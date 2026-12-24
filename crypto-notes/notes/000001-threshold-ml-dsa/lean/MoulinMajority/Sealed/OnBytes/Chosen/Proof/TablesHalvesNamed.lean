import MoulinMajority.Sealed.OnBytes.Chosen.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Proof.SealsBase
import Common.Hops.Proof.HiddenLate
/-! # Pair keys of honest pairs are uniform names -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Halves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
set_option exponentiation.threshold 600

section
variable {Z : Type} {W : Z → Type} {ν : (z : Z) → PMF (W z)} {T T' : Tab W} {d : ℝ≥0∞}
theorem ask_same {z : Z} {k k' : W z → Prog Z W Bool} (e : T z = T' z) (old : ∀ v, T z = some v → lazy ν (k v) T true ≤ lazy ν (k' v) T' true + d)
    (new : T z = none → ∀ v, lazy ν (k v) (put T z v) true ≤ lazy ν (k' v) (put T' z v) true + d) :
    lazy ν (.ask z k) T true ≤ lazy ν (.ask z k') T' true + d := by
  rcases u : T z with _ | v
  · rw [lazy_new k u, lazy_new k' (e ▸ u), ← avg_plus]; exact avg_le_avg fun v _ => new u v
  · rw [lazy_ask_some k u, lazy_ask_some k' (e ▸ u)]; exact old v u
theorem fill_same {z : Z} {p p' : Prog Z W Bool} (e : T z = T' z) (old : ∀ v, T z = some v → lazy ν p T true ≤ lazy ν p' T' true + d)
    (new : T z = none → ∀ v, lazy ν p (put T z v) true ≤ lazy ν p' (put T' z v) true + d) : lazy ν p T true ≤ lazy ν p' T' true + d := by
  rcases u : T z with _ | v
  · rw [← fill_true p u, ← fill_true p' (e ▸ u), ← avg_plus]; exact avg_le_avg fun v _ => new u v
  · exact old v u
theorem both_two {P : Z → Prop} {I : Tab W → Tab W → Prop} (agree : ∀ T T' z, P z → I T T' → T z = T' z)
    (keep : ∀ T T' z v, P z → I T T' → I (put T z v) (put T' z v)) {p : Prog Z W α} (a : Only P p) {K K' : α → Prog Z W Bool}
    (h : ∀ r T T', I T T' → lazy ν (K r) T true ≤ lazy ν (K' r) T' true + d) :
    ∀ T T', I T T' → lazy ν (p >>= K) T true ≤ lazy ν (p >>= K') T' true + d := by
  induction p with
  | ret x => exact h x
  | draw q k ih =>
    intro T T' i
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => ih b (a b) T T' i
  | ask z k ih =>
    exact fun T T' i => ask_same (agree T T' z a.1 i) (fun v _ => ih v (a.2 v) T T' i) fun _ v => ih v (a.2 v) _ _ (keep T T' z v a.1 i)
end
theorem avg_hits {N J : Type} [Fintype N] [Nonempty N] (j : J) (l : List (J × N)) :
    avg (unif N) (fun c => if (j, c) ∈ l then 1 else 0) ≤ l.length * (Fintype.card N : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => simp [avg]
  | cons y l ih =>
    refine le_trans (avg_le_avg (F' := fun c => (if (j, c) ∈ l then 1 else 0) + indB (decide (c = y.2))) fun c _ => ?_) ?_
    · split_ifs with u v
      · exact le_self_add
      · obtain rfl := (List.mem_cons.1 u).resolve_right v
        simp [indB]
      all_goals exact bot_le
    · rw [Linking.Guess.avg_sum, Key.avg_point, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih le_rfl
theorem avg_xor (v : Dig) (F : Dig → ℝ≥0∞) : avg (unif Dig) F = avg (unif Dig) fun x => F fun n => x n ^^^ v n := by
  let e : Dig ≃ Dig := Function.Involutive.toPerm (fun x n => x n ^^^ v n) fun x => funext fun _ => Seal.xor_back ..
  simp only [avg, unif, PMF.uniformOfFintype_apply]
  exact (e.tsum_eq _).symm

abbrev hz (a b : Party G) (h : Handle G) : WideAt G := .inl (.inl (.inr (.half a b h)))
abbrev kz (h : Handle G) (p : Party G × Party G) : WideAt G := .inr (.key (some h) p)
abbrev sz (i : Party G) (s : Source) (t : Deal G) (j : Party G) : WideAt G := .inl (.inl (.inr (.sent i s t j)))
abbrev mz (j : Party G) (y : Short) : WideAt G := .inl (.inl (.inr (.made j y)))
def Plain : WideAt G → Prop
  | .inl (.inl (.inr (.half ..))) | .inr (.key (some _) _) | .inl (.inl (.inr (.sent ..))) | .inl (.inl (.inr (.made ..))) => False | _ => True
/-- U lists the halves that stand for a key: only the left side has read them. -/
structure Tie' (X U : List (Party G × Party G × Handle G)) (s m : List (Party G × Ct)) (T T' : Tab (Wide G)) : Prop where
  same : ∀ z, (∀ y ∈ U, z ≠ hz y.1 y.2.1 y.2.2) → (∀ h p, z ≠ kz h p) → T z = T' z
  used : ∀ a b h, (a, b, h) ∈ U → a ∉ G.corrupt ∧ b ∉ G.corrupt ∧ (b, h.from a b) ∈ s ∧ ∃ u v : Dig, T (hz a b h) = some u ∧ T (hz b a h) = some v ∧
    T' (kz h (pairOf a b)) = some fun n => u n ^^^ v n
  key : ∀ h p, T' (kz h p) ≠ none → (p.1, p.2, h) ∈ U ∨ (p.2, p.1, h) ∈ U
  read : ∀ a b h, a ∉ G.corrupt → b ∉ G.corrupt → T (hz a b h) ≠ none → (b, h.from a b) ∈ m ∨ (a, b, h) ∈ U ∨ (b, a, h) ∈ U ∨ (a, b, h) ∈ X
  apart : ∀ x ∈ s, x ∉ m
  sent : ∀ i u t j c, T (sz i u t j) = some c → (j, c) ∈ s
  made : ∀ j y c, T (mz j y) = some c → (j, c) ∈ m
abbrev Tie := Tie' (G := G) []
variable {X U : List (Party G × Party G × Handle G)} {s m : List (Party G × Ct)} {T T' : Tab (Wide G)}
/-- A new value at a point that is no key and no half in U. -/
theorem Tie'.put (h : Tie' X U s m T T') {s' m'} (z : WideAt G) (v) (n : T z = none) (nk : ∀ h p, z ≠ kz h p) (hs : s ⊆ s') (hm : m ⊆ m') (ap : ∀ x ∈ s', x ∉ m')
    (r : ∀ a b k, z = hz a b k → a ∉ G.corrupt → b ∉ G.corrupt → (b, k.from a b) ∈ m' ∨ (a, b, k) ∈ U ∨ (b, a, k) ∈ U ∨ (a, b, k) ∈ X)
    (se : ∀ i u t j c, put T z v (sz i u t j) = some c → z = sz i u t j → (j, c) ∈ s') (ma : ∀ j y c, put T z v (mz j y) = some c → z = mz j y → (j, c) ∈ m') :
    Tie' X U s' m' (Linking.Guess.put T z v) (Linking.Guess.put T' z v) := by
  refine ⟨fun y a b => ?_, fun a b k u => ?_, fun k p u => h.key k p (by rwa [put_ne _ _ (nk k p).symm] at u), fun a b k ha hb u => ?_, ap,
    fun i u t j c e => ?_, fun j y c e => ?_⟩
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y a b
  · obtain ⟨h₁, h₂, h₃, x, y, e₁, e₂, e₃⟩ := h.used a b k u
    refine ⟨h₁, h₂, hs h₃, x, y, ?_, ?_, by rw [put_ne _ _ (nk _ _).symm]; exact e₃⟩
    · rw [put_ne _ _ fun c => by rw [← c, e₁] at n; cases n]; exact e₁
    · rw [put_ne _ _ fun c => by rw [← c, e₂] at n; cases n]; exact e₂
  · by_cases c : z = hz a b k
    · exact r a b k c ha hb
    · rw [put_ne _ _ (Ne.symm c)] at u; exact (h.read a b k ha hb u).imp_left fun w => hm w
  · by_cases w : z = sz i u t j
    · exact se _ _ _ _ _ e w
    · rw [put_ne _ _ (Ne.symm w)] at e; exact hs (h.sent _ _ _ _ _ e)
  · by_cases w : z = mz j y
    · exact ma _ _ _ e w
    · rw [put_ne _ _ (Ne.symm w)] at e; exact hm (h.made _ _ _ e)
theorem Tie.grow (h : Tie U s m T T') {s' m'} (hs : s ⊆ s') (hm : m ⊆ m') (ap : ∀ x ∈ s', x ∉ m') : Tie U s' m' T T' :=
  ⟨h.same, fun a b k u => let ⟨h₁, h₂, h₃, w⟩ := h.used a b k u; ⟨h₁, h₂, hs h₃, w⟩, h.key, fun a b k ha hb u => (h.read a b k ha hb u).imp_left fun w => hm w, ap,
    fun _ _ _ _ _ e => hs (h.sent _ _ _ _ _ e), fun _ _ _ e => hm (h.made _ _ _ e)⟩
theorem Tie.agree (T T' : Tab (Wide G)) (z) (p : Plain z) (h : Tie U s m T T') : T z = T' z :=
  h.same z (fun _ _ e => by subst e; exact p) fun _ _ e => by subst e; exact p
theorem Tie.plain (T T' : Tab (Wide G)) (z v) (p : Plain z) (h : Tie U s m T T') : Tie U s m (Linking.Guess.put T z v) (Linking.Guess.put T' z v) := by
  have n {y : WideAt G} (u : ¬ Plain y) : y ≠ z := fun e => u (e ▸ p)
  refine ⟨fun y a b => ?_, fun a b k u => ?_, fun k q u => h.key k q (by rwa [put_ne _ _ (n id)] at u),
    fun a b k ha hb u => h.read a b k ha hb (by rwa [put_ne _ _ (n id)] at u), h.apart,
    fun i u t j c e => h.sent _ _ _ _ _ (by rwa [put_ne _ _ (n id)] at e), fun j y c e => h.made _ _ _ (by rwa [put_ne _ _ (n id)] at e)⟩
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y a b
  · obtain ⟨h₁, h₂, h₃, x, y, e₁, e₂, e₃⟩ := h.used a b k u
    exact ⟨h₁, h₂, h₃, x, y, (put_ne _ _ (n id)).trans e₁, (put_ne _ _ (n id)).trans e₂, (put_ne _ _ (n id)).trans e₃⟩
/-- The first use of a name, where the half from b to a stands at v on both sides. -/
theorem Tie'.first {a b : Party G} {k : Handle G} (h : Tie' [(b, a, k)] U s m T T') (ha : a ∉ G.corrupt) (hb : b ∉ G.corrupt) (ne : a ≠ b) (own : (b, k.from a b) ∈ s)
    (n₁ : (a, b, k) ∉ U) (n₂ : (b, a, k) ∉ U) (n : T (hz a b k) = none) {v : Dig} (e : T (hz b a k) = some v) (x : Dig) :
    Tie ((a, b, k) :: U) s m (Linking.Guess.put T (hz a b k) x) (Linking.Guess.put T' (kz k (pairOf a b)) fun n => x n ^^^ v n) := by
  have ne' : hz b a k ≠ hz a b k := fun c => ne (by cases c; rfl)
  refine ⟨fun y u w => ?_, fun a' b' k' u => ?_, fun k' p u => ?_, fun a' b' k' ha' hb' u => ?_, h.apart,
    fun i u t j c e => h.sent _ _ _ _ _ (by rwa [put_ne _ _ (by nofun)] at e), fun j y c e => h.made _ _ _ (by rwa [put_ne _ _ (by nofun)] at e)⟩
  · rw [put_ne _ _ (u _ (.head _)), put_ne _ _ (w _ _)]; exact h.same y (fun c o => u c (.tail _ o)) w
  · rcases List.mem_cons.1 u with u | u
    · cases u; exact ⟨ha, hb, own, x, v, put_self .., (put_ne _ _ ne').trans e, put_self ..⟩
    obtain ⟨h₁, h₂, h₃, y, y', e₁, e₂, e₃⟩ := h.used a' b' k' u
    refine ⟨h₁, h₂, h₃, y, y', ?_, ?_, ?_⟩
    · rw [put_ne _ _ fun c => by cases c; rw [n] at e₁; cases e₁]; exact e₁
    · rw [put_ne _ _ fun c => by cases c; rw [n] at e₂; cases e₂]; exact e₂
    · rw [put_ne _ _ fun c => ?_]; · exact e₃
      have := h.key k (pairOf a b) (by rw [← c, e₃]; nofun)
      unfold pairOf at this
      rcases le_total a b with l | l <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, l] at this
      exacts [this.elim n₁ n₂, this.elim n₂ n₁]
  · by_cases c : kz k' p = kz k (pairOf a b)
    · cases c
      unfold pairOf
      rcases le_total a b with l | l <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, l]
      exacts [.inl (.head _), .inr (.head _)]
    · rw [put_ne _ _ c] at u; exact (h.key k' p u).imp (.tail _) (.tail _)
  · by_cases c : hz a' b' k' = hz a b k
    · cases c; exact .inr (.inl (.head _))
    · rw [put_ne _ _ c] at u; exact (h.read _ _ _ ha' hb' u).imp_right (Or.imp (.tail _) fun w => w.elim (fun w => .inl (.tail _ w)) fun w => by
        cases List.mem_singleton.1 w; exact .inl (.head _))
theorem Tie.weak (h : Tie U s m T T') : Tie' X U s m T T' :=
  ⟨h.same, h.used, h.key, fun a b k ha hb u => (h.read a b k ha hb u).imp_right (Or.imp_right (Or.imp_right nofun)), h.apart, h.sent, h.made⟩
abbrev L (p : Wides G Bool) (T : Tab (Wide G)) : ℝ≥0∞ := lazy (wideLaw G) p T true
/-- The key under a name of two honest parties is the value of the name. -/
theorem key_step {lo hi : Party G} {k : Handle G} (lt : lo < hi) (hl : lo ∉ G.corrupt) (hh : hi ∉ G.corrupt) (own : (hi, k.2.1) ∈ s ∨ (lo, k.2.2) ∈ s)
    (h : Tie U s m T T') {K K' : Dig → Wides G Bool} {d : ℝ≥0∞} (next : ∀ y U T T', Tie U s m T T' → L (K y) T ≤ L (K' y) T' + d) :
    L (keyAt 5 (lo, hi) (some k) >>= K) T ≤ L (keyAt 6 (lo, hi) (some k) >>= K') T' + d := by
  have p₁ : pairOf lo hi = (lo, hi) := by simp [pairOf, lt.le]
  have p₂ : pairOf hi lo = (lo, hi) := by simp [pairOf, lt.le]
  show L (.ask (hz lo hi k) fun u => .ask (hz hi lo k) fun v => K fun n => u n ^^^ v n) T ≤ L (.ask (kz k (lo, hi)) K') T' + d
  by_cases u₁ : (lo, hi, k) ∈ U
  · obtain ⟨-, -, -, x, y, e₁, e₂, e₃⟩ := h.used _ _ _ u₁
    rw [p₁] at e₃
    unfold L; rw [lazy_ask_some _ e₁, lazy_ask_some _ e₂, lazy_ask_some _ e₃]; exact next _ _ _ _ h
  by_cases u₂ : (hi, lo, k) ∈ U
  · obtain ⟨-, -, -, x, y, e₁, e₂, e₃⟩ := h.used _ _ _ u₂
    rw [p₂] at e₃
    unfold L; rw [lazy_ask_some _ e₂, lazy_ask_some _ e₁, lazy_ask_some _ e₃, show (fun n => y n ^^^ x n) = fun n => x n ^^^ y n from funext fun _ => Seal.xor_swap ..]
    exact next _ _ _ _ h
  have first {a b : Party G} (ha : a ∉ G.corrupt) (hb : b ∉ G.corrupt) (ne : a ≠ b) (own : (b, k.from a b) ∈ s) (n₁ : (a, b, k) ∉ U) (n₂ : (b, a, k) ∉ U)
      (pp : pairOf a b = (lo, hi)) (p : Wides G Bool) (shape : ∀ (T : Tab (Wide G)) (v : Dig), T (hz a b k) = none → T (hz b a k) = some v →
        L p T = avg (unif Dig) fun x => L (K fun n => x n ^^^ v n) (put T (hz a b k) x)) : L p T ≤ L (.ask (kz k (lo, hi)) K') T' + d := by
    have go {T T'} (h : Tie' [(b, a, k)] U s m T T') (v : Dig) (e : T (hz b a k) = some v) : L p T ≤ L (.ask (kz k (lo, hi)) K') T' + d := by
      have n : T (hz a b k) = none := by_contra fun c => (h.read a b k ha hb c).elim (h.apart _ own) fun w => w.elim n₁ fun w => w.elim n₂ fun w =>
        ne (by cases List.mem_singleton.1 w; rfl)
      have n' : T' (kz k (lo, hi)) = none := by_contra fun c => (h.key _ _ c).elim u₁ u₂
      rw [shape T v n e]; unfold L
      rw [lazy_new _ n']
      refine le_of_le_of_eq ?_ (congrArg (· + d) (avg_xor v _).symm)
      rw [← avg_plus]
      exact avg_le_avg fun x _ => next _ _ _ _ (pp ▸ h.first ha hb ne own n₁ n₂ n e x)
    have off : ∀ y ∈ U, hz b a k ≠ hz y.1 y.2.1 y.2.2 := fun y o c => n₂ (by cases c; exact o)
    exact fill_same (z := hz b a k) (h.same _ off (by nofun)) (fun v e => go h.weak v e) fun e v =>
      go (h.weak.put _ v e (by nofun) (fun _ => id) (fun _ => id) h.apart (fun _ _ _ c _ _ => by cases c; exact .inr (.inr (.inr (.head _))))
        (by nofun) (by nofun)) v (put_self ..)
  have ne : lo ≠ hi := lt.ne
  rcases own with own | own
  · refine first hl hh ne (by rwa [Handle.from, if_pos lt]) u₁ u₂ p₁ _ fun T v n e => ?_
    unfold L; rw [lazy_new _ n]
    refine congrArg _ (funext fun x => ?_)
    rw [lazy_ask_some _ ((put_ne _ _ fun c => ne (by cases c; rfl)).trans e)]
  · refine first hh hl ne.symm (by rwa [Handle.from, if_neg lt.not_gt]) u₂ u₁ p₂ _ fun T v n e => ?_
    unfold L; rw [lazy_ask_some _ e, lazy_new _ n]
    exact congrArg _ (funext fun x => by rw [show (fun n => v n ^^^ x n) = fun n => x n ^^^ v n from funext fun _ => Seal.xor_swap ..])
/-- A ciphertext is read at the point z. A new value lies in the list l with a small chance. -/
theorem new_value {z : WideAt G} {c : Wide G z → Ct} (law : (wideLaw G z).map c = unif Ct) (j : Party G) (l : List (Party G × Ct)) {N : ℕ} (len : l.length ≤ N)
    (e : T z = T' z) {k k' : Wide G z → Wides G Bool} {d : ℝ≥0∞} (old : ∀ v, T z = some v → L (k v) T ≤ L (k' v) T' + d)
    (new : T z = none → ∀ v, (j, c v) ∉ l → L (k v) (put T z v) ≤ L (k' v) (put T' z v) + d) :
    L (.ask z k) T ≤ L (.ask z k') T' + (d + N * (Fintype.card Ct : ℝ≥0∞)⁻¹) := by
  unfold L at *
  rcases u : T z with _ | v
  swap; · rw [lazy_ask_some k u, lazy_ask_some k' (e ▸ u)]; exact (old v u).trans (add_le_add le_rfl le_self_add)
  rw [lazy_new k u, lazy_new k' (e ▸ u), ← add_assoc, ← avg_plus]
  have price := avg_hits j l
  rw [← law, Hop.avg_map] at price
  refine le_trans ?_ (add_le_add le_rfl (price.trans (by gcongr)))
  refine le_of_le_of_eq (avg_le_avg fun v _ => ?_) (Linking.Guess.avg_sum ..)
  by_cases q : (j, c v) ∈ l
  · exact (PMF.coe_le_one _ _).trans (le_add_left (if_pos q).ge)
  · exact (new u v q).trans le_self_add
theorem named (N : ℕ) (p : Prims G Bool) : ∀ ns ne U s m T T', Law.Calls Prim.sends p ns → Law.Calls Prim.encs p ne → s.length + ns ≤ N → m.length + ne ≤ N →
    Safe p s m → Tie U s m T T' → L (p.via (direct 5)) T ≤ L (p.via (direct 6)) T' + (ns + ne : ℕ) * (N * (Fintype.card Ct : ℝ≥0∞)⁻¹) := by
  induction p with
  | ret a => intros; exact le_self_add
  | draw q k ih =>
    intro ns ne U s m T T' c c' l l' f t
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b hb => ih b ns ne U s m T T' (c b hb) (c' b hb) l l' (f b hb) t
  | ask x k ih =>
    intro ns ne U s m T T' c c' l l' f t
    have plain (e : direct 6 x = direct 5 x) (a : Only Plain (direct 5 x)) (u : Prim.sends x = false) (u' : Prim.encs x = false) (f : ∀ r, Safe (k r) s m) :
        L ((Prog.ask x k).via (direct 5)) T ≤ L ((Prog.ask x k).via (direct 6)) T' + (ns + ne : ℕ) * (N * (Fintype.card Ct : ℝ≥0∞)⁻¹) := by
      show L (direct 5 x >>= _) T ≤ L (direct 6 x >>= _) T' + _
      rw [e]
      exact both_two (I := Tie U s m) Tie.agree Tie.plain a (fun r T T' t => ih r ns ne U s m T T' (by simpa [u] using c.2 r) (by simpa [u'] using c'.2 r) l l' (f r) t) T T' t
    cases x with
    | ora | side | ask | more | nonce | seeds | reveal => exact plain rfl ⟨trivial, fun _ => trivial⟩ rfl rfl f
    | send i u w j =>
      obtain ⟨ns, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ns from c.1)
      have next (y T T') (t : Tie U ((j, y) :: s) m T T') := ih y ns ne U _ m T T' (c.2 y) (c'.2 y) (by rw [List.length_cons]; omega) l' (f y) t
      rw [show ((ns + 1 + ne : ℕ) : ℝ≥0∞) = (ns + ne : ℕ) + 1 by push_cast; ring, add_mul, one_mul]
      exact new_value (z := sz i u w j) (c := id) (PMF.map_id _) j m (by omega) (t.same _ (by nofun) (by nofun))
        (fun v e => next v _ _ (t.grow (List.subset_cons_self ..) (fun _ => id) fun x o => (List.mem_cons.1 o).elim (fun q => q ▸ t.apart _ (t.sent _ _ _ _ _ e)) (t.apart x)))
        fun e v q => next v _ _ (t.put _ v e (by nofun) (List.subset_cons_self ..) (fun _ => id) (fun x o => (List.mem_cons.1 o).elim (fun r => r ▸ q) (t.apart x))
          (by nofun) (fun _ _ _ _ _ a b => by cases b; rw [put_self] at a; cases a; exact .head _) (by nofun))
    | encaps j y =>
      obtain ⟨ne, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ne from c'.1)
      have next (y T T') (t : Tie U s ((j, y) :: m) T T') := ih y ns ne U s _ T T' (c.2 y) (c'.2 y) l (by rw [List.length_cons]; omega) (f y) t
      rw [show ((ns + (ne + 1) : ℕ) : ℝ≥0∞) = (ns + ne : ℕ) + 1 by push_cast; ring, add_mul, one_mul]
      exact new_value (z := mz j y) (c := id) (PMF.map_id _) j s (by omega) (t.same _ (by nofun) (by nofun))
        (fun v e => next v _ _ (t.grow (fun _ => id) (List.subset_cons_self ..) fun x o r => (List.mem_cons.1 r).elim
          (fun q => t.apart x o (q ▸ t.made _ _ _ e)) (t.apart x o)))
        fun e v q => next v _ _ (t.put _ v e (by nofun) (fun _ => id) (List.subset_cons_self ..) (fun x o r => (List.mem_cons.1 r).elim (fun r => q (r ▸ o)) (t.apart x o))
          (by nofun) (by nofun) fun _ _ _ a b => by cases b; rw [put_self] at a; cases a; exact .head _)
    | half a b h =>
      have next (y T T') (t : Tie U s m T T') := ih y ns ne U s m T T' (c.2 y) (c'.2 y) l l' (f.2 y) t
      have off : ∀ y ∈ U, hz a b h ≠ hz y.1 y.2.1 y.2.2 := fun y o e => by
        cases e
        obtain ⟨h₁, h₂, h₃, -⟩ := t.used _ _ _ o
        exact f.1.elim h₁ fun w => w.elim h₂ (t.apart _ h₃)
      exact ask_same (z := hz a b h) (t.same _ off (by nofun)) (fun v _ => next v _ _ t) fun e v => next v _ _
        (t.put _ v e (by nofun) (fun _ => id) (fun _ => id) t.apart (fun _ _ _ e ha hb => by cases e; exact .inl ((f.1.resolve_left ha).resolve_left hb))
          (by nofun) (by nofun))
    | eval h u =>
      rcases h with _ | h
      · cases u <;> exact plain rfl ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩ rfl rfl f.2
      obtain ⟨⟨sh, o⟩, f⟩ := f
      obtain ⟨lt, o⟩ := o h rfl
      show L ((keyAt 5 (u.pair.1, u.pair.2) (some h) >>= _) >>= _) T ≤ L ((keyAt 6 (u.pair.1, u.pair.2) (some h) >>= _) >>= _) T' + _
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      exact key_step lt sh.1 sh.2 o t fun y U T T' t => both_two (I := Tie U s m) Tie.agree Tie.plain (p := cellAt' y u) (by cases u <;> exact ⟨trivial, fun _ => trivial⟩)
        (fun r T T' t => ih r ns ne U s m T T' (c.2 r) (c'.2 r) l l' (f r) t) T T' t
theorem primed_eq (k : ℕ) (B : Caller (Prim.Ans (G := G))) : (primed G k).chance B = (L ((B ()).via (direct k)) fun _ => none).toReal := by
  rw [primed, chance_on]
  refine congrArg (fun p => (lazy (wideLaw G) p (fun _ => none) true).toReal) ?_
  show (B ()).serve _ () >>= (fun r => pure r.1) = _
  rw [serve_plain, bind_map_left]; exact bind_pure _
theorem keysNamed : KeysNamed := fun G B m e hm he f => by
  have := named (m + e) (B ()) m e [] [] [] (fun _ => none) (fun _ => none) hm he (by simp) (by simp) f
    ⟨fun _ _ _ => rfl, nofun, fun _ _ u => absurd rfl u, fun _ _ _ _ _ u => absurd rfl u, nofun, nofun, nofun⟩
  rw [primed_eq, primed_eq]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) (this.trans ?_)
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine add_le_add le_rfl ?_
  have card : (2 : ℝ≥0∞) ^ 512 ≤ Fintype.card Ct := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num), ← Nat.cast_add, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, ← mul_assoc, ← sq, div_eq_mul_inv]
  exact mul_le_mul_right (ENNReal.inv_le_inv.2 card) _
end MoulinMajority.Sealed.OnBytes.Chosen.Halves
