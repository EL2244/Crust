import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.NamedBox
/-! # A key of two honest parties holds a half that only it reads, so it is a uniform value of its name -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Secrets
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Chosen.Halves (ask_same fill_same both_two avg_xor)
variable {G : Setup} {α β : Type} (K : MoulinMajority.Kem) (z : Party G → Dig)

abbrev At (G : Setup) := (Oracle G ⊕ Own G) ⊕ KeyCell G
abbrev oz (x : Rest G) : At G := .inr (.own (owner x) x)
abbrev bz (x : Rest G) : At G := .inr (.base (decaps K (z (owner x).1) (owner x).2) x)
abbrev kz (h : Handle G) (p : Party G × Party G) : At G := .inl (.inr (.key (some h) p))
def Free : At G → Prop
  | .inr (.own _ x) => x.1 ∈ G.corrupt ∨ x.2.1 ∈ G.corrupt | .inl (.inr (.key (some _) _)) => False | _ => True
abbrev Pairs (G : Setup) := List (Party G × Ct)
variable (ch D : Pairs G) (T T' : Tab (Inside G))
/-- The half x stands at u. D lists the ciphertexts that were read as no challenge. -/
def Val (x : Rest G) (u : Dig) : Prop := owner x ∈ ch ∧ T (oz x) = some u ∨ owner x ∉ ch ∧ owner x ∈ D ∧ T (bz K z x) = some u
def Holds (h : Handle G) (p : Party G × Party G) : Prop := T' (kz h p) = none ∧ T (oz (p.1, p.2, h)) = none ∧ T (oz (p.2, p.1, h)) = none ∨
  ∃ u v, Val K z ch D T (p.1, p.2, h) u ∧ Val K z ch D T (p.2, p.1, h) v ∧ T' (kz h p) = some fun n => u n ^^^ v n
structure Tie (X : Option (Handle G × Party G × Party G)) : Prop where
  same : ∀ y, Free y → T y = T' y
  holds : ∀ h p, p.1 < p.2 → Shut p → some (h, p) ≠ X → Holds K z ch D T T' h p
variable {K z ch D T T'} {ch' D' : Pairs G} {U U' : Tab (Inside G)} {X : Option (Handle G × Party G × Party G)}
theorem kept {y : At G} (n : T y = none) (w) (y' v) (e : T y' = some v) : put T y w y' = some v :=
  (put_ne _ _ fun c => by subst c; rw [n] at e; cases e).trans e
theorem Val.step {x u} (h : Val K z ch D T x u) (t : ∀ y v, T y = some v → U y = some v) (c : ch ⊆ ch') (n : ∀ y ∈ ch', y ∉ ch → y ∉ D) (d : D ⊆ D') :
    Val K z ch' D' U x u := h.imp (fun a => ⟨c a.1, t _ _ a.2⟩) fun a => ⟨fun m => n _ m a.1 a.2.1, d a.2.1, t _ _ a.2.2⟩
theorem Holds.step {h p} (a : Holds K z ch D T T' h p) (t : ∀ y v, T y = some v → U y = some v) (t' : ∀ y v, T' y = some v → U' y = some v)
    (e₁ : U (oz (p.1, p.2, h)) = T (oz (p.1, p.2, h))) (e₂ : U (oz (p.2, p.1, h)) = T (oz (p.2, p.1, h))) (e₃ : U' (kz h p) = T' (kz h p))
    (c : ch ⊆ ch') (n : ∀ y ∈ ch', y ∉ ch → y ∉ D) (d : D ⊆ D') : Holds K z ch' D' U U' h p :=
  a.imp (fun a => ⟨e₃.trans a.1, e₁.trans a.2.1, e₂.trans a.2.2⟩) fun ⟨u, v, a₁, a₂, a₃⟩ => ⟨u, v, a₁.step t c n d, a₂.step t c n d, t' _ _ a₃⟩
theorem Tie.grow (t : Tie K z ch D T T' X) (c : ch ⊆ ch') (n : ∀ y ∈ ch', y ∉ ch → y ∉ D) (d : D ⊆ D') : Tie K z ch' D' T T' X :=
  ⟨t.same, fun h p a b e => (t.holds h p a b e).step (fun _ _ => id) (fun _ _ => id) rfl rfl rfl c n d⟩
theorem Tie.free (t : Tie K z ch D T T' X) {y} (f : Free y) (n : T y = none) (w) : Tie K z ch D (put T y w) (put T' y w) X := by
  refine ⟨fun y' u => ?_, fun h p a b e => (t.holds h p a b e).step (kept n w) (kept ((t.same y f).symm.trans n) w)
    (put_ne _ _ fun c => by subst c; exact f.elim b.1 b.2) (put_ne _ _ fun c => by subst c; exact f.elim b.2 b.1) (put_ne _ _ fun c => by subst c; exact f)
    (fun _ => id) (fun _ a b => (b a).elim) fun _ => id⟩
  by_cases c : y' = y
  · subst c; rw [put_self, put_self]
  · rw [put_ne _ _ c, put_ne _ _ c]; exact t.same y' u
theorem Tie.own {h} {p : Party G × Party G} (t : Tie K z ch D T T' (some (h, p))) (lt : p.1 < p.2) (sh : Shut p) {x} (o : x = (p.1, p.2, h) ∨ x = (p.2, p.1, h))
    (n : T (oz x) = none) (w) : Tie K z ch D (put T (oz x) w) T' (some (h, p)) := by
  refine ⟨fun y u => (put_ne _ _ fun c => ?_).trans (t.same y u), fun h' p' a b e => (t.holds h' p' a b e).step (kept n w) (fun _ _ => id)
    (put_ne _ _ fun c => ?_) (put_ne _ _ fun c => ?_) rfl (fun _ => id) (fun _ a b => (b a).elim) fun _ => id⟩
  · subst c; rcases o with rfl | rfl; exacts [u.elim sh.1 sh.2, u.elim sh.2 sh.1]
  all_goals
    obtain ⟨a₁, a₂⟩ := p; obtain ⟨b₁, b₂⟩ := p'
    have c' := (Hop.Keyed.Cell.own.inj (Sum.inr.inj c)).2
    rcases o with rfl | rfl <;> cases c' <;> first | exact e rfl | exact lt_asymm lt a
theorem Tie.key {h} {p : Party G × Party G} (t : Tie K z ch D T T' (some (h, p))) (n : T' (kz h p) = none) (w) : Tie K z ch D T (put T' (kz h p) w) (some (h, p)) :=
  ⟨fun y u => (t.same y u).trans (put_ne _ _ fun c => by subst c; exact u).symm, fun h' p' a b e => (t.holds h' p' a b e).step (fun _ _ => id) (kept n w) rfl rfl
    (put_ne _ _ fun c => e (by cases c; rfl)) (fun _ => id) (fun _ a b => (b a).elim) fun _ => id⟩
theorem Tie.close {h p} (t : Tie K z ch D T T' (some (h, p))) (a : Holds K z ch D T T' h p) : Tie K z ch D T T' none :=
  ⟨t.same, fun h' p' l s _ => if e : some (h', p') = some (h, p) then by cases e; exact a else t.holds h' p' l s e⟩
theorem Tie.ask (t : Tie K z ch D T T' none) {y} (f : Free y) {k k' : Inside G y → Insides G Bool} {d : ℝ≥0∞}
    (next : ∀ v T T', Tie K z ch D T T' none → L (k v) T ≤ L (k' v) T' + d) : L (.ask y k) T ≤ L (.ask y k') T' + d :=
  ask_same (t.same y f) (fun v _ => next v _ _ t) fun n v => next v _ _ (t.free f n v)
variable {s : St G}
theorem half_eq (x : Rest G) (k : Dig → Insides G Bool) : halfOn K baseIn (hidIn true) s x >>= k = if owner x ∈ s.2 then .ask (oz x) k else .ask (bz K s.1.seed x) k := by
  unfold halfOn; split_ifs <;> rfl
theorem Val.read {x u} (h : Val K s.1.seed s.2 D T x u) (k : Dig → Insides G Bool) : L (halfOn K baseIn (hidIn true) s x >>= k) T = L (k u) T := by
  rw [half_eq]; unfold L
  rcases h with h | h
  · rw [if_pos h.1, lazy_ask_some _ h.2]
  · rw [if_neg h.1, lazy_ask_some _ h.2.2]
theorem key_step {lo hi : Party G} {h : Handle G} (lt : lo < hi) (sh : Shut (lo, hi)) (own : owner (lo, hi, h) ∈ s.2 ∨ owner (hi, lo, h) ∈ s.2)
    (d₁ : owner (lo, hi, h) ∈ D) (d₂ : owner (hi, lo, h) ∈ D) (t : Tie K s.1.seed s.2 D T T' none) {k k' : Dig → Insides G Bool} {d : ℝ≥0∞}
    (next : ∀ y T T', Tie K s.1.seed s.2 D T T' none → L (k y) T ≤ L (k' y) T' + d) :
    L (halfOn K baseIn (hidIn true) s (lo, hi, h) >>= fun u => halfOn K baseIn (hidIn true) s (hi, lo, h) >>= fun v => k fun n => u n ^^^ v n) T ≤
      L (.ask (kz h (lo, hi)) k') T' + d := by
  rcases t.holds h (lo, hi) lt sh nofun with ⟨n₃, n₁, n₂⟩ | ⟨u, v, e₁, e₂, e₃⟩
  swap
  · rw [e₁.read, e₂.read]; unfold L; rw [lazy_ask_some _ e₃]; exact next _ _ _ t
  replace t : Tie K s.1.seed s.2 D T T' (some (h, lo, hi)) := ⟨t.same, fun h p a b _ => t.holds h p a b nofun⟩
  have first {x x' : Rest G} (o : x = (lo, hi, h) ∧ x' = (hi, lo, h) ∨ x = (hi, lo, h) ∧ x' = (lo, hi, h)) (own : owner x ∈ s.2) (n : T (oz x) = none)
      (n' : T (oz x') = none) (p : Insides G Bool) (shape : ∀ (T : Tab (Inside G)) (v : Dig), T (oz x) = none → Val K s.1.seed s.2 D T x' v →
        L p T = avg (unif Dig) fun y => L (k fun n => y n ^^^ v n) (put T (oz x) y)) : L p T ≤ L (.ask (kz h (lo, hi)) k') T' + d := by
    have o₁ : x = (lo, hi, h) ∨ x = (hi, lo, h) := o.imp (·.1) (·.1)
    have go {T T'} (t : Tie K s.1.seed s.2 D T T' (some (h, lo, hi))) (n : T (oz x) = none) (n₃ : T' (kz h (lo, hi)) = none) (v : Dig)
        (e : Val K s.1.seed s.2 D T x' v) : L p T ≤ L (.ask (kz h (lo, hi)) k') T' + d := by
      rw [shape T v n e]; unfold L
      rw [lazy_new _ n₃]
      refine le_of_le_of_eq ?_ (congrArg (· + d) (avg_xor v _).symm)
      rw [← avg_plus]
      refine avg_le_avg fun y _ => next _ _ _ (((t.own lt sh o₁ n y).key n₃ _).close (.inr ?_))
      have a : Val K s.1.seed s.2 D (put T (oz x) y) x y := .inl ⟨own, put_self ..⟩
      have b : Val K s.1.seed s.2 D (put T (oz x) y) x' v := e.step (kept n y) (fun _ => id) (fun _ a b => (b a).elim) fun _ => id
      rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨y, v, a, b, put_self ..⟩, ⟨v, y, b, a, (put_self ..).trans (congrArg some (funext fun _ => Seal.xor_swap ..))⟩]
    have ne : oz x ≠ oz x' := fun c => by
      have c' := (Hop.Keyed.Cell.own.inj (Sum.inr.inj c)).2
      rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lt.ne (by cases c'; rfl)
    by_cases u : owner x' ∈ s.2
    · refine (fill_true (ν := insideLaw G) p n').ge.trans ((avg_le_avg fun v _ => ?_).trans_eq (avg_const ..))
      exact go (t.own lt sh (o.symm.imp (·.2) (·.2)) n' v) ((put_ne _ _ ne).trans n) n₃ v (.inl ⟨u, put_self ..⟩)
    · have dd : owner x' ∈ D := by rcases o with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [d₂, d₁]
      exact fill_same (z := bz K s.1.seed x') (t.same _ trivial) (fun v e => go t n n₃ v (.inr ⟨u, dd, e⟩)) fun e v =>
        go (t.free (y := bz K s.1.seed x') trivial e v) ((put_ne _ _ (by nofun)).trans n) ((put_ne _ _ (by nofun)).trans n₃) v (.inr ⟨u, dd, put_self ..⟩)
  rcases own with own | own
  · refine first (.inl ⟨rfl, rfl⟩) own n₁ n₂ _ fun T v n e => ?_
    rw [half_eq, if_pos own]; unfold L; rw [lazy_new _ n]
    exact congrArg _ (funext fun y => (e.step (kept n y) (fun _ => id) (fun _ a b => (b a).elim) fun _ => id).read _)
  · refine first (.inr ⟨rfl, rfl⟩) own n₂ n₁ _ fun T v n e => ?_
    rw [e.read, half_eq, if_pos own]; unfold L; rw [lazy_new _ n]
    exact congrArg _ (funext fun y => by rw [show (fun n => v n ^^^ y n) = fun n => y n ^^^ v n from funext fun _ => Seal.xor_swap ..])
theorem avg_in (sz : Sized K) (d : Dig) (j : Party G) (l : Pairs G) :
    avg (unif Short) (fun y => if (j, (encaps K (K.gen d).1 y).1) ∈ l then 1 else 0) ≤ l.length * spreadAt K d := by
  induction l with
  | nil => simp [avg]
  | cons c l ih =>
    refine le_trans (avg_le_avg (F' := fun y => (if (j, (encaps K (K.gen d).1 y).1) ∈ l then 1 else 0) + indB (decide ((encaps K (K.gen d).1 y).1 = c.2))) fun y _ => ?_) ?_
    · split_ifs with u v
      · exact le_self_add
      · obtain rfl := (List.mem_cons.1 u).resolve_right v
        simp [indB]
      all_goals exact bot_le
    · rw [Linking.Guess.avg_sum, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih (avg_ct sz d c.2)
/-- Each ciphertext that was sent to an honest party is a challenge. -/
structure Sent (s : St G) (l : Pairs G) : Prop where
  (told : ∀ y ∈ l, y.1 ∉ G.corrupt → y ∈ s.2) (kept : ∀ i u t j c, s.1.sent.lookup (i, u, t, j) = some c → j ∉ G.corrupt → (j, c) ∈ s.2)
theorem named_le (sz : Sized K) (N : ℕ) (p : Prims G Bool) : ∀ ns ne s l D T T', Law.Calls Prim.sends p ns → Law.Calls Prim.evals p ne → Law.Calls Prim.kems p 0 →
    D.length + 2 * ne ≤ N → Chosen.Safe p l [] → Sent s l → Tie K s.1.seed s.2 D T T' none →
    L (p.serve (flat K true false) s >>= fun r => pure r.1) T ≤ L (p.serve (flat K true true) s >>= fun r => pure r.1) T' + ns * (N * spreads K s.1.seed) := by
  induction p with
  | ret a => intros; exact le_self_add
  | draw q k ih =>
    intro ns ne s l D T T' c c' c'' n f u t
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b hb => ih b ns ne s l D T T' (c b hb) (c' b hb) (c'' b hb) n (f b hb) u t
  | ask x k ih =>
    intro ns ne s l D T T' c c' c'' n f u t
    show L ((flat K true false x s >>= _) >>= _) T ≤ L ((flat K true true x s >>= _) >>= _) T' + _
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    cases x with
    | encaps | reveal => exact absurd c''.1 (by simp [Prim.kems])
    | ora | side | ask | nonce | seeds => exact t.ask (y := .inl _) (by exact trivial) fun r T T' t => ih r ns ne s l D T T' (c.2 r) (c'.2 r) (c''.2 r) n (f r) u t
    | more x =>
      have next (r T T') (t) := ih r ns ne s l D T T' (c.2 r) (c'.2 r) (c''.2 r) n (f r) u t
      cases x <;> first | exact t.ask (y := .inr (.base _ _)) trivial next | exact t.ask (y := .inl (.inl _)) trivial next
    | half a b h =>
      have next (r T T') (t) := ih r ns ne s l D T T' (c.2 r) (c'.2 r) (by simpa using c''.2 r) n (f.2 r) u t
      simp only [flat, hostOn, plainOn, bind_map_left]
      rw [half_eq, half_eq]; split_ifs
      exacts [t.ask (y := oz (a, b, h)) (f.1.imp_right fun w => w.resolve_right nofun) next, t.ask (y := bz K s.1.seed (a, b, h)) trivial next]
    | eval o w =>
      rcases w with w | w
      · obtain ⟨ne, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ne from c'.1)
        have last (D : Pairs G) (n : D.length + 2 * ne ≤ N) (y : Dig) (T T') (t : Tie K s.1.seed s.2 D T T' none) :=
          t.ask (y := .inl (.inl (.inl (.inr (.keyed y w))))) trivial fun r T T' t => ih r ns ne s l D T T' (c.2 r) (c'.2 r) (c''.2 r) n (f.2 r) u t
        rcases o with _ | h
        · exact t.ask (y := .inl (.inr (.key none _))) trivial (last D (by omega))
        obtain ⟨lt, o⟩ := f.1.2 h rfl
        have sh := f.1.1
        simp only [flat, hostOn, plainOn, keyOn, Bool.false_eq_true, if_false, if_true, bind_map_left, LawfulMonad.bind_assoc]
        refine key_step (D := owner ((Locked.pair (.inl w)).1, (Locked.pair (.inl w)).2, h) :: owner ((Locked.pair (.inl w)).2, (Locked.pair (.inl w)).1, h) :: D) lt sh (o.imp (fun o => ?_) fun o => ?_) (.head _) (.tail _ (.head _))
          (t.grow (fun _ => id) (fun _ a b => (b a).elim) fun _ m => .tail _ (.tail _ m)) (last _ (by simp only [List.length_cons]; omega))
        · rw [owner, Handle.from, if_pos lt]; exact u.told _ o sh.2
        · rw [owner, Handle.from, if_neg lt.not_gt]; exact u.told _ o sh.1
      · obtain ⟨ne, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ne from c'.1)
        have last (D : Pairs G) (n : D.length + 2 * ne ≤ N) (y : Dig) (T T') (t : Tie K s.1.seed s.2 D T T' none) :=
          t.ask (y := .inl (.inl (.inr (.pad y w.1 w.2.1 w.2.2)))) trivial fun r T T' t => ih r ns ne s l D T T' (c.2 r) (c'.2 r) (c''.2 r) n (f.2 r) u t
        rcases o with _ | h
        · exact t.ask (y := .inl (.inr (.key none _))) trivial (last D (by omega))
        obtain ⟨lt, o⟩ := f.1.2 h rfl
        have sh := f.1.1
        simp only [flat, hostOn, plainOn, keyOn, Bool.false_eq_true, if_false, if_true, bind_map_left, LawfulMonad.bind_assoc]
        refine key_step (D := owner ((Locked.pair (.inr w)).1, (Locked.pair (.inr w)).2, h) :: owner ((Locked.pair (.inr w)).2, (Locked.pair (.inr w)).1, h) :: D) lt sh (o.imp (fun o => ?_) fun o => ?_) (.head _) (.tail _ (.head _))
          (t.grow (fun _ => id) (fun _ a b => (b a).elim) fun _ m => .tail _ (.tail _ m)) (last _ (by simp only [List.length_cons]; omega))
        · rw [owner, Handle.from, if_pos lt]; exact u.told _ o sh.2
        · rw [owner, Handle.from, if_neg lt.not_gt]; exact u.told _ o sh.1
    | send i w a j =>
      obtain ⟨ns, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ns from c.1)
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      simp only [flat, hostOn, sendOn]
      cases e : s.1.sent.lookup (i, w, a, j) with
      | some y =>
        exact (ih y ns ne s _ D T T' (c.2 y) (c'.2 y) (c''.2 y) n (f y)
          ⟨fun x m b => (List.mem_cons.1 m).elim (fun q => by subst q; exact u.kept _ _ _ _ _ e b) fun m => u.told x m b, u.kept⟩ t).trans le_self_add
      | none =>
        refine (lazy_drawn _ _ T).trans_le (le_trans ?_ (add_le_add (add_le_add (lazy_drawn _ _ T').ge le_rfl) le_rfl))
        rw [← avg_plus]
        refine le_trans ?_ (add_le_add le_rfl ((avg_in sz (s.1.seed j) j D).trans (mul_le_mul' (Nat.cast_le.2 (by omega)) (spreadAt_le_spreads _ j))))
        refine le_of_le_of_eq (avg_le_avg fun y _ => ?_) (Linking.Guess.avg_sum ..)
        show L ((k _).serve (flat K true false) _ >>= _) T ≤ L ((k _).serve (flat K true true) _ >>= _) T' + _ + _
        dsimp only
        by_cases q₀ : (j, (encaps K (K.gen (s.1.seed j)).1 y).1) ∈ D
        · exact (PMF.coe_le_one _ _).trans (le_add_left (if_pos q₀).ge)
        have q (b : j ∉ G.corrupt) : (j, if j ∈ G.corrupt then pad y else (encaps K (K.gen (s.1.seed j)).1 y).1) ∉ D := by rwa [if_neg b]
        clear q₀
        generalize (if j ∈ G.corrupt then pad y else (encaps K (K.gen (s.1.seed j)).1 y).1) = ct at q ⊢
        have sub : s.2 ⊆ (s.sent (i, w, a, j) ct).2 := by
          unfold St.sent; dsimp only; split_ifs; exacts [fun _ => id, List.subset_append_left ..]
        have new (b : j ∉ G.corrupt) : (j, ct) ∈ (s.sent (i, w, a, j) ct).2 := by simp [St.sent, b]
        refine (ih ct ns ne (s.sent (i, w, a, j) ct) _ D T T' (c.2 _) (c'.2 _) (c''.2 _) n (f _)
          ⟨fun x m b => (List.mem_cons.1 m).elim (fun r => by subst r; exact new b) fun m => sub (u.told x m b), fun i' w' a' j' c' m b => ?_⟩
          (t.grow sub (fun x m b r => ?_) fun _ => id)).trans le_self_add
        · simp only [St.sent, List.lookup_cons] at m
          split at m
          · rename_i r; cases m; cases eq_of_beq r; exact new b
          · exact sub (u.kept _ _ _ _ _ m b)
        · unfold St.sent at m; dsimp only at m; split_ifs at m with o
          · exact b m
          · exact q o (List.mem_singleton.1 ((List.mem_append.1 m).resolve_left b) ▸ r)
theorem late_named {C : View G → Prims G Bool} {m e f : ℕ} (sz : Sized K) (p : Plain C m e f) :
    (Hop.Keyed.late may fun _ => unif Dig).chance ((toBox K G false).run C) ≤ (Hop.Keyed.late may fun _ => unif Dig).chance ((toBox K G true).run C) +
      m * (2 * e) * G.n * spread K := by
  rw [late_run, late_run]
  have fin : avg (unif (Party G → Dig)) (opened K true true C) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_one _ fun _ => PMF.coe_le_one _ _)
  have pos : (0 : ℝ) ≤ m * (2 * e) * G.n * spread K := mul_nonneg (by positivity) (spread_nonneg K)
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg pos) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg pos, ENNReal.ofReal_toReal fin, mul_assoc, ENNReal.ofReal_mul (by positivity), ← avg_spreads, ← KemHyb.avg_mul_left',
    ← Linking.Guess.avg_sum]
  refine avg_le_avg fun x _ => (named_le sz (2 * e) _ m e (begun x) [] [] _ _ (p.sends _) (p.evals _) (p.kems _) (by simp) (p.safe _) ⟨nofun, nofun⟩
    ⟨fun _ _ => rfl, fun _ _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩⟩).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [← mul_assoc, show ((m : ℝ) * (2 * e)) = ((m * (2 * e) : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast, Nat.cast_mul m]; rfl
end MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Secrets
