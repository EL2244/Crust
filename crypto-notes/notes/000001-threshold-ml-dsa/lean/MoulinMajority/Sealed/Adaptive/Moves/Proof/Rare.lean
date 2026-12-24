import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingLast
import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingFair
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsPairs
import MoulinMajority.Adaptive.OnBytes.Proof.RingFalls
/-! # Fresh coins seldom give one ciphertext twice -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
open MoulinMajority.Linking.Fairly (Mon Obeys idle obeys_idle)
open MoulinMajority.KemHyb (hit col col_mean avg_fsum avg_mul_left' avg_at' avg_list_sum)
open Shared.Gauss.Tool.Hyb (ind_le avg_le_one)
attribute [local irreducible] pairOf

section
variable {Q M σ : Type} {R : Q → Type} {ν : (z : Z) → PMF (U z)}
theorem lazy_split (q : Prog Z U α) {Φ Φ₁ Φ₂ : α → Prog Z U Bool} (h : ∀ a T, lazy ν (Φ a) T true ≤ lazy ν (Φ₁ a) T true + lazy ν (Φ₂ a) T true) :
    ∀ T, lazy ν (q >>= Φ) T true ≤ lazy ν (q >>= Φ₁) T true + lazy ν (q >>= Φ₂) T true := by
  induction q with
  | ret a => exact h a
  | draw p k ih => exact fun T => (lazy_drawn ..).trans_le ((avg_le_avg fun b _ => ih b T).trans_eq ((avg_sum ..).trans (congrArg₂ _ (lazy_drawn ..).symm (lazy_drawn ..).symm)))
  | ask z k ih =>
    intro T
    show lazy ν (.ask z fun v => k v >>= Φ) T true ≤ lazy ν (.ask z fun v => k v >>= Φ₁) T true + lazy ν (.ask z fun v => k v >>= Φ₂) T true
    rcases e : T z with _ | v
    · rw [lazy_new _ e, lazy_new _ e, lazy_new _ e, ← avg_sum]; exact avg_le_avg fun v _ => ih v _
    · rw [lazy_ask_some _ e, lazy_ask_some _ e, lazy_ask_some _ e]; exact ih v T
theorem lazy_ask_le {z : Z} {k : U z → Prog Z U Bool} {T : Tab U} {c : ℝ≥0∞} (h : ∀ v, lazy ν (k v) (put T z v) true ≤ c) : lazy ν (.ask z k) T true ≤ c := by
  rcases e : T z with _ | v
  · rw [lazy_new _ e]; exact (avg_le_avg fun v _ => h v).trans_eq (avg_const ..)
  · rw [lazy_ask_some _ e, ← show put T z v = T from update_eq_self_iff.2 e.symm]; exact h v
theorem sim_bound {P : Z → Prop} {S : α → β → Prop} {p : Prog Z U α} {q : Prog Z U β} {I : Tab U → Prop} (keep : ∀ T z v, P z → I T → I (put T z v)) (h : Sim P S p q)
    {Φ : β → Prog Z U Bool} {c : ℝ≥0∞} (u : ∀ a b T, S a b → I T → lazy ν (Φ b) T true ≤ c) : ∀ T, I T → lazy ν (q >>= Φ) T true ≤ c := by
  induction h with
  | ret h => exact fun T => u _ _ T h
  | ask h _ ih => exact fun T i => lazy_ask_le fun v => ih v _ (keep T _ v h i)
/-- A potential that falls in the mean bounds the chance, for callers whose paths meet P. -/
theorem lazy_falls {h : (x : Q) → σ → Prog Z U (R x × σ)} (P : Prog Q R Bool → M → Prop) (ok : Q → M → Prop) (upd : (x : Q) → R x → M → M)
    (draw : ∀ (β : Type) (q : PMF β) k m, P (.draw q k) m → ∀ b ∈ q.support, P (k b) m) (ask : ∀ x k m, P (.ask x k) m → ok x m ∧ ∀ r, P (k r) (upd x r m))
    (Inv : M → σ → Tab U → Prop) (Ψ : M → σ → ℝ≥0∞) (last : ∀ m s T, P (.ret true) m → Inv m s T → 1 ≤ Ψ m s)
    (step : ∀ x m s T (Φ : R x × σ → Prog Z U Bool), ok x m → Inv m s T →
      (∀ r s T, Inv (upd x r m) s T → lazy ν (Φ (r, s)) T true ≤ Ψ (upd x r m) s) → lazy ν (h x s >>= Φ) T true ≤ Ψ m s) (p : Prog Q R Bool) :
    ∀ m s T, P p m → Inv m s T → lazy ν (runOut p h s) T true ≤ Ψ m s := by
  induction p with
  | ret a =>
    intro m s T u i
    cases a
    exacts [(show PMF.pure false true = 0 by simp).trans_le zero_le, (PMF.coe_le_one _ _).trans (last m s T u i)]
  | draw q k ih => exact fun m s T u i => (lazy_drawn ..).trans_le ((avg_le_avg fun b hb => ih b m s T (draw _ q k m u b hb) i).trans_eq (avg_const ..))
  | ask x k ih =>
    intro m s T u i
    rw [Many.runOut_ask]
    exact step x m s T _ (ask x k m u).1 i fun y s T v => ih y _ s T ((ask x k m u).2 y) v
end

/-! ## The machines post what they were given -/
abbrev Posts (G : Setup) := List (Slot G × Ct)
def Clash (l : Posts G) : Prop := ∃ x ∈ l, ∃ y ∈ l, x.1 ≠ y.1 ∧ x.1.1 = y.1.1 ∧ x.1.2.2.2 = y.1.2.2.2 ∧ x.2 = y.2
theorem Clash.mono {l l' : Posts G} (h : Clash l) (u : l ⊆ l') : Clash l' := let ⟨x, a, y, b, c⟩ := h; ⟨x, u a, y, u b, c⟩
/-- The ciphertexts given so far, and the falls. Only a standing party sends. -/
def posting : Mon (Posts G × List (Party G)) (Svc.Ans (G := G)) where
  ok m | .wish i (.send ..) => i ∉ m.2 | _ => True
  fit _ _ := True
  upd m | .wish i (.send u t j), c => (((i, u, t, j), c) :: m.1, m.2) | .fall i, _ => (m.1, i :: m.2) | _, _ => m
def sending (i : Party G) : Mon (Posts G) (Wish.Ans (G := G)) where
  ok _ _ := True
  fit _ _ := True
  upd l | .send u t j, c => ((i, u, t, j), c) :: l | _, _ => l
variable {i : Party G} {W : Gear G}
theorem posting_wish {p : Acts G α} {l d P} (h : Obeys (sending i) l p P) (st : i ∉ d) :
    Obeys posting (l, d) (p.via fun w => .ask (.wish i w) .ret) fun a m => P a m.1 ∧ m.2 = d := by
  induction p generalizing l with
  | ret => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => cases x <;> exact ⟨by trivial, fun r _ => ih r (h.2 r trivial)⟩
theorem sending_grows (p : Acts G α) (l) : Obeys (sending i) l p fun _ l' => l ⊆ l' := by
  induction p generalizing l with
  | ret => exact fun _ => id
  | draw q k ih => exact fun b _ => ih b l
  | ask x k ih => exact ⟨trivial, fun r _ => (ih r _).mono fun _ _ u => List.Subset.trans (by cases x <;> first | exact fun _ => id | exact List.subset_cons_self ..) u⟩
theorem sending_all (u τ) (L : List (Party G)) : ∀ l, Obeys (sending i) l (L.mapM fun j => wish (.send u τ j))
    fun c l' => l ⊆ l' ∧ (L.zip c).map (fun z => ((i, u, τ, z.1), z.2)) ⊆ l' := by
  induction L with
  | nil => exact fun l => ⟨fun _ => id, nofun⟩
  | cons j L ih =>
    intro l
    rw [List.mapM_cons]
    exact ⟨trivial, fun c _ => (ih _).bind fun cs l' v => ⟨List.Subset.trans (List.subset_cons_self ..) v.1, List.cons_subset.2 ⟨v.1 (.head _), v.2⟩⟩⟩
theorem sending_step (q : Desk G) (x l run) : Obeys (sending i) l (q.step W i x) fun y l' => l ⊆ l' ∧ posts (W := W) ⟨([], ()), [.step i run x y.1 []]⟩ ⊆ l' := by
  have other (e : ∀ y, posts (W := W) ⟨([], ()), [.step i run x y []]⟩ = []) := (sending_grows (i := i) (q.step W i x) l).mono
    (S := fun y l' => l ⊆ l' ∧ posts (W := W) ⟨([], ()), [.step i run x y.1 []]⟩ ⊆ l') fun _ _ u => ⟨u, e _ ▸ nofun⟩
  rcases x with x | ⟨p, t, s, parts⟩ | _ | _ | _
  any_goals exact other fun _ => rfl
  have idle {l'} (u : l ⊆ l') : Obeys (sending i) l' (pure ({}, q) : Acts G (Said G × Desk G))
    fun y l' => l ⊆ l' ∧ posts (W := W) ⟨([], ()), [.step i run (.inr (.start p t s parts)) y.1 []]⟩ ⊆ l' := ⟨u, by simp [posts]⟩
  rw [Desk.step]; split
  swap; · exact idle fun _ => id
  by_cases m : q.procs p = none ∧ t.Ok ∧ i ∈ everyone t
  swap; · rw [if_neg m]; exact idle fun _ => id
  rw [if_pos m]
  refine (sending_grows ..).bind fun y l' u => ?_
  cases y
  · exact idle u
  · exact ⟨trivial, fun _ _ => (sending_all ..).bind fun c l'' v => ⟨List.Subset.trans u v.1, by simpa only [posts, List.flatMap_singleton] using v.2⟩⟩
def repeated (_ : α) (s : Seats W) : X Bool := pure (decide (Repeated s.log))
theorem world_posts (A : Threshold.Adversary (layered W) α) : Obeys posting ([], []) ((worldBy W repeated).run A ()) fun b m => b → Clash m.1 := by
  rw [world_play]
  refine (Obeys.serve (w := idle _) (fun _ m (s : Seats W) => posts s.log ⊆ m.1 ∧ ∀ i ∈ m.2, s.log.Corrupt i) ?_ (obeys_idle _) ⟨List.nil_subset _, fun _ u => (List.not_mem_nil u).elim⟩).bind
    fun r m ⟨_, _, u, _⟩ e => Clash.mono (of_decide_eq_true e) u
  rintro x s - ⟨l, d⟩ ⟨a, b⟩ -
  rcases x with ((z | z) | z) | ⟨i, run, x⟩ | i | ⟨c, j⟩
  iterate 3 exact ⟨trivial, fun _ _ => ⟨trivial, a, b⟩⟩
  all_goals simp only [moving']; split_ifs with u
  · rw [map_eq_pure_bind]
    refine (posting_wish (sending_step _ x l run) fun v => u.1 (b i v)).bind fun y m v => ⟨trivial, ?_, fun j w => ?_⟩
    · exact List.append_subset.2 ⟨by simpa only [posts, List.flatMap_singleton] using v.1.2, List.Subset.trans a v.1.1⟩
    · simpa [Log.Corrupt, Log.add] using b j (v.2 ▸ w)
  · exact ⟨trivial, a, b⟩
  · exact ⟨trivial, a, b⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, a, List.forall_mem_cons.2 ⟨by simp [Log.Corrupt, Log.add], fun j w => by simpa [Log.Corrupt, Log.add] using .inr (b j w)⟩⟩⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, a, b⟩⟩
  · exact ⟨trivial, a, b⟩

/-! ## The potential -/
variable (W) (P : Finset (Party G × Party G)) (x : Party G → Dig)
def ctOf (d : Dig) (v : Short) : Ct := (encaps W (W.K.gen d).1 v).1
/-- The chance that a new ciphertext to the key with seed d is c, and that two new ones are equal. -/
def hits (d : Dig) (c : Ct) : ℝ≥0∞ := avg (unif Short) fun v => indB (decide (c = ctOf W d v))
def twice (d : Dig) : ℝ≥0∞ := avg (unif Short) fun v => hits W d (ctOf W d v)
def meets (l : Posts G) (p : Party G × Party G) : ℝ≥0∞ := (l.map fun z => if (z.1.1, z.1.2.2.2) = p then hits W (x p.2) z.2 else 0).sum
def pot (b : Party G → Party G → ℕ) (l : Posts G) : ℝ≥0∞ := indB (decide (Clash l)) + ∑ p ∈ P, ((b p.1 p.2 : ℝ≥0∞) * meets W x l p + (b p.1 p.2 : ℝ≥0∞) ^ 2 * twice W (x p.2))
variable {W P x} {b b' : Party G → Party G → ℕ} {l : Posts G}
theorem pot_mono (less : ∀ i j, b' i j ≤ b i j) : pot W P x b' l ≤ pot W P x b l := by
  unfold pot; gcongr <;> exact less ..
theorem clash_new (y : Slot G) : avg (unif Short) (fun v => indB (decide (Clash ((y, ctOf W (x y.2.2.2) v) :: l)))) ≤ indB (decide (Clash l)) + meets W x l (y.1, y.2.2.2) := by
  calc _ ≤ avg (unif Short) fun v => indB (decide (Clash l)) +
        (l.map fun z => if (z.1.1, z.1.2.2.2) = (y.1, y.2.2.2) then indB (decide (z.2 = ctOf W (x y.2.2.2) v)) else 0).sum := avg_le_avg fun v _ => ?_
    _ = _ := by
      rw [avg_sum, avg_const, avg_list_sum, meets]
      exact congrArg (_ + List.sum ·) (List.map_congr_left fun z _ => by split_ifs; exacts [rfl, avg_const ..])
  by_cases c : Clash ((y, ctOf W (x y.2.2.2) v) :: l)
  swap; · simp [c, indB]
  refine (ind_le _).trans ?_
  have one {z : Slot G × Ct} (m : z ∈ l) (e₁ : z.1.1 = y.1) (e₂ : z.1.2.2.2 = y.2.2.2) (e₃ : z.2 = ctOf W (x y.2.2.2) v) : 1 ≤ indB (decide (Clash l)) +
      (l.map fun z => if (z.1.1, z.1.2.2.2) = (y.1, y.2.2.2) then indB (decide (z.2 = ctOf W (x y.2.2.2) v)) else 0).sum :=
    le_add_left (le_of_eq_of_le (by simp [e₁, e₂, e₃, indB]) (List.le_sum_of_mem (List.mem_map.2 ⟨z, m, rfl⟩)))
  obtain ⟨z, m, z', m', n, e₁, e₂, e₃⟩ := c
  rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
  exacts [(n rfl).elim, one m' e₁.symm e₂.symm e₃.symm, one m e₁ e₂ e₃,
    le_add_right (by rw [decide_eq_true (show Clash l from ⟨z, m, z', m', n, e₁, e₂, e₃⟩)]; rfl)]
theorem pot_step (y : Slot G) (pair : (y.1, y.2.2.2) ∈ P) (less : ∀ i j, b' i j ≤ b i j) (pay : b' y.1 y.2.2.2 < b y.1 y.2.2.2) :
    avg (unif Short) (fun v => pot W P x b' ((y, ctOf W (x y.2.2.2) v) :: l)) ≤ pot W P x b l := by
  unfold pot
  rw [avg_sum, avg_fsum]
  refine (add_le_add (clash_new y) le_rfl).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_))
  rw [show meets W x l (y.1, y.2.2.2) = ∑ p ∈ P, if p = (y.1, y.2.2.2) then meets W x l p else 0 by rw [Finset.sum_ite_eq', if_pos pair], ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  simp only [meets, List.map_cons, List.sum_cons]
  rw [avg_sum, avg_const, avg_mul_left', avg_sum, avg_const]
  generalize (l.map fun z => if (z.1.1, z.1.2.2.2) = p then hits W (x p.2) z.2 else 0).sum = S
  by_cases e : p = (y.1, y.2.2.2)
  · subst e
    obtain ⟨n, u⟩ := Nat.exists_eq_add_of_lt pay
    simp only [if_true, u]
    rw [show avg (unif Short) (fun v => hits W (x y.2.2.2) (ctOf W (x y.2.2.2) v)) = twice W (x y.2.2.2) from rfl]
    generalize twice W (x y.2.2.2) = C; generalize b' y.1 y.2.2.2 = k
    push_cast
    exact le_of_le_of_eq (le_self_add (b := n * S + (k + 1 + n * (2 * k + n + 2)) * C)) (by ring)
  · simp only [if_neg e, if_neg (Ne.symm e), avg_const, zero_add]
    gcongr <;> exact less ..
theorem twice_le (len : ∀ y m, (W.K.enc y m).1.length = 1568) (d) : twice W d ≤ col (Adaptive.OnBytes.Linking.Rg.bare W.K) d :=
  avg_le_avg fun v _ => avg_le_avg fun v' _ => by
    by_cases e : ctOf W d v = ctOf W d v'
    · exact (ind_le _).trans_eq (congrArg indB (decide_eq_true ((Fairness.ofFn_asCt (len _ v)).symm.trans ((congrArg List.ofFn e).trans (Fairness.ofFn_asCt (len _ v')))))).symm
    · rw [decide_eq_false e]; exact zero_le

/-! ## The service -/
/-- The ciphertexts given and the falls, the draws, and the ciphertexts that are left for each pair. -/
abbrev Count (G : Setup) := (Posts G × List (Party G)) × List (Party G × Source) × (Party G → Party G → ℕ)
def kept (s : Rung G) : Posts G := s.sends.map fun z => (z.1, z.2.1)
def drawn (d : List (Party G × Source)) : Svc G → List (Party G × Source) | .wish i (.old _ (.nonce u)) => (i, u) :: d | _ => d
variable (W P x) (r₀ : ℕ)
structure Holds (m : Count G) (u : Rung G × Adaptive.OnBytes.Ring G) (T : Tab (Far G)) : Prop where
  (tied : ∃ F, Tied W P r₀ m.2.2 F u.1.vault u.1 u.2) (seeds : u.2.seeds = x) (fresh : ∀ y, y.1 ∉ u.1.vault.fallen → u.1.sends.lookup y = none → T (cz y) = none)
  (sent : m.1.1 ⊆ kept u.1) (down : u.1.vault.fallen ⊆ m.1.2) (drew : ∀ z ∈ m.2.1, z.1 ∉ u.1.vault.fallen → z ∈ u.1.vault.sources)
variable {W P x r₀}
theorem rare_step (y : Svc G) {l d D} {s : Rung G} {r T} (less : ∀ i j, b' i j ≤ b i j) (pay : ∀ i u τ j, y = .wish i (.send u τ j) → b' i j < b i j ∧ (i, u) ∈ D)
    (ok : posting.ok (l, d) y) (I : Holds W P x r₀ ((l, d), D, b) (s, r) T) (Φ : y.Ans × Rung G × Adaptive.OnBytes.Ring G → Fars G Bool)
    (h : ∀ v u T, Holds W P x r₀ (posting.upd (l, d) y v, drawn D y, b') u T → lazy (farLaw G) (Φ (v, u)) T true ≤ pot W P x b' (kept u.1)) :
    lazy (farLaw G) (rightHost W P r₀ y (s, r) >>= Φ) T true ≤ pot W P x b (kept s) := by
  obtain ⟨⟨F, t⟩, seeds, fresh, sent, down, drew⟩ := I
  dsimp only at t seeds fresh sent down drew
  have t' := t.less less
  have keep {T : Tab (Far G)} {L : Slot G → Prop} (f : ∀ y, L y → T (cz y) = none) {z} (v) (n : ∀ y, L y → z ≠ cz y) : ∀ y, L y → put T z v (cz y) = none :=
    fun y u => (put_ne _ _ (n y u).symm).trans (f y u)
  by_cases send : ∃ i u τ j, y = .wish i (.send u τ j)
  · obtain ⟨i, u, τ, j, rfl⟩ := send
    have st : i ∉ s.vault.fallen := fun v => ok (down v)
    have c : ¬ Refused s.vault i (.send u τ j) := fun v => v.elim st fun v => v (drew _ (pay i u τ j rfl).2 st)
    rcases n : s.sends.lookup (i, u, τ, j) with _ | z
    swap
    · rw [rightHost, Law.nest, Rung.answer, if_neg c, Rung.wish, n]
      exact (h z.1 (s, r) T ⟨⟨F, t'⟩, seeds, fresh, List.cons_subset.2 ⟨List.mem_map.2 ⟨_, Fairness.mem_of_lookup n, rfl⟩, sent⟩, down, drew⟩).trans (pot_mono less)
    obtain ⟨-, pair, o, s', r', a, e⟩ := t.new c n less (pay i u τ j rfl).1
    have ct (v) : (F.sent W (i, u, τ, j) v).1 = ctOf W (x j) v := by rw [← seeds, t.seeds]; rfl
    have next (v T') (f : ∀ y, y.1 ∉ s.vault.fallen ∧ s.sends.lookup y = none ∧ y ≠ (i, u, τ, j) → T' (cz y) = none) :
        lazy (farLaw G) (Φ ((F.sent W (i, u, τ, j) v).1, s' v, r' v)) T' true ≤ pot W P x b' (((i, u, τ, j), ctOf W (x j) v) :: kept s) := by
      obtain ⟨a₁, a₂, a₃⟩ := a v
      have k : kept (s' v) = ((i, u, τ, j), (F.sent W (i, u, τ, j) v).1) :: kept s := by rw [kept, a₂]; rfl
      refine (h _ (s' v, r' v) T' ⟨⟨_, a₁.vault.symm ▸ a₁⟩, a₃.trans seeds, fun y w e => ?_, k ▸ List.cons_subset_cons _ sent, a₁.vault.symm ▸ down,
        a₁.vault.symm ▸ drew⟩).trans_eq (by rw [k, ct])
      rw [a₂, lookup_head] at e; split_ifs at e with q
      exact f y ⟨a₁.vault ▸ w, e, q⟩
    refine le_trans ?_ (pot_step (i, u, τ, j) pair less (pay i u τ j rfl).1)
    obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := e <;> rw [e]
    · exact (lazy_new (z := cz (i, u, τ, j)) (fun v : Short => Φ ((F.sent W (i, u, τ, j) v).1, s' v, r' v)) (fresh _ st n)).trans_le
        (avg_le_avg fun v _ => next v _ (keep (fun y w => fresh y w.1 w.2.1) v fun y w => cz_ne w.2.2.symm))
    · exact (lazy_drawn ..).trans_le (avg_le_avg fun v _ => next v T fun y w => fresh y w.1 w.2.1)
  refine le_trans ?_ (pot_mono less)
  by_cases n : Plain s.vault s y
  · refine sim_bound (I := fun T => ∀ y, y.1 ∉ s.vault.fallen ∧ s.sends.lookup y = none → T (cz y) = none)
      (fun T z v o f => keep f v fun y _ e => (e ▸ o : NoCoin (cz y))) (t'.plain y n) (fun a z T v f => ?_) T fun y w => fresh y w.1 w.2
    obtain ⟨-, t₁, e₁, -, e₂, e₃⟩ := v
    have e₄ : z.2.1.vault.fallen = (moved s.vault y).fallen := t₁.vault ▸ congrArg (·.fallen) e₃
    have e₅ : z.2.1.vault.sources = (moved s.vault y).sources := t₁.vault ▸ congrArg (·.sources) e₃
    have k : kept z.2.1 = kept s := by rw [kept, e₁]; rfl
    have sub := e₄ ▸ moved_fallen s.vault y
    refine (h z.1 z.2 T ⟨⟨_, t₁.vault.symm ▸ t₁⟩, e₂.trans seeds, fun y w e => f y ⟨fun v => w (sub v), e₁ ▸ e⟩, ?_, ?_, ?_⟩).trans_eq (by rw [k]) <;>
      simp only [k, e₄, e₅] <;> rcases y with _ | _ | _ | _ | _ | i | ⟨i, y⟩ <;> first | assumption | skip
    · cases y <;> first | exact sent | exact (send ⟨_, _, _, _, rfl⟩).elim
    · rw [moved]; split_ifs
      exacts [List.subset_cons_of_subset _ down, List.append_subset.2 ⟨List.subset_cons_of_subset _ down, by simp [posting]⟩]
    · rw [moved]; split_ifs
      all_goals rcases y with ⟨κ, y⟩ | _ | _ | _ | _ | _ <;> first | exact down | (cases y <;> exact down)
    · rw [moved]; split_ifs
      exacts [drew, fun z v w => drew z v fun a => w (List.mem_append_left _ a)]
    · rw [moved]; split_ifs with c
      all_goals rcases y with ⟨κ, y⟩ | _ | _ | _ | _ | _ <;> first | exact drew | cases y <;> first | exact drew | skip
      exacts [List.forall_mem_cons.2 ⟨fun w => (w (c.resolve_right id)).elim, drew⟩, List.forall_mem_cons.2 ⟨fun _ => .head _, fun z v w => .tail _ (drew z v w)⟩]
  obtain ⟨k, τ, j, z, rfl, f⟩ | ⟨i, u, τ, j, rfl, -⟩ := not_plain n
  swap; · exact (send ⟨_, _, _, _, rfl⟩).elim
  obtain ⟨a, -, e⟩ := t.coined f
  rw [e]
  cases serial s.sends (z.i, z.s, τ, j)
  · exact lazy_ask_le (z := cz (z.i, z.s, τ, j)) (k := fun v : Short => Φ (v, s, r)) fun v => h v (s, r) _ ⟨⟨F, t'⟩, seeds, fun y w e => keep (L := fun y => y.1 ∉ s.vault.fallen ∧ s.sends.lookup y = none)
      (fun y w => fresh y w.1 w.2) v (fun y w => cz_ne fun e => w.1 (e ▸ a)) y ⟨w, e⟩, sent, down, drew⟩
  · exact h _ (s, r) T ⟨⟨F, t'⟩, seeds, fresh, sent, down, drew⟩
theorem rare_run {B : Caller (Svc.Ans (G := G))} (o : Obeys posting ([], []) (B ()) fun b m => b → Clash m.1) (d : Drew (B ()) []) (h : Paired B P r₀) (x κ) :
    lazy (farLaw G) (runOut (B ()) (rightHost W P r₀) ({ vault := { keys := κ }, pk := publicKeys W x }, { seeds := x })) (fun _ => none) true ≤
      ∑ p ∈ P, (r₀ : ℝ≥0∞) ^ 2 * twice W (x p.2) := by
  obtain ⟨c, hc, h⟩ := paired_by h
  refine (lazy_falls (fun p (m : Count G) => Obeys posting m.1 p (fun b m => b → Clash m.1) ∧ Drew p m.2.1 ∧ ∀ i j, Law.Calls (c i j) p (m.2.2 i j))
    (fun y m => posting.ok m.1 y ∧ (∀ i u τ j, y = .wish i (.send u τ j) → (i, u) ∈ m.2.1) ∧ ∀ i j, (c i j y).toNat ≤ m.2.2 i j)
    (fun y v m => (posting.upd m.1 y v, drawn m.2.1 y, fun i j => m.2.2 i j - (c i j y).toNat)) (fun _ _ _ _ u b v => ⟨u.1 b v, u.2.1 b v, fun i j => u.2.2 i j b v⟩)
    (fun y k m u => ?_) (Holds W P x r₀) (fun m u => pot W P x m.2.2 (kept u.1)) (fun m u T v I => le_add_right ?_)
    (fun y m u T Φ ok I => rare_step y (fun _ _ => Nat.sub_le ..) (fun i u τ j e => ⟨?_, ok.2.1 i u τ j e⟩) ok.1 I Φ) (B ())
    (([], []), [], fun i j => if (i, j) ∈ P then r₀ else 0) _ _ ⟨o, d, h⟩ ⟨⟨_, .start x κ⟩, rfl, fun _ _ _ => rfl, List.nil_subset _, List.nil_subset _, nofun⟩).trans_eq ?_
  · have : (∀ i u τ j, y = .wish i (.send u τ j) → (i, u) ∈ m.2.1) ∧ ∀ v, Drew (k v) (drawn m.2.1 y) := by
      rcases y with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, y⟩ | _ | _ | _ | _ | _⟩
      case wish.old => cases y <;> exact ⟨nofun, u.2.1⟩
      case wish.send => exact ⟨fun _ _ _ _ e => by cases e; exact u.2.1.1, u.2.1.2⟩
      all_goals exact ⟨nofun, u.2.1⟩
    exact ⟨⟨u.1.1, this.1, fun i j => (u.2.2 i j).1⟩, fun v => ⟨u.1.2 v trivial, this.2 v, fun i j => (u.2.2 i j).2 v⟩⟩
  · rw [decide_eq_true ((v.1 rfl).mono I.sent)]; rfl
  · have := ok.2.2 i j
    rw [e, hc] at this ⊢; exact Nat.sub_lt this Nat.one_pos
  · rw [pot, decide_eq_false (by rintro ⟨_, ⟨⟩, -⟩)]
    exact (zero_add _).trans (Finset.sum_congr rfl fun p m => by simp [m, meets, kept])
theorem rare_split (fin : α → Seats W → Moulin.Proof.Box.X Bool) (A u) : lazy (farLaw G) (runOut ((worldBy W (orRepeated fin)).run A ()) (rightHost W P r₀) u) (fun _ => none) true ≤
    lazy (farLaw G) (runOut ((worldBy W fin).run A ()) (rightHost W P r₀) u) (fun _ => none) true +
      lazy (farLaw G) (runOut ((worldBy W repeated).run A ()) (rightHost W P r₀) u) (fun _ => none) true := by
  simp only [world_play, Hop.play, pure_bind, Many.runOut_bind]
  refine lazy_split _ (fun a T => ?_) _
  by_cases c : Repeated a.1.2.log
  · refine (PMF.coe_le_one _ _).trans (le_add_left (le_of_eq ?_))
    rw [repeated, decide_eq_true c]; exact (PMF.pure_apply_self true).symm
  · rw [orRepeated, decide_eq_false c, show (fun b : Bool => b || false) = id from funext Bool.or_false, LawfulFunctor.id_map]; exact le_self_add
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Common Common.Hop Ringing MoulinMajority.Linking.Guess
open MoulinMajority.KemHyb (col col_mean avg_fsum avg_mul_left' avg_at')
open scoped ENNReal
theorem rare : Rare := fun G α W P r fin A M hG hA len => by
  have one {ι : Type} (p : PMF ι) {f : ι → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : avg p f ≤ 1 := (avg_le_avg fun a _ => h a).trans_eq (avg_const ..)
  have top : avg (unif Dig) (col (Adaptive.OnBytes.Linking.Rg.bare W.K)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (one _ fun _ => one _ fun _ => one _ fun _ => Shared.Gauss.Tool.Hyb.ind_le _)
  have e : (P.card * r ^ 2 * W.K.clash : ℝ) = ((P.card : ℝ≥0∞) * (r ^ 2 * avg (unif Dig) (col (Adaptive.OnBytes.Linking.Rg.bare W.K)))).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, col_mean, mul_assoc]; rfl
  have fin₁ := ne_top_of_le_ne_top ENNReal.one_ne_top (one (unif (Party G → Dig)) fun x => one (unif (Keys G)) fun κ => PMF.coe_le_one (lazy (farLaw G) (Many.runOut
    ((worldBy W fin).run ((replayer W α).run A) ()) (rightHost W P r) ({ vault := { keys := κ }, pk := publicKeys W x }, { seeds := x })) fun _ => none) true)
  have fin₂ : (P.card : ℝ≥0∞) * (r ^ 2 * avg (unif Dig) (col (Adaptive.OnBytes.Linking.Rg.bare W.K))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) top)
  rw [upper_run, upper_run, ring_eq, ring_eq, e, ← ENNReal.toReal_add fin₁ fin₂]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin₁, fin₂⟩) (le_trans (avg_le_avg fun x _ => avg_le_avg fun κ _ => (rare_split fin _ _).trans (add_le_add le_rfl
    (rare_run (world_posts _) (world_drew hG (replayer_passes hG hA.1).2.1) (world_paired hG hA) x κ))) ?_)
  simp only [avg_sum, avg_const]
  refine add_le_add le_rfl ?_
  rw [avg_fsum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [avg_mul_left', avg_at' p.2 (twice W)]
  exact mul_le_mul' le_rfl (avg_le_avg fun d _ => twice_le len d)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
