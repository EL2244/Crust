import ExactSeeds.Shares.Witness.ControlsBase
/-! # Control: coins that do not read the reply

The weights of a check come from a call of the oracle on the reply that they test. If they are known before the reply, the
coordinator finds a false reply to Low whose weighted errors cancel. It differs from the true reply by at most 1 at each place, and
only on places that the coordinator picks. The tested wire is then zero, so all parties pass check 2. If the reply is fixed before
the weights, this has chance at most `2/k`. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ}

/-- The weighted sum of values at the places of Low. -/
def weighed (w : G.Wt .long) (δ : Vec 6 Fq) : G.K .long := ∑ k, G.weight .long w (.low k) * G.embQ (δ k)
theorem sum_low {M : Type} [AddCommMonoid M] (F : LongPlace → M) (short : Bool) :
    ∑ x : Place Γ.σ .long with Covers (Γ := Γ) short .second .long x, F x = ∑ k, F (.low k) := by
  refine (sum_bij (fun k _ => LongPlace.low k) (fun k _ => mem_filter.2 ⟨mem_univ _, trivial⟩) (fun _ _ _ _ e => by injection e)
    (fun x hx => ?_) fun _ _ => rfl).symm
  rcases x with k | k | k
  exacts [⟨k, mem_univ _, rfl⟩, (mem_filter.1 hx).2.elim, (mem_filter.1 hx).2.elim]
/-- Check 2 tests modulo `q` the weighted sum of the rows of Low. -/
theorem tested_low (A : Mat) (s : G.Seen) (h : G.Hand) (one : Bool) (w : (c : Rg) → G.Wt c) :
    s.tested A h one .second w .long none = weighed (w .long) fun k => s.row A h .long (.low k) := by
  simp only [Seen.tested, if_neg (show ¬ Folds Γ .second .long from fun h => h.2.2 rfl), if_true]
  exact sum_low (fun x => G.weight .long (w .long) x * G.emb .long (s.row A h .long x)) _

/-- For known weights, and a set `P` of places with more subsets than the check field has elements, some errors in
`{-1, 0, 1}` on `P` are not all zero and cancel under the weights. -/
theorem small_errors (w : G.Wt .long) (P : Finset (Fin (6 * 256))) (h : Fintype.card (G.K .long) < 2 ^ #P) :
    ∃ δ : Vec 6 Fq, δ ≠ 0 ∧ (∀ k, δ k = 0 ∨ δ k = 1 ∨ δ k = -1) ∧ (∀ k ∉ P, δ k = 0) ∧ weighed w δ = 0 := by
  let one (S : Finset (Fin (6 * 256))) : Vec 6 Fq := fun k => if k ∈ S then 1 else 0
  obtain ⟨S, hS, S', hS', ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := P.powerset) (t := univ)
    (by rwa [card_powerset, card_univ]) (f := fun S => weighed w (one S)) fun _ _ => mem_univ _
  refine ⟨one S - one S', fun z => ne (ext fun k => ?_), fun k => ?_, fun k hk => ?_, ?_⟩
  · have z := congrFun z k
    have : (1 : Fq) ≠ 0 := by decide
    by_cases a : k ∈ S <;> by_cases b : k ∈ S' <;> simp_all [one]
  · by_cases a : k ∈ S <;> by_cases b : k ∈ S' <;> simp [one, a, b]
  · simp [one, show k ∉ S from fun a => hk (mem_powerset.1 hS a), show k ∉ S' from fun a => hk (mem_powerset.1 hS' a)]
  · simpa only [weighed, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib, sub_eq_zero] using e
/-- Errors that are fixed first cancel under uniform weights with chance at most `2/k`. -/
theorem fixed_errors (V : G.Valid) {δ : Vec 6 Fq} (h : δ ≠ 0) :
    mean (unif (G.Wt .long)) (fun w => ind (weighed w δ = 0)) ≤ 2 / Fintype.card (G.K .long) := by
  let e : Place Γ.σ .long → Fq := fun | .low k => δ k | _ => 0
  refine le_of_eq_of_le (congrArg _ (funext fun w => congrArg ind (congrArg (· = 0) ?_)))
    (V.weights false .second .long e (fun z => h (funext fun k => congrFun z (.low k))) fun x hx => by
      rcases x with k | k | k
      exacts [by simp [Covers] at hx, rfl, rfl])
  refine (sum_low (Γ := Γ) (fun x => G.weight .long w x * G.emb .long (G.up .long (e x))) false).symm.trans
    (sum_subset (subset_univ _) fun x _ hx => ?_)
  rcases x with k | k | k
  exacts [by simp [Covers] at hx, by simp [e], by simp [e]]
/-- The weights modulo `q` in uniform coins are uniform. -/
theorem mean_coins (F : G.Wt .long → ℝ≥0∞) : mean (unif G.Coins) (fun y => F (y .long).1) = mean (unif (G.Wt .long)) F := by
  rw [← unif_map_equiv (Equiv.piSplitAt Rg.long fun c => G.Wt c × G.K c).symm, mean_map]
  simp only [mean_unif_prod, Equiv.piSplitAt_symm_apply, dite_true, mean_const]

section Views
variable {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u : G.Sight}
/-- If the tested wire is zero, the honest sums pass check 2 at each online party. -/
theorem passes_of_zero (V : G.Valid) {a} (q : u.check t₀ = some (.second, a)) (long : Γ.short u.req = false)
    (l : 2 * Γ.f < #u.req.O) (z : testedAt A d t u .second a .long none none = 0) {v} (hv : v ∈ u.req.O) :
    Passes A t₀ d t u v (heardBy A t₀ d t u v) := fun c w => by
  obtain rfl : c = .long := by
    obtain ⟨k, a', e, x, hx⟩ := w
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans e))
    rw [long] at hx
    cases c
    · cases x <;> simp [Covers] at hx
    · cases x <;> simp [Covers] at hx
    · rfl
  refine (congrFun (heardBy_add hv) _).trans ((verdictAt_eq V q w (lies_tested V _ a) (by omega) v).trans (sum_eq_zero fun i _ => ?_))
  rcases i with _ | i
  · rw [z, mul_zero]
  · simp [testedAt, Seen.tested, show ¬ Folds Γ .second .long from fun h => h.2.2 rfl]

/-- The reply that holds `y` at the places of Low of the attempt at position `a`. -/
def lowReply (a : Fin G.most) (y : Vec 6 Fq) : G.Msg := Pi.single a fun | .plain .long (.low k) => y k | _ => 0
variable (A t₀ d t u) in
/-- The true reply to Low, as the sum of the messages gives it. -/
def trueLow (a : Fin G.most) : Vec 6 Fq := fun k => heard A t₀ d t u a (.plain .long (.low k))
variable (Γ t₀ u) in
/-- The view `u` sends Low on the attempt at position `a` and has no reply to it yet, and `ch` holds the challenge of this attempt. -/
structure AtLow (a : Fin G.most) (g : ℕ) (ch : ℕ → Bytes × Chal) : Prop where
  step : u.step t₀ = .low a g
  online : #u.req.O = Γ.T
  fresh : ∀ k, (u.seen a).got (.plain .long (.low k)) = 0
  challenge : (ch a).2 = (u.seen a).c
theorem next_gate {e ch y} (n : ∀ a g, (u.next t₀ e ch y).step t₀ ≠ .low a g) (a : ℕ) :
    ((u.next t₀ e ch y).seen a).gate = (u.seen a).gate := by
  unfold Sight.next at n ⊢
  dsimp only
  split
  exacts [(n _ _ ‹_›).elim, rfl]
theorem trueLow_eq (V : G.Valid) {a : Fin G.most} {g} (h : u.step t₀ = .low a g) (o : #u.req.O = Γ.T) (k) :
    trueLow A t₀ d t u a k = (u.seen a).line A (d.hand t (u.seen a).tag none) .long (.low k) := by
  have e (o) : termAt A d t u a (.plain .long (.low k)) o = (u.seen a).line A (d.hand t (u.seen a).tag o) .long (.low k) := by
    simp only [termAt, Seen.term, Seen.cross, Hand.masked, zero_add, sub_zero]
  refine (heard_eq (n := Γ.f) ?_ ?_).trans (e none)
  · rw [funext e]; exact lies_long V d t _ A _ _
  · rw [Sight.senders, if_pos ⟨g, h⟩]; exact (V.lows _ k o).1.2
/-- After the true reply plus `δ`, the tested wire of check 2 is minus the weighted sum of `δ`. -/
theorem tested_next (V : G.Valid) {a : Fin G.most} {g ch} (h : AtLow Γ t₀ u a g ch) (δ : Vec 6 Fq) (y : G.Dg × G.Coins)
    (n : (u.next t₀ (lowReply a (trueLow A t₀ d t u a + δ)) ch y).step t₀ = .verdict .second a g) :
    testedAt A d t (u.next t₀ (lowReply a (trueLow A t₀ d t u a + δ)) ch y) .second a .long none none = -weighed (y.2 .long).1 δ := by
  set e := lowReply a (trueLow A t₀ d t u a + δ) with he
  have eon : e.on a = fun | .plain .long (.low k) => (trueLow A t₀ d t u a + δ) k | _ => 0 := by
    simp only [he, Msg.on, a.2, dite_true, lowReply, Pi.single_eq_same]
  have got : ((u.next t₀ e ch y).seen a).got = (u.seen a).got + e.on a := rfl
  have top : ((u.next t₀ e ch y).seen a).tops = (u.seen a).tops := by
    funext k; simp only [Seen.tops, got, eon, Pi.add_apply, add_zero]
  have gate := next_gate (u := u) (e := e) (ch := ch) (y := y) (fun _ _ z => by rw [n] at z; cases z) a
  have c : ((u.next t₀ e ch y).seen a).c = (u.seen a).c := h.challenge
  rw [testedAt, tested_low, weighed, weighed, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_neg, ← map_neg]
  congr 2
  simp only [Seen.row, Seen.rest, Seen.cross, Hand.masked, zero_add, sub_zero, got, eon, Pi.add_apply, h.fresh k,
    trueLow_eq V h.step h.online, Seen.line, top, gate, c]
  exact sub_add_cancel_left _ _
/-- A party keeps such a reply whole. -/
theorem keep_low {a : Fin G.most} {g} (h : u.step t₀ = .low a g) (y : Vec 6 Fq) : u.keep t₀ (lowReply a y) = lowReply a y := by
  funext b x
  refine ite_eq_left_iff.2 fun n => ?_
  by_cases e : b = a
  · subst e
    simp only [lowReply, Pi.single_eq_same]
    split
    exacts [(n ⟨g, h⟩).elim, rfl]
  · simp only [lowReply, Pi.single_eq_of_ne e, Pi.zero_apply]

/-- **Control.** Let the digest and the coins `y` of the next call be known before the reply to Low, as they are if the call does not
read the reply. Then the coordinator has a false reply, within 1 of the true one and true off the places `P`, after which the honest
sums pass check 2 at each online party, whatever the streams are. -/
theorem early_coins (V : G.Valid) (T : 2 * Γ.f < Γ.T) (y : G.Dg × G.Coins) (P : Finset (Fin (6 * 256)))
    (many : Fintype.card (G.K .long) < 2 ^ #P) :
    ∃ δ : Vec 6 Fq, δ ≠ 0 ∧ (∀ k, δ k = 0 ∨ δ k = 1 ∨ δ k = -1) ∧ (∀ k ∉ P, δ k = 0) ∧
      ∀ (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight) (a : Fin G.most) (g : ℕ) (ch : ℕ → Bytes × Chal),
        AtLow Γ t₀ u a g ch → Γ.short u.req = false →
        let v := u.next t₀ (lowReply a (trueLow A t₀ d t u a + δ)) ch y
        v.step t₀ = .verdict .second a g → ∀ i ∈ v.req.O, Passes A t₀ d t v i (heardBy A t₀ d t v i) := by
  obtain ⟨δ, ne, small, off, z⟩ := small_errors (y.2 .long).1 P many
  refine ⟨δ, ne, small, off, fun A t₀ d t u a g ch h long => ?_⟩
  intro v n i hi
  refine passes_of_zero (u := v) V (a := a) ?_ long ?_ ?_ hi
  · simp only [Sight.check, n]
  · exact h.online.symm ▸ T
  · rw [tested_next V h δ y n, z, neg_zero]
/-- With a check field of `q¹¹` elements, any 253 of the 1,536 places serve. -/
theorem places_serve : q ^ 11 < 2 ^ 253 := by norm_num [q]
/-- **With the rule.** The coins are drawn after the reply. A false reply then leaves the tested wire zero with chance at most `2/k`. -/
theorem late_coins (V : G.Valid) {a : Fin G.most} {g ch} (h : AtLow Γ t₀ u a g ch) {δ : Vec 6 Fq} (ne : δ ≠ 0) (g' : G.Dg) :
    mean (unif G.Coins) (fun y => ind (
      let v := u.next t₀ (lowReply a (trueLow A t₀ d t u a + δ)) ch (g', y)
      v.step t₀ = .verdict .second a g ∧ testedAt A d t v .second a .long none none = 0)) ≤ 2 / Fintype.card (G.K .long) := by
  refine le_trans (mean_mono _ fun y _ => ind_mono fun z => ?_) ((mean_coins fun w => ind (weighed w δ = 0)).trans_le (fixed_errors V ne))
  exact neg_eq_zero.1 ((tested_next V h δ (g', y) z.1).symm.trans z.2)
end Views

/-! ## The count does not see the lie -/

/-- The value `x` lies in the range of the count, and its place hints at neither end. -/
def Quiet (B : ℤ) (w : ZMod 16) (e x : ℤ) : Prop :=
  (197 ≤ x ∧ x ≤ ExactSeeds.G - 197 + B) ∧ ¬ Hints w e (lowEnd B x) ∧ ¬ Hints w e (highEnd x)
/-- Let two replies to Low differ only at places that are quiet in both. Then a party takes the same step after them. -/
theorem quiet_same {B : ℤ} {w : Tops} {e x x' : Vec 6 ℤ} (h : ∀ k, x k = x' k ∨ Quiet B (w k) (e k) (x k) ∧ Quiet B (w k) (e k) (x' k)) :
    (Shut B w e x ↔ Shut B w e x') ∧ (Decided B w e x ↔ Decided B w e x') ∧ doubt B w e x = doubt B w e x' := by
  have s : sure B w e x = sure B w e x' := by
    ext k; simp only [sure, mem_filter, mem_univ, true_and]
    rcases h k with z | ⟨z, z'⟩
    · rw [z]
    · simp [z.2.1, z'.2.1]
  have s' : doubt B w e x = doubt B w e x' := by
    ext k; simp only [doubt, mem_filter, mem_univ, true_and]
    rcases h k with z | ⟨z, z'⟩
    · rw [z]
    · simp [z.2.1, z'.2.1, z.2.2, z'.2.2]
  refine ⟨or_congr (exists_congr fun k => not_congr ?_) (by rw [s]), by rw [Decided, Decided, s, s'], s'⟩
  rcases h k with z | ⟨z, z'⟩
  exacts [by rw [z], iff_of_true z.1 z'.1]
end ExactSeeds.Shares.Witness
