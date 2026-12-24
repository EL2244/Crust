import ExactSeeds.Robust.Proof.InvDefs
import ExactSeeds.Robust.Proof.Parts
import ExactSeeds.Robust.Proof.SumsShares
import ExactSeeds.Robust.Proof.RulesStep
import RobustTools.Proof.WordsLaw
import RobustTools.Proof.EntriesForm
/-! The sums of the messages and entries of all senders, on the stores that any values, named points and streams give. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Coeffs word wordPoint basis)
open RobustTools.Proof (wordForm wordDecodes entryForm_of)
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {u : X.G.Sight} {c : Rg} {x : X.G.Test} {j l : X.G.H}

/-- The value that an element carries in the slot `s` if it is packed, and in all if it is not, from the replies `τ`. -/
def carried (u : X.G.Sight) (τ : ℕ → X.G.One) {c : Rg} : (e : X.G.Elem c) → X.G.Sl → e.P
  | .packed n, s => ∑ w ∈ u.places X.t (.packed n) with u.home c w = s, u.factor X.t w (.packed n) * X.G.up c (τ w.1 (.plain c w.2))
  | .summed n, _ => ∑ w ∈ u.places X.t (.summed n), u.factor X.t w (.summed n) * X.G.up c (τ w.1 (.plain c w.2))
  | .bare x, _ => ∑ w ∈ u.places X.t (.bare x), X.G.up c (τ w.1 (.plain c w.2))
  | .level n i, _ => τ (((u.clock X.t).map (·.1)).getD 0) (.level u.au c n i)
  | .opened s, _ => τ (((u.clock X.t).map (·.1)).getD 0) (.opened u.au c s)

namespace Total
/-! ## Members of `C⁺` and of `C` -/

section Known
variable (hid known : X.G.Streams) (w : X.G.Wires)
/-- A member of `C⁺` reads known masks and blinds only. -/
theorem mask_plus (h : l ∈ X.G.plus.1) : (store w (hid.mix known) l).mask = (store w known l).mask := by
  funext tag y s
  refine Points.point_congr y.pts (y.slot s) (p := fun U => y.up ((hid.mix known).mask tag U y)) fun U n => ?_
  simp only [Streams.mix, if_neg fun e : U = X.G.plus => n (e ▸ h)]
theorem blind_plus (h : l ∈ X.G.plus.1) : (store w (hid.mix known) l).blind = (store w known l).blind := by
  funext b c i s
  refine Points.point_congr (X.G.ptsK c) ((X.G.slotsK c).a s) (p := (hid.mix known).blind b c i) fun U n => ?_
  simp only [Streams.mix, if_neg fun e : U = X.G.plus => n (e ▸ h)]
/-- A corrupt party reads known streams only. -/
theorem store_known (h : l ∈ X.C) : store w (hid.mix known) l = store w known l := by
  have a := mask_plus hid known w (X.fits.corrupt h)
  have b := blind_plus hid known w (X.fits.corrupt h)
  have no {U : Sets X.G.H X.Γ.f} (n : l ∉ U.1) : ¬ X.G.corrupt ⊆ U.1 := fun s => n (s h)
  unfold store at a b ⊢
  congr 1
  · funext r g c e P σ i
    exact ((wordForm _ _ _ e.pts e.slots _ P σ _ _).2.2 i).2.1 l fun U _ n => if_neg (no n)
  · funext g c P i
    exact ((wordForm _ _ _ _ (X.G.slotsK c) _ P {0} _ _).2.2 i).2.1 l fun U _ n => if_neg (no n)
theorem store_corrupt (val) (named : X.G.H → X.G.Wires) (h : l ∈ X.C) :
    store (wires val named l) (hid.mix known) l = store (named l) known l := by
  rw [wires_mem val named (X.fits.corrupt h), store_known hid known _ h]
end Known

/-! ## Terms -/

theorem degree_lt (f : Fit u) : (if u.full then 3 * X.Γ.f else 2 * X.Γ.f) < #u.O := by
  split_ifs with e
  · exact of_decide_eq_true e
  · exact f
section Terms
variable {V : X.Vals} {p : X.G.H → X.G.Store} (sp : Spread p V.store)
include sp
/-- The weighted terms of an unpacked element add up to its true value. -/
theorem terms_sum (f : Fit u) : ∀ {e : X.G.Elem c}, ¬ IsBare e → (∀ i, e ≠ .packed i) →
    ∑ j ∈ u.O, u.term X.A X.t j (p j) e = carried u (V.truth u) e 0
  | .packed n, _, n' => (n' n rfl).elim
  | .bare w, n, _ => (n ⟨w, rfl⟩).elim
  | .summed n, _, _ => by
    refine sum_comm.trans (sum_congr rfl fun y _ => ?_)
    rw [← mul_sum, sum_comm]
    refine congrArg _ ((sum_congr rfl fun s _ => ?_).trans (Truth.form_up V (u.seen y.1) u.full c y.2))
    exact (sp.part X.A _ u.full c y.2 s).interpolate (Set.subset_univ _) (degree_lt f)
  | .level n i, _, _ => by
    refine (sum_sub_distrib ..).trans (congrArg₂ (· - ·) (sum_comm.trans (sum_congr rfl fun s _ => ?_)) ?_)
    · exact (Shares.sum _ fun k _ => Shares.mul_two (sp.atNode X.A (u.folding X.t) c n i s k).1
        (sp.atNode X.A (u.folding X.t) c n i s k).2).interpolate (Set.subset_univ _) f
    · exact (sp.mask _ (.level _ c n i) 0).interpolate (Set.subset_univ _) (lt_of_le_of_lt (by omega) f)
  | .opened s, _, _ => ((sp.folded X.A (u.folding X.t) c _).X s 0).interpolate (Set.subset_univ _) (lt_of_le_of_lt (by omega) f)
/-- The forms of a bundle in one slot share the values that it carries there, with degree `2f`. -/
theorem shares_bundle (n s) : Sh (X.G.pts c) ((X.G.slots c).a s) (2 * X.Γ.f)
    (fun j => ∑ y ∈ u.places X.t (.packed n) with u.home c y = s, u.factor X.t y (.packed n) * (u.seen y.1).part X.A (p j) u.full c y.2 s)
    (carried u (V.truth u) (.packed n : X.G.Elem c) s) :=
  Shares.sum _ fun y hy => by
    obtain ⟨hb, rfl⟩ := mem_filter.1 hy
    have k : Packs c y.2 := (mem_filter.1 (mem_filter.1 hb).1).2.2
    exact ((sp.part_packs X.A _ u.full k _).const_mul _).congr (fun _ _ => rfl) (congrArg _ (V.part_home _ u.full (.inl k)))
end Terms
theorem zone_le (f : Fit u) (n) : 2 * X.Γ.f + #(u.zone X.t (.packed n : X.G.Elem c)) ≤ #u.O := by
  have := (X.fits.engine.pos c (#u.O - 2 * X.Γ.f) (u.among X.t c (Packs c)) (u.home c) (Nat.sub_pos_of_lt f)).1 n
  exact add_le_of_le_tsub_left_of_le (le_of_lt f) this
theorem home_mem_zone (f : Fit u) {n y} (h : y ∈ u.places X.t (.packed n : X.G.Elem c)) :
    u.home c y ∈ u.zone X.t (.packed n : X.G.Elem c) := by
  obtain ⟨k, rfl⟩ := mem_filter.1 h
  exact ((X.fits.engine.pos c _ (u.among X.t c (Packs c)) (u.home c) (Nat.sub_pos_of_lt f)).2 y k).1
/-- The term of a bundle joins its forms over its slots. -/
theorem term_packed (f : Fit u) (h : X.G.Store) (n) : u.term X.A X.t j h (.packed n : X.G.Elem c) =
    ∑ s ∈ u.zone X.t (.packed n : X.G.Elem c), basis (X.G.slots c) (u.zone X.t (.packed n : X.G.Elem c)) s ((X.G.pts c).x j) *
      ∑ y ∈ u.places X.t (.packed n) with u.home c y = s, u.factor X.t y (.packed n) * (u.seen y.1).part X.A h u.full c y.2 s := by
  refine ((sum_fiberwise_of_maps_to (fun y => home_mem_zone f) _).symm.trans (sum_congr rfl fun s _ => ?_))
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hb, rfl⟩ := mem_filter.1 hy
  have k : Packs c y.2 := (mem_filter.1 (mem_filter.1 hb).1).2.2
  rw [mul_left_comm]
  exact congrArg _ (sum_part_home X.A _ h u.full (.inl k) (fun s z => u.weight X.t j s (.packed n : X.G.Elem c) * z) fun _ => mul_zero _)

/-! ## Bare points -/

theorem holds_long {a a' : ℕ} : ∀ {w}, u.Holds X.t a (.plain .long w) → u.Holds X.t a' (.plain .long w) → a = a'
  | .low _, ⟨_, e⟩, ⟨_, e'⟩ => by cases e.symm.trans e'; rfl
  | .band _, ⟨_, _, e, _⟩, ⟨_, _, e', _⟩ => by cases e.symm.trans e'; rfl
  | .release _, e, e' => by cases (show u.step X.t = _ from e).symm.trans e'; rfl
/-- A bare element lies modulo `q` and carries one place. -/
theorem places_bare {w} (q : u.Sends X.t (.bare w : X.G.Elem c)) : c = .long ∧ ∃ a, u.places X.t (.bare w : X.G.Elem c) = {(a, w)} := by
  obtain ⟨y, hy⟩ := q
  have e : c = .long := by_contra fun n => by simp [Sight.places, n] at hy
  subst e
  have all {y} (hy : y ∈ u.places X.t (.bare w : X.G.Elem .long)) : u.Holds X.t y.1 (.plain .long y.2) ∧ y.2 = w := (mem_filter.1 hy).2
  obtain ⟨a, w'⟩ := y
  obtain rfl : w' = w := (all hy).2
  refine ⟨rfl, a, eq_singleton_iff_unique_mem.2 ⟨hy, fun ⟨a', w⟩ h' => ?_⟩⟩
  obtain rfl : w = w' := (all h').2
  exact Prod.ext (Fin.ext (holds_long (all h').1 (all hy).1)) rfl
/-- A bare point is the part of its place at its home. -/
theorem message_bare {a w} (e : u.places X.t (.bare w : X.G.Elem .long) = {(a, w)}) (h : X.G.Store) :
    u.message X.A X.t j h .long (.bare w) = (u.seen a).part X.A h u.full .long w (u.home .long (a, w)) := by
  refine (if_pos (show (u.places X.t _).Nonempty from e ▸ singleton_nonempty _)).trans ?_
  show ∑ y ∈ u.places X.t (.bare w : X.G.Elem .long), 1 * ∑ s, 1 * (u.seen y.1).part X.A h u.full .long y.2 s + 0 * _ = _
  rw [e, sum_singleton, zero_mul, add_zero, one_mul]
  exact (sum_part_home X.A _ h u.full (.inr rfl) (fun _ z => 1 * z) fun _ => mul_zero _).trans (one_mul _)
/-- A bare point lies on the polynomial through the true value and the points of `C⁺`, on any stores `k` with the same wires and masks
there. -/
theorem bare_fill {V : X.Vals} {p k : X.G.H → X.G.Store} (sp : Spread p V.store)
    (hk : ∀ l ∈ X.G.plus.1, (p l).wire = (k l).wire ∧ (p l).mask = (k l).mask) {w} (q : u.Sends X.t (.bare w : X.G.Elem c)) :
    u.message X.A X.t j (p j) c (.bare w) = ∑ y ∈ u.places X.t (.bare w), (X.G.pts c).fill ((X.G.slots c).a (u.home c y)) X.G.plus.1
      (u.factor X.t y (.bare w) * X.G.up c (V.truth u y.1 (.plain c y.2))) (fun l => u.message X.A X.t l (k l) c (.bare w)) j := by
  obtain ⟨rfl, a, e⟩ := places_bare q
  simp only [message_bare e]
  rw [e, sum_singleton]
  have s := ((sp.part_long X.A (u.seen a) u.full w (u.home .long (a, w))).mono X.G.plus.2.ge).congr (fun _ _ => rfl)
    ((V.part_home _ u.full (.inr rfl)).trans (one_mul _).symm)
  refine (s.eq_fill ((X.G.slots .long).slot _) (Set.subset_univ _) trivial).trans (congrFun (Points.fill_congr _ _ _ fun l hl => ?_) j)
  rw [part_congr X.A _ (hk l hl).1 (hk l hl).2]

/-! ## Tested wires -/

theorem test_low (n : u.full = false) {k} (e : k ≠ .early) (a c) : (u.test k a).Folds c ∨ c = .long ∨ ¬ (u.test k a).Uses c := by
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨nf, nl, us⟩ := h
  refine nf ⟨?_, nl, us⟩
  obtain ⟨i, y, cov⟩ := us
  obtain ⟨⟨r, l⟩ | l, _⟩ := u
  · have s : r.short = false := by simp [Request.short, show r.full = false from n]
    have cov : Covers r.short k c y := cov.2
    refine ⟨by simp [n], ?_⟩
    rw [s] at cov
    cases c with
    | long => exact (nl rfl).elim
    | two => cases k <;> cases y <;> simp_all [Covers]
    | short => cases k <;> cases y <;> simp_all [Covers]
  · exact (Bool.not_eq_true' _).mpr n
/-- Among `3f` or fewer, a test folds in each ring in which it has products. -/
theorem check_low (q : u.check X.t = some x) (n : u.full = false) (c) : x.Folds c ∨ c = .long ∨ ¬ x.Uses c := by
  unfold Sight.check at q
  split at q
  · rename_i k a g e
    cases q
    refine test_low n (fun z => ?_) a c
    subst z
    unfold Sight.step at e
    split at e
    · exact step_commit_early e
    all_goals cases e
  · simp [n] at q
  · cases q
theorem tested_lt (f : Fit u) : X.Γ.f + (if u.full then 2 * X.Γ.f else X.Γ.f) < #u.O := by
  have := degree_lt f
  split_ifs at this ⊢ <;> omega
theorem shares_tested {p : X.G.H → X.G.Store} {v} (sp : Spread p v) (q : u.check X.t = some x) (w i s) :
    (X.G.ptsK c).Shares ((X.G.slotsK c).a s) u.O (if u.full then 2 * X.Γ.f else X.Γ.f) (fun j => x.tested X.A (p j) w c i s)
      (x.tested X.A v w c i s) := by
  split_ifs with e
  · exact (sp.tested X.A x w c i s).of_univ _
  · exact (sp.tested_low X.A x w (check_low q (by simpa using e) c) i s).of_univ _
/-- The factors of the hidden pieces of a blind add up to the value of the tested wire. -/
theorem factors_sum {V : X.Vals} {p : X.G.H → X.G.Store} (sp : Spread p V.store) (f : Fit u) (q : u.check X.t = some x) (w i) :
    ∑ j ∈ u.O \ X.C, RobustTools.factor (X.G.slotsK c) u.O X.G.plus (x.tested X.A (p j) w c i) j = V.tested x w c i := by
  convert ((entryForm_of wordForm _ _ _ _ _ (X.G.slotsK c) _ _ 0 X.C u.O X.G.plus ∅ 0 (fun j => x.tested X.A (p j) w c) _ 0).2 (tested_lt f)
    (shares_tested sp q w)).1 X.fits.corrupt i
  rfl
theorem entry_eq (w : X.G.Wires) (t : X.G.Streams) : u.entry X.A x j (store w t j) c = if x.Uses c then RobustTools.entry (X.G.slotsK c) 0 u.O
    (t.blind ((x.seen 0).tag, x.use) c) (x.tested X.A (store w t j) u.last c) (t.tally u.g c) j else 0 := by
  unfold RobustTools.entry
  rw [← wordPoint_self]
  rfl

/-! ## Messages and entries -/

variable {V : X.Vals} (named : X.G.H → X.G.Wires) {t : X.G.Streams} (hm : t.mask = V.t.mask)
include hm
theorem spread : Spread (fun j => store (wires V.val named j) t j) V.store :=
  spread_store V.val named t (fun _ _ _ => rfl) fun _ _ _ => hm ▸ rfl
/-- The messages of all senders of an unpacked element add up to its true value. -/
theorem sum_messages (f : Fit u) {e : X.G.Elem c} (q : u.Sends X.t e) (n : ¬ IsBare e) (n' : ∀ i, e ≠ .packed i) :
    ∑ j ∈ u.O, u.message X.A X.t j (store (wires V.val named j) t j) c e = carried u (V.truth u) e 0 := by
  simp only [Sight.message, if_pos q, sum_add_distrib]
  rw [terms_sum (spread named hm) f n n', add_eq_left]
  have z {R : Type} [CommRing R] {π : Points X.G.H R} (T : SeedEngine.Slots π X.G.Sl) (r : Sets X.G.H X.Γ.f → Coeffs X.G.H R) :
      ∑ j ∈ u.O, π.weight (T.a 0) u.O j * wordPoint T u.O {0} r j j = 0 := by
    simp only [wordPoint_self]
    exact (wordForm _ _ _ π T _ u.O {0} r r).2.1.1 0 (mem_singleton_self _)
  match e, n, n' with
  | .packed i, _, n' => exact (n' i rfl).elim
  | .bare w, n, _ => exact (n ⟨w, rfl⟩).elim
  | .summed _, _, _ => exact z (X.G.slots c) _
  | .level .., _, _ | .opened _, _, _ => exact z (X.G.slotsK c) _
/-- The messages of all senders of a bundle decode to its true values on its slots. -/
theorem packed_messages (f : Fit u) {n} (q : u.Sends X.t (.packed n : X.G.Elem c)) : ∀ s ∈ u.zone X.t (.packed n : X.G.Elem c),
    (X.G.slots c).decode u.O (fun j => u.message X.A X.t j (store (wires V.val named j) t j) c (.packed n)) s =
      carried u (V.truth u) (.packed n) s := fun s hs => by
  refine Eq.trans ?_ ((wordDecodes _ _ _ _ (X.G.slots c) X.Γ.f u.O (t.word (u.round + 1 : ℕ) u.g c (.packed n)) _ _).1 _ (zone_le f n)
    (fun s _ => (shares_bundle (spread named hm) n s).of_univ _) s hs)
  refine congrArg ((X.G.slots c).decode u.O · s) (funext fun j => (if_pos q).trans ?_)
  rw [term_packed f, ← wordPoint_self]
  exact congrArg _ (one_mul _)
/-- The entries of all senders add up to the sum of the blinds times the tested values. -/
theorem sum_entry (f : Fit u) (q : u.check X.t = some x) : ∑ j ∈ u.O, u.entry X.A x j (store (wires V.val named j) t j) c =
    if x.Uses c then ∑ i, (∑ U, t.blind ((x.seen 0).tag, x.use) c i U) * V.tested x u.last c i else 0 := by
  simp only [entry_eq]
  split_ifs
  · exact ((entryForm_of wordForm _ _ _ _ _ (X.G.slotsK c) _ _ 0 X.C u.O X.G.plus ∅ _ _ _ _).2 (tested_lt f)
      (shares_tested (spread named hm) q u.last)).2
  · exact sum_const_zero
theorem sum_entry_zero (f : Fit u) (q : u.check X.t = some x) (n : ∀ i, V.tested x u.last c i = 0) :
    ∑ j ∈ u.O, u.entry X.A x j (store (wires V.val named j) t j) c = 0 := by
  simp only [sum_entry named hm f q, n, mul_zero, sum_const_zero, ite_self]
omit hm

/-! ## The stores of the middle games -/

variable {μ : X.G.Streams} {m : X.Mem} {st : X.St}
theorem spread_points : Spread (X.points μ m st) (X.vals μ m st).store := spread (V := X.vals μ m st) (t := X.bare μ m) m.named rfl
theorem own_corrupt (q : j ∈ X.C) : X.points μ m st j = m.store j := store_corrupt _ _ _ _ q
theorem sum_terms (f : Fit u) {e : X.G.Elem c} (q : u.Sends X.t e) (n : ¬ IsBare e) (n' : ∀ i, e ≠ .packed i) :
    ∑ j ∈ u.O, X.own μ m st u j c e = carried u ((X.vals μ m st).truth u) e 0 :=
  sum_messages (V := X.vals μ m st) (t := X.bare μ m) m.named rfl f q n n'
theorem packed_terms (f : Fit u) {n} (q : u.Sends X.t (.packed n : X.G.Elem c)) : ∀ s ∈ u.zone X.t (.packed n : X.G.Elem c),
    (X.G.slots c).decode u.O (fun j => X.own μ m st u j c (.packed n)) s = carried u ((X.vals μ m st).truth u) (.packed n) s :=
  packed_messages (V := X.vals μ m st) (t := X.bare μ m) m.named rfl f q
theorem bare_point {w} (q : u.Sends X.t (.bare w : X.G.Elem c)) :
    X.own μ m st u j c (.bare w) = ∑ p ∈ u.places X.t (.bare w), (X.G.pts c).fill ((X.G.slots c).a (u.home c p)) X.G.plus.1
      (u.factor X.t p (.bare w) * X.G.up c ((X.vals μ m st).truth u p.1 (.plain c p.2)))
      (fun l => u.message X.A X.t l (m.store l) c (.bare w)) j :=
  bare_fill (k := m.store) spread_points (fun l hl => ⟨wires_mem _ m.named hl, mask_plus _ m.streams (m.named l) hl⟩) q
theorem sum_factors (f : Fit u) (q : u.check X.t = some x) (i) :
    ∑ j ∈ u.O \ X.C, (X.ownEntry μ m st u x j).e c i = (X.vals μ m st).tested x u.last c i :=
  factors_sum spread_points f q u.last i
theorem sum_entries (f : Fit u) (q : u.check X.t = some x) (n : ∀ i, (X.vals μ m st).tested x u.last c i = 0) :
    ∑ j ∈ u.O \ X.C, (X.ownEntry μ m st u x j).t c = -∑ l ∈ X.C ∩ u.O, u.entry X.A x l (m.store l) c := by
  have e : ∑ j ∈ u.O, u.entry X.A x j (X.points μ m st j) c = 0 := sum_entry_zero (V := X.vals μ m st) (t := X.bare μ m) m.named rfl f q n
  rw [← sum_inter_add_sum_sdiff u.O X.C, inter_comm, sum_congr rfl fun l hl => by rw [own_corrupt (mem_inter.1 hl).1]] at e
  exact eq_neg_of_add_eq_zero_right e
end Total
end ExactSeeds.Robust.Proof.Setup
