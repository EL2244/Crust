import ExactSeeds.SlotRuns.Proof.BoxHopKeep
import SeedEngine.Proof.Pads
/-! For an honest party, the host of pads and covers with a hidden table gives the messages, MACs and tests of the parties. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Hop
open Classical Finset Function Common Engine Setup
open SeedEngine (signed Points Sets)
open SeedEngine.Proof.Pad (signed_zero)

section Split
variable {Γ : Profile} {G : Engine Γ} {C : Finset G.H} {j : G.H} {A B : Type}
/-- Signed pads of an honest party split into those with corrupt and those with honest parties. -/
theorem split_pads [AddCommGroup A] [Zero B] (f : B → A) (f0 : f 0 = 0) (hid kn : Sym2 G.H → B) (S : Finset G.H) (hj : j ∉ C)
    [∀ a : Sym2 G.H, Decidable (∀ i ∈ a, i ∉ C)] :
    ∑ l ∈ S.erase j ∩ univ, signed j l (f (if ∀ i ∈ s(j, l), i ∉ C then hid s(j, l) else kn s(j, l))) =
      ∑ l ∈ S.erase j ∩ univ, signed j l (f (if ∀ i ∈ s(j, l), i ∉ C then 0 else kn s(j, l))) +
        ∑ l ∈ (S \ C).erase j, signed j l (f (hid s(j, l))) := by
  have e : (S \ C).erase j = (S.erase j ∩ univ).filter (· ∉ C) := by ext l; simp; tauto
  rw [e, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases c : l ∈ C <;> simp [c, hj, f0, signed_zero]
/-- A point splits into the part of the known pieces and that of the piece of `C⁺`. -/
theorem split_drawn [CommRing A] (π : Points G.H A) (a : A) (f : B → A) [Zero B] (f0 : f 0 = 0) (hid kn : Sets G.H Γ.f → B) :
    drawn π a (some j) (fun U => f (if U = G.plus then hid U else kn U)) =
      drawn π a (some j) (fun U => f (if U = G.plus then 0 else kn U)) +
        f (hid G.plus) * if j ∈ G.plus.1 then 0 else π.phi a G.plus.1 (π.x j) := by
  have e (U) : f (if U = G.plus then hid U else kn U) * π.phi a U.1 (π.x j) = f (if U = G.plus then 0 else kn U) * π.phi a U.1 (π.x j) +
      if U = G.plus then f (hid G.plus) * π.phi a G.plus.1 (π.x j) else 0 := by
    by_cases c : U = G.plus <;> simp [c, f0]
  simp only [drawn, Points.point, e, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  by_cases c : j ∈ G.plus.1 <;> simp [c]
/-- A cover splits into the part of the known keys and that of the hidden keys. -/
theorem split_cover (c : Rg) (O : Finset G.H) (f : B → G.P c) [Zero B] (f0 : f 0 = 0) (hid kn : Finset G.H → B)
    [∀ K : Finset G.H, Decidable (Disjoint K C)] :
    (G.slots c).cover O {K ∈ G.family | K ⊆ O} (fun K => f (if Disjoint K C then hid K else kn K)) j =
      (G.slots c).cover O {K ∈ G.family | K ⊆ O} (fun K => f (if Disjoint K C then 0 else kn K)) j +
        hiddenCover C c O (fun K => f (hid K)) j := by
  simp only [hiddenCover, SeedEngine.Slots.cover, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun K _ => ?_
  by_cases a : K ⊆ O <;> by_cases b : j ∈ K <;> by_cases d : Disjoint K C <;> simp [a, b, d, f0]
/-- The masks of `μ` with the pads, blinds, MACs and covers of `w`. -/
def tab (μ w : G.Streams) : G.Streams := ⟨μ.mask, w.blind, w.pad, w.verdict, w.mac, w.cover⟩
/-- Two uniform tables mixed are uniform. -/
theorem mean_tab (Φ : G.Streams → ENNReal) :
    mean (unif G.Streams) Φ = mean (unif G.Streams) fun μ => mean (unif G.Streams) fun w => Φ (tab μ w) := by
  let e : G.Streams × G.Streams ≃ G.Streams × G.Streams :=
    ⟨fun p => (tab p.1 p.2, tab p.2 p.1), fun p => (tab p.1 p.2, tab p.2 p.1), fun _ => rfl, fun _ => rfl⟩
  rw [← mean_unif_prod fun p => Φ (tab p.1 p.2)]
  exact Eq.symm ((mean_unif_equiv e fun p => Φ p.1).trans (by rw [mean_unif_prod]; simp only [mean_const]))
end Split

variable (X : Setup) (μ w : X.G.Streams) (m : X.Mem) (st : X.St) (u : X.G.Sight) {j : X.G.H} (hj : j ∉ X.C)
include hj
theorem realTo_eq (v : X.G.H) : realTo X.C w u.g j (X.frame u) (X.own μ m st u j) v =
    toward X.A X.t (X.points m st j) ((tab μ w).mix X.C m.streams) u v j := by
  funext c
  simp only [realTo, toward, frame, own]
  split
  · next h =>
    obtain ⟨k, a, h, -⟩ := h
    have e : sealing ((tab μ w).mix X.C m.streams) u univ v j c = sealing (X.bare μ m) u univ v j c + _ :=
      split_pads (C := X.C) (fun y : X.G.Ver => y c) rfl (w.verdict u.g v) (m.streams.verdict u.g v) u.req.O hj
    have e' (n i) : drawn (X.G.ptsK c) (X.G.slotK c n) (some j)
          (fun U => ((tab μ w).mix X.C m.streams).blind (u.seen a).tag U (position k) v c i) =
        drawn (X.G.ptsK c) (X.G.slotK c n) (some j) (fun U => (X.bare μ m).blind (u.seen a).tag U (position k) v c i) + _ :=
      split_drawn (X.G.ptsK c) _ (fun y : Fin 3 → X.G.H → X.G.Blinds => y (position k) v c i) rfl
        (w.blind (u.seen a).tag) (m.streams.blind (u.seen a).tag)
    have e'' : hand (X.points m st j) ((tab μ w).mix X.C m.streams) = hand (X.points m st j) (X.bare μ m) := rfl
    simp only [h, Option.map_some, Option.getD_some, blinded, e, e', e'', add_mul, sum_add_distrib, mul_add, mul_sum, map_add]
    rw [sum_comm (f := fun i n => w.blind (u.seen a).tag X.G.plus (position k) v c i * _)]
    simp only [mul_assoc, mul_left_comm ((X.G.ptsK c).weight _ u.req.O j)]
    abel
  · rfl
theorem send_eq : boxReal X.C w (.send u.g j (X.frame u) (X.own μ m st u j)) =
    message X.A X.t (X.points m st j) ((tab μ w).mix X.C m.streams) u j := by
  refine Prod.ext (funext₂ fun a x => ?_) (Prod.ext (funext fun v => ?_) (funext₂ fun c n => ?_))
  · have e : padding X.t ((tab μ w).mix X.C m.streams) u univ j a x = padding X.t (X.bare μ m) u univ j a x + _ :=
      split_pads (C := X.C) (fun y : X.G.Msg => y a x) rfl (w.pad (u.round + 1 : ℕ) u.g) (m.streams.pad (u.round + 1 : ℕ) u.g)
        (u.senders X.t a x) hj
    simp only [boxReal, message, frame, own, e]
    by_cases p : x.Packed
    · simp only [p, if_true, notMem_empty, if_false, not_true, and_false]
    simp only [p, if_false, not_false_eq_true, and_true]
    split
    · exact add_assoc ..
    · rfl
  · simp only [boxReal, message, realTo_eq X μ w m st u hj]; rfl
  · refine if_ctx_congr .rfl (fun _ => ?_) fun _ => rfl
    exact (add_assoc ..).trans (congrArg _ (split_cover (C := X.C) c u.req.O (fun y : X.G.Packet => y c n) rfl
      (w.cover (u.round + 1 : ℕ) u.g) (m.streams.cover (u.round + 1 : ℕ) u.g)).symm)
theorem mac_eq : (fun v => if j ∈ u.req.S ∧ v ∈ u.req.O.erase j then (if v ∈ X.C then m.streams.mac u.g j v else
      boxReal X.C w (.mac u.g j (if j ∈ u.req.S then u.req.O.erase j \ X.C else ∅)) v) else 0) =
    fun v => if j ∈ u.req.S ∧ v ∈ u.req.O.erase j then ((tab μ w).mix X.C m.streams).mac u.g j v else 0 := by
  funext v
  by_cases c : v ∈ X.C <;> by_cases d : j ∈ u.req.S <;> by_cases e : v ∈ u.req.O.erase j <;>
    simp [boxReal, Streams.mix, tab, -mem_erase, c, d, e, hj]
theorem admit_eq (y : X.G.Mac) :
    boxReal X.C w (.admit u.g j (u.req.S.erase j \ X.C) (y - ∑ l ∈ u.req.S.erase j ∩ X.C, m.streams.mac u.g l j)) =
      (y = ∑ l ∈ u.req.S.erase j, ((tab μ w).mix X.C m.streams).mac u.g l j) := by
  have e : ∑ l ∈ u.req.S.erase j, ((tab μ w).mix X.C m.streams).mac u.g l j =
      ∑ l ∈ u.req.S.erase j \ X.C, w.mac u.g l j + ∑ l ∈ u.req.S.erase j ∩ X.C, m.streams.mac u.g l j := by
    rw [← sum_inter_add_sum_sdiff _ X.C, add_comm]
    congr 1 <;> refine sum_congr rfl fun l hl => ?_
    · exact if_pos ⟨(mem_sdiff.1 hl).2, hj⟩
    · exact if_neg fun c => c.1 (mem_inter.1 hl).2
  rw [e]; exact propext sub_eq_iff_eq_add
theorem test_eq (y : X.G.Ver) : boxReal X.C w (.test u.g j (X.frame u) (X.own μ m st u j) y) =
    ∀ c, u.Tests X.t c → y c + toward X.A X.t (X.points m st j) ((tab μ w).mix X.C m.streams) u j j c = 0 := by
  simp only [boxReal, realTo_eq X μ w m st u hj]; rfl
omit hj

/-- The answers of the hidden table `w` in place of calls to the host of pads. -/
def table : (x : X.Left) → Prog (Empty ⊕ X.G.Hash) (Two (fun _ => Unit) Hash.Ans) (Left.Ans X x)
  | .inl x => pure (boxReal X.C w x)
  | .inr z => call (R := Two (fun _ => Unit) Hash.Ans) (Sum.inr z)
theorem agree : Agree X.C (sideVia (table X w) (X.boxed μ))
    (parties X.ρ X.C X.cap (fun y => pure (X.H y)) X.a X.s (tab μ w)) where
  rules := funext₂ fun _ _ => via_memory ..
  macs m _ hi := funext₂ fun u st => congrArg (fun y => Prog.ret (y, st)) (mac_eq X μ w m u hi)
  admits m _ hi := funext₃ fun u y st => congrArg (fun y => Prog.ret (y, st)) (admit_eq X μ w m u hi y)
  passes m _ hi := funext₃ fun u y st => congrArg (fun y => Prog.ret (y, st)) (test_eq X μ w m st u hi y)
  sends m _ hi := funext₃ fun u _ st => congrArg (fun y => Prog.ret (y, st)) (send_eq X μ w m st u hi)
theorem refuses : Refuses X.C (sideVia (table X w) (X.boxed μ)) := fun i hi r st => by
  simp only [sideVia, boxed, memory, hi, not_true, false_and, if_false, via_pure]
end ExactSeeds.SlotRuns.Proof.Hop
