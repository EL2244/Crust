import ExactSeeds.SlotRuns.Proof.HonestDefs
import SeedEngine.Proof.Pads
import SeedEngine.Proof.Slots
/-! A message splits into the part that reads points and masks, and the parts of pads, covers and the blinds of `C⁺`. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open SeedEngine (signed Points Sets)
open SeedEngine.Proof.Pad (signed_zero)
variable {X : Setup} {u : X.G.Sight} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {a : ℕ} {k : Check} {c : Rg} {j v : X.G.H}
  {z : X.G.Spot}

/-- A corrupt party computes the same from the named points and known streams as from its points and all streams. -/
theorem message_corrupt (hj : j ∈ X.C) : message X.A X.t (m.named j) m.streams u j =
    message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j := by
  have ne {U : Sets X.G.H X.Γ.f} (n : j ∉ U.1) : U ≠ X.G.plus := fun e => n (e ▸ X.fits.corrupt hj)
  have w : X.points m st j = m.named j := by
    funext c w t
    exact Points.fill_mem ((X.G.slots c).slot t) _ _ (X.fits.corrupt hj)
  have e (x) : hand (m.named j) (μ.mix X.C m.streams) x (some j) = hand (m.named j) m.streams x (some j) := by
    funext t
    unfold hand
    congr 1
    funext y
    exact Points.point_congr _ _ fun U n => by simp only [Streams.mix, if_neg (ne n)]
  have pair (l : X.G.H) : ¬ ∀ i ∈ s(j, l), i ∉ X.C := fun n => n j (by simp) hj
  have blind (x i v c n b) : drawn (X.G.ptsK c) b (some j) (fun U => (μ.mix X.C m.streams).blind x U i v c n) =
      drawn (X.G.ptsK c) b (some j) fun U => m.streams.blind x U i v c n :=
    Points.point_congr _ _ fun U n => by simp only [Streams.mix, if_neg (ne n)]
  have pad (r g l) : (μ.mix X.C m.streams).pad r g s(j, l) = m.streams.pad r g s(j, l) := if_neg (pair l)
  have shut (g v l) : (μ.mix X.C m.streams).verdict g v s(j, l) = m.streams.verdict g v s(j, l) := if_neg (pair l)
  have cover (r g c n O F) : (X.G.slots c).cover O F ((μ.mix X.C m.streams).cover r g · c n) j =
      (X.G.slots c).cover O F (m.streams.cover r g · c n) j := sum_congr rfl fun B hB => by
    simp only [mem_filter] at hB
    simp only [Streams.mix, if_neg fun d : Disjoint B X.C => disjoint_left.1 d hB.2 hj]
  have ver (v) : toward X.A X.t (m.named j) (μ.mix X.C m.streams) u v j = toward X.A X.t (m.named j) m.streams u v j := by
    funext c
    simp only [toward, blinded, sealing, e, blind, shut]
  have pack : packet X.A X.t (m.named j) (μ.mix X.C m.streams) u j = packet X.A X.t (m.named j) m.streams u j := by
    funext c n
    simp only [packet, e, cover]
  simp only [w, message, weighted, padding, e, pad, ver, pack]
theorem spoken_eq : X.spoken μ m st u j = message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j := by
  unfold spoken
  split_ifs with hj
  exacts [message_corrupt hj, rfl]

/-- The same game with no corrupt party. -/
abbrev clean (X : Setup) : Setup := { X with C := ∅, fits := ⟨X.fits.profile, X.fits.engine, empty_subset _, X.fits.size⟩ }
theorem own_round {a : Fin X.G.most} (q : j ∈ u.senders X.t a z ∧ ¬ z.Packed) :
    (X.clean.own μ m st u j).t a z = weighted X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j a z := by
  have : padding X.t (X.clean.bare μ m) u univ j a z = 0 := sum_eq_zero fun l _ => by simp [bare, Streams.mix, signed_zero]
  exact (if_pos q).trans ((congrArg _ this).trans (add_zero _))
theorem own_packet (n) : packet X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j c n = (X.clean.own μ m st u j).p c n +
    (X.G.slots c).cover u.req.O {B ∈ X.G.family | B ⊆ u.req.O} ((μ.mix X.C m.streams).cover (u.round + 1 : ℕ) u.g · c n) j := by
  have : (X.G.slots c).cover u.req.O {B ∈ X.G.family | B ⊆ u.req.O} ((X.clean.bare μ m).cover (u.round + 1 : ℕ) u.g · c n) j = 0 :=
    sum_eq_zero fun B _ => by simp [bare, Streams.mix]
  exact congrArg (· + _) ((congrArg _ this).trans (add_zero _)).symm
/-- A point splits into the part of the known pieces and that of the piece of `C⁺`. -/
theorem drawn_plus {R B : Type} [CommRing R] (π : Points X.G.H R) (b : R) (f : B → R) [Zero B] (f0 : f 0 = 0)
    (hid kn : Sets X.G.H X.Γ.f → B) :
    drawn π b (some j) (fun U => f (if U = X.G.plus then hid U else kn U)) =
      drawn π b (some j) (fun U => f (if U = X.G.plus then 0 else kn U)) +
        f (hid X.G.plus) * if j ∈ X.G.plus.1 then 0 else π.phi b X.G.plus.1 (π.x j) := by
  have e (U) : f (if U = X.G.plus then hid U else kn U) * π.phi b U.1 (π.x j) =
      f (if U = X.G.plus then 0 else kn U) * π.phi b U.1 (π.x j) +
        if U = X.G.plus then f (hid X.G.plus) * π.phi b X.G.plus.1 (π.x j) else 0 := by
    by_cases c : U = X.G.plus <;> simp [c, f0]
  simp only [drawn, Points.point, e, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  by_cases c : j ∈ X.G.plus.1 <;> simp [c]
theorem own_toward (q : u.check X.t = some (k, a)) (w : u.Tests X.t c) :
    toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j c = (X.clean.own μ m st u j).b v c +
      X.G.cut c (∑ i, μ.blind (u.seen a).tag X.G.plus (position k) v c i * (X.clean.own μ m st u j).κ c i) +
      sealing (μ.mix X.C m.streams) u univ v j c := by
  have z : sealing (X.clean.bare μ m) u univ v j c = 0 := sum_eq_zero fun l _ => by simp [bare, Streams.mix, signed_zero]
  have e (i b) : drawn (X.G.ptsK c) b (some j) (fun U => (μ.mix X.C m.streams).blind (u.seen a).tag U (position k) v c i) =
      drawn (X.G.ptsK c) b (some j) (fun U => (X.clean.bare μ m).blind (u.seen a).tag U (position k) v c i) + _ :=
    drawn_plus (X.G.ptsK c) b (fun y : Fin 3 → X.G.H → X.G.Blinds => y (position k) v c i) rfl
      (μ.blind (u.seen a).tag) (m.streams.blind (u.seen a).tag)
  have e' : hand (X.clean.points m st j) (X.clean.bare μ m) = hand (X.points m st j) (μ.mix X.C m.streams) := rfl
  simp only [toward, own, if_pos w, q, Option.map_some, Option.getD_some, z, add_zero, blinded, e, e', ← map_add]
  congr 2
  simp only [add_mul, sum_add_distrib, mul_add, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- What a party computes reads only the wires and streams of the run. -/
theorem message_congr (h : X.Grown u) (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.req.attempts.length, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      m.streams.blind (u.seen a).tag = m'.streams.blind (u.seen a).tag)
    (p : m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict ∧ m.streams.cover = m'.streams.cover) :
    message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j = message X.A X.t (X.points m' st' j) (μ.mix X.C m'.streams) u j ∧
      ∀ v, toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j =
        toward X.A X.t (X.points m' st' j) (μ.mix X.C m'.streams) u v j := by
  have e : X.clean.own μ m st u j = X.clean.own μ m' st' u j := own_congr (X := X.clean) h s n p
  have ver (v) : toward X.A X.t (X.points m st j) (μ.mix X.C m.streams) u v j =
      toward X.A X.t (X.points m' st' j) (μ.mix X.C m'.streams) u v j := by
    funext c
    by_cases w : u.Tests X.t c
    · obtain ⟨k, a, q, -⟩ := id w
      rw [own_toward q w, own_toward q w, e]
      simp only [sealing, Streams.mix, p.2.1]
    · exact (if_neg w).trans (if_neg w).symm
  refine ⟨Prod.ext (funext₂ fun a x => ?_) (Prod.ext (by simp only [message, ver]) (funext₂ fun c n => ?_)), ver⟩
  · refine if_ctx_congr Iff.rfl (fun q => ?_) fun _ => rfl
    rw [← own_round q, ← own_round q, e]
    simp only [padding, Streams.mix, p.1]
  · refine if_congr Iff.rfl ?_ rfl
    rw [own_packet, own_packet, e]
    simp only [Streams.mix, p.2.2]
end ExactSeeds.SlotRuns.Proof.Setup
