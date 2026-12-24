import RobustTables.Witness.Names.Plan

/-! # Values at a position whose bodies open beside the cheaters -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Release
open MoulinCores (Chal Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {ε : ℝ}
namespace Bodies
/-- The pads of all signers cancel. -/
theorem sum_padded (W : Desk X.R) (V : Vault p) (v : View p) (chals : List Chal) :
    ∑ j ∈ v.list.signers, padded C C' key g W V v chals j = ∑ j ∈ v.list.signers, terms C' W (values key V) (g.secrets v.list) v chals j := by
  simp only [padded, sum_add_distrib]
  rw [add_eq_left]
  exact SeedEngine.Proof.Pad.sum_signed v.list.signers (Sym2.lift ⟨fun j l => g.pairPads C j v l, fun j l => (Dispute.pairPads_swap v j l).symm⟩)
/-- Decoding is additive. -/
theorem decode_add (S : Finset p.Party) (y y' : p.Party → Vec 5 Fq) :
    Clerk.decode (R := X.R) ∅ S (fun j => y j + y' j) = Clerk.decode (R := X.R) ∅ S y + Clerk.decode (R := X.R) ∅ S y' := by
  funext i
  simp only [Clerk.decode, Pi.add_apply, mul_add, sum_add_distrib]
/-- The end of a list reads the items of the list and the shifts that were drawn. -/
theorem shifted_kept {H l e} {V V' : Vault p} (h : Kept l V V') {i x y r} (pk : Picked H key V l i x y r) : shifted C key t H V' l e x y r = shifted C key t H V l e x y r := by
  rw [shifted, shifted, (h.2.1 x (List.mem_of_getElem? pk.1)).1]

variable {u : Here C key t} {toss : Toss} {D : List Fp} {m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags} {w : X.Walk}
variable (C C' key g t u toss D m w) in
/-- The premises at a position that opens beside the cheaters. -/
structure Near : Prop extends At C C' key g _ u toss D m w where
  straight : Straight C C' key g t w u
  twist : ∀ j ∈ w.view.list.signers ∩ C, ∃ m', m j = twisted t w.view.list.signers j m' ∧ Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j m'
namespace Near
variable (a : Near C C' key g t u toss D m w)
include a
/-- The chain of each signer is true. -/
theorem chainAll {j} (hj : j ∈ w.view.list.signers) : w.chain j = chainAt C' g u.2.2.1.desk w.view w.height j := by
  have := a.straight.chained j (by rwa [sdiff_empty]); rwa [if_neg (by have := a.lt; omega)] at this
/-- The same, as the chain at the position. -/
theorem chainAll' {j} (hj : j ∈ w.view.list.signers) :
    w.chain j = (u.2.2.1.desk.setting []).chain C' w.view (g.secrets w.view.list) (.ofNat 16 w.height) j := (a.chainAll hj).trans (chainAt_eq _ _ a.toAt.small _)
/-- The open elements of each signer are true. -/
theorem opensAll {j} (hj : j ∈ w.view.list.signers) : w.opens j = below w.height (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j) := by
  by_cases c : j ∈ C
  exacts [a.straight.opens j (mem_inter.2 ⟨hj, c⟩), a.walk.opens j (mem_sdiff.2 ⟨hj, c⟩)]
/-- Each message is that of honest code, but for the twist of a cheater. -/
theorem sends {j} (hj : j ∈ w.view.list.signers) : let i : Fin 16 := .ofNat 16 w.height
    let b : (p.Party → X.R.K) × Vec 5 Fq := g.stream (.body w.view i j (w.chain j))
    (∀ l ∈ w.view.list.signers, (m j).1.1.2.2.2 i l = (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j).2.2.2.2 i l + b.1 l + if j ∈ C then t.seed else 0) ∧
    (m j).1.2 i = (u.2.2.1.desk.setting w.chals).response C' w.view (values key u.2.2.2) i j +
      (g.stream (.lock w.view i j (seedOf C' g u.2.2.1.desk w.view i j true)) : Vec 5 Fq) + b.2 + (if j ∈ C then t.point w.view.list.signers j else 0) ∧
    ∀ c, (m j).2.2 i c = g.tag w.view i j (.seed c (seedOf C' g u.2.2.1.desk w.view i j c)) := by
  intro i b
  simp only [b, i, padded_body paddedStep _ _ a.walk.length a.toAt.released]
  rw [a.chainAll' hj]
  by_cases c : j ∈ C
  · obtain ⟨m', e, s⟩ := a.twist j (mem_inter.2 ⟨hj, c⟩)
    obtain ⟨h1, h2, h3⟩ := s.body _ a.toAt.released
    rw [e, if_pos c, if_pos c]
    exact ⟨fun l hl => congrArg (· + t.seed) (h1 l hl), congrArg (· + _) h2, h3⟩
  · rw [if_neg c, if_neg c, add_zero]
    simp only [add_zero]
    exact (a.stepped j (mem_sdiff.2 ⟨hj, c⟩)).body _ a.toAt.released
/-- The terms in a body, with the twist for a cheater. -/
theorem inner_eq {j} (hj : j ∈ w.view.list.signers) : Release.inner g m w j = (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j).2.2.2.2 (.ofNat 16 w.height) +
    fun l => if l ∈ w.view.list.signers ∧ j ∈ C then t.seed else 0 := by
  funext l
  rw [Release.inner, Pi.add_apply]
  split
  · next hl => rw [(a.sends hj).1 l hl]; simp only [hl, true_and]; abel
  · next hl =>
    rw [if_neg fun h => hl h.1, add_zero, padded_body paddedStep _ _ a.walk.length a.toAt.released]
    exact (if_neg fun h => hl h.2).symm
/-- The open elements after the bodies have opened. -/
theorem opens_succ {j} (hj : j ∈ w.view.list.signers) : (opened g m w).opens j = below (w.height + 1) (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j) +
    (0, 0, 0, 0, Pi.single (.ofNat 16 w.height) fun l => if l ∈ w.view.list.signers ∧ j ∈ C then t.seed else 0) := by
  show w.opens j + _ = _
  rw [below_succ _ a.toAt.small, ← a.opensAll hj, a.inner_eq hj, add_assoc, Pi.single_add]
  simp only [Prod.mk_add_mk, add_zero]
/-- Each sum is the seed for the true bit, with the twist of each cheater among the signers. -/
theorem total_eq (fine : X.Fine C C' ε) {l} (hl : l ∈ w.view.list.signers) : total g m w l =
    seedOf C' g u.2.2.1.desk w.view (.ofNat 16 w.height) l (decide (PassesAt u.2.2.2 w.view w.height)) + ∑ j ∈ w.view.list.signers, if j ∈ C then t.seed else 0 := by
  have s := (termSums p X ε C' key u.2.2.1.desk u.2.2.2 g w.view w.chals fine.ok fine.card a.walk.form.card a.walk.within).2.2.2.2 _ a.toAt.released l hl
  rw [a.toAt.val, ← sum_padded (C := C)] at s
  rw [← s, total, sum_congr rfl fun j hj => congrFun (a.inner_eq hj) l]
  simp only [Pi.add_apply, sum_add_distrib, hl, true_and, Prod.snd_sum, Finset.sum_apply]
end Near
end Bodies

end RobustTables.Witness.Names
