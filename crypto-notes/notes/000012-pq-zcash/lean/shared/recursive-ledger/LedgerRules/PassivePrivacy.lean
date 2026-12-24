import LedgerRules.PassiveStaticPart
import LedgerRules.TwinPassiveClass
import LedgerRules.TallyVerdict
/-! The recursive design on passive runs (reveals, jobs, presses, refusals, re-proofs, forks, unseen merges): PrivOn and Count under its own leak,
    and under L0, the allowed leakage, with the anchor's block on its class. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits PaymentKeys LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
/-- the public dials of the design, as its leak reads them -/
def dialOf (P : Par) (two : Bool) (R : Nat) : CoreLeakView.Dial :=
  { E := P.E, C := P.C, K := R, room := P.room, len := 2 ^ P.dH, MAX := P.MAX.toNat, maxN := P.maxN, lag := P.lag, L := P.L,
    win := P.win.toNat, two, own := P.own, pend := P.pend, one := P.one }
/-- the declared life is at least the floor of the parameters, 2^24 blocks -/
class Lives (P : Par) (two : Bool) (R : Nat) : Prop where life : 2 ^ 24 ≤ life (design P two R Term symOps)
variable {P : Par} {two : Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63)
  (hp : P.pend = false) (R : Nat) (mde : Mode)
include hP hv in
theorem dial_ok : DialOk (dialOf P two R) P := ⟨hP, ⟨rfl, rfl, hv⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, P.MAX.toNat_lt⟩
variable [lv' : Lives P two R]
include hl hw in
theorem dial_all (lt) (t : StrictTotal lt) : Dials (dialOf P two R) lt P two R := by
  constructor <;> first | assumption | exact lv'.life | repeat' constructor
include hP hv hl hw hp
theorem twins_K : Twins P two R (dialOf P two R) mde (inPas (dialOf P two R)) :=
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R
  have v : ∀ {accts roles}, LV (dialOf P two R) P two R accts roles := fun lt ms u m v e o => lv d hp dl lt _ _ ms u m v e o
  have c : ∀ {x}, inPas (dialOf P two R) x = true → pasv x = true ∧ noTwin (CoreLeakView.run (dialOf P two R) x) = true := fun h => by
    simp only [inPas, Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.2⟩
  ⟨fun _ h => ⟨(inPas_cls h).1, (inPas_cls h).2, (c h).1⟩,
   fun _ _ p r g a => let ⟨t, b⟩ := twin_eq hP hv hl v p g r a; ⟨t.1, b, t.2.2.2.1, fun j e h => (t.2.2.2.2 j e h).2⟩,
   fun _ _ p g => twin_ex hP hv hl v p g (pkO_K (by rw [hv]; rfl)),
   fun _ _ p g => by
    simp only [Play.good, Bool.and_eq_true] at g
    exact (tally_gives_verdict d (dl _ p.ord) (.inl hp) p.ok (by simpa only [pasv, Play.x, List.all_reverse] using (c g.2).1) g.1.1.1 (c g.2).2).fol⟩
theorem passive_K (dc) : let g := dialOf P two R
    let Law B L := (PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L) ∧ Whole (design P two R) mde B L
    Law (inPas g) (leakK g) ∧ Law (fun x => inPas g x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => inPas g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  (twins_K hP hv hl hw hp R mde).three (dial_ok hP hv R) ⟨rfl, rfl, fun _ => rfl⟩ dc
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.passive_K
