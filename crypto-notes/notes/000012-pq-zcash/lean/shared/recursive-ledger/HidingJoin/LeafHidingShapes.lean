import TowerZeroKnowledge.BuiltShapes
import TowerProofs.TowerLeafRank
/-! Every leaf that passes the admission test meets the shape hypotheses of the hiding theorems (nlZ, nlCmp, nlP, nlC, nlT, nlK, nlR), at the verifier N0, P0 of its soundness theorem: any margin, any xq. -/
open Classical
namespace TowerProofs.SliceQuantum.Lf
open ReferenceVerifier NL GeneratorTree CellTableRel
theorem hz {s : ReferenceVerifier.NL} (h : s.Sh) : hzOK s.cb s.NI s.ZN s.HH s.CLB s.t := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c, d, ⟨e1, e2⟩, -⟩ := h.num
  have r : s.RD.sum = 17 := by rw [ReferenceVerifier.NL.RD, if_neg (by omega)]; rfl
  have p : 2 ^ s.cb - 1 = s.cb := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a3 with e | e <;> rw [e] <;> rfl
  refine ⟨by unfold ReferenceVerifier.NL.ZN; split <;> omega, ?_, by omega, a3, b2, b3⟩
  rw [← c, ReferenceVerifier.NL.kd, r, p, np]; omega
variable {l : Lf} (h : l.Ok)
/-- the shape hypotheses with the mask set mk -/
def Hid (j2 : ℕ) (mk : ℕ → ℕ → Prop) : Prop := let s := l.nl; Shp (cA l.κ) (cS l.κ) s.cb s.NI s.ZN s.HH s.CLB (s.G l.pm) l.o s.t s.nb s.r1 (Nat.find h.sh.cert) s.gq s.mx j2 mk
theorem hid {j2} (j : j2 ≤ 24) : Hid h j2 (mkMin j2 (np l.nl.cb l.nl.NI) l.nl.ZN l.nl.t (8 * l.nl.CX)) ∧ Hid h j2 (mkAll l.nl.ZN (8 * l.nl.CX)) := by
  obtain ⟨⟨g1, g2, g3⟩, g4⟩ := h.glue; have n := h.sh.num
  have gc := G_col (pm := l.pm) fun q a x b => ⟨((g3 q a).2.2.2.2 x b).2.1, g4 q a x b, ((g3 q a).2.2.2.2 x b).2.2.1⟩
  refine shp ⟨Nat.find_spec h.sh.cert, by omega, hz h.sh⟩ j ⟨le_rfl, show _ < 10 * (63 + 1) by omega⟩ mx8 ?_
  rintro c (⟨j, sl, I, v⟩ | u)
  · obtain ⟨x, m, rfl⟩ := List.mem_map.1 v; have := (gc _ _ _ x m).2; omega
  · unfold o at u; omega
/-- the verifier of the hiding theorems is the verifier of the soundness theorem -/
theorem hid_eq {j2 mk} (s : Hid h j2 mk) (dU d0) : Shp.P dK (fun m i => KeccakPrograms.lo (m.getD i 0)) dF dU d0 s = @P0 l.κ l.nl dU d0 h.sh ∧
    nlQ (cA l.κ) l.nl.cb l.nl.NI l.nl.ZN l.nl.HH l.nl.CLB l.inst (l.nl.G l.pm) l.o l.nl.xq l.nl.mx = N0 l.κ l.nl l.pm l.inst := ⟨rfl, rfl⟩
/-- the codec hypothesis hd of these theorems: a field element is sent as its two lanes -/
theorem enc_ok (m : List Q) : dK (m.flatMap fun x => [KeccakPrograms.e (KeccakPrograms.lo x), KeccakPrograms.e (KeccakPrograms.hi x)]) = (m.getD · 0) := funext fun i => by
  induction m generalizing i with
  | nil => simp [dK]
  | cons x m ih =>
    cases i; swap; exact ih _
    show KeccakPrograms.e _ + _ * KeccakPrograms.e _ = x
    rw [sh64, KeccakPrograms.e, SlotProgramsModel.q2_add]; exact (congrArg₂ _ BitVec.xor_zero BitVec.zero_xor).trans (SlotProgramsModel.q2_eta x)
#print axioms hid
#print axioms hid_eq
end TowerProofs.SliceQuantum.Lf
