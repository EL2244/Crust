import NistP.Small.Extra.Counts
import NistP.Small.Across.Main
/-! # fastp_decompress over the machine of the model -/
namespace NistP.Small.Extra
open Isa NistP.Edge Text Across
theorem turning_with {P : Program} {symbol F lays} : turning (P.with symbol F) lays = (turning P lays).with symbol F := by simp only [turning, Program.with, List.append_assoc]

variable [Routines] [Paces] {env : Isa.Core.Env} {p : Isa.Core.Program} {As entry stack call} {C : Curve} {D : Dump} {R} {X : Format C.p} {free symbol rest P control place Y lays}

/-- As DecompressesAll, from memories that hold no pointer to a function that only the stand-in names -/
def DecompressesFrom (C : Curve) (P : Program) (Y : Outside) (more : ℕ) (lays : List Lay) : Prop :=
  ∀ m c e w o i xc xe (cs : List Bytes), Clean own m → cs.length < 2 ^ 56 → (∀ x ∈ cs, x.length = C.bytes + 1) → xe.length = more → Laid lays xc xe → Scene P m c e w o i xc xe (2 * C.bytes * cs.length) cs.flatten →
    Edge.Call P Y "fastp_decompress" [.ptr c, .ptr e, .ptr w, .ptr o, .ptr i, .int cs.length] m (Whole C m w o cs)
def standing (D : Dump) (symbol : String) (P : Program) : Bool :=
  let runs := liftRuns.map fun i => (i, D.runOf i)
  fine runs && unnamed P symbol runs && P.funcs.all (avoids own ·.2.body)

/-- STATUS: what holds with the stand-in holds without it, if the calls of symbol are runs of a machine that is proved. -/
theorem crossed (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol (rest.toList.map .int) control place Y) (r : standing D symbol P = true) (r4 : ∀ i ∈ liftRuns, i ∈ reach D)
    (s : ∀ Z f J, Obeying liftRuns Z C D R X f J control → DecompressesAll C (P.with symbol (liftStand D free rest)) Z extraWords lays) : DecompressesFrom C P Y extraWords lays := by
  obtain ⟨f, J, c, l, d⟩ := foreign_does M h
  simp only [standing, Bool.and_eq_true] at r
  obtain ⟨⟨r1, r2⟩, r3⟩ := r
  have rs : ∀ e ∈ liftRuns.map fun i => (i, D.runOf i), e.1 ∈ reach D ∧ e.2 = D.runOf e.1 := List.forall_mem_map.2 fun i hi => ⟨r4 i hi, rfl⟩
  have new : P.funcs.lookup symbol = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  obtain ⟨o, lv⟩ := strict_yields (control := control) (fun i hi x => (c i hi x).2) l
  intro m pc pe w po pi xc xe cs cl a1 a2 a3 a4 S
  obtain ⟨v, m', ran, q⟩ := s _ f J ⟨fun i hi => ⟨⟨o i (r4 i hi), c i (r4 i hi)⟩, lv.1 i (r4 i hi)⟩, lv.2⟩ m pc pe w po pi xc xe cs a1 a2 a3 a4 ⟨S.1, S.2, S.3, S.4, S.5, S.6, S.7⟩
  refine ⟨v, m', replace_named new r3 (fun x m v m' k e => ?_) (fun _ _ _ _ e => (strict_named e).own) (by decide +kernel) (by simp [plain_ptr, plain_int]) cl ran, q⟩
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does (free := free) (rest := rest) (control := control) r1 r2 rs (fun i hi y => (c i hi y).2) l (by rw [liftStand] at e; exact e)
  exact ⟨d _ (by simp [liftRuns]) rs _ _ _ _ _ _ _ _ _ q, q.clean k⟩

end NistP.Small.Extra
