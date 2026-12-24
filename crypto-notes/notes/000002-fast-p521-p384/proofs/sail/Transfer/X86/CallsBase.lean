import Transfer.X86.LinkSmall
import Transfer.X86.KeptSmall
import Transfer.X86.Landings
import Transfer.SmallX86
/-! # What the calls of all entries share -/
noncomputable section
namespace SailX86.Small
open NistP Isa Isa.Core Isa.X86 NistP.Small NistP.Small.X86 Compose Compose.X86
open Isa.Link (Choice Resolved)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
export NistP.Small (sysV)

/-! ## Statements (trusted) -/

/-- Sail with the features fs, and for calls of fastp_run_open384 with those of BMI, ADX and FMA -/
def sail (c : Choice) (base : W) (fs : List Need) (g : Small.Call) : Cpu := On (object.link c) base (if machine.labels.lookup "fastprun_open384" = some g.entry then [.bmi, .adx, .fma] else fs)
abbrev sym (c : Choice) (base : W) : Sym → W := places (object.link c) base
/-- The linker has filled the holes, and the code lies low. -/
def Fits (c : Choice) (base : W) : Prop := Resolved machine (object.link c) masked base ∧ base.toNat < 2 ^ 47
/-- As Carried, for contracts that relate results to inputs -/
def Related (E : Cpu) (sym : Sym → W) (p : Program) (g : Small.Call) : Prop := let n := p.data.length; ∀ (K : Contract → Prop) P R,
  (∀ env, Loaded env p → ∃ c, ValidR env p c P R ∧ g.opens sysV n c ∧ g.returns sysV n c ∧ K c) → ∃ c, ValidROn E sym p c P R ∧ g.opens sysV n c ∧ g.returns sysV n c ∧ K c

/-! ## Proofs -/

theorem related {env E p F} (t : Carry env E p F) (L : Loaded env p) (r : NistP.Small.Run) : let g := call p F r; Related (E g) env.sym p g := fun _ _ _ h =>
  let ⟨c, v, o, x, k⟩ := h _ L; ⟨c, (t _ _ _ fun _ l => let ⟨_, v, o, x, _⟩ := h _ l; .validR o x v).validR o x v, o, x, k⟩

theorem marked {c base} (n : Fits c base) : Marked machine (object.link c) := checked.marked n.1

/-- The entries begin with endbr64. -/
theorem lands (c : Choice) : ∀ l ∈ machine.labels, l.1.startsWith "fastprun_" → Lands (object.link c) l.2 := fun l m s =>
  checked.lands fits (show landsOk cut object object.pieces.length c l.2 = true by simpa only [s, Bool.not_true, Bool.false_or] using List.all_eq_true.1 (anyLink.all open_entries c) l m)
def entryOk (k : Nat) (fs : List Need) (name : String) : Bool := sets.contains k && within k fs masks && (machine.labels.lookup ("fastprun_" ++ name)).any k.testBit
theorem one {k fs name c base} {g : Small.Call} (h : entryOk k fs name = true) (n : Fits c base) (e : g.entry = (machine.labels.lookup ("fastprun_" ++ name)).getD 0) (ov P)
    (B : ∀ env, Loaded env machine → Back env machine sysV g ov P fun _ _ => True) : Compose.Link (envOf machine (sym c base)) (On (object.link c) base fs) machine sysV g ov P := by
  simp only [entryOk, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨h, a, x, y⟩ := h
  have L := inj (checked.linked n.1)
  have Z : Placed machine (sym c base) (Away (object.link c) base) := ⟨L, fun i hi => by have := near checked n.1 n.2 i hi; unfold sym; have := n.2; omega, by have := checked.len; omega,
    fun a w => ⟨by have := w.1; omega, fun i hi e => by have := near checked n.1 n.2 i hi; have := w.2; rw [e, sym] at this; omega⟩⟩
  exact link L (Nat.le_refl _) (G := fun _ => True) (fun _ _ e => .inr ⟨e, trivial⟩) ((takes' checked n.1 h.2).mono fun _ _ _ g => g.2) fun _ _ _ _ => stays_reached Z (kept.closed fits checked.len (List.contains_iff_mem.1 h.1)) (by rw [e, x]; exact y) B
theorem opened : entryOk from_open384 [.bmi, .adx, .fma] "open384" = true := by decide +kernel
theorem links {k fs c base} {F : Field} (h : entryOk k fs F.name = true) (d : machine.labels.lookup "fastprun_open384" ≠ some ((machine.labels.lookup ("fastprun_" ++ F.name)).getD 0)) (n : Fits c base) :
    Loaded (envOf machine (sym c base)) machine ∧ Carry (envOf machine (sym c base)) (sail c base fs) machine F := ⟨envOf_loaded (inj (checked.linked n.1)), fun r ov P B => by
  unfold sail
  by_cases o : (!r.secret && r.opens) = true
  · have e : (call machine F r).entry = (machine.labels.lookup ("fastprun_" ++ "open384")).getD 0 := by simp only [call, o, if_true]; rfl
    rw [if_pos (by rw [e]; decide +kernel)]; exact one opened n e ov P B
  · have e : (call machine F r).entry = (machine.labels.lookup ("fastprun_" ++ F.name)).getD 0 := by simp only [call, o]; rfl
    rw [if_neg (e ▸ d)]; exact one h n e ov P B⟩

end SailX86.Small
