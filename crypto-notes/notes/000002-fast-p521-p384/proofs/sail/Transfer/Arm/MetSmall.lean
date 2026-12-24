import Transfer.Arm.LinkSmall
import Transfer.Arm.Witness
import Transfer.Arm.Stock
import Transfer.Small
import NistP.Small.Check.A64Whole
/-! # The premises of Calls* can hold, with and without signing -/
noncomputable section
namespace SailArm.Code.Small
open Sail Armv9 Armv9.Functions Register NistP Isa Isa.Core NistP.Small NistP.Small.A64 Compose Compose.Arm
open Isa.A64 (xLoc spLoc nLoc zLoc cLoc vLoc ditLoc)
set_option maxRecDepth 1000000

/-! ## Statements (trusted) -/

abbrev image : Isa.Image := object.link linked
abbrev sym (ws : ℕ → W) : Sym → W := plan.placed (places image 0) ws
/-- The premises of Signed, behind blr: with a, on a core that signs and checks branch targets; without, those of Unsigned too -/
def Premises (a : Bool) (ws : ℕ → W) (s : State) (may : May) : Prop := Out machine (sym ws) (s.reg (xLoc 30)) ∧ ∃ T σ r, Away image 0 r ∧ Rel₀ T { s with reg := put s.reg (xLoc 30) r } σ ∧ (get σ PSTATE).BTYPE = 2#2 ∧
  get σ BTypeNext = 2#2 ∧ Ready T image 0 [.dit, .sb, .sve2] s.mem may σ ∧ Gives T σ r (s.reg spLoc) (s.reg (xLoc 30)) ∧ (∀ z ∈ plan.sites, Gives T σ (places image 0 (.code z.back)) (s.reg spLoc - .ofNat 64 plan.depth) (ws z.back)) ∧
  if a then checks T σ ∧ ¬ Need.noPac.holds T σ else Need.noPac.holds T σ ∧ r = s.reg (xLoc 30) ∧ sym ws = places image 0
/-- In the link of images.py, without signing and with it -/
def Meets (p : Program) (d : W) (g : Small.Call) : Prop := ∀ a c, g.opens (aapcs d) p.data.length c → g.returns (aapcs d) p.data.length c →
  ∃ ws β v, Inj machine (sym ws) ∧ Layout (bare (sym ws)) p c β ∧ ∀ x : List W, x.getD g.nArg 0 = v → (x.getD g.atControl 0).toNat < 2 ^ 16 →
    ∃ s, c.Pre (bare (sym ws)) p β x s ∧ Premises a ws s (Compose.bytes (Event.Safe β (c.all p)))
def sample (D : Dump) : List NistP.Small.Run := (List.range 19).map D.run ++ [digestRun D 0, digestRun D D.form.size, wipeRun D] ++ ((D.pieces 0).take 1).map (writerRun D ·.1)

/-! ## Proofs -/

def made (a : Bool) (x sp : W) : W := if a then signedAt x sp else x
theorem made_low : (made a x sp).toNat % 2 ^ 25 = x.toNat % 2 ^ 25 := by cases a; rfl; exact signed_low _ _
def words (a : Bool) (sp : W) (i : ℕ) : W := made a (places image 0 (.code i)) (sp - .ofNat 64 plan.depth)
theorem near (hi : i < machine.code.length) : (places image 0 (.code i)).toNat < 2 ^ 25 := by
  have := (checked.room placed hi).1; have := (checked.short linked).1.1
  show (0 + BitVec.ofNat 64 (object.labels.getD i 0) : W).toNat < _
  rw [show (0 : W) = 0#64 from rfl, BitVec.zero_add, BitVec.toNat_ofNat]; omega
theorem away : Away image 0 (2 ^ 20) := away_of (checked.short linked).1.1 (by decide) (by decide)
theorem seated : Inj machine (sym (words a sp)) ∧ Out machine (sym (words a sp)) (made a (2 ^ 20) sp) :=
  apart_low (inj (checked.linked placed)) (fun _ => near) (fun _ => made_low) (checked.out placed away) (by decide) made_low
theorem backs : ∀ z ∈ plan.sites, z.back < machine.code.length := by decide +kernel
theorem ready (a) : Admits (fun s may => s.reg (xLoc 30) = made a (2 ^ 20) (s.reg spLoc) → Premises a (words a (s.reg spLoc)) s may) (2 ^ 20) (fun a => image.bytes.getD a.toNat 0) flags := fun s _ lo M bits e => by
  obtain ⟨σ, R, N, B⟩ := witness' true a { s with reg := put s.reg (xLoc 30) (2 ^ 20) } fun l h => by
    dsimp only; rw [show put s.reg (xLoc 30) _ l = s.reg l from if_neg ((by decide : ∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], l ≠ xLoc 30) l h)]; exact bits (l, 2) (List.mem_map_of_mem (f := (·, 2)) h)
  let ρ := set (set σ PSTATE { get σ PSTATE with BTYPE := 2#2 }) BTypeNext 2#2
  have S : Same twoBlocks σ ρ := (same_set_PSTATE (p := { get σ PSTATE with BTYPE := 2#2 }) rfl).set (r := BTypeNext) (by decide +kernel)
  have mem : ρ.mem = σ.mem := by simp only [ρ, mem_set]
  have G {x : W} (h : x.toNat < 2 ^ 25) sp : Gives twoBlocks ρ x sp (made a x sp) := by
    cases a; exact .inl ⟨Need.of_same S (by simp [N]), rfl⟩; exact .inr ((signs_at B h _).same S)
  refine ⟨e ▸ seated.2, twoBlocks, ρ, _, away,
    ⟨(R.ok.set_PSTATE (p := { get σ PSTATE with BTYPE := 2#2 }) rfl rfl rfl rfl rfl).set (r := BTypeNext) (by decide +kernel), (R.regs.set_PSTATE (p := { get σ PSTATE with BTYPE := 2#2 }) rfl rfl rfl rfl rfl).set (r := BTypeNext) (by decide +kernel), fun va c => mem ▸ R.mem va c, by simp only [ρ, sail_simp, R.pc]⟩,
    by simp only [ρ, sail_simp], by simp only [ρ, sail_simp], two_blocks (checked.short linked).1.1 lo M fun f h => Need.of_same S (by revert f; simp [N]), e ▸ G (by decide) _, fun z hz => G (near (backs z hz)) _, ?_⟩
  cases a
  · exact ⟨Need.of_same S (by simp [N]), e.symm, funext fun | .code _ => ite_self _ | .data _ => rfl⟩
  · exact ⟨⟨rfl, by rw [(B.same S).feat]; rfl⟩, fun h => by simpa [N] using Need.of_same ⟨fun r h => (S.regs r h).symm, S.pstate.symm, fun a h => (S.tables a h).symm⟩ h⟩
theorem met {p : Program} {d g} (e : plan.sites.all (·.back != g.entry) = true) (h : callOk p (aapcs d) spots (2 ^ 20) flags g = true) : Meets p d g := fun a c o r => by
  obtain ⟨β, L, i, ex, m⟩ := call_met (Away := fun _ => True) (sym := places image 0) (ready a) h (spotted (by decide +kernel)) c o r
  refine ⟨words a (addr β p.data.length g.stack), β, made a (2 ^ 20) (addr β p.data.length g.stack), seated.1, ⟨L.1, L.2, L.3, L.4⟩, fun x hx k => ?_⟩
  obtain ⟨s, P, R, -⟩ := m x trivial k
  have x30 := P.3 (.reg (xLoc 30), .inp g.nArg) (by rw [(opened o).2.2.2]; simp [Call.pre, Call.back, aapcs])
  have sp : s.reg spLoc = addr β p.data.length g.stack := P.3 (.reg spLoc, .ptr p.data.length (.ofNat 64 g.stack)) (by rw [(opened o).2.2.2]; exact .head _)
  refine ⟨s, ⟨P.1.trans (if_neg ?_).symm, P.2, fun y hy => ?_⟩, sp ▸ R (by rw [sp, ← hx]; exact x30)⟩
  · rw [(opened o).1]; simpa using e
  · have k := P.3 y hy; have q := pre_plain y ((opened o).2.2.2 ▸ hy)
    obtain ⟨_ | _, v⟩ := y <;> cases v <;> first | exact k | cases q

end SailArm.Code.Small
