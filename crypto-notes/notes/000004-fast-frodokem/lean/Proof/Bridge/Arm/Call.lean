import Proof.Arm.Logged
import Proof.Bridge.Arm.Fits
import Proof.Bridge.Arm.Sim
import Proof.Bridge.Transfer
import Proof.Model.Arm.Call

/-! # From calls in the working model to calls in the shared model, on aarch64 -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

/-- The state of the working model for a state of the shared model, with no events. -/
def start (t : State) : ArmState :=
  ⟨t.rip, fun r => t.reg (if r = 31 then A64.spLoc else A64.xLoc r.toNat),
    fun r => t.reg (Loc.v r.toNat 1) ++ t.reg (Loc.v r.toNat 0),
    t.reg A64.zLoc != 0, t.mem, []⟩

theorem rel_start (t : State) : Rel (start t) t := by
  refine ⟨fun _ => rfl, fun r l h => BitVec.eq_of_getLsbD_eq fun k hk => ?_, rfl, rfl⟩
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  all_goals
    simp only [start, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    split <;> first | omega | exact congrArg (BitVec.getLsbD _) (by omega)

theorem loaded_iff {s t} (r : Rel s t) {a : W} {l : List Byte} :
    holds_code s a l ↔ t.mem.bytes a l.length = l := by
  rw [← r.mem]
  rfl

theorem step_of_read {l n i μ s t} (u : Loc → W) (h : arch.read l = some (n, i))
    (hμ : Instr.effect i = some μ) (r : Rel s t ∧ s.PC = t.rip) (hl : t.mem.bytes t.rip l.length = l)
    (al : t.rip.toNat % arch.c.align = 0) :
    ((t.reg A64.spLoc).toNat % 16 ≠ 0 ∧ ∀ s', arm s s') ∨
    ∃ t' e, μ.step (fun _ => 0) (t.rip + BitVec.ofNat 64 n) u t = some (t', e) ∧
      ∃ s', arm s s' ∧ (Rel s' t' ∧ s'.PC = t'.rip) ∧
        s'.events = told μ (t.rip + BitVec.ofNat 64 n - 4) e t'.rip ++ s.events := by
  obtain ⟨rfl, a, b, c, d, _, rfl, -, hc⟩ := read_sound h
  obtain ⟨x, hx, μ', e, g⟩ := shared_sound hc
  cases e.symm.trans hμ
  have hb : aligned_holds_code s t.rip (bytes_of_words [d ++ c ++ b ++ a]) := by
    refine ⟨al, (loaded_iff r.1).2 ?_⟩
    have : bytes_of_words [d ++ c ++ b ++ a] = [a, b, c, d] := by
      have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
      simp only [bytes_of_words, le_bytes, List.range, List.range.loop, List.map, List.append_nil,
        List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow, ← BitVec.toNat_inj, BitVec.toNat_append, BitVec.toNat_ofNat]
      rw [← Nat.shiftLeft_add_eq_or_of_lt c.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
        ← Nat.shiftLeft_add_eq_or_of_lt a.isLt]
      simp only [Nat.shiftLeft_eq]
      omega
    rw [this]
    exact bytes_take hl 4
  have st := arm_iff_of_holds_code (i := 0) (by simp) hb (r.2.trans (BitVec.add_zero _).symm) hx
  exact (g ({ s with PC := (t.rip + BitVec.ofNat 64 4) }) t u
    ⟨r.1.gpr, r.1.vec, r.1.z, r.1.mem⟩).imp
      (fun w => ⟨fun e => w.1 ((congrArg (·.toNat % 16) (r.1.gpr 31)).trans e), fun s' => (st s').2 (w.2 s')⟩)
    fun ⟨t', e, q, s', x, r', ip, ev⟩ => ⟨t', e, q, s', (st s').2 x, ⟨r', ip⟩, ev⟩

theorem tied : Tied arch (· - 4) arm Model.Arm.at_ret (·.events) fun s t => Rel s t ∧ s.PC = t.rip where
  grows _ _ h := (arm_logged h).imp_left (·.suffix)
  ret {s t l} r hl n := by
    have e := bytes_take hl 4
    rw [List.length_take, Nat.min_eq_left (show 4 ≤ l.length from n)] at e
    rw [Model.Arm.at_ret, loaded_iff r.1, r.2, List.prefix_iff_eq_take]
    exact ⟨fun h => h.symm.trans e, fun h => e.trans h.symm⟩
  long h := by
    obtain ⟨-, _, _, _, _, _, rfl, -⟩ := read_sound h
    exact Nat.le_add_left ..
  sim u h hμ r hl al := (step_of_read u h hμ r hl al).imp_left (·.2)

theorem arguments {t : State} {args : List W} (hn : args.length ≤ 8)
    (h : (List.range args.length).map (fun i => t.reg (A64.argReg i)) = args) :
    passes_args args (start t) := by
  refine (List.map_congr_left fun i hi => ?_).trans h
  have : ∀ i < 8, (if BitVec.ofNat 5 i = 31 then A64.spLoc else A64.xLoc (BitVec.ofNat 5 i).toNat) =
      A64.argReg i := by decide
  exact congrArg t.reg (this i (Nat.lt_of_lt_of_le (List.mem_range.1 hi) hn))

noncomputable def trace : List Byte → W → List trace_event → List Event := Bridge.trace arch (· - 4)

theorem call_of {mc : List Byte} {pc sp ra : W} {args : List W} {rd ws : List (W × Nat)}
    {pre post : Mem → Prop} {evs : List trace_event}
    (hf : fits mc) (hn : args.length ≤ 8)
    (hc : aligned 16 sp → Model.Arm.call mc pc sp ra args ws (fun s => pre s.memory)
      fun s => post s.memory)
    (hs : aligned 16 sp → Model.Arm.call mc pc sp ra args ws (fun s => s.events = [])
      fun s => s.events = evs ∧ trace_within evs rd ws)
    (ha : ∀ r ∈ ws, no_overlap (pc, mc.length) r) :
    call convention mc pc sp ra args ws pre fun s' es =>
      post s'.mem ∧ es = trace mc pc evs ∧ inbounds es rd ws := by
  intro t u hm hp hal hi hsp hl hargs hpre
  obtain ⟨k, hf⟩ := hf
  obtain ⟨-, At, a, C⟩ := closed_of_passes hf
  have al : aligned 16 sp := hal
  have b : aligned_holds_code (start t) pc mc :=
    ⟨hp, (loaded_iff (rel_start t)).2 hm⟩
  obtain ⟨n, t', es, s', _, run, r, ⟨⟨⟨p1, p3⟩, k1, k2, -⟩, -⟩, e, w, ib, ic, own, mem⟩ :=
    transfer fetches tied C hp (fun _ h => h.2.1.2)
      ⟨{ start t with PC := ra + 1 }, fun h => by have : ra + 1 = ra := h.1.1.1; bv_omega⟩ ha
      (returns_with_and (hc al _ ⟨b, hi, hsp, hl, arguments hn hargs, hpre⟩)
        (hs al _ ⟨b, hi, hsp, hl, arguments hn hargs, rfl⟩))
      u ⟨rel_start t, rfl⟩ a (by simpa using hi) hm
  cases e.trans (List.append_nil _)
  have gpr (i : BitVec 5) (h : 18 ≤ i.toNat) := (r.1.gpr i).symm.trans (k1 i h)
  have vec (i : BitVec 5) (h1 : 8 ≤ i.toNat) (h2 : i.toNat ≤ 15) :
      t'.reg (Loc.v i.toNat 0) = t.reg (Loc.v i.toNat 0) := by
    have := k2 i h1 h2
    rw [← r.1.vec i 0 (by decide), ← (rel_start t).vec i 0 (by decide)]
    simpa only [bits_at, BitVec.setWidth_eq] using this
  refine ⟨n, t', es, run, ic, r.2.symm.trans p1,
    ((gpr 31 (by decide)).trans hsp).trans (BitVec.add_zero _).symm,
    fun x h1 h2 => ?_, mem, r.1.mem ▸ p3, w.trace, ib⟩
  cases ho : arch.own x with
  | false => exact own x ho
  | true =>
    have lt : x < Loc.count := by
      simp only [arch, Arm.own, flag, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
      rcases ho with (h | rfl) | h
      · exact Nat.lt_of_le_of_lt h.2 (by decide)
      · decide
      · exact h.1.2
    have : ∀ x ∈ List.range Loc.count, ¬ arch.own x ∨ convention.scratch x ∨ ∃ i : BitVec 5,
        18 ≤ i.toNat ∧ x = (if i = 31 then A64.spLoc else A64.xLoc i.toNat : Nat) ∨
        8 ≤ i.toNat ∧ i.toNat ≤ 15 ∧ x = (Loc.v i.toNat 0 : Nat) := by decide +kernel
    obtain ⟨i, ⟨h, rfl⟩ | ⟨h3, h4, rfl⟩⟩ :=
      ((this x (List.mem_range.2 lt)).resolve_left (· ho)).resolve_left (by simp [h2])
    · exact gpr i h
    · exact vec i h3 h4

end FrodoAsm.Bridge.Arm
