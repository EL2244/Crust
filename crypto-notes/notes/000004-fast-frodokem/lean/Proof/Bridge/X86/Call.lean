import Proof.Bridge.Mem
import Proof.Bridge.Transfer
import Proof.Bridge.X86.Fits
import Proof.Bridge.X86.Sim
import Proof.Model.Call
import Proof.X86.Logged

/-! # From calls in the working model to calls in the shared model, on x86-64 -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core FrodoAsm.X86

/-- The vector registers. -/
def zmm (r : Loc → W) (j : BitVec 5) : BitVec 512 :=
  let v := fun l => r (Loc.v j.toNat l)
  v 7 ++ v 6 ++ v 5 ++ v 4 ++ v 3 ++ v 2 ++ v 1 ++ v 0

theorem zmm_lane (r : Loc → W) (j : BitVec 5) {l : Nat} (h : l < 8) :
    (zmm r j).extractLsb' (64 * l) 64 = r (Loc.v j.toNat l) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [zmm, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and] <;>
    (repeat' split) <;> first | omega | exact congrArg (BitVec.getLsbD _) (by omega)

theorem Rel.zmm {s t} (h : Rel s t) : s.vregs = zmm t.reg := by
  funext j
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have := congrArg (·.getLsbD (k % 64)) ((h.vec j (k / 64) (by omega)).trans (zmm_lane t.reg j (by omega)).symm)
  simpa only [BitVec.getLsbD_extractLsb', Nat.mod_lt k (show 0 < 64 by omega), decide_true, Bool.true_and,
    Nat.div_add_mod] using this

/-- The state of the working model for a state of the shared model, with no events. -/
def start (t : State) : X86State :=
  ⟨t.rip, fun r => t.reg r.toNat, zmm t.reg, fun r => t.reg (Loc.k r.toNat), t.reg Loc.zf != 0, t.mem, []⟩

theorem rel_start (t : State) : Rel (start t) t :=
  ⟨fun _ => rfl, fun r _ h => zmm_lane _ r h, fun _ => rfl, rfl, rfl⟩

theorem step_of_read {l n i μ s t} (u : Loc → W) (h : read l = some (n, i))
    (hμ : Instr.effect i = some μ) (r : Rel s t ∧ s.RIP = t.rip) (hl : t.mem.bytes t.rip l.length = l) :
    ∃ t' e, μ.step (fun _ => 0) (t.rip + BitVec.ofNat 64 n) u t = some (t', e) ∧
      ∃ s', x86 s s' ∧ (Rel s' t' ∧ s'.RIP = t'.rip) ∧
        s'.events = told μ (t.rip + BitVec.ofNat 64 n) e t'.rip ++ s.events := by
  obtain ⟨h1, -, -, j, d, ht⟩ := read_sound h
  obtain ⟨μ', e, g⟩ := sim ht d.admitted
  cases e.symm.trans hμ
  have hb : holds_code s t.rip (l.take n) := by
    show load_list _ _ s.memory = _
    rw [load_list_range, r.1.mem]
    exact bytes_take hl n
  obtain ⟨t', e, st, s', x, r', ip, ev⟩ := g ({ s with RIP := (t.rip + BitVec.ofNat 64 n) }) t u
    ⟨r.1.gpr, r.1.vec, r.1.k, r.1.zf, r.1.mem⟩
  refine ⟨t', e, st, s', ?_, ⟨r', ip⟩, ev⟩
  refine (x86_iff_of_holds_code (o := 0) hb (Nat.zero_le _) (by rw [List.drop_zero, List.take_length])
    (r.2.trans (BitVec.add_zero _).symm) d s').2 ?_
  rwa [Nat.zero_add, h1]

theorem tied : Tied arch id x86 Model.X86.at_ret (·.events) fun s t => Rel s t ∧ s.RIP = t.rip where
  grows _ _ h := .inl (x86_grows h)
  ret {s t l} r hl n := by
    obtain _ | ⟨b, l⟩ := l
    · cases n
    have : t.mem t.rip = b :=
      (congrArg t.mem (BitVec.add_zero _).symm).trans (bytes_eq_iff.1 hl 0 (by simp))
    simp only [Model.X86.at_ret, r.1.mem, r.2, this, arch, List.cons_prefix_cons, List.nil_prefix, and_true]
    exact eq_comm
  long {l n i} h := by
    obtain _ | _ := l
    · cases (show read [] = none from rfl).symm.trans h
    · exact Nat.le_add_left ..
  sim u h hμ r hl _ := .inr (step_of_read u h hμ r hl)

theorem arguments {t : State} {args : List W} (h6 : args.length ≤ 6)
    (h : (List.range args.length).map (fun i => t.reg (argReg i)) = args) :
    passes_args args (start t) := by
  refine Eq.trans ?_ h
  generalize args.length = k at h6
  match k, h6 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

noncomputable def trace : List Byte → W → List trace_event → List Event := Bridge.trace arch id

theorem call_of {mc : List Byte} {pc sp ra : W} {args : List W} {rd ws : List (W × Nat)}
    {pre : Mem → Prop} {post : (BitVec 5 → BitVec 512) → Mem → Prop} {evs : List trace_event}
    (hf : fits mc) (h6 : args.length ≤ 6)
    (hc : Model.X86.call mc pc sp ra args ws (fun s => pre s.memory)
      fun s => post s.vregs s.memory)
    (hs : Model.X86.call mc pc sp ra args ws (fun s => s.events = [])
      fun s => s.events = evs ∧ trace_within evs rd ws)
    (ha : ∀ r ∈ ws, no_overlap (pc, mc.length) r) :
    call convention mc pc sp ra args ws pre fun s' es =>
      post (zmm s'.reg) s'.mem ∧ es = trace mc pc evs ∧ inbounds es rd ws := by
  intro t u hm hp _ hi hsp hl hargs hpre
  obtain ⟨k, hf⟩ := hf
  obtain ⟨-, At, a, C⟩ := closed_of_passes hf
  have b : holds_code (start t) pc mc := (load_list_range ..).trans hm
  have l : load64 sp (start t).memory = ra := by
    rw [← hl, ← hsp]
    exact (word_zero t.mem _ 8).symm
  obtain ⟨n, t', es, s', _, run, r, ⟨⟨⟨p1, p2, p3⟩, fr⟩, -⟩, e, w, ib, ic, own, mem⟩ :=
    transfer fetches tied C hp (fun _ h => h.2.1.2.2)
      ⟨{ start t with RIP := ra + 1 }, fun h => by have : ra + 1 = ra := h.1.1.1; bv_omega⟩ ha
      (returns_with_and (hc _ ⟨b, hi, hsp, l, arguments h6 hargs, hpre⟩) (hs _ ⟨b, hi, hsp, l, arguments h6 hargs, rfl⟩))
      u ⟨rel_start t, rfl⟩ a (by simpa using hi) hm
  cases e.trans (List.append_nil _)
  refine ⟨n, t', es, run, ic, r.2.symm.trans p1, (r.1.gpr 4).symm.trans p2, fun x h1 h2 => ?_, mem,
    r.1.zmm ▸ r.1.mem ▸ p3, w.trace, ib⟩
  cases ho : arch.own x with
  | false => exact own x ho
  | true =>
    have lt : x < Loc.count := by
      simp only [arch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho
      exact ho.elim (Nat.lt_trans · (by decide)) (·.2)
    have : ∀ x ∈ List.range Loc.count, ¬ arch.own x ∨ x = rsp ∨ convention.scratch x ∨
        x ∈ [3, 5, 12, 13, 14, 15] := by decide +kernel
    have g (i : BitVec 4) (h) : t'.reg i.toNat = t.reg i.toNat := (r.1.gpr i).symm.trans (fr.1 i h)
    have := (((this x (List.mem_range.2 lt)).resolve_left (· ho)).resolve_left h1).resolve_left
      (by simp [h2])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g 3 (by decide)
    · exact g 5 (by decide)
    · exact g 12 (by decide)
    · exact g 13 (by decide)
    · exact g 14 (by decide)
    · exact g 15 (by decide)

end FrodoAsm.Bridge.X86
