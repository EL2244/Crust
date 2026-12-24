import Proof.Sample.Ball.Spec
import Proof.Sample.Bytes
import Proof.Dsa.Table
/-! # From the statement on the challenge to `Acts` -/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym
open Spec.Keccak (little)

theorem bytesOf_append (a b : List W) {n : Nat} (h : n ≤ 8 * a.length) : bytesOf (a ++ b) n = bytesOf a n :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    simp only [byteOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (show j / 8 < a.length by omega)]

theorem offsets_eq (g : Call) (h : g.tau ≤ 64) (m : Mem) (a : W) : Dsa.offsetsOf g.tau (m.bytes a 128) = g.offsets m a := by
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  simp only [Dsa.field, Lanes.bits, Bool.false_and, Bool.false_eq_true, ite_false, Int.toNat_natCast]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [readNat_bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Sig.little_number, Sig.number_bit]
  by_cases c : i < 16
  · rw [show (16 * j + i) / 8 = 2 * j + i / 8 by omega, show (16 * j + i) % 8 = i % 8 by omega]
    simp [Mem.bytes, List.getD_eq_getElem?_getD, show 2 * j + i / 8 < 128 by omega, c, BitVec.ofNat_add, BitVec.add_assoc]
  · simp [c]

theorem Challenges.acts {p name} {T : Dsa.Target} (h : Challenges p name T.a64) {len tau}
    (hl : len ∈ [136, 272]) (ht : tau ∈ [39, 49, 60]) : PQ.Acts p name (Dsa.challenge T 0 len tau) := by
  obtain ⟨e, h1, h3⟩ := h len hl tau ht
  refine ⟨e, h1, fun env hl' => ?_⟩
  obtain ⟨Tr, hT⟩ := h3 env hl'
  have l8 : len % 8 = 0 ∧ 0 < len ∧ len < 1000 := by simp at hl; omega
  have t8 : tau ≤ 64 := by simp at ht; omega
  let g : Call := ⟨T.a64, len, tau⟩
  generalize hG : (Dsa.challenge T 0 len tau).sig = G
  have eG : G = { a64 := g.a64, params := [.output 128 2, .input len 1 true, .const len, .const tau], status := true } := hG.symm
  generalize hn : p.data.length = nD
  refine ⟨fun β l _ => Tr ([β (nD + 1), β (nD + 2), β nD, l.headD 0], bytesOf l.tail len), fun β x s u L low P px => ?_⟩
  have ins : G.ins nD = (Span.cells (nD + 2) (0, len)).map (·, true) ++ [] := by simp [eG, Sig.ins, Param.output, Param.input, List.zipIdx]
  have sizes : G.inSizes = [len] := by simp [eG, Sig.inSizes, Param.output, Param.input]
  have outs : G.outs nD = Span.cells (nD + 1) (0, 128) ++ [.reg g.sig.value] := by rw [eG]; rfl
  have osizes : G.outSizes = [128, 8] := by simp [eG, Sig.outSizes, Param.output, Param.input]
  have r1 : (⟨nD + 1, 0, 128, true⟩ : Region) ∈ G.regions nD := by simp [eG, Sig.regions, Param.output, Param.input, List.zipIdx]
  have r2 : (⟨nD + 2, 0, len, false⟩ : Region) ∈ G.regions nD := by
    simp [eG, Sig.regions, Param.output, Param.input, List.zipIdx, show len ≠ 0 by omega]
  have r0 : g.a64 = false → (⟨nD, 0, 8, false⟩ : Region) ∈ G.regions nD := fun a => by simp [eG, Sig.regions, a]
  have pub : (G.contract nD e).pub = List.range G.size ++ [] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rw [eG]; rcases hl with rfl | rfl <;> rfl
  have size : G.size = len / 8 := by rw [← Sig.ins_length nD, ins]; simp [Sig.cells_length]; omega
  subst hn
  have ptr : ∀ i v, (.reg (g.sig.arg i), v) ∈ G.pointers p.data.length → Val.Is env β x [] v (s.reg (g.sig.arg i)) := fun i v m => Sig.pre_pointer P m
  have pts : G.pointers p.data.length = [(.reg (g.sig.arg 0), .ptr (p.data.length + 1) 0), (.reg (g.sig.arg 1), .ptr (p.data.length + 2) 0),
      (.reg (g.sig.arg 2), .c (BitVec.ofNat 64 len)), (.reg (g.sig.arg 3), .c (BitVec.ofNat 64 tau))] := by rw [eG]; rfl
  have eo : g.out s = β (p.data.length + 1) := by
    simpa [Val.Is, Call.out, Call.inp] using ptr 0 (.ptr (p.data.length + 1) 0) (by simp [pts])
  have ei : g.inp s = β (p.data.length + 2) := by
    simpa [Val.Is, Call.out, Call.inp] using ptr 1 (.ptr (p.data.length + 2) 0) (by simp [pts])
  have es : s.reg g.sig.sp = β p.data.length := by
    have := Sig.pre_sp P
    rw [show G.sp = g.sig.sp by rw [eG]; rfl, show G.stack = 0 by rw [eG]] at this
    simpa [addr] using this
  have b1 := Sig.in_span P (o := 0) (n := len) (k := 0) (A := []) r2 rfl (by omega) (by rw [Nat.zero_add]; exact ins) rfl
  simp only [addr, BitVec.add_zero, List.drop_zero, ← ei] at b1
  have up {r} (h : r ∈ G.regions p.data.length) : r ∈ (G.contract p.data.length e).all p := List.mem_append_right _ h
  have lo := low (p.data.length + 1); have li := low (p.data.length + 2); have ls := low p.data.length
  have Q : g.Pre env p e s := by
    refine ⟨P.rip, ptr 2 (.c (BitVec.ofNat 64 len)) (by simp [pts]),
      ptr 3 (.c (BitVec.ofNat 64 tau)) (by simp [pts]),
      fun a => Sig.pre_mx P (eG ▸ a) (eG ▸ rfl), by rw [eo, ei, es]; omega, ⟨?_, fun a => ?_⟩, fun j d hd => ?_⟩
    · have := L.sep _ (up r1) _ (up r2) rfl (by simp)
      rw [eo, ei]; simp only [Apart, g] at *; omega
    · have := L.sep _ (up r1) _ (up (r0 a)) rfl (by simp)
      rw [eo, es]; simp only [Apart] at *; omega
    · rw [eo]; exact Sig.data_of L P.data r1 (by omega) j d hd
  have bk : g.back s = x.getD (G.size + G.saved.length) 0 := by
    have := Sig.pre_link P (eG ▸ rfl)
    rw [← this, eG]; rfl
  obtain ⟨n, s', run, Z, safe⟩ := hT s u Q
  have sh : g.shown s = ([β (p.data.length + 1), β (p.data.length + 2), β p.data.length, x.getD (G.size + G.saved.length) 0],
      bytesOf ((G.contract p.data.length e).pub.map (x.getD · 0)) len) := by
    rw [Call.shown, eo, ei, es, bk, pub, List.map_append, bytesOf_append _ _ (by simp [size]; omega), Call.bytes, b1]; rfl
  simp only [List.headD_cons, List.tail_cons, ← sh]
  refine ⟨s', _, steps_iff.2 ⟨n, run⟩, Sig.post_of P (eG ▸ rfl) (Z.rip.trans bk) (eG ▸ Z.sp) (eG ▸ Z.kept) fun a => ?_, ?_, fun ev hev => ?_⟩
  · by_cases c : Within a (g.out s) 128
    case neg => exact .inl (Z.mem a c)
    rw [eo, Within] at c
    refine .inr ⟨_, r1, rfl, a.toNat - (β (p.data.length + 1)).toNat, ⟨rfl, Nat.zero_le _, by simp only []; omega⟩, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      have := a.isLt
      rw [addr_val (by simp only []; omega)]; simp only []; omega
    · rw [outs]
      exact List.mem_append_left _ (List.mem_append_left _ (Sig.mem_cells (Nat.zero_le _) (by simp only []; omega)))
  · have o0 := Sig.out_span (β := β) (s' := s') (o := 0) (n := 128) (k := 0) (A := []) rfl outs rfl
    simp only [addr, BitVec.add_zero, List.drop_zero, ← eo] at o0
    have o1 : little (cut [128, 8] ((G.outs p.data.length).map (Sig.held β s')))[1]! = (s'.reg g.sig.value).toNat := by
      show little (bytesOf _ 8) = _
      rw [Sig.little_word, Sig.getD_drop, outs]; rfl
    have r := Z.result
    rw [sizes, osizes]
    show match Math.Dsa.challenge tau (bytesOf (G.words x) len) with
      | none => _
      | some os => _ ∧ Dsa.offsetsOf tau (bytesOf _ 128) = os
    rw [o1, ← o0, ← b1]
    change match Math.Dsa.challenge tau (s.mem.bytes (g.inp s) len) with | some os => _ | none => _ at r
    generalize Math.Dsa.challenge tau (s.mem.bytes (g.inp s) len) = c at *
    cases c with
    | none => rw [show s'.reg g.sig.value = 0 from r]; rfl
    | some os => exact ⟨by rw [r.1]; rfl, (offsets_eq g t8 _ _).trans r.2⟩
  · rcases safe ev hev with z | ⟨_, a, c⟩ | ⟨w, (⟨a, c⟩ | ⟨a, c, d⟩) | ⟨j, d, hd, a, c⟩⟩
    · exact .inl z
    · exact Sig.safe_in (up r1) (by rw [← eo]; exact a) (by rw [← eo]; exact c) fun _ => rfl
    · exact Sig.safe_in (up r2) (by rw [← ei]; exact a) (by rw [← ei]; exact c) (by simp [w])
    · exact Sig.safe_in (up (r0 a)) (by rw [c, es]; exact Nat.le_refl _) (by rw [c, d, es]) (by simp [w])
    · exact Sig.safe_in (Sig.data_region hd) (by rw [(L.data j d hd).1]; exact a) (by rw [(L.data j d hd).1]; exact c) (by simp [w])

end PQ.Sample.Ball
