import Proof.Arm.FrodoFusedDot
import Proof.Arm.FrodoLabels

/-!
# `frodo_as_dot`: four rows of `A S` from AES, beside up to one permutation

The routine leaves `is_as` and `permuted`, for a table in the layout `.Dot`.
-/

namespace FrodoAsm.Arm

open trace_event Term Fused FrodoAsm.Arm.Frodo FrodoAsm.Frodo Keccak

private def live (f : Nat → T) : List (Nat × T) :=
  ((List.range 30).filter fun i => i < 20 ∨ 25 ≤ i).map fun i => (i, f i)

private theorem mem_live (f : Nat → T) {i : Nat} (hi : i < 20 ∨ 25 ≤ i ∧ i < 30) :
    (i, f i) ∈ live f :=
  List.mem_map.2
    ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true (by omega)⟩, rfl⟩

private def bodyT : Nat → Nat → T
  | 0 => .q
  | k + 1 => tA.asStep (fun j => .ld true 1 (24 + 16 * j)) (fun o => .ld true 3 (256 * k + o))
      (bodyT k)

private def frameT : Nat → T :=
  tA.asFrame (fun r => .ld true 1 (16 * r)) (fun t => inT ((T.x 4).plus t)) c80T

private def kernel : Shape :=
  ⟨frodo_as_dot_words, as_dot.at_to_plain, as_dot.at_round, as_dot.at_to_round, as_dot.at_to_state,
    as_dot.at_group, as_dot.at_to_group, 64, false, 256, 3, fun k => [(0, 256 * k + 16, false)],
    fun k => { qs := live (bodyT k) },
    { qs := live (tA.asInit (fun r => .ld true 1 (16 * r)) frameT zeroT (.ld true 2 0))
      cq := [0, 1, 2, 3, 6, 7, 8, 9].map fun j => (0, 56 + (24 + 16 * j), frameT j) }⟩

private def finW : Want where
  cq := tab 4 fun t => (1, 16 * t, tA.asOut (.ld true 2 240) .q t)

private theorem checked : Checked kernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem last : passes (block dec (finL kernel (sl 64)) kernel.prog (kernel.toGroup + 1)
    as_dot.at_return) (fun σ => restoreW.ok (finL kernel (sl 64)) σ &&
      finW.ok (finL kernel (sl 64)) σ) = true := by
  decide +kernel

private structure Inv (a : Args) (u : Nat) (s0 s : St) : Prop where
  tab : Same a.tab 0 (32 * a.n + 256) s0.mem s.mem
  fr : ∀ j, j < 4 ∨ 6 ≤ j ∧ j < 10 → heldAt a s.mem j = asF (keyOf a s0.mem) a.idx j
  regs : ∀ i, i < 20 ∨ 25 ≤ i ∧ i < 30 →
    s.simd (BitVec.ofNat 5 i) = asV (keyOf a s0.mem) (cellOf a s0.mem) a.idx u i

variable {a : Args}

private theorem product (hn : valid_n a.n) (hp : 64 * a.p ≤ 64) (hi : a.idx + 4 ≤ a.n) :
    Product kernel a (a.n / 8) fun u (_ : Unit) => Inv a u := by
  have h8 : 256 * (a.n / 8) = 32 * a.n ∧ 3 * (24 * a.p) < a.n / 8 ∧ a.n ≤ 1344 := by
    unfold valid_n at hn
    omega
  refine ⟨h8.1, h8.2.1, by omega, by decide, fun _ _ _ _ _ h hq hf ht => ?_,
    fun _ s0 s' he h ht => ?_, fun u k _ s0 s e s' _ hu _ h b => ?_⟩
  · exact ⟨fun o l h1 h2 => (ht o l h1 h2).trans (h.tab o l h1 h2),
      fun j hj => (hf.q (by omega) (by omega)).trans (h.fr j hj), hq ▸ h.regs⟩
  · obtain ⟨hk, hc, h0⟩ := setup_places a s0
    have hf : ∀ j, j < 10 → ((frameT j).eval (setupE a s0)).q = asF (keyOf a s0.mem) a.idx j :=
      fun j hj => by
        rw [frameT, asFrame_eval hk (x' := fun t => BitVec.ofNat 128 (a.idx + t))
          (fun t ht => inT_eval _ (by omega) ?_) hj, c80T_eval, asF]
        rw [T.eval_plus _ _ t (v := BitVec.ofNat 64 a.idx) (by rw [← he.x4]; rfl), BitVec.ofNat_add]
    refine ⟨ht, fun j hj => ?_, fun i hi => ?_⟩
    · rw [← hf j (by omega), heldAt, ← h0]
      exact h.cq (0, 56 + (24 + 16 * j), frameT j) (List.mem_map_of_mem (a := j) (by simp; omega))
    · rw [h.q _ (mem_live _ hi), asInit_eval hk hf hi, zeroT_eval, hc, asV]
  · have ht := b.tab 0 _ (Nat.le_refl _) fun p hp hw => by
      rw [List.mem_singleton.1 hp] at hw
      cases hw
    have key : ∀ j, j ≤ k → ∀ i, i < 20 ∨ 25 ≤ i ∧ i < 30 → ((bodyT j i).eval e).q =
        asV (keyOf a s0.mem) (cellOf a s0.mem) a.idx (u + j) i := by
      intro j
      induction j with
      | zero => exact fun _ i hi => (congrFun b.simd _).trans (h.regs i hi)
      | succ j ih =>
        refine fun hj i hi => asStep_eval (fun c hc => ?_) (fun o ho => ?_) (ih (by omega)) hi
        · rw [← h.fr c hc, heldAt, ← b.frame, ← b.mem]
          rfl
        · rw [Nat.add_eq, cellOf, ← h.tab.q (by omega) (by omega), ← b.mem,
            show 256 * (u + j) + o = 256 * u + 0 + (256 * j + o) by omega]
          exact congrArg (fun x => load128 x e.mem) (b.part 0 _ _ rfl)
    exact ⟨fun o l h1 h2 => (ht o l h1 h2).trans (h.tab o l h1 h2),
      fun j hj => (b.fr.q (by omega) (by omega)).trans (h.fr j hj),
      fun i hi => (b.got.q _ (mem_live _ hi)).trans (key k (Nat.le_refl k) i hi)⟩

private def Stored (a : Args) (m m' : Memory) : Prop :=
  ∀ t, t < 4 → load128 (a.out + BitVec.ofNat 64 (16 * t)) m' =
    vA.asOut (cellOf a m (32 * a.n + 240)) (asV (keyOf a m) (cellOf a m) a.idx (a.n / 8)) t

private theorem whole {pc : BitVec 64} (ha : Apart (tops kernel a) pc (4 * kernel.prog.length))
    (hal : aligned 16 a.fr) (hn : valid_n a.n) (hp : 64 * a.p ≤ 64) (hi : a.idx + 4 ≤ a.n) :
    Seg (fin := true) (tops kernel a) pc kernel.prog (ins pc 0) (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) a.ra
      fun _ s0 s => Kept s0 s ∧ Stored a s0.mem s.mem ∧ (consts a s0.mem →
        permuted (memory_words a.st (25 * a.p) s0.mem) (memory_words a.st (25 * a.p) s.mem)) := by
  refine (main ha hal checked (product hn hp hi)).trans (finish ha hal last (by decide +kernel)
    (fun _ _ _ hg => ⟨hg.1, hg.2.2.1, .inl rfl⟩) fun _ s0 s s' hg hw _ t ht => ?_)
  have h1 := (hw.cq _ (mem_tab _ ht)).trans
    (asOut_eval (fun j hj => hg.2.2.2.regs j (by omega)) ht)
  rw [cellOf, ← hg.2.2.2.tab.q (by omega) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc,
    ← BitVec.add_zero a.out]
  exact h1

private theorem apart {pc : Nat}
    (hr : frodo_dot_regions a.out a.tab a.rk a.st a.rc a.fr 64 a.n a.p pc frodo_as_dot_mc.length) :
    Apart (tops kernel a) (BitVec.ofNat 64 pc) (4 * kernel.prog.length) := by
  have hn := hr.dim
  have hp := hr.count
  refine ⟨?_, ?_, ?_⟩
  · unfold valid_n at hn
    simp [tops, kernel]
    omega
  · simp [tops, kernel, hr.frame_out, hr.frame_table, hr.frame_keys, hr.frame_states,
      hr.frame_consts, hr.out_table, hr.out_keys, hr.out_states, hr.out_consts, hr.table_states,
      hr.keys_states, hr.states_consts]
  · rw [← length_bytes_of_words]
    intro r h
    simp only [writable, tops, kernel, List.filter, List.map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hr.code_frame
    · exact hr.code_out
    · exact hr.code_states

private theorem call (a : Args) (pc : Nat) (sp : BitVec 64) :
    ∃ E : List trace_event, a.fr = sp - 464#64 → aligned 16 sp →
      frodo_dot_regions a.out a.tab a.rk a.st a.rc a.fr 64 a.n a.p pc frodo_as_dot_mc.length →
      a.idx + 4 ≤ a.n → ∀ s : ArmState,
      aligned_holds_code s (BitVec.ofNat 64 pc) frodo_as_dot_mc →
      s.PC = BitVec.ofNat 64 pc → (s.registers 31#5) = sp → (s.registers 30#5) = a.ra →
      passes_args [a.out, a.tab, a.rk, BitVec.ofNat 64 a.n, BitVec.ofNat 64 a.idx, a.st,
        BitVec.ofNat 64 a.p, a.rc] s →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = a.ra ∧ s'.events = E ++ s.events ∧
        trace_within E
          [(a.fr, 464), (a.out, 64), (a.tab, 32 * a.n + 256), (a.rk, 176), (a.st, 200 * a.p),
            (a.rc, 192)]
          [(a.fr, 464), (a.out, 64), (a.st, 200 * a.p)] ∧
        (frame [(a.fr, 464), (a.out, 64), (a.st, 200 * a.p)]) s s' ∧
        Stored a s.memory s'.memory ∧ (consts a s.memory → permuted
          (memory_words a.st (25 * a.p) s.memory) (memory_words a.st (25 * a.p) s'.memory))) s := by
  refine events_of_imp fun hfr => events_of_imp fun hal => events_of_imp fun hr =>
    events_of_imp fun hi => ?_
  obtain ⟨E, hE⟩ := Seg.call (apart hr)
    (whole (apart hr) (hfr ▸ aligned_16_sub hal 464 (by decide)) hr.dim hr.count hi)
  exact ⟨E, fun s hc hpc hsp h30 hargs => hE () s hc hpc (entry_of hfr hsp h30 hargs)⟩

private theorem value {g : List (BitVec 8)} {m m' : Memory} (hn : valid_n a.n)
    (hi : a.idx + 4 ≤ a.n) (hop : Operand a.tab m g a.n)
    (hte : holds_terms .Dot (load_list a.tab (32 * a.n + 256) m)
      (load_list a.rk 176 m) true a.n) (h : Stored a m m') :
    is_as a.n (aes_entry (load_list a.rk 176 m)) a.idx 4 g (load_list a.out 64 m') := by
  refine is_as_of (ofInt_aes_entry _) fun t j ht hj => ?_
  rw [← lane8_load_w16 (off := 16 * t) _ _ hj (by omega) (by omega), h t ht]
  exact as_value (tile_of hn hop hte) ht hj (by unfold valid_n at hn; omega)
    (by unfold valid_n at hn; omega)

theorem FRODO_AS_DOT_SUBROUTINE_CORRECT (out tab rk st rc : BitVec 64) (n first p : Nat)
    (g table keys : List (BitVec 8)) (states : List (BitVec 64)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_dot_regions out tab rk st rc (stackpointer - 464#64) 64 n p pc
      frodo_as_dot_mc.length)
    (hfirst : first + 4 ≤ n) (hlen : g.length = 16 * n) (hsmall : all_small g) :
    calls arm Model.Arm.at_ret
      (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_as_dot_mc ∧
        s.PC = BitVec.ofNat 64 pc ∧
        (s.registers 31#5) = stackpointer ∧
        (s.registers 30#5) = returnaddress ∧
        passes_args [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st,
          BitVec.ofNat 64 p, rc] s ∧
        load_list tab (32 * n + 256) (s.memory) = table ∧
        load_list rk 176 (s.memory) = keys ∧
        memory_words st (25 * p) (s.memory) = states ∧
        memory_words rc 24 (s.memory) = round_constants ∧
        holds_operand .Dot table g n ∧
        holds_terms .Dot table keys true n)
      (fun s => s.PC = returnaddress ∧
        is_as n (aes_entry keys) first 4 g (load_list out 64 (s.memory)) ∧
        permuted states (memory_words st (25 * p) (s.memory)))
      (frame [(stackpointer - 464#64, 464), (out, 64), (st, 200 * p)]) := by
  rintro s ⟨hc, hpc, hsp, h30, hargs, rfl, rfl, rfl, hrc, hop, hte⟩
  refine returns_with_mono (fun s' ⟨h1, _, _, h2, h3⟩ => ⟨⟨h1, ?_⟩, h2⟩)
    ((call ⟨out, tab, rk, st, rc, _, returnaddress, n, first, p⟩ pc
      stackpointer).choose_spec rfl hal hr hfirst s hc hpc hsp h30 hargs)
  exact ⟨value (m := s.memory) (m' := s'.memory)
    (a := ⟨out, tab, rk, st, rc, stackpointer - 464#64, returnaddress, n, first, p⟩) hr.dim hfirst
    ⟨hlen, hsmall, hop⟩ hte h3.1, h3.2 hrc⟩

theorem FRODO_AS_DOT_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat →
        Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (out tab rk st rc : BitVec 64) (n first p pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_dot_regions out tab rk st rc (stackpointer - 464#64) 64 n p pc
          frodo_as_dot_mc.length →
        first + 4 ≤ n →
        calls arm Model.Arm.at_ret
          (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_as_dot_mc ∧
            s.PC = BitVec.ofNat 64 pc ∧
            (s.registers 31#5) = stackpointer ∧
            (s.registers 30#5) = returnaddress ∧
            passes_args [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st,
              BitVec.ofNat 64 p, rc] s ∧
            s.events = e)
          (fun s => s.PC = returnaddress ∧
            ∃ e2, s.events = e2 ++ e ∧
              e2 = trace_of out tab rk st rc n first p pc stackpointer returnaddress ∧
              trace_within e2
                [(stackpointer - 464#64, 464), (out, 64), (tab, 32 * n + 256), (rk, 176),
                  (st, 200 * p), (rc, 192)]
                [(stackpointer - 464#64, 464), (out, 64), (st, 200 * p)])
          (frame [(stackpointer - 464#64, 464), (out, 64), (st, 200 * p)]) := by
  refine ⟨fun out tab rk st rc n first p pc sp ra => (call
    ⟨out, tab, rk, st, rc, sp - 464#64, ra, n, first, p⟩ pc sp).choose, ?_⟩
  rintro e out tab rk st rc n first p pc sp ra hal hr hfirst s ⟨hc, hpc, hsp, h30, hargs, rfl⟩
  exact returns_with_mono (fun s' ⟨h1, h2, h3, h4, _⟩ => ⟨⟨h1, _, h2, rfl, h3⟩, h4⟩)
    ((call ⟨out, tab, rk, st, rc, _, ra, n, first, p⟩ pc sp).choose_spec rfl hal hr
      hfirst s hc hpc hsp h30 hargs)

end FrodoAsm.Arm
