import Proof.Arm.Regions
import Proof.Arm.FrodoFusedDot
import Proof.Arm.FrodoLabels

/-!
# `frodo_sa_dot`: eight columns of `S A` from AES, beside up to two permutations

The routine leaves `is_sa_tile` and `permuted`, for a table in the layout `.Dot`.
-/

namespace FrodoAsm.Arm

open trace_event Term Fused FrodoAsm.Arm.Frodo FrodoAsm.Frodo Keccak

private def live (f : Nat → T) : List (Nat × T) :=
  ((List.range 31).filter fun i => i < 20 ∨ i = 23 ∨ 25 ≤ i).map fun i => (i, f i)

private theorem mem_live (f : Nat → T) {i : Nat} (hi : i < 20 ∨ i = 23 ∨ 25 ≤ i ∧ i < 31) :
    (i, f i) ∈ live f :=
  List.mem_map.2
    ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true (by omega)⟩, rfl⟩

private def bodyT : Nat → Nat → T
  | 0 => .q
  | k + 1 => tA.saStep (fun j => .ld true 1 (24 + 16 * j))
      (fun o => .ld true (3 + 2 * (k + o / 128)) (o % 128)) (bodyT k)

private def frameT : Nat → T := tA.saFrame (fun r => .ld true 1 (16 * r)) c80T

private def part (i : Nat) : Nat × Nat × Bool :=
  (128 * (i / 2) + 96 * (i % 2), 96 - 64 * (i % 2), decide (i % 2 = 1))

private def kernel : Shape :=
  ⟨frodo_sa_dot_words, sa_dot.at_to_plain, sa_dot.at_round, sa_dot.at_to_round, sa_dot.at_to_state,
    sa_dot.at_group, sa_dot.at_to_group, 128, true, 128, 3, fun k => tab (2 * k + 1) part,
    fun k => {
      qs := live (bodyT k)
      cq := tab (2 * k) fun c =>
        (3 + (2 * (c / 2) + 1), 16 * (c % 2), tA.cols (bodyT (c / 2)) 0 (c % 2)) },
    { qs := live (tA.saInit (fun r => .ld true 1 (16 * r)) frameT (.ld true 2) zeroT
        (inT (.opx .lsl 16 (.x 4) (.c 0))))
      cq := tab 3 fun j => (0, 56 + (24 + 16 * j), frameT j) }⟩

private abbrev spare : Region := ⟨.ld false 1 0, 0, 8, false⟩

private def upW : Want where
  xs := [(31, .x 31), (18, .x 18), (0, .ld false 1 8), (5, .ld false 1 16), (6, .x 6)]
  qs := tab 16 fun i => (i, .opq .shl32 8 (.q i) (.c 0) (.c 0))

private def lowW : Want where
  xs := [(31, .x 31), (18, .x 18), (0, .x 0), (5, .addc (.x 5) 256), (6, .x 6)]
  qs := tab 16 fun i => (i, tA.lowStep (.ld true 3) .q i)
  zf := [(.addc (.x 5) 256, .x 6)]

private def finW : Want where
  cq := tab 8 fun k => (1, 16 * k, tA.saOut (.ld true 2 240) .q k)

private theorem checked : Checked kernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem up : passes (block dec (frameL spare ++ winL (.c 0) []) kernel.prog
    (kernel.toGroup + 1) sa_dot.at_low) (upW.ok (frameL spare ++ winL (.c 0) [])) = true := by
  decide +kernel

private theorem low : passes (block dec (frameL spare ++ winL (.x 5) [(0, 256, false)]) kernel.prog
    sa_dot.at_low sa_dot.at_to_low)
    (lowW.ok (frameL spare ++ winL (.x 5) [(0, 256, false)])) = true := by
  decide +kernel

private theorem last : passes (block dec (finL kernel (.x 0)) kernel.prog (sa_dot.at_to_low + 1)
    sa_dot.at_return) (fun σ => restoreW.ok (finL kernel (.x 0)) σ &&
      finW.ok (finL kernel (.x 0)) σ) = true := by
  decide +kernel

/-- The table after `u` bodies: what the contract reads is kept, and the low bytes are stored. -/
private structure Table (a : Args) (u : Nat) (m0 m : Memory) : Prop where
  kept : ∀ o l, o + l ≤ 32 * a.n + 256 → o % 128 + l ≤ 96 ∨ 32 * a.n ≤ o →
    load_nat (a.tab + BitVec.ofNat 64 o) l m = load_nat (a.tab + BitVec.ofNat 64 o) l m0
  low : ∀ v p, v < u → p < 2 → cellOf a m (128 * v + 96 + 16 * p) =
    vA.cols (saV (keyOf a m0) (cellOf a m0) a.idx v) 0 p

private structure Inv (a : Args) (u : Nat) (s0 s : St) : Prop where
  bound : 128 * u ≤ 32 * a.n
  tab : Table a u s0.mem s.mem
  fr : ∀ j, j < 3 → heldAt a s.mem j = vA.saFrame (keyOf a s0.mem) c80 j
  regs : ∀ i, i < 20 ∨ i = 23 ∨ 25 ≤ i ∧ i < 31 →
    s.simd (BitVec.ofNat 5 i) = saV (keyOf a s0.mem) (cellOf a s0.mem) a.idx u i

variable {a : Args}

private theorem Table.keep {u : Nat} {m0 m m' : Memory} (h : Table a u m0 m)
    (hu : 128 * u ≤ 32 * a.n) (ht : Same a.tab 0 (32 * a.n + 256) m m') : Table a u m0 m' :=
  ⟨fun o l h1 h2 => (ht o l (Nat.zero_le _) h1).trans (h.kept o l h1 h2),
    fun v p hv hp => (ht.q (Nat.zero_le _) (by omega)).trans (h.low v p hv hp)⟩

private theorem Table.cell {u o : Nat} {m0 m : Memory} (h : Table a u m0 m)
    (h1 : o + 16 ≤ 32 * a.n + 256) (h2 : o % 128 + 16 ≤ 96 ∨ 32 * a.n ≤ o) :
    cellOf a m o = cellOf a m0 o :=
  congrArg (BitVec.ofNat 128) (h.kept o 16 h1 h2)

private theorem product (hn : valid_n a.n) (hp : 64 * a.p ≤ 128) (hi : a.idx < a.n) :
    Product kernel a (2 * (a.n / 8)) fun u (_ : Unit) => Inv a u := by
  have h8 : 128 * (2 * (a.n / 8)) = 32 * a.n ∧ 3 * (24 * a.p) < 2 * (a.n / 8) ∧ a.n ≤ 1344 := by
    unfold valid_n at hn
    omega
  refine ⟨h8.1, h8.2.1, by omega, by decide, fun _ _ _ _ _ h hq hf ht => ?_,
    fun _ s0 s' he h ht => ?_, fun u k _ s0 s e s' _ hu _ h b => ?_⟩
  · exact ⟨h.bound, h.tab.keep h.bound ht,
      fun j hj => (hf.q (by omega) (by omega)).trans (h.fr j hj), hq ▸ h.regs⟩
  · obtain ⟨hk, hc, h0⟩ := setup_places a s0
    have hf : ∀ j, ((frameT j).eval (setupE a s0)).q = vA.saFrame (keyOf a s0.mem) c80 j :=
      fun j => by rw [frameT, saFrame_eval hk, c80T_eval]
    refine ⟨Nat.zero_le _, ⟨fun o l h1 _ => ht o l (Nat.zero_le _) h1, nofun⟩, fun j hj => ?_,
      fun i hl => ?_⟩
    · rw [← hf j, heldAt, ← h0]
      exact h.cq (0, 56 + (24 + 16 * j), frameT j) (mem_tab _ hj)
    · rw [h.q _ (mem_live _ hl), saInit_eval hk (fun j _ => hf j) (fun o _ => hc o) hl, zeroT_eval,
        inT_eval _ (n := 65536 * a.idx) (by omega), saV]
      show s0.regs 4#5 <<< 16 = _
      rw [he.x4, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
      rfl
  · have hpl : ∀ i o, i ≤ 2 * k → Term.place e.addrs (3 + i) o =
        a.tab + BitVec.ofNat 64 (128 * u + (128 * (i / 2) + 96 * (i % 2)) + o) := fun i o hi =>
      b.part i (part i) o (by simp [kernel, tab, show i < 2 * k + 1 by omega])
    have hk : ∀ o l, o + l ≤ 32 * a.n + 256 →
        o % 128 + l ≤ 96 ∨ 32 * a.n ≤ o ∨ o + l ≤ 128 * u →
        load_nat (a.tab + BitVec.ofNat 64 o) l s'.mem =
          load_nat (a.tab + BitVec.ofNat 64 o) l s.mem := fun o l h1 h2 => by
      refine b.tab o (o + l) h1 (forall_mem_tab.2 fun i hi hw => ?_) o l (Nat.le_refl _)
        (Nat.le_refl _)
      have hw : i % 2 = 1 := of_decide_eq_true hw
      show o + l ≤ 128 * u + (128 * (i / 2) + 96 * (i % 2)) ∨
        128 * u + (128 * (i / 2) + 96 * (i % 2)) + (96 - 64 * (i % 2)) ≤ o
      omega
    have key : ∀ j, j ≤ k → ∀ i, i < 20 ∨ i = 23 ∨ 25 ≤ i ∧ i < 31 → ((bodyT j i).eval e).q =
        saV (keyOf a s0.mem) (cellOf a s0.mem) a.idx (u + j) i := by
      intro j
      induction j with
      | zero => exact fun _ i hi => (congrFun b.simd _).trans (h.regs i hi)
      | succ j ih =>
        refine fun hj i hi => saStep_eval (fun c hc => ?_) (fun o ho => ?_) (ih (by omega)) hi
        · rw [← h.fr c hc, heldAt, ← b.frame, ← b.mem]
          rfl
        · rw [Nat.add_eq, ← h.tab.cell (by omega) (by omega), cellOf, ← b.mem, T.eval,
            hpl _ _ (by omega), loaded]
          exact congrArg (fun x => load128 (a.tab + BitVec.ofNat 64 x) e.mem) (by omega)
    refine ⟨by omega, ⟨fun o l h1 h2 => (hk o l h1 (by omega)).trans (h.tab.kept o l h1 h2),
      fun v p hv hp => ?_⟩, fun j hj => (b.fr.q (by omega) (by omega)).trans (h.fr j hj),
      fun i hi => (b.got.q _ (mem_live _ hi)).trans (key k (Nat.le_refl k) i hi)⟩
    by_cases hvu : v < u
    · exact (congrArg (BitVec.ofNat 128) (hk _ 16 (by omega) (by omega))).trans
        (h.tab.low v p hvu hp)
    · have h1 := b.got.cq _ (mem_tab _ (show 2 * (v - u) + p < 2 * k by omega))
      simp only [show (2 * (v - u) + p) / 2 = v - u by omega,
        show (2 * (v - u) + p) % 2 = p by omega] at h1
      rw [hpl _ _ (by omega), cols_eval (key _ (by omega)), show u + (v - u) = v by omega] at h1
      rw [← h1, cellOf]
      congr 4
      omega

/-- At the head of the loop over the low bytes, after `v` passes. -/
private structure AtLow (a : Args) (v : Nat) (s0 s : St) : Prop where
  base : Base a a.p s0 s
  x0 : s.regs 0#5 = a.out
  x5 : s.regs 5#5 = a.tab + BitVec.ofNat 64 (256 * v)
  x6 : s.regs 6#5 = a.tab + BitVec.ofNat 64 (32 * a.n)
  tab : Table a (2 * (a.n / 8)) s0.mem s.mem
  regs : ∀ i, i < 16 → s.simd (BitVec.ofNat 5 i) =
    lowV (keyOf a s0.mem) (cellOf a s0.mem) a.idx (2 * (a.n / 8)) v i

private def Stored (a : Args) (m m' : Memory) : Prop :=
  Table a (2 * (a.n / 8)) m m' ∧
    ∀ k, k < 8 → load128 (a.out + BitVec.ofNat 64 (16 * k)) m' =
      vA.saOut (cellOf a m (32 * a.n + 240))
        (lowV (keyOf a m) (cellOf a m) a.idx (2 * (a.n / 8)) (a.n / 8)) k

private theorem whole {pc : BitVec 64} (ha : Apart (tops kernel a) pc (4 * kernel.prog.length))
    (hal : aligned 16 a.fr) (hn : valid_n a.n) (hp : 64 * a.p ≤ 128)
    (hi : a.idx % 8 = 0 ∧ a.idx < a.n) :
    Seg (fin := true) (tops kernel a) pc kernel.prog (ins pc 0) (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) a.ra
      fun _ s0 s => Kept s0 s ∧ Stored a s0.mem s.mem ∧ (consts a s0.mem →
        permuted (memory_words a.st (25 * a.p) s0.mem) (memory_words a.st (25 * a.p) s.mem)) := by
  have h8 : 8 * (a.n / 8) = a.n ∧ 0 < a.n / 8 ∧ a.n ≤ 1344 := by
    unfold valid_n at hn
    omega
  have h1 : Seg (tops kernel a) pc kernel.prog (ins pc (kernel.toGroup + 1))
      (AtGroup kernel a (fun u (_ : Unit) => Inv a u) (2 * (a.n / 8))) (ins pc sa_dot.at_low)
      fun _ => AtLow a 0 := by
    refine mid ha hal up 5 0 0 (ext := 0) rfl (by omega) (.inr ⟨rfl, rfl, rfl, by decide⟩) rfl
      (fun g s0 s e h _ hm _ p1 => ⟨h.1.sp, ?_, fun h => absurd rfl h⟩)
      fun g s0 s σ e s' _ h hchk haf m => ?_
    · simp only [T.eval, loaded, p1, hm]
      exact h.1.rc.trans (BitVec.add_zero _).symm
    · have g1 := haf.got hchk
      have hx := g1.x
      simp only [upW, List.forall_mem_cons, T.eval, loaded, m.p1, m.regs, m.mem] at hx
      refine ⟨h.1.keep (Nat.le_refl _) hx.1 hx.2.1 m.fr (m.st _ _ (Nat.le_refl _) nofun),
        hx.2.2.1.trans h.1.out, (hx.2.2.2.1.trans h.1.tab).trans (BitVec.add_zero _).symm,
        hx.2.2.2.2.1.trans h.2.2.1,
        h.2.2.2.tab.keep (by omega) (m.tab _ _ (Nat.le_refl _) nofun), fun i hi => ?_⟩
      simp only [g1.q _ (mem_tab _ hi), lowV, ← h.2.2.2.regs i (by omega), ← m.simd]
      rfl
  have h2 : ∀ v, v < a.n / 8 → Seg (tops kernel a) pc kernel.prog (ins pc sa_dot.at_low)
      (fun (_ : Unit) => AtLow a v) (ins pc sa_dot.at_to_low)
      fun _ s0 s => (s.fl = false ↔ v + 1 < a.n / 8) ∧ AtLow a (v + 1) s0 s := by
    intro v hv
    refine mid ha hal low 5 0 (256 * v) (ext := 256) rfl (by omega)
      (.inr ⟨rfl, rfl, rfl, by decide⟩) rfl (fun g s0 s e h hr hm _ p1 => ?_)
      fun g s0 s σ e s' _ h hchk haf m => ?_
    · simp only [T.eval, loaded, p1, hm, hr]
      exact ⟨h.base.sp, h.base.rc.trans (BitVec.add_zero _).symm, fun _ => h.x5⟩
    · have g1 := haf.got hchk
      have hx := g1.x
      have hz := g1.zf _ List.mem_cons_self
      simp only [lowW, List.forall_mem_cons, T.eval, m.regs, h.x0, h.x5, h.x6,
        add_ofNat_add_ofNat] at hx hz
      refine ⟨hz.trans ?_,
        h.base.keep (Nat.le_refl _) hx.1 hx.2.1 m.fr (m.st _ _ (Nat.le_refl _) nofun),
        hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
        h.tab.keep (by omega) (m.tab _ _ (Nat.le_refl _) (by simp)), fun i hi => ?_⟩
      · rw [ne_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · refine (g1.q _ (mem_tab _ hi)).trans (lowStep_eval (fun o o1 o2 o3 => ?_)
          (fun j hj => (congrFun m.simd _).trans (h.regs j hj)) hi)
        have hc : ((T.ld true 3 o).eval e).q = cellOf a s.mem (256 * v + o) := by
          rw [cellOf, ← m.mem]
          exact congrArg (fun x => load128 x e.mem) (m.part 0 _ o rfl)
        rw [hc, lowQ]
        split
        · exact h.tab.cell (by omega) (by omega)
        · rw [← h.tab.low _ _ (by omega) (by omega)]
          congr 1
          omega
  have h3 := Seg.loop (I := fun v (_ : Unit) => AtLow a v) h8.2.1 fun v hv =>
    (h2 v hv).trans (Seg.bne ha (by decide +kernel) _)
  refine (((main ha hal checked (product hn hp hi.2)).trans h1).trans h3).trans
    (finish ha hal last (by decide +kernel) (fun _ _ _ h => ⟨h.base, h.x6, .inr ⟨rfl, h.x0⟩⟩)
      fun _ s0 s s' h hw ht => ⟨h.tab.keep (by omega) ht, fun k hk => ?_⟩)
  have h1 := (hw.cq _ (mem_tab _ hk)).trans (saOut_eval h.regs hk)
  rw [← h.tab.cell (by omega) (by omega), cellOf, BitVec.ofNat_add, ← BitVec.add_assoc,
    ← BitVec.add_zero a.out]
  exact h1

private theorem apart {pc : Nat}
    (hr : frodo_sa_dot_regions a.out a.tab a.rk a.st a.rc a.fr a.n a.p pc) :
    Apart (tops kernel a) (BitVec.ofNat 64 pc) (4 * kernel.prog.length) := by
  have hn := hr.dim
  have hp := hr.count
  refine ⟨?_, ?_, ?_⟩
  · unfold valid_n at hn
    simp [tops, kernel]
    omega
  · simp [tops, kernel, hr.frame_out, hr.frame_table, hr.frame_keys, hr.frame_states,
      hr.frame_consts, hr.out_table, hr.out_keys, hr.out_states, hr.out_consts, hr.table_states,
      hr.keys_states, hr.states_consts, hr.table_keys, hr.table_consts]
  · rw [← length_bytes_of_words]
    intro r h
    simp only [writable, tops, kernel, List.filter, List.map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hr.code_frame
    · exact hr.code_out
    · exact hr.code_table
    · exact hr.code_states

private theorem call (a : Args) (pc : Nat) (sp : BitVec 64) :
    ∃ E : List trace_event, a.fr = sp - 464#64 → aligned 16 sp →
      frodo_sa_dot_regions a.out a.tab a.rk a.st a.rc a.fr a.n a.p pc →
      a.idx % 8 = 0 ∧ a.idx < a.n → ∀ s : ArmState,
      aligned_holds_code s (BitVec.ofNat 64 pc) frodo_sa_dot_mc →
      s.PC = BitVec.ofNat 64 pc → (s.registers 31#5) = sp → (s.registers 30#5) = a.ra →
      passes_args [a.out, a.tab, a.rk, BitVec.ofNat 64 a.n, BitVec.ofNat 64 a.idx, a.st,
        BitVec.ofNat 64 a.p, a.rc] s →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = a.ra ∧ s'.events = E ++ s.events ∧
        trace_within E
          [(a.fr, 464), (a.out, 128), (a.tab, 32 * a.n + 256), (a.rk, 176), (a.st, 200 * a.p),
            (a.rc, 192)]
          [(a.fr, 464), (a.out, 128), (a.tab, 32 * a.n + 256), (a.st, 200 * a.p)] ∧
        (frame [(a.fr, 464), (a.out, 128), (a.tab, 32 * a.n + 256), (a.st, 200 * a.p)]) s s' ∧
        Stored a s.memory s'.memory ∧ (consts a s.memory → permuted
          (memory_words a.st (25 * a.p) s.memory) (memory_words a.st (25 * a.p) s'.memory))) s := by
  refine events_of_imp fun hfr => events_of_imp fun hal => events_of_imp fun hr =>
    events_of_imp fun hi => ?_
  obtain ⟨E, hE⟩ := Seg.call (apart hr)
    (whole (apart hr) (hfr ▸ aligned_16_sub hal 464 (by decide)) hr.dim hr.count hi)
  exact ⟨E, fun s hc hpc hsp h30 hargs => hE () s hc hpc (entry_of hfr hsp h30 hargs)⟩

private theorem value {g : List (BitVec 8)} {m m' : Memory} (hn : valid_n a.n)
    (hi : a.idx % 8 = 0 ∧ a.idx < a.n) (hop : Operand a.tab m g a.n)
    (hte : holds_terms .Dot (load_list a.tab (32 * a.n + 256) m)
      (load_list a.rk 176 m) false a.n) (h : Stored a m m') :
    holds_operand .Dot (load_list a.tab (32 * a.n + 256) m') g a.n ∧
      holds_terms .Dot (load_list a.tab (32 * a.n + 256) m')
        (load_list a.rk 176 m) false a.n ∧
      is_sa_tile a.n (aes_entry (load_list a.rk 176 m)) a.idx g
        (load_list a.out 128 m') := by
  have T := tile_of hn hop hte
  have h8 : 8 * (a.n / 8) = a.n ∧ a.n ≤ 1344 := by
    unfold valid_n at hn
    omega
  refine ⟨holds_operand_dot.2 ⟨fun k i hk hi => ?_, fun k hk => ?_⟩,
    (holds_terms_read _ _ _ _ T.small).2 fun i hi => ?_,
    is_sa_tile_of (ofInt_aes_entry _) fun k t hk ht => ?_⟩
  · rw [← (holds_operand_dot.1 hop.holds).1 k i hk hi, show 128 * (i / 4) + 64 + 4 * k + i % 4 =
        128 * (i / 4) + 64 + 16 * (k / 4) + (4 * (k % 4) + i % 4) by omega,
      ← laneB_load _ _ (by omega) (by omega), ← laneB_load _ _ (by omega) (by omega)]
    exact congrArg (laneB · _) (h.1.cell (by omega) (by omega))
  · rw [← lane8_load_w16 (off := 32 * a.n + 240) _ _ hk (by omega) (by omega), ← T.total k hk]
    exact congrArg (lane8 · _) (h.1.cell (by omega) (by omega))
  · exact (h.1.cell (by unfold term_at; simp only; omega)
      (by unfold term_at; simp only; omega)).trans (T.terms i hi)
  · rw [← lane8_load_w16 (off := 16 * k) _ _ ht (by omega) (by omega), h.2 k hk,
      show a.idx = 8 * (a.idx / 8) by omega]
    exact sa_value T ht hk (by omega) h8.1

theorem FRODO_SA_DOT_SUBROUTINE_CORRECT (out tab rk st rc : BitVec 64) (n first p : Nat)
    (g table keys : List (BitVec 8)) (states : List (BitVec 64)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_sa_dot_regions out tab rk st rc (stackpointer - 464#64) n p pc)
    (hfirst : first % 8 = 0 ∧ first < n) (hlen : g.length = 16 * n) (hsmall : all_small g) :
    calls arm Model.Arm.at_ret
      (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_sa_dot_mc ∧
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
        holds_terms .Dot table keys false n)
      (fun s => s.PC = returnaddress ∧
        holds_operand .Dot (load_list tab (32 * n + 256) (s.memory)) g n ∧
        holds_terms .Dot (load_list tab (32 * n + 256) (s.memory)) keys false n ∧
        is_sa_tile n (aes_entry keys) first g (load_list out 128 (s.memory)) ∧
        permuted states (memory_words st (25 * p) (s.memory)))
      (frame [(stackpointer - 464#64, 464), (out, 128), (tab, 32 * n + 256), (st, 200 * p)]) := by
  rintro s ⟨hc, hpc, hsp, h30, hargs, rfl, rfl, rfl, hrc, hop, hte⟩
  refine returns_with_mono (fun s' ⟨h1, _, _, h2, h3⟩ => ⟨⟨h1, ?_⟩, h2⟩)
    ((call ⟨out, tab, rk, st, rc, _, returnaddress, n, first, p⟩ pc
      stackpointer).choose_spec rfl hal hr hfirst s hc hpc hsp h30 hargs)
  have hv := value (m := s.memory) (m' := s'.memory)
    (a := ⟨out, tab, rk, st, rc, stackpointer - 464#64, returnaddress, n, first, p⟩) hr.dim hfirst
    ⟨hlen, hsmall, hop⟩ hte h3.1
  exact ⟨hv.1, hv.2.1, hv.2.2, h3.2 hrc⟩

theorem FRODO_SA_DOT_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat →
        Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (out tab rk st rc : BitVec 64) (n first p pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_sa_dot_regions out tab rk st rc (stackpointer - 464#64) n p pc →
        first % 8 = 0 ∧ first < n →
        calls arm Model.Arm.at_ret
          (fun s => aligned_holds_code s (BitVec.ofNat 64 pc) frodo_sa_dot_mc ∧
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
                [(stackpointer - 464#64, 464), (out, 128), (tab, 32 * n + 256), (rk, 176),
                  (st, 200 * p), (rc, 192)]
                [(stackpointer - 464#64, 464), (out, 128), (tab, 32 * n + 256), (st, 200 * p)])
          (frame [(stackpointer - 464#64, 464), (out, 128), (tab, 32 * n + 256), (st, 200 * p)]) := by
  refine ⟨fun out tab rk st rc n first p pc sp ra => (call
    ⟨out, tab, rk, st, rc, sp - 464#64, ra, n, first, p⟩ pc sp).choose, ?_⟩
  rintro e out tab rk st rc n first p pc sp ra hal hr hfirst s ⟨hc, hpc, hsp, h30, hargs, rfl⟩
  exact returns_with_mono (fun s' ⟨h1, h2, h3, h4, _⟩ => ⟨⟨h1, _, h2, rfl, h3⟩, h4⟩)
    ((call ⟨out, tab, rk, st, rc, _, ra, n, first, p⟩ pc sp).choose_spec rfl hal hr
      hfirst s hc hpc hsp h30 hargs)

end FrodoAsm.Arm
