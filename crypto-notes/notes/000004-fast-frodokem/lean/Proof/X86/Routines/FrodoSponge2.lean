import Proof.Frodo.Contracts
import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.FrodoSponge2Laid
import Proof.X86.QuadRun

/-!
# `frodo_sponge2`: `_CORRECT` and `_SAFE`

The routine has one state in the low lane and the other in the second lane of fifteen registers.
Each list of vector instructions is run on terms (`Proof/X86/QuadRun.lean`), and the terms that
it leaves are compared with those of the specification.
-/

namespace FrodoAsm.X86

open Keccak Frodo Quad Wide

namespace Sponge2

/-- The lane of a state that half `h` of register `r` has. -/
private def lane (r h : Nat) : Nat := if r < 10 then r % 5 + 10 * (r / 5) + 5 * h else r + 10

/-- The registers have the fifty words `S`, the first state and then the second. -/
private def Has (z : BitVec 5 → BitVec 512) (S : Nat → BitVec 64) : Prop :=
  ∀ r l h, r < 15 → l < 2 → h < 2 → half (zlane (z (BitVec.ofNat 5 r)) l) h = S (25 * l + lane r h)

private theorem Has.congr {z : BitVec 5 → BitVec 512} {S S' : Nat → BitVec 64} (h : Has z S)
    (he : ∀ i, i < 50 → S i = S' i) : Has z S' := fun r l k hr hl hk =>
  (h r l k hr hl hk).trans (he _ (by unfold lane; split <;> omega))

/-- A list: what it may load and store, whether the registers have the states before it, the terms
of the fifty words after it, and the words that are stored before and after it, from word `sh`. -/
private structure Job where
  c : Cfg
  held : Bool := true
  W : Nat → KT := .atom
  sh : Nat := 0
  n0 : Nat := 0

/-- The terms before the list. -/
private def Job.start (j : Job) : Sym where
  z r l h := if j.held ∧ r < 15 then .atom (25 * l + lane r h) else .atom (80 + 4 * r + 2 * l + h)
  st i := if i < j.n0 then some (.atom (j.sh + i)) else none

/-- The list runs on terms and leaves those of the job. -/
private def Job.ok (j : Job) (is : List instruction) : Bool :=
  match run j.c is j.start with
  | some σ =>
    KT.eqvAllAt 210 300 ((List.range 60).map fun n => σ.z (n / 4) (n / 2 % 2) (n % 2))
        ((List.range 60).map fun n => j.W (25 * (n / 2 % 2) + lane (n / 4) (n % 2))) &&
      decide (j.sh + j.c.stores ≤ 50 ∧ j.n0 ≤ j.c.stores) && (List.range j.c.stores).all fun i =>
        match σ.st i with
        | some (.atom n) => Nat.beq n (j.sh + i)
        | _ => false
  | none => false

private structure Did (j : Job) (v x : wide_state) : Prop where
  regs : x.regs = v.regs
  mem : j.c.stores = 0 → x.mem = v.mem
  out : agrees_outside [(v.regs j.c.base, 8 * j.c.stores)] v.mem x.mem
  vals : ∀ g : Nat → BitVec 64, ∃ ρ : Nat → BitVec 64, (∀ n, n < 80 → ρ n = g n) ∧
    ((j.held = true → Has v.zmm g) →
      (∀ b i, i < j.c.loads b → wordAt (v.regs b) i v.mem = (j.c.term b i).eval ρ) →
      (∀ i, i < j.n0 → wordAt (v.regs j.c.base) i v.mem = g (j.sh + i)) →
      Has x.zmm (fun i => (j.W i).eval ρ) ∧
        ∀ i, i < j.c.stores → wordAt (v.regs j.c.base) i x.mem = g (j.sh + i))

variable {pc : Nat} {sp : BitVec 64} {rr ws : List (BitVec 64 × Nat)} {v : wide_state}

private theorem run_append (a b : List instruction) (v : wide_state) :
    wide_run (a ++ b) v = wide_run b (wide_run a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih => exact ih _

/-- A list of vector instructions between general ones that have no event. -/
private theorem block (j : Job) {l : List instruction} (pre tail : List instruction) (n : Nat)
    (hok : (decide (l = pre ++ ((l.drop pre.length).take n ++ tail)) &&
      j.ok ((l.drop pre.length).take n)) = true)
    (hpre : (wide_run pre v).ev = v.ev) (htail : ∀ x, (wide_run tail x).ev = x.ev)
    (hb : Bounds j.c (wide_run pre v).regs rr ws) {R : wide_state → Prop}
    (hR : ∀ x, Did j (wide_run pre v) x → R (wide_run tail x)) :
    reaches ⟨pc, sp, 0⟩ rr ws (.run l) v R := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hl, hok⟩ := hok
  generalize (l.drop pre.length).take n = is at hl hok
  subst hl
  unfold Job.ok at hok
  split at hok
  case h_2 => cases hok
  rename_i σ hσ
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨heq, hsh, hn0⟩, hst⟩ := hok
  have ran := run_sound (v := wide_run pre v) hσ
  refine reaches_run ws (by rw [run_append, run_append, htail, wide_run_ev, hpre])
    (ran.bounds rr ws hb) (fun _ h => ⟨h, no_overlap_empty _ _⟩) fun _ => ?_
  rw [run_append, run_append]
  generalize wide_run pre v = y at *
  refine hR _ ⟨ran.regs, ran.mem, wide_trace_agrees (ran.bounds rr _ ⟨hb.loads, fun i hi =>
    inside_offset List.mem_cons_self (by omega)⟩), fun g => ⟨fun n => if n < 80 then g n else
      half (zlane (y.zmm (BitVec.ofNat 5 ((n - 80) / 4))) (n / 2 % 2)) (n % 2),
    fun n hn => ite_eq_left hn, fun hh hld h0 => ?_⟩⟩
  have hv := ran.vals _ ⟨fun r l h hl hk => ?_, fun _ => hld, fun i t _ ht => ?_⟩
  · refine ⟨fun r l h hr hl hk => ?_, fun i hi => ?_⟩
    · have h1 := KT.eqvAllAt_sound heq
      simp only [List.map_map, List.map_inj_left, List.mem_range, Function.comp] at h1
      have h2 := hv.z (BitVec.ofNat 5 r) l h hl hk
      have h3 := fun ρ => h1 ρ (4 * r + 2 * l + h) (by omega)
      rw [show (4 * r + 2 * l + h) / 4 = r by omega, show (4 * r + 2 * l + h) / 2 % 2 = l by omega,
        show (4 * r + 2 * l + h) % 2 = h by omega] at h3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h3] at h2
      exact h2
    · have h1 := hst i hi
      split at h1
      case h_2 => cases h1
      rename_i n hn
      rw [← ran.regs, hv.st i _ (by omega) hn, Nat.eq_of_beq_eq_true h1]
      exact ite_eq_left (by omega)
  · simp only [Job.start]
    split
    · rename_i hr
      have h1 := hh hr.1 r.toNat l h hr.2 hl hk
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
      exact h1.trans (ite_eq_left (by unfold lane; split <;> omega)).symm
    · rw [KT.eval, ite_eq_right (by omega),
        show (80 + 4 * r.toNat + 2 * l + h - 80) / 4 = r.toNat by omega,
        show (80 + 4 * r.toNat + 2 * l + h) / 2 % 2 = l by omega,
        show (80 + 4 * r.toNat + 2 * l + h) % 2 = h by omega, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  · simp only [Job.start] at ht
    split at ht <;> cases ht
    exact (h0 i ‹_›).trans (ite_eq_left (by omega)).symm

/-- A list without events. -/
private theorem quiet {l : List instruction} {R : wide_state → Prop} (h : (wide_run l v).ev = v.ev)
    (hR : R (wide_run l v)) : reaches ⟨pc, sp, 0⟩ rr ws (.run l) v R :=
  reaches_run (evs := []) [] h (trace_within_nil _ _) nofun fun _ => hR

private theorem then_ {s : site} {p q : prog} {R : wide_state → Prop}
    (h : reaches s rr ws p v fun x => reaches s rr ws q x R) : reaches s rr ws (.seq p q) v R :=
  reaches_seq h fun _ _ h => h

/-! ## Absorbing -/

/-- The words `lo` to `hi - 1` of the input added to the first state. -/
private def inJob (lo hi : Nat) : Job where
  c := { loads := fun b => if b = 2#4 then hi else 0, term := fun _ i => .atom (50 + i) }
  W i := if lo ≤ i ∧ i < hi then .xor (.atom i) (.atom (50 + i)) else .atom i

private theorem in_bounds {lo hi : Nat} {r : BitVec 4 → BitVec 64}
    (hin : ∀ off k, off + k ≤ 8 * hi → inside (r 2#4 + BitVec.ofNat 64 off) k rr) :
    Bounds (inJob lo hi).c r rr ws := by
  refine ⟨fun b off k hk h => ?_, nofun⟩
  simp only [inJob] at h
  split at h
  · subst b
    exact hin off k h
  · omega

private theorem in_did {lo hi : Nat} {x : wide_state} (h : Did (inJob lo hi) v x) (hhi : hi ≤ 25)
    {S : Nat → BitVec 64} (hS : Has v.zmm S) :
    Has x.zmm fun i => if lo ≤ i ∧ i < hi then S i ^^^ wordAt (v.regs 2#4) i v.mem else S i := by
  obtain ⟨ρ, hρ, hv⟩ := h.vals fun n => if n < 50 then S n else wordAt (v.regs 2#4) (n - 50) v.mem
  have h1 : ∀ i, i < 50 → ρ i = S i := fun i hi => (hρ i (by omega)).trans (ite_eq_left hi)
  have h2 : ∀ i, i < hi → ρ (50 + i) = wordAt (v.regs 2#4) i v.mem := fun i hi => by
    rw [hρ _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine (hv (fun _ => hS.congr fun i hi => (ite_eq_left hi).symm) (fun b i hi => ?_) nofun).1.congr
    fun i hi => ?_
  · simp only [inJob] at hi
    split at hi
    · subst b
      exact (h2 i hi).symm
    · omega
  · simp only [inJob]
    split
    · rw [← h1 i hi, ← h2 i (by omega)]
      rfl
    · exact h1 i hi

private theorem absorb {ri a b c d : Nat} (hri : ri = 0 ∨ ri = 17 ∨ ri = 21)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (8 * ri)) (hz : v.zf = some (decide (v.regs 9#4 = 0#64)))
    (hin : ∀ off k, off + k ≤ 8 * ri → inside (v.regs 2#4 + BitVec.ofNat 64 off) k rr) :
    reaches ⟨pc, sp, 0⟩ rr ws (.skip false a b (.seq (.run frodo_sponge2_2)
      (.seq (.skip true c d (.run frodo_sponge2_3)) (.run frodo_sponge2_4)))) v fun w =>
      w.regs 2#4 = v.regs 2#4 + v.regs 9#4 ∧ w.mem = v.mem ∧ ∀ S, Has v.zmm S →
        Has w.zmm fun i => if i < ri then S i ^^^ wordAt (v.regs 2#4) i v.mem else S i := by
  rcases hri with rfl | hri
  · exact reaches_over (by rw [hz, h9]; rfl) ⟨by rw [h9]; exact (BitVec.add_zero _).symm, rfl,
      fun _ h => h⟩
  refine reaches_into (by rw [hz, h9]; rcases hri with rfl | rfl <;> rfl) (then_ ?_)
  refine block (inJob 0 17) [] [CMP (R 9) (Imm32 168)] 27 (by decide +kernel) rfl (fun _ => rfl)
    ?_ fun x hx => ?_
  · exact in_bounds fun off k h => hin off k (by omega)
  refine then_ ?_
  have xr : x.regs = v.regs := hx.regs
  have xm : x.mem = v.mem := hx.mem rfl
  have hzf : (wide_run [CMP (R 9) (Imm32 168)] x).zf = some (decide (x.regs 9#4 = 168#64)) := rfl
  rw [xr, h9] at hzf
  rcases hri with rfl | rfl
  · exact reaches_over hzf (quiet rfl ⟨by rw [← xr]; rfl, xm, fun S hS =>
      (in_did hx (by decide) hS).congr fun i _ => by simp only [Nat.zero_le, true_and]; rfl⟩)
  · refine reaches_into hzf ?_
    refine block (inJob 17 21) [] [] 10 (by decide +kernel) rfl (fun _ => rfl)
      ?_ fun y hy => ?_
    · exact in_bounds (r := x.regs) (xr ▸ hin :)
    refine quiet rfl ?_
    have yr : y.regs = x.regs := hy.regs
    refine ⟨by rw [← xr, ← yr]; rfl, (hy.mem rfl).trans xm, fun S hS =>
      (in_did hy (by decide) (in_did hx (by decide) hS)).congr fun i _ => ?_⟩
    show (if 17 ≤ i ∧ i < 21 then (if 0 ≤ i ∧ i < 17 then S i ^^^ wordAt (v.regs 2#4) i v.mem
      else S i) ^^^ wordAt (x.regs 2#4) i x.mem else
        if 0 ≤ i ∧ i < 17 then S i ^^^ wordAt (v.regs 2#4) i v.mem else S i) = _
    rw [xr, xm]
    split <;> split <;> split <;> first | rfl | omega

/-! ## The permutation -/

/-- The count of rotation at word `i` of the table. -/
private def turn (i : Nat) : Nat :=
  rho_offsets.getD (pi_source (i / 4 % 5 + 5 * (2 * (i / 20) + i % 2))) 0

/-- A round of both states. -/
private def roundJob : Job where
  c := { loads := fun b => if b = 6#4 then 40 else if b = 0#4 then 4 else 0
         term := fun b i =>
           if b = 6#4 then .const (turn i) else if i % 2 = 0 then .atom 50 else .const 0 }
  W i := roundT (fun k => .atom (25 * (i / 25) + k)) (.atom 50) (i % 25)

/-- The fifty words of two states. -/
private def both (T : Nat → List (BitVec 64)) (i : Nat) : BitVec 64 := nth (i % 25) (T (i / 25))

private theorem table_turn : ∀ i, i < 40 → nth i sponge2_table = BitVec.ofNat 64 (turn i) := by
  decide +kernel

private theorem table_round {u i : Nat} (hu : u < 24) (hi : i < 4) :
    nth (40 + 4 * u + i) sponge2_table = if i % 2 = 0 then round_constant u else 0#64 := by
  rw [sponge2_table, nth_append_right _ _ (by simp; omega), List.length_map, List.length_range,
    nth_map_range _ (by omega), show (40 + 4 * u + i - 40) % 2 = i % 2 by omega,
    show (40 + 4 * u + i - 40) / 4 = u by omega, round_constant_eq u hu]

private theorem permute {a b : Nat} {t : BitVec 64} (ht : (t, 1088) ∈ rr) (h6 : v.regs 6#4 = t)
    (h0 : v.regs 0#4 = t + 320#64) (h11 : v.regs 11#4 = t + 1088#64) :
    reaches ⟨pc, sp, 0⟩ rr ws (.loop a b (.run frodo_sponge2_6)) v fun w => w.mem = v.mem ∧
      (memory_words t 136 v.mem = sponge2_table → ∀ T, (∀ s, (T s).length = 25) →
        Has v.zmm (both T) → Has w.zmm (both fun s => keccak_f (T s))) := by
  simp only [keccak_f_eq]
  refine reaches_imp (reaches_loop (n := 24) (fun u r z m => r 6#4 = t ∧ r 11#4 = t + 1088#64 ∧
    r 0#4 = t + BitVec.ofNat 64 (320 + 32 * u) ∧ m = v.mem ∧
      (memory_words t 136 v.mem = sponge2_table → ∀ T, (∀ s, (T s).length = 25) →
        Has v.zmm (both T) → Has z (both fun s => keccak u (T s)))) (by decide) ?_
    ⟨h6, h11, h0, rfl, fun _ _ _ h => h⟩) fun _ _ h => h.2.2.2
  rintro u x hu ⟨x6, x11, x0, xm, xv⟩
  refine block roundJob [] [ADD (R 0) (Imm8 32), CMP (R 0) (R 11)] 86 (by decide +kernel) rfl
    (fun _ => rfl) ⟨fun b off k hk h => ?_, nofun⟩ fun y hy => ?_
  · show inside (x.regs b + _) k rr
    simp only [roundJob] at h
    split at h
    · rw [‹b = _›, x6]
      exact inside_offset ht (by omega)
    · split at h
      · rw [‹b = 0#4›, x0, Arm.add_ofNat_add_ofNat]
        exact inside_offset ht (by omega)
      · omega
  have yr : y.regs = x.regs := hy.regs
  have y0 : y.regs 0#4 + 32#64 = t + BitVec.ofNat 64 (320 + 32 * (u + 1)) := by
    rw [yr, x0, Arm.add_ofNat_add_ofNat]
    rfl
  refine ⟨⟨(congrFun yr _).trans x6, (congrFun yr _).trans x11, y0, (hy.mem rfl).trans xm,
    fun htab T hT hS => ?_⟩, ?_⟩
  · obtain ⟨ρ, hρ, hv⟩ := hy.vals fun n =>
      if n < 50 then both (fun s => keccak u (T s)) n else round_constant u
    have hrc : ρ 50 = round_constant u := hρ 50 (by decide)
    refine (hv (fun _ => (xv htab T hT hS).congr fun i hi => (ite_eq_left hi).symm)
      (fun b i hi => ?_) nofun).1.congr fun i hi => ?_
    · show wordAt (x.regs b) i x.mem = _
      simp only [roundJob] at hi ⊢
      split at hi
      · rw [ite_eq_left ‹_›, ‹b = _›, x6, xm, KT.eval, ← table_turn i hi, ← htab,
          nth_memory_words _ _ (by omega)]
      · split at hi
        · have h1 := table_round hu hi
          rw [← htab, nth_memory_words _ _ (by omega)] at h1
          rw [ite_eq_right ‹_›, ‹b = 0#4›, x0, xm, wordAt, Arm.add_ofNat_add_ofNat,
            show 320 + 32 * u + 8 * i = 8 * (40 + 4 * u + i) by omega, h1, ← hrc]
          split <;> rfl
        · omega
    · have h1 := eval_roundT ρ (fun k => .atom (25 * (i / 25) + k)) (rc := .atom 50) hrc
      rw [lanes_congr (g := fun k => nth k (keccak u (T (i / 25)))) fun k hk => by
        rw [KT.eval, hρ _ (by omega), ite_eq_left (by omega), both,
          show (25 * (i / 25) + k) % 25 = k by omega,
          show (25 * (i / 25) + k) / 25 = i / 25 by omega],
        lanes_nth (length_keccak (hT _) u)] at h1
      rw [both, keccak, ← h1, nth_map_range _ (Nat.mod_lt _ (by decide))]
      rfl
  · show some (decide (y.regs 0#4 + 32#64 = y.regs 11#4)) = _
    rw [y0, yr, x11]
    simp only [BitVec.add_right_inj, Option.some.injEq, decide_eq_decide]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-! ## Squeezing -/

/-- The words `lo` to `hi - 1` from word `sh` of the states stored at register `b`. -/
private def outJob (b : BitVec 4) (sh lo hi : Nat) : Job where
  c := { loads := fun _ => 0, term := fun _ _ => .const 0, base := b, stores := hi }
  sh := sh
  n0 := lo

private theorem out_did {b : BitVec 4} {sh lo hi : Nat} {x : wide_state}
    (h : Did (outJob b sh lo hi) v x) {S : Nat → BitVec 64} (hS : Has v.zmm S)
    (h0 : ∀ i, i < lo → wordAt (v.regs b) i v.mem = S (sh + i)) :
    Has x.zmm S ∧ ∀ i, i < hi → wordAt (v.regs b) i x.mem = S (sh + i) := by
  obtain ⟨ρ, hρ, hv⟩ := h.vals S
  have h1 := hv (fun _ => hS) nofun h0
  exact ⟨h1.1.congr fun i hi => hρ i (by omega), h1.2⟩

private theorem out_bounds {b : BitVec 4} {sh lo hi : Nat} {r : BitVec 4 → BitVec 64}
    (h : ∀ i, i < hi → inside (r b + BitVec.ofNat 64 (8 * i)) 8 ws) :
    Bounds (outJob b sh lo hi).c r rr ws :=
  ⟨fun _ _ _ hk h => absurd (show _ ≤ 0 from h) (by omega), h⟩

private theorem squeeze {ro a b c d : Nat} (hro : ro = 0 ∨ ro = 17 ∨ ro = 21)
    (h10 : v.regs 10#4 = BitVec.ofNat 64 (8 * ro)) (hz : v.zf = some (decide (v.regs 10#4 = 0#64)))
    (hin : ∀ i, i < ro → inside (v.regs 1#4 + BitVec.ofNat 64 (8 * i)) 8 ws) :
    reaches ⟨pc, sp, 0⟩ rr ws (.skip false a b (.seq (.run frodo_sponge2_8)
      (.seq (.skip true c d (.run frodo_sponge2_9)) (.run frodo_sponge2_10)))) v fun w =>
      w.regs 1#4 = v.regs 1#4 + v.regs 10#4 ∧ agrees_outside [(v.regs 1#4, 8 * ro)] v.mem w.mem ∧
        ∀ S, Has v.zmm S →
          Has w.zmm S ∧ ∀ i, i < ro → wordAt (v.regs 1#4) i w.mem = S (25 + i) := by
  rcases hro with rfl | hro
  · exact reaches_over (by rw [hz, h10]; rfl) ⟨by rw [h10]; exact (BitVec.add_zero _).symm,
      agrees_outside_refl _ _, fun _ h => ⟨h, nofun⟩⟩
  refine reaches_into (by rw [hz, h10]; rcases hro with rfl | rfl <;> rfl) (then_ ?_)
  refine block (outJob 1#4 25 0 17) [] [CMP (R 10) (Imm32 168)] 34 (by decide +kernel) rfl
    (fun _ => rfl) ?_ fun x hx => ?_
  · exact out_bounds fun i h => hin i (by omega)
  refine then_ ?_
  have xr : x.regs = v.regs := hx.regs
  have hzf : (wide_run [CMP (R 10) (Imm32 168)] x).zf = some (decide (x.regs 10#4 = 168#64)) := rfl
  rw [xr, h10] at hzf
  rcases hro with rfl | rfl
  · exact reaches_over hzf (quiet rfl ⟨by rw [← xr]; rfl, hx.out, fun S hS => out_did hx hS nofun⟩)
  · refine reaches_into hzf ?_
    refine block (outJob 1#4 25 17 21) [] [] 11 (by decide +kernel) rfl
      (fun _ => rfl) ?_ fun y hy => ?_
    · exact out_bounds (r := x.regs) (xr ▸ hin :)
    refine quiet rfl ?_
    have yr : y.regs = x.regs := hy.regs
    have xo : agrees_outside [(v.regs 1#4, 8 * 17)] v.mem x.mem := hx.out
    have yo : agrees_outside [(x.regs 1#4, 8 * 21)] x.mem y.mem := hy.out
    refine ⟨by rw [← xr, ← yr]; rfl, agrees_outside_trans (agrees_outside_within xo ?_) (xr ▸ yo),
      fun S hS => ?_⟩
    · exact List.forall_mem_singleton.2 fun b ⟨i, hi, hb⟩ =>
        ⟨_, List.mem_cons_self, i, Nat.lt_trans hi (by decide : 8 * 17 < 8 * 21), hb⟩
    · have h1 := out_did hx hS nofun
      have h2 : ∀ i, i < 17 → wordAt (x.regs 1#4) i x.mem = S (25 + i) := xr ▸ h1.2
      have h3 : _ ∧ ∀ i, i < 21 → wordAt (x.regs 1#4) i y.mem = S (25 + i) := out_did hy h1.1 h2
      exact xr ▸ h3

/-! ## A call -/

private def loadJob : Job where
  c := { loads := fun b => if b = 7#4 then 50 else 0, term := fun _ => .atom }
  held := false

/-- The two states after `u` blocks. -/
private def states (st input : BitVec 64) (ri : Nat) (m : Memory) (u s : Nat) : List (BitVec 64) :=
  if s = 0 then absorb_words ri (memory_words st 25 m) (fun t => wordAt input t m) u
  else iter_p (memory_words (st + BitVec.ofNat 64 (200 * 1)) 25 m) u

private theorem length_states (st input : BitVec 64) (ri : Nat) (m : Memory) (u s : Nat) :
    (states st input ri m u s).length = 25 := by
  unfold states
  split <;> cases u <;> first | exact memory_words_length _ _ _ | exact length_keccak_f _

/-- What a call leaves, where the table is in the memory. -/
private def Post (st table input out : BitVec 64) (nb ri ro : Nat) (m : Memory)
    (z : BitVec 5 → BitVec 512) (m' : Memory) : Prop :=
  high_zero z ∧ (memory_words table 136 m = sponge2_table →
    (∀ i, i < 50 → wordAt st i m' = both (states st input ri m nb) i) ∧
      ∀ k l, k < nb → l < ro → wordAt out (ro * k + l) m' = nth l (states st input ri m (k + 1) 1))

private theorem call {st table input out : BitVec 64} {nb ri ro len : Nat} (pc : Nat)
    (hnb : 1 ≤ nb ∧ nb ≤ 1024) (hri : ri = 0 ∨ ri = 17 ∨ ri = 21)
    (hro : ro = 0 ∨ ro = 17 ∨ ro = 21)
    (hs : separate pc len sp [(table, 1088), (input, nb * (8 * ri))]
      [(st, 400), (out, nb * (8 * ro))]) (v : wide_state)
    (hc : called [st, table, input, out, BitVec.ofNat 64 nb,
      BitVec.ofNat 64 (8 * ri + 2 ^ 16 * (8 * ro))] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(table, 1088), (input, nb * (8 * ri)), (st, 400)]
      [(st, 400), (out, nb * (8 * ro))] frodo_sponge2_prog v fun w =>
      abi_kept v w ∧ Post st table input out nb ri ro v.mem w.zmm w.mem := by
  obtain ⟨h7, h6, h2, h1, h8, h9, -⟩ : v.regs 7#4 = st ∧ v.regs 6#4 = table ∧ v.regs 2#4 = input ∧
      v.regs 1#4 = out ∧ v.regs 8#4 = BitVec.ofNat 64 nb ∧
      v.regs 9#4 = BitVec.ofNat 64 (8 * ri + 2 ^ 16 * (8 * ro)) ∧ True := by
    simpa only [arg_regs, List.length_cons, List.length_nil, List.take, List.map, List.cons.injEq]
      using hc.2
  have hro' := hs.2.2 (out, nb * (8 * ro)) (by simp)
  refine reaches_imp ?_ fun w hw h => ⟨runs_keeps_abi hw (by decide +kernel), h⟩
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    (r 7#4 = st ∧ r 6#4 = table ∧ r 11#4 = table + 1088#64 ∧ r 9#4 = BitVec.ofNat 64 (8 * ri) ∧
      r 10#4 = BitVec.ofNat 64 (8 * ro)) ∧ r 2#4 = input + BitVec.ofNat 64 (8 * (ri * u)) ∧
    r 1#4 = out + BitVec.ofNat 64 (8 * (ro * u)) ∧ r 8#4 = BitVec.ofNat 64 (nb - u) ∧
    agrees_outside [(out, nb * (8 * ro))] v.mem m ∧
    (memory_words table 136 v.mem = sponge2_table → Has z (both (states st input ri v.mem u)) ∧
      ∀ k l, k < u → l < ro → wordAt out (ro * k + l) m = nth l (states st input ri v.mem (k + 1) 1))
  refine then_ ?_
  refine block loadJob (frodo_sponge2_0.take 4) [] 75 (by decide +kernel) rfl (fun _ => rfl)
    ⟨fun b off k hk h => ?_, nofun⟩ fun x hx => reaches_seq (reaches_loop (n := nb) I hnb.1 ?_ ?_)
      fun y _ ⟨⟨y7, _⟩, _, _, _, _, yv⟩ => then_ ?_
  · simp only [loadJob] at h
    split at h
    · subst b
      show inside (v.regs 7#4 + _) _ _
      rw [h7]
      exact inside_offset (n := 400) (by simp) h
    · omega
  · -- A block: absorb, permute, squeeze and count.
    rintro u y hu ⟨⟨y7, y6, y11, y9, y10⟩, y2, y1, y8, ym, yv⟩
    have hi : 8 * (ri * u) + 8 * ri ≤ nb * (8 * ri) := by rcases hri with rfl | rfl | rfl <;> omega
    have ho : 8 * (ro * u) + 8 * ro ≤ nb * (8 * ro) ∧ nb * (8 * ro) ≤ 2 ^ 20 := by
      rcases hro with rfl | rfl | rfl <;> omega
    refine reaches_imp (M := fun w => (w.regs 2#4 = _ ∧ w.regs 1#4 = _ ∧ w.regs 8#4 = _ ∧ _) ∧ _) ?_
      fun w hw h => ⟨⟨⟨(runs_keeps_gpr hw (by decide +kernel)).trans y7,
        (runs_keeps_gpr hw (by decide +kernel)).trans y6,
        (runs_keeps_gpr hw (by decide +kernel)).trans y11,
        (runs_keeps_gpr hw (by decide +kernel)).trans y9,
        (runs_keeps_gpr hw (by decide +kernel)).trans y10⟩, h.1⟩, h.2⟩
    refine then_ (quiet rfl (reaches_seq (absorb hri y9 rfl fun off k h => ?_)
      fun a ra ⟨a2, am, av⟩ => ?_))
    · show inside (y.regs 2#4 + _) _ _
      rw [y2, Arm.add_ofNat_add_ofNat]
      exact inside_offset (n := nb * (8 * ri)) (by simp) (by omega)
    have ak : ∀ r : BitVec 4, r ≠ 2#4 → a.regs r = y.regs r := fun r hr =>
      runs_keeps_gpr ra (by revert r; decide +kernel)
    have a6 := (ak 6#4 (by decide)).trans y6
    refine then_ (quiet rfl (reaches_seq (permute (t := table) (by simp) a6
      (congrArg (· + 320#64) a6) ((ak 11#4 (by decide)).trans y11)) fun b rb ⟨bm, bv⟩ => ?_))
    have bk : ∀ r : BitVec 4, r ≠ 0#4 → b.regs r = a.regs r := fun r hr =>
      (runs_keeps_gpr rb (by revert r; decide +kernel)).trans
        (wide_run_keeps_gpr (by revert r; decide +kernel) a)
    have b1 := (bk 1#4 (by decide)).trans ((ak 1#4 (by decide)).trans y1)
    have b10 := (bk 10#4 (by decide)).trans ((ak 10#4 (by decide)).trans y10)
    refine then_ (quiet rfl (reaches_seq (squeeze hro b10 rfl fun i h => ?_)
      fun c rc ⟨c1, cm, cv⟩ => quiet rfl ?_))
    · show inside (b.regs 1#4 + _) _ _
      rw [b1, Arm.add_ofNat_add_ofNat]
      exact inside_offset (n := nb * (8 * ro)) (by simp) (by omega)
    have ck : ∀ r : BitVec 4, r ≠ 1#4 → c.regs r = b.regs r := fun r hr =>
      runs_keeps_gpr rc (by revert r; decide +kernel)
    have c8 : c.regs 8#4 - 1#64 = BitVec.ofNat 64 (nb - (u + 1)) := by
      rw [ck _ (by decide), bk _ (by decide), ak _ (by decide), y8,
        show nb - u = nb - (u + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    replace a2 : a.regs 2#4 = y.regs 2#4 + y.regs 9#4 := a2
    replace c1 : c.regs 1#4 = b.regs 1#4 + b.regs 10#4 := c1
    replace am : a.mem = y.mem := am
    replace cm : agrees_outside [(b.regs 1#4, 8 * ro)] b.mem c.mem := cm
    rw [b1, show b.mem = y.mem from bm.trans am] at cm
    refine ⟨⟨?_, ?_, c8, agrees_outside_trans ym (agrees_outside_within cm
      (List.forall_mem_singleton.2 fun _ h => ⟨_, List.mem_cons_self, in_region_of_part ho.1 h⟩)),
      fun ht => ?_⟩, ?_⟩
    · show c.regs 2#4 = _
      rw [ck _ (by decide), bk _ (by decide), a2, y2, y9, Arm.add_ofNat_add_ofNat, Nat.mul_succ ri,
        Nat.mul_add]
    · show c.regs 1#4 = _
      rw [c1, b1, b10, Arm.add_ofNat_add_ofNat, Nat.mul_succ ro, Nat.mul_add]
    · have hb := bv (by
          rw [show (wide_run frodo_sponge2_5 a).mem = y.mem from am, ← ht]
          exact memory_words_of_agrees_outside ym _ _
            (List.forall_mem_singleton.2 (hro' _ (by simp))))
        (fun s => if s = 0 then xor_words ri (states st input ri v.mem u 0)
          fun l => wordAt input (ri * u + l) v.mem else states st input ri v.mem u s)
        (fun s => by
          split
          · exact length_lanes _
          · exact length_states ..)
        ((av _ (yv ht).1).congr fun i hi => by
          show (if i < ri then _ ^^^ wordAt (y.regs 2#4) i y.mem else _) = _
          by_cases h25 : i < 25
          · simp only [both, Nat.div_eq_of_lt h25, Nat.mod_eq_of_lt h25, ite_true, xor_words,
              nth_lanes _ h25]
            refine ite_congr rfl (fun hlt => congrArg _ ?_) fun _ => rfl
            rw [y2, wordAt, Arm.add_ofNat_add_ofNat, ← Nat.mul_add]
            exact load64_of_agrees_outside_offset ym
              (List.forall_mem_singleton.2 (hro' (input, nb * (8 * ri)) (by simp))) _ (by omega)
          · rw [ite_eq_right (by omega), both, both, ite_eq_right (by omega)])
      obtain ⟨c1, c2⟩ := cv (both (states st input ri v.mem (u + 1))) (hb.congr fun i _ => by
        by_cases h0 : i / 25 = 0 <;>
          simp only [both, states, h0, ite_true, ite_false, absorb_words, iter_p])
      refine ⟨c1, fun k l hk hl => ?_⟩
      show wordAt out _ c.mem = _
      by_cases hku : k = u
      · have h3 : wordAt (b.regs 1#4) l c.mem = _ := c2 l hl
        rw [b1, wordAt, Arm.add_ofNat_add_ofNat, ← Nat.mul_add, both,
          show (25 + l) % 25 = l by omega, show (25 + l) / 25 = 1 by omega] at h3
        exact hku ▸ h3
      · have hle : ro * k + ro ≤ ro * u := Nat.mul_le_mul_left ro (show k + 1 ≤ u by omega)
        exact (load64_of_agrees_outside_part cm _ (by omega) (by omega) (by omega)).trans
          ((yv ht).2 k l (by omega) hl)
    · show some (decide (c.regs 8#4 - 1#64 = 0#64)) = _
      rw [c8, Option.some.injEq, decide_eq_decide, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
  · -- The state at the head of the loop.
    show I 0 x.regs x.zmm x.mem
    rw [hx.regs, hx.mem rfl]
    refine ⟨⟨h7, h6, congrArg (· + 1088#64) h6, ?_, ?_⟩, h2.trans (BitVec.add_zero _).symm,
      h1.trans (BitVec.add_zero _).symm, h8, agrees_outside_refl _ _, fun _ => ⟨?_, nofun⟩⟩
    · show v.regs 9#4 &&& 255#64 = _
      rw [h9]
      rcases hri with rfl | rfl | rfl <;> rcases hro with rfl | rfl | rfl <;> rfl
    · show v.regs 9#4 >>> 16 = _
      rw [h9]
      rcases hri with rfl | rfl | rfl <;> rcases hro with rfl | rfl | rfl <;> rfl
    · obtain ⟨ρ, hρ, hv⟩ := hx.vals fun i => wordAt st i v.mem
      refine (hv nofun (fun b i hi => ?_) nofun).1.congr fun i hi => (hρ i (by omega)).trans ?_
      · simp only [loadJob] at hi
        split at hi
        · subst b
          exact (h7 ▸ hρ i (by omega) :).symm
        · omega
      · have hm : i % 25 < 25 := Nat.mod_lt _ (by decide)
        unfold both states
        split
        · rw [absorb_words, nth_memory_words _ _ hm, Nat.mod_eq_of_lt (by omega)]
        · rw [iter_p, nth_memory_words _ _ hm, Arm.add_ofNat_add_ofNat,
            show 200 * 1 + 8 * (i % 25) = 8 * i by omega]
  · -- The states stored, and the registers cleared.
    refine block (outJob 7#4 0 0 50) [] [] 85 (by decide +kernel) rfl (fun _ => rfl)
      (out_bounds (r := y.regs) fun i h => y7 ▸ inside_offset (n := 400) (by simp) (by omega))
      fun z hz => reaches_imp (leave_evex_run _ _ _ z) fun w _ ⟨w0, _, wm⟩ => ⟨w0, fun ht => ?_⟩
    have zo : agrees_outside [(y.regs 7#4, 400)] y.mem z.mem := hz.out
    have zv : ∀ i, i < 50 → wordAt (y.regs 7#4) i z.mem = _ := (out_did hz (yv ht).1 nofun).2
    rw [y7] at zo zv
    rw [wm]
    refine ⟨fun i hi => (zv i hi).trans (by rw [Nat.zero_add]), fun k l hk hl =>
      (load64_of_agrees_outside_offset (n := nb * (8 * ro)) zo (List.forall_mem_singleton.2
        (no_overlap_symm (List.pairwise_pair.1 hs.2.1))) _ ?_).trans ((yv ht).2 k l hk hl)⟩
    rcases hro with rfl | rfl | rfl <;> omega

private theorem words {r : Nat} (h : r = 0 ∨ r = 136 ∨ r = 168) :
    ∃ w, r = 8 * w ∧ (w = 0 ∨ w = 17 ∨ w = 21) := ⟨r / 8, by omega⟩

end Sponge2

open Sponge2

/-- A call absorbs into the first state where the rate of the input is not zero, writes the output
of the second where the rate of the output is not zero, and permutes the second once for each
block. -/
theorem FRODO_SPONGE2_SUBROUTINE_CORRECT : sponge2_correct frodo_sponge2_mc := by
  intro st table input out nb rin rout A P pc sp ra ⟨h1, h2, hi, ho⟩ hs
  obtain ⟨ri, rfl, hri⟩ := words hi
  obtain ⟨ro, rfl, hro⟩ := words ho
  refine prog_correct frodo_sponge2_mc_bridge frodo_sponge2_ok rfl _ _ hs.1
    (call pc ⟨h1, h2⟩ hri hro hs) ?_
  rintro m z m' ⟨rfl, rfl, ht⟩ ⟨hz, h⟩
  obtain ⟨hst, hout⟩ := h ht
  have hg : ∀ s, s < 2 → group (memory_words st 50 m') s = states st input ri m nb s := by
    intro s hs
    rw [group_memory_words _ _ (by omega), ← lanes_nth (length_states st input ri m nb s),
      memory_words_eq_lanes]
    refine lanes_congr fun l hl => ?_
    have h3 := hst (25 * s + l) (by omega)
    rw [both, show (25 * s + l) % 25 = l by omega, show (25 * s + l) / 25 = s by omega] at h3
    rw [← h3, Arm.add_ofNat_add_ofNat, show 200 * s + 8 * l = 8 * (25 * s + l) by omega]
  rw [hg 0 (by decide), hg 1 (by decide), group_memory_words _ _ (by decide),
    group_memory_words _ _ (by decide), Nat.mul_comm nb, Nat.mul_comm nb]
  refine ⟨hz, fun h0 => ?_, fun _ => squeezed_of_memory hout, rfl⟩
  rw [absorb_blocks_memory (by omega), BitVec.add_zero]
  rfl

theorem FRODO_SPONGE2_SUBROUTINE_SAFE : sponge2_safe frodo_sponge2_mc := by
  refine ⟨fun args pc sp ra => laid_events frodo_sponge2_prog 2353 0 args pc sp sp ra, ?_⟩
  rintro e st table input out nb rin rout pc sp ra _ ⟨h1, h2, hi, ho⟩ hs rfl
  obtain ⟨ri, rfl, hri⟩ := words hi
  obtain ⟨ro, rfl, hro⟩ := words ho
  exact prog_safe frodo_sponge2_mc_bridge frodo_sponge2_ok rfl e hs.1 (call pc ⟨h1, h2⟩ hri hro hs)

end FrodoAsm.X86
