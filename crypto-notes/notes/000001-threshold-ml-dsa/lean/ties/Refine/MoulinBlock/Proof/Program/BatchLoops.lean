import Refine.MoulinBlock.Proof.Program.BatchCalls
/-! # src/program.rs: the loops of the rounds -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Bat
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable {V : View} {R : Run} {p p' : program.Program} {ls ms : List Lab} {h c d n : ℕ}

instance someNoise : Inhabited gadgets.Noise :=
  ⟨⟨default, default, default, ⟨default, default⟩, ⟨default⟩, default, ⟨default, default⟩⟩⟩
def Noises (V : View) (R : Run) (p : program.Program) (l : List gadgets.Noise) (paired : Bool) (cs : ℕ → List Cmp)
    (r level : ℕ) (rw rc : Prop) (ls : List Lab) : Prop := All 238 l fun a N => NoiseIs V R p N a paired (cs a) r level rw rc ls
theorem Noises.mono {l pa cs r lv rw rc} (b : Noises V R p l pa cs r lv rw rc ls) (e : Later R p p') :
    Noises V R p' l pa cs r lv rw rc ls := All.imp b fun _ _ _ x => x.mono e
/-- The candidate that each attempt takes, or 2. -/
def Chosen (V : View) (l : List Usize) : Prop := All 238 l fun a x => x.val = (V.taken (tn a)).elim 2 (·.val)
theorem taken_lt {a : ℕ} {x : Usize} (e : x.val = (V.taken (tn a)).elim 2 (·.val)) :
    (x < moulin_core.dist.CANDIDATES ↔ (V.taken (tn a)).isSome) ∧ ∀ h : x.val < 2, (V.taken (tn a)).getD 0 = ⟨x, h⟩ := by
  unfold moulin_core.dist.CANDIDATES
  cases t : V.taken (tn a) with
  | none => rw [t] at e; simp at e; exact ⟨by simp; scalar_tac, fun h => by omega⟩
  | some j => rw [t] at e; have := j.isLt; exact ⟨by simp; simp at e; scalar_tac, fun _ => Fin.ext e.symm⟩

variable [moulin_unaided.Ext] (T : Told V R) (s : St V R p ls h c) (hc : c + 2 ^ 23 < 2 ^ 31)
include T in
theorem ten : before V 10 <+: plan V := by
  rw [plan, T.valid]; exact before_mono (by norm_num) (show 10 ≤ 12 by norm_num)
include T s hc

/-! ## Noise -/
/-- A loop over the attempts' gadgets before round 10, when no range has opened. -/
theorem noise_sweep {σ : Type} (put : alloc.vec.Vec gadgets.Noise → σ) (body)
    (step : gadgets.Noise → program.Program → Result (gadgets.Noise × program.Program)) {pa pa' cs cs' r r' lv lv' rw rw' rc rc'}
    (f : ℕ → List Lab) {b : Usize} (hb : b.val = 238) {v} (a : Noises V R p v.val pa cs r lv rw rc [])
    (hp : ls ++ each 238 f <+: before V 10)
    (hs : ∀ a < 238, ∀ x q ls c, St V R q ls h c → c + 2 ^ 14 < 2 ^ 31 → NoiseIs V R q x a pa (cs a) r lv rw rc ls →
      ls ++ f a <+: plan V → step x q ⦃ y => Go V R q y.2 ls (f a) h c (2 ^ 14) ∧
        ∃ ms, NoiseIs V R y.2 y.1 a pa' (cs' a) r' lv' rw' rc' ms ⦄)
    (h1 : ∀ it it' (i : Usize) v p', nextOf it = ok (some i, it') → body (it, put v, p') =
      (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v i >>= fun y =>
        step y.1 p' >>= fun z => ok (.cont (it', put (y.2 z.1), z.2))))
    (h2 : ∀ it it' x p', nextOf it = ok (none, it') → body (it, x, p') = ok (.done (x, p'))) :
    loop body (⟨0#usize, b⟩, put v, p) ⦃ y => ∃ v', y.1 = put v' ∧ Go V R p y.2 ls (each 238 f) h c (2 ^ 22) ∧
      Noises V R y.2 v'.val pa' cs' r' lv' rw' rc' [] ⦄ := by
  refine spec_mono (vec_sweep put body step (fun a N q => NoiseIs V R q N a pa (cs a) r lv rw rc [])
    (fun a N q => NoiseIs V R q N a pa' (cs' a) r' lv' rw' rc' []) f (2 ^ 14) hb s a
    (fun _ _ _ _ x e => x.mono e) (fun _ _ _ _ x e => x.mono e) (fun a ha x q st n => ?_) h1 h2) ?_
  · exact spec_mono (hs a ha x q _ _ st (by omega) (n.bare (no_good T.valid (pre_left (pre_each hp ha)) _))
      ((pre_each hp ha).trans (ten T))) fun y ⟨g, _, w⟩ => ⟨g, w.bare List.not_mem_nil⟩
  · rintro y ⟨v', e, g, w⟩; exact ⟨v', e, g.weaken (by omega), w⟩
theorem pairs_loop {v rw rc} {b : Usize} (hb : b.val = 238) (a : Noises V R p v.val false (fun _ => []) 0 0 rw rc [])
    (hp : ls ++ each 238 (fun a => each 14 fun u => pairTies (numOf a u)) <+: before V 10) :
    program.BlockProgram.round_1_loop2 ⟨0#usize, b⟩ v p ⦃ y =>
      Go V R p y.2 ls (each 238 fun a => each 14 fun u => pairTies (numOf a u)) h c (2 ^ 22) ∧
        Noises V R y.2 y.1.val true (fun _ => []) 0 0 False rc [] ⦄ := by
  refine spec_mono (noise_sweep T s hc id _ gadgets.Noise.impl.pairs _ hb a hp (fun a ha x q ls c st hc n hp =>
    spec_mono (noise_pairs T st ha hc n hp) fun _ y => ⟨y.1, _, y.2⟩) (fun _ _ _ _ _ e => ?_) fun _ _ _ _ e => ?_) ?_
  · simp only [program.BlockProgram.round_1_loop2.body, e, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.round_1_loop2.body, e, bind_tc_ok]; rfl
  · rintro y ⟨_, rfl, w⟩; exact w
theorem start_loop {v rc} {b : Usize} (hb : b.val = 238) (a : Noises V R p v.val true (fun _ => []) 0 0 True rc [])
    (hp : ls <+: before V 10) : program.BlockProgram.round_2_loop0 ⟨0#usize, b⟩ v p ⦃ y =>
      Go V R p y.2 ls [] h c (2 ^ 22) ∧ Noises V R y.2 y.1.val true cmpsOf 0 0 True True [] ⦄ := by
  obtain ⟨th, e0, -⟩ := spec_imp_exists (show suite.NOISE ⦃ _ => True ⦄ by
    unfold suite.NOISE moulin_lines.suite.SUITE_18 moulin_core.gauss.Gaussian.plus
    step*)
  refine spec_mono (noise_sweep T s hc id _ (fun N q => gadgets.long.Noise.compare_under N q th) (fun _ => []) hb a
    (by rwa [each_nil, List.append_nil])
    (fun a ha x q ls c st hc n _ => spec_mono (noise_compare T st ha hc n e0) fun _ y => ⟨y.1, _, y.2⟩)
    (fun _ _ _ _ _ e => ?_) fun _ _ _ _ e => ?_) ?_
  · simp only [program.BlockProgram.round_2_loop0.body, e, e0, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.round_2_loop0.body, e, bind_tc_ok]; rfl
  · rintro y ⟨_, rfl, w⟩; rw [each_nil] at w; exact w
variable {x : program.BlockProgram}
theorem compare_spec {r lv rw} (hr : r < 5) (hl : lv = min r 2) (a : Noises V R p x.noise.val true cmpsOf r lv rw True [])
    (hp : ls ++ each 238 (fun a => roundTies (cmpsOf a) r) <+: before V 10) :
    x.compare p ⦃ y => ∃ v, y.1 = { x with noise := v } ∧
      Go V R p y.2 ls (each 238 fun a => roundTies (cmpsOf a) r) h c (2 ^ 22) ∧
        Noises V R y.2 v.val true cmpsOf (r + 1) lv rw False [] ⦄ := by
  simp only [program.BlockProgram.compare, program.BlockProgram.attempts, bind_tc_ok]
  refine noise_sweep T s hc (fun v => { x with noise := v }) _ gadgets.Noise.round _ (b := x.noise.len) (by simpa using a.1) a hp
    (fun a ha x q ls c st hc n hp => spec_mono (noise_round T st ha hc hr hl n hp) fun _ y => ⟨y.1, _, y.2⟩)
    (fun _ _ _ _ _ e => ?_) fun _ _ _ _ e => ?_
  · simp only [program.BlockProgram.compare_loop.body, e, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.compare_loop.body, e, bind_tc_ok]; rfl
theorem first_loop {rc} {b : Usize} (hb : b.val = 238) (a : Noises V R p x.noise.val true cmpsOf 1 0 True rc [])
    (hp : ls ++ each 238 (fun a => joinTies a [(96, 24), (6, 1)]) <+: before V 10) :
    program.BlockProgram.round_2_loop1 ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with noise := v } ∧
      Go V R p y.2 ls (each 238 fun a => joinTies a [(96, 24), (6, 1)]) h c (2 ^ 22) ∧
        Noises V R y.2 v.val true cmpsOf 1 1 False rc [] ⦄ := by
  refine noise_sweep T s hc (fun v => { x with noise := v }) _ gadgets.Noise.first_joins _ hb a hp
    (fun a ha x q ls c st hc n hp => spec_mono (first_joins_spec T st ha hc n hp) fun _ y => ⟨y.1, _, y.2⟩)
    (fun _ _ _ _ _ e => ?_) fun _ _ _ _ e => ?_
  · simp only [program.BlockProgram.round_2_loop1.body, e, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.round_2_loop1.body, e, bind_tc_ok]; rfl
theorem second_loop {rc} {b : Usize} (hb : b.val = 238) (a : Noises V R p x.noise.val true cmpsOf 2 1 True rc [])
    (hp : ls ++ each 238 (fun a => joinTies a [(120, 7)]) <+: before V 10) :
    program.BlockProgram.round_3_loop1 ⟨0#usize, b⟩ x p ⦃ y => ∃ v, y.1 = { x with noise := v } ∧
      Go V R p y.2 ls (each 238 fun a => joinTies a [(120, 7)]) h c (2 ^ 22) ∧
        Noises V R y.2 v.val true cmpsOf 2 2 False rc [] ⦄ := by
  refine noise_sweep T s hc (fun v => { x with noise := v }) _ gadgets.Noise.second_joins _ hb a hp
    (fun a ha x q ls c st hc n hp => spec_mono (second_joins_spec T st ha hc n hp) fun _ y => ⟨y.1, _, y.2⟩)
    (fun _ _ _ _ _ e => ?_) fun _ _ _ _ e => ?_
  · simp only [program.BlockProgram.round_3_loop1.body, e, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.round_3_loop1.body, e, bind_tc_ok]; rfl
theorem round_7_spec {rw} (a : Noises V R p x.noise.val true cmpsOf 5 2 rw True [])
    (hp : ls ++ each 238 (fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]) <+: plan V) :
    x.round_7 p ⦃ y => ∃ v, y.1 = { x with noise := v } ∧
      Go V R p y.2 ls (each 238 fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]) h c (2 ^ 22) ∧
        Noises V R y.2 v.val true cmpsOf 5 2 rw True (plan V) ⦄ := by
  simp only [program.BlockProgram.round_7, program.BlockProgram.attempts, bind_tc_ok]
  refine spec_mono (vec_sweep (fun v => ({ x with noise := v } : program.BlockProgram)) _ gadgets.Noise.open_ranges
    (fun a N q => NoiseIs V R q N a true (cmpsOf a) 5 2 rw True [])
    (fun a N q => NoiseIs V R q N a true (cmpsOf a) 5 2 rw True (plan V)) 
    (fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]) (2 ^ 14) (b := x.noise.len)
    (by simpa using a.1) s a
    (fun _ _ _ _ x e => x.mono e) (fun _ _ _ _ x e => x.mono e) (fun a ha x q st n => ?_) (fun _ _ _ _ _ e => ?_)
    fun _ _ _ _ e => ?_) ?_
  · have pre := pre_each hp ha
    refine spec_mono (noise_ranges T st ha (by omega) (n.bare (fresh T.valid pre (by simp))) pre) fun y ⟨g, w⟩ =>
      ⟨g, w.longer pre fun j => List.mem_append_right _ ?_⟩
    fin_cases j <;> simp
  · simp only [program.BlockProgram.round_7_loop.body, e, bind_tc_ok]; rfl
  · simp only [program.BlockProgram.round_7_loop.body, e, bind_tc_ok]; rfl
  · rintro y ⟨v', e, g, w⟩; exact ⟨v', e, g.weaken (by omega), w⟩
omit hc in
theorem choose_loop (hc : c + 2 ^ 14 < 2 ^ 31) {rw rc} {b : Usize} (hb : b.val = 238)
    (a : Noises V R p x.noise.val true cmpsOf 5 2 rw rc (plan V))
    (len : x.chosen.val.length = 238) (hp : ls <+: plan V) (heard : ∀ a < 238, ∀ j, Lab.good (.try (tn a) j) ∈ ls.take h) :
    program.BlockProgram.round_8_loop0 ⟨0#usize, b⟩ x p true ⦃ y => ∃ v, y.1 = { x with chosen := v } ∧
      Chosen V v.val ∧ (y.2 = true ↔ V.Goods) ⦄ := by
  refine index_loop _ (fun i y => ∃ v, y.1 = { x with chosen := v } ∧ v.val.length = 238 ∧
    (∀ a < i, v.val[a]!.val = (V.taken (tn a)).elim 2 (·.val)) ∧
    (y.2 = true ↔ ∀ a < i, ∀ j, V.sh (.good (.try (tn a) j)) = 0 ∨ V.sh (.good (.try (tn a) j)) = 1)) _ _ b _ (by simp)
    ⟨_, rfl, len, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, sound⟩ hi e ⟨v, rfl, lv, w, sd⟩
    have hi : i.val < 238 := hb ▸ hi
    simp only [program.BlockProgram.round_8_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_read x.noise (a.1 ▸ hi)) ?_
    rintro _ rfl
    refine spec_bind (candidate_spec T s hi hc ((a.2 i hi).shorter hp fun j => List.mem_of_mem_take (heard i hi j)) hp
      (heard i hi) sound) ?_
    rintro ⟨k, sound'⟩ ⟨e1, e2⟩
    refine spec_bind (vec_cell v (lv ▸ hi)) ?_
    rintro ⟨_, back⟩ ⟨-, e3⟩
    dsimp only at e1 e2 e3 sd
    refine spec.ret ⟨_, rfl, _, rfl, by simp [e3, lv], fun a ha => ?_, ?_⟩
    · rw [e3, get_set]
      split_ifs with z
      · exact z.1 ▸ e2
      · exact w a (by have : i.val ≠ a := fun y => z ⟨y, lv ▸ hi⟩; omega)
    · rw [e1, sd, Nat.forall_lt_succ_right]
  · rintro it it' ⟨_, sound⟩ e ⟨v, rfl, lv, w, sd⟩
    simp only [program.BlockProgram.round_8_loop0.body, e, bind_tc_ok]
    rw [hb] at w sd
    exact spec.ret ⟨_, rfl, v, rfl, ⟨lv, w⟩, sd.trans (goods_iff T.valid).symm⟩
end Refine.MoulinBlock.Prog.Bat
