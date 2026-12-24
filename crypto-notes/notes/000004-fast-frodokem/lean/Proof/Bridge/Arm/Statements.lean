import Proof.Bridge.Arm.Call
import Proof.Common.Call
import Proof.Arm.Routines.FrodoAsDot
import Proof.Arm.Routines.FrodoAsMla
import Proof.Arm.Routines.FrodoPrepDot
import Proof.Arm.Routines.FrodoPrepMla
import Proof.Arm.Routines.FrodoRowsAsDot
import Proof.Arm.Routines.FrodoRowsAsMla
import Proof.Arm.Routines.FrodoRowsSaDot
import Proof.Arm.Routines.FrodoRowsSaMla
import Proof.Arm.Routines.FrodoSaDot
import Proof.Arm.Routines.FrodoSaMla
import Proof.Arm.Routines.FrodoSample
import Proof.Arm.Routines.FrodoSqueeze2
import Proof.Arm.Routines.FrodoSqueeze3
import Proof.Arm.Routines.FrodoSqueeze4
import Proof.Arm.Routines.Sha3KeccakF1600X1Scalar
import Proof.Arm.Routines.Sha3KeccakF1600X1Sha3
import Spec.ArmStatements

/-! # The statements of the aarch64 routines, from the theorems in the working model -/

namespace FrodoAsm.Bridge.Arm

open Isa.Core FrodoAsm.Arm Spec.Arm

section
variable {mc : List (BitVec 8)} {pc sp ra : BitVec 64} {args : List (BitVec 64)}
  {ro rr rr' ws ws' : List (BitVec 64 × Nat)} {evs : List trace_event}

theorem ofNat_pc (pc : BitVec 64) : BitVec.ofNat 64 pc.toNat = pc := by simp

/-- The form of the theorems on events. -/
def Safe (mc : List (BitVec 8)) (pc sp ra : BitVec 64) (args : List (BitVec 64))
    (rr ws : List (BitVec 64 × Nat)) (evs : List trace_event) : Prop :=
  aligned 16 sp → ∀ e, Model.Arm.call mc (BitVec.ofNat 64 pc.toNat) sp ra args ws (·.events = e)
    fun s => ∃ e2, s.events = e2 ++ e ∧ e2 = evs ∧ trace_within e2 rr ws

theorem both_of {pre post : Memory → Prop} (hf : fits mc)
    (hs : separate convention mc pc sp ro ws') (hw : ws ⊆ ws')
    (h : aligned 16 sp → Model.Arm.call mc (BitVec.ofNat 64 pc.toNat) sp ra args ws
      (fun s => pre s.memory) fun s => post s.memory)
    (safe : Safe mc pc sp ra args rr ws evs) (hn : args.length ≤ 8) :
    call convention mc pc sp ra args ws' pre fun s es =>
      post s.mem ∧ es = trace mc pc evs ∧ inbounds es rr ws := by
  unfold Safe at safe
  rw [ofNat_pc] at h safe
  refine call_mono (call_of hf hn h (fun hal s hs => returns_with_mono ?_ (safe hal [] s hs))
    fun r hr => hs.2 r (hw hr) _ (.head _)) hw (fun _ h => h) fun _ _ h => h
  rintro t ⟨⟨a, _, c, rfl, d⟩, e⟩
  exact ⟨⟨a, c.trans (List.append_nil _), d⟩, e⟩

theorem correct_of {pre post : Memory → Prop} (hf : fits mc)
    (hs : separate convention mc pc sp ro ws') (safe : Safe mc pc sp ra args rr ws evs)
    (hw : ws ⊆ ws')
    (h : aligned 16 sp → Model.Arm.call mc (BitVec.ofNat 64 pc.toNat) sp ra args ws
      (fun s => pre s.memory) fun s => post s.memory) (hn : args.length ≤ 8 := by simp) :
    call_correct convention mc pc sp ra args ws' pre fun _ m => post m :=
  call_mono (both_of hf hs hw h safe hn) (fun _ h => h) (fun _ h => h) fun _ _ h => h.1

theorem safe_of (hf : fits mc) (hs : separate convention mc pc sp ro ws')
    (safe : Safe mc pc sp ra args rr ws evs) (hw : ws ⊆ ws') (hr : rr ⊆ rr')
    (hn : args.length ≤ 8 := by simp) :
    call_safe convention mc pc sp ra args rr' ws' (trace mc pc evs) :=
  call_mono (both_of (pre := fun _ => True) (post := fun _ => True) hf hs hw
    (fun hal s ⟨a, b, c, d, e, _⟩ => returns_with_mono (fun _ h => ⟨⟨h.1.1, trivial⟩, h.2⟩)
      (safe hal _ s ⟨a, b, c, d, e, rfl⟩)) safe hn) (fun _ h => h) (fun _ h => h) fun _ _ h =>
    ⟨h.2.1, inbounds_mono h.2.2 (List.subset_cons_of_subset _ hr) hw⟩

end

local macro "apart" hs:ident : tactic =>
  `(tactic| first
    | (simp only [ofNat_pc, $hs:ident]; done)
    | (apply no_overlap_symm; simp only [ofNat_pc, $hs:ident]; done)
    | omega
    | (unfold Frodo.valid_n; omega))

/-- The regions of a proof, from `hs : separate …` and the bounds on the counts. -/
local macro "regions" hs:ident : tactic =>
  `(tactic| (
    simp +zetaDelta only [separate, Spec.Arm.frame, sa_tile_reads, sa_tile_writes, rows_sa_counts,
      Frodo.valid_n, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true, reduceIte, Nat.reduceEqDiff, Nat.reduceMul] at *
    constructor
    all_goals first | apart $hs | (constructor <;> apart $hs)))

local macro "among" : tactic =>
  `(tactic| simp +zetaDelta [Spec.Arm.frame, sa_tile_reads, sa_tile_writes])

theorem frodo_sample_correct (hf : fits frodo_sample_mc) :
    sample_correct frodo_sample_mc := by
  intro x table len X T pc sp ra hc hs
  have hr : frodo_sample_regions x table len pc.toNat := by regions hs
  exact correct_of (ws := [(x, len)])
    hf hs (fun hal e => FRODO_SAMPLE_SUBROUTINE_SAFE.choose_spec e x table len
    pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SAMPLE_SUBROUTINE_CORRECT x table len X T pc.toNat sp ra hal hr hp.2.2 t ⟨h1, h2, h3,
        h4, h5, hp.1, hp.2.1⟩

theorem frodo_sample_safe (hf : fits frodo_sample_mc) :
    sample_safe frodo_sample_mc := by
  have safe := FRODO_SAMPLE_SUBROUTINE_SAFE
  refine ⟨fun x table len pc ra => trace frodo_sample_mc pc (safe.choose x table len pc.toNat ra),
    ?_⟩
  intro x table len pc sp ra hc hs
  have hr : frodo_sample_regions x table len pc.toNat := by regions hs
  exact safe_of (ws := [(x, len)])
    hf hs (fun hal e => safe.choose_spec e x table len pc.toNat sp ra hal hr) (by among)
    (by among)

theorem frodo_as_dot_correct (hf : fits frodo_as_dot_mc) :
    as_tile_correct frodo_as_dot_mc .Dot 4 := by
  intro out tab rk st rc n first p g keys states pc sp ra hc hs
  have hr : frodo_dot_regions out tab rk st rc (sp - 464#64) 64 n p pc.toNat frodo_as_dot_mc.length
    := by regions hs
  exact correct_of (ws := [(sp - 464#64, 464), (out, 64), (st, 200 * p)])
    hf hs (fun hal e => FRODO_AS_DOT_SUBROUTINE_SAFE.choose_spec e out tab rk st rc n
    first p pc.toNat sp ra hal hr hc.2.2) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_AS_DOT_SUBROUTINE_CORRECT out tab rk st rc n first p g _ keys states pc.toNat sp ra hal
        hr hc.2.2 hp.2.2.2.1.1 hp.2.2.2.1.2 t ⟨h1, h2, h3, h4, h5, rfl, hp.1, hp.2.1, hp.2.2.1,
        hp.2.2.2.2⟩

theorem frodo_as_dot_safe (hf : fits frodo_as_dot_mc) :
    as_tile_safe frodo_as_dot_mc 4 := by
  have safe := FRODO_AS_DOT_SUBROUTINE_SAFE
  refine ⟨fun out tab rk st rc n first p pc sp ra => trace frodo_as_dot_mc pc (safe.choose out tab
    rk st rc n first p pc.toNat sp ra), ?_⟩
  intro out tab rk st rc n first p pc sp ra hc hs
  have hr : frodo_dot_regions out tab rk st rc (sp - 464#64) 64 n p pc.toNat frodo_as_dot_mc.length
    := by regions hs
  exact safe_of (ws := [(sp - 464#64, 464), (out, 64), (st, 200 * p)])
    hf hs (fun hal e => safe.choose_spec e out tab rk st rc n first p pc.toNat sp ra hal
    hr hc.2.2) (by among) (by among)

theorem frodo_as_mla_correct (hf : fits frodo_as_mla_mc) :
    as_tile_correct frodo_as_mla_mc .Mla 8 := by
  intro out tab rk st rc n first p g keys states pc sp ra hc hs
  have hr : frodo_mla_regions out tab rk st rc (sp - 464#64) n p pc.toNat frodo_as_mla_mc.length :=
    by regions hs
  exact correct_of (ws := [(sp - 464#64, 464), (out, 128), (st, 200 * p)])
    hf hs (fun hal e => FRODO_AS_MLA_SUBROUTINE_SAFE.choose_spec e out tab rk st rc n
    first p pc.toNat sp ra hal hr hc.2.2) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_AS_MLA_SUBROUTINE_CORRECT out tab rk st rc n first p g _ keys states pc.toNat sp ra hal
        hr hc.2.2 t ⟨h1, h2, h3, h4, h5, rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩

theorem frodo_as_mla_safe (hf : fits frodo_as_mla_mc) :
    as_tile_safe frodo_as_mla_mc 8 := by
  have safe := FRODO_AS_MLA_SUBROUTINE_SAFE
  refine ⟨fun out tab rk st rc n first p pc sp ra => trace frodo_as_mla_mc pc (safe.choose out tab
    rk st rc n first p pc.toNat sp ra), ?_⟩
  intro out tab rk st rc n first p pc sp ra hc hs
  have hr : frodo_mla_regions out tab rk st rc (sp - 464#64) n p pc.toNat frodo_as_mla_mc.length :=
    by regions hs
  exact safe_of (ws := [(sp - 464#64, 464), (out, 128), (st, 200 * p)])
    hf hs (fun hal e => safe.choose_spec e out tab rk st rc n first p pc.toNat sp ra hal
    hr hc.2.2) (by among) (by among)

theorem frodo_prep_dot_correct (hf : fits frodo_prep_dot_mc) :
    prep_correct frodo_prep_dot_mc .Dot := by
  intro table s rk n by_column S K pc sp ra hc hs
  have hr : frodo_prep_regions table s rk n pc.toNat frodo_prep_dot_mc.length := by regions hs
  exact correct_of (ws := [(table, 32 * n + 256)])
    hf hs (fun hal e => FRODO_PREP_DOT_SUBROUTINE_SAFE.choose_spec e table s rk _ n
    pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_PREP_DOT_SUBROUTINE_CORRECT table s rk n by_column S K pc.toNat sp ra hal hr hp.2.2 t
        ⟨h1, h2, h3, h4, h5, hp.1, hp.2.1⟩

theorem frodo_prep_dot_safe (hf : fits frodo_prep_dot_mc) :
    prep_safe frodo_prep_dot_mc := by
  have safe := FRODO_PREP_DOT_SUBROUTINE_SAFE
  refine ⟨fun table s rk n pc ra => trace frodo_prep_dot_mc pc (safe.choose table s rk n pc.toNat
    ra), ?_⟩
  intro table s rk step n pc sp ra hc hs
  have hr : frodo_prep_regions table s rk n pc.toNat frodo_prep_dot_mc.length := by regions hs
  exact safe_of (ws := [(table, 32 * n + 256)])
    hf hs (fun hal e => safe.choose_spec e table s rk step n pc.toNat sp ra hal hr) (by
    among) (by among)

theorem frodo_prep_mla_correct (hf : fits frodo_prep_mla_mc) :
    prep_correct frodo_prep_mla_mc .Mla := by
  intro table s rk n by_column S K pc sp ra hc hs
  have hr : frodo_prep_regions table s rk n pc.toNat frodo_prep_mla_mc.length := by regions hs
  exact correct_of (ws := [(table, 32 * n + 256)])
    hf hs (fun hal e => FRODO_PREP_MLA_SUBROUTINE_SAFE.choose_spec e table s rk _ n
    pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_PREP_MLA_SUBROUTINE_CORRECT table s rk n by_column S K pc.toNat sp ra hal hr hp.2.2 t
        ⟨h1, h2, h3, h4, h5, hp.1, hp.2.1⟩

theorem frodo_prep_mla_safe (hf : fits frodo_prep_mla_mc) :
    prep_safe frodo_prep_mla_mc := by
  have safe := FRODO_PREP_MLA_SUBROUTINE_SAFE
  refine ⟨fun table s rk n pc ra => trace frodo_prep_mla_mc pc (safe.choose table s rk n pc.toNat
    ra), ?_⟩
  intro table s rk step n pc sp ra hc hs
  have hr : frodo_prep_regions table s rk n pc.toNat frodo_prep_mla_mc.length := by regions hs
  exact safe_of (ws := [(table, 32 * n + 256)])
    hf hs (fun hal e => safe.choose_spec e table s rk step n pc.toNat sp ra hal hr) (by
    among) (by among)

theorem frodo_rows_as_dot_correct (hf : fits frodo_rows_as_dot_mc) :
    rows_as_correct frodo_rows_as_dot_mc .Dot 64 := by
  intro out rows table stride n A S pc sp ra hc hs
  have hr : frodo_rows_as_dot_regions out rows table (sp - 64#64) stride n pc.toNat := by regions hs
  exact correct_of (ws := [(sp - 64#64, 64), (out, 64)])
    hf hs (fun hal e => FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE.choose_spec e out rows
    table stride n pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT out rows table stride n A _ S pc.toNat sp ra hal hr
        hp.2.1.1 hp.2.1.2 hp.2.2 t ⟨h1, h2, h3, h4, h5, hp.1, rfl⟩

theorem frodo_rows_as_dot_safe (hf : fits frodo_rows_as_dot_mc) :
    rows_as_safe frodo_rows_as_dot_mc 64 := by
  have safe := FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE
  refine ⟨fun out rows table stride n pc fr ra => trace frodo_rows_as_dot_mc pc (safe.choose out
    rows table stride n pc.toNat ((fr.headD (0, 0)).1 + 64#64) ra), ?_⟩
  intro out rows table stride n pc sp ra hc hs
  have hr : frodo_rows_as_dot_regions out rows table (sp - 64#64) stride n pc.toNat := by regions hs
  simp only [Spec.Arm.frame, Nat.reduceEqDiff, reduceIte, List.headD_cons, BitVec.sub_add_cancel]
  exact safe_of (ws := [(sp - 64#64, 64), (out, 64)])
    hf hs (fun hal e => safe.choose_spec e out rows table stride n pc.toNat sp ra hal
    hr) (by among) (by among)

theorem frodo_rows_as_mla_correct (hf : fits frodo_rows_as_mla_mc) :
    rows_as_correct frodo_rows_as_mla_mc .Mla 0 := by
  intro out rows table stride n A S pc sp ra hc hs
  have hr : frodo_rows_as_mla_regions out rows table stride n pc.toNat := by regions hs
  exact correct_of (ws := [(out, 64)])
    hf hs (fun hal e => FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE.choose_spec e out rows
    table stride n pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT out rows table stride n A _ S pc.toNat sp ra hal hr
        hp.2.2 t ⟨h1, h2, h3, h4, h5, hp.1, rfl⟩

theorem frodo_rows_as_mla_safe (hf : fits frodo_rows_as_mla_mc) :
    rows_as_safe frodo_rows_as_mla_mc 0 := by
  have safe := FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE
  refine ⟨fun out rows table stride n pc _ ra => trace frodo_rows_as_mla_mc pc (safe.choose out rows
    table stride n pc.toNat ra), ?_⟩
  intro out rows table stride n pc sp ra hc hs
  have hr : frodo_rows_as_mla_regions out rows table stride n pc.toNat := by regions hs
  exact safe_of (ws := [(out, 64)])
    hf hs (fun hal e => safe.choose_spec e out rows table stride n pc.toNat sp ra hal
    hr) (by among) (by among)

theorem frodo_rows_sa_dot_correct (hf : fits frodo_rows_sa_dot_mc) :
    rows_sa_correct frodo_rows_sa_dot_mc .Dot := by
  intro out rows table stride first n count B A S pc sp ra hc hs
  have hr : frodo_rows_sa_dot_regions out rows table stride first n count pc.toNat := by regions hs
  exact correct_of (ws := [(out, 16 * n)])
    hf hs (fun hal e => FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE.choose_spec e out rows
    table stride first n count pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩
    =>
      FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT out rows table stride first n count B A _ S pc.toNat sp
        ra hal hr hp.2.2.1.1 hp.2.2.1.2 hp.2.2.2 t ⟨h1, h2, h3, h4, h5, hp.1, hp.2.1, rfl⟩

theorem frodo_rows_sa_dot_safe (hf : fits frodo_rows_sa_dot_mc) :
    rows_sa_safe frodo_rows_sa_dot_mc := by
  have safe := FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE
  refine ⟨fun out rows table stride first n count pc ra => trace frodo_rows_sa_dot_mc pc
    (safe.choose out rows table stride first n count pc.toNat ra), ?_⟩
  intro out rows table stride first n count pc sp ra hc hs
  have hr : frodo_rows_sa_dot_regions out rows table stride first n count pc.toNat := by regions hs
  exact safe_of (ws := [(out, 16 * n)])
    hf hs (fun hal e => safe.choose_spec e out rows table stride first n count pc.toNat
    sp ra hal hr) (by among) (by among)

theorem frodo_rows_sa_mla_correct (hf : fits frodo_rows_sa_mla_mc) :
    rows_sa_correct frodo_rows_sa_mla_mc .Mla := by
  intro out rows table stride first n count B A S pc sp ra hc hs
  have hr : frodo_rows_sa_mla_regions out rows table stride first n count pc.toNat := by regions hs
  exact correct_of (ws := [(out, 16 * n)])
    hf hs (fun hal e => FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE.choose_spec e out rows
    table stride first n count pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩
    =>
      FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT out rows table stride first n count B A _ S pc.toNat sp
        ra hal hr hp.2.2.2 t ⟨h1, h2, h3, h4, h5, hp.1, hp.2.1, rfl⟩

theorem frodo_rows_sa_mla_safe (hf : fits frodo_rows_sa_mla_mc) :
    rows_sa_safe frodo_rows_sa_mla_mc := by
  have safe := FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE
  refine ⟨fun out rows table stride first n count pc ra => trace frodo_rows_sa_mla_mc pc
    (safe.choose out rows table stride first n count pc.toNat ra), ?_⟩
  intro out rows table stride first n count pc sp ra hc hs
  have hr : frodo_rows_sa_mla_regions out rows table stride first n count pc.toNat := by regions hs
  exact safe_of (ws := [(out, 16 * n)])
    hf hs (fun hal e => safe.choose_spec e out rows table stride first n count pc.toNat
    sp ra hal hr) (by among) (by among)

theorem frodo_sa_dot_correct (hf : fits frodo_sa_dot_mc) :
    sa_tile_correct frodo_sa_dot_mc .Dot := by
  intro out tab rk st rc n first p g keys states pc sp ra _ _ hc hs
  have hr : frodo_sa_dot_regions out tab rk st rc (sp - 464#64) n p pc.toNat := by regions hs
  exact correct_of (ws := [(sp - 464#64, 464), (out, 128), (tab, 32 * n + 256), (st, 200 * p)])
    hf hs (fun hal e => FRODO_SA_DOT_SUBROUTINE_SAFE.choose_spec e out tab rk st rc n
    first p pc.toNat sp ra hal hr hc.2.2) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SA_DOT_SUBROUTINE_CORRECT out tab rk st rc n first p g _ keys states pc.toNat sp ra hal
        hr hc.2.2 hp.2.2.2.1.1 hp.2.2.2.1.2 t ⟨h1, h2, h3, h4, h5, rfl, hp.1, hp.2.1, hp.2.2.1,
        hp.2.2.2.2⟩

theorem frodo_sa_dot_safe (hf : fits frodo_sa_dot_mc) :
    sa_tile_safe frodo_sa_dot_mc .Dot := by
  have safe := FRODO_SA_DOT_SUBROUTINE_SAFE
  refine ⟨fun out tab rk st rc n first p pc sp ra => trace frodo_sa_dot_mc pc (safe.choose out tab
    rk st rc n first p pc.toNat sp ra), ?_⟩
  intro out tab rk st rc n first p pc sp ra _ _ hc hs
  have hr : frodo_sa_dot_regions out tab rk st rc (sp - 464#64) n p pc.toNat := by regions hs
  exact safe_of (ws := [(sp - 464#64, 464), (out, 128), (tab, 32 * n + 256), (st, 200 * p)])
    hf hs (fun hal e => safe.choose_spec e out tab rk st rc n first p pc.toNat sp ra hal
    hr hc.2.2) (by among) (by among)

theorem frodo_sa_mla_correct (hf : fits frodo_sa_mla_mc) :
    sa_tile_correct frodo_sa_mla_mc .Mla := by
  intro out tab rk st rc n first p g keys states pc sp ra _ _ hc hs
  have hr : frodo_mla_regions out tab rk st rc (sp - 464#64) n p pc.toNat frodo_sa_mla_mc.length :=
    by regions hs
  exact correct_of (ws := [(sp - 464#64, 464), (out, 128), (st, 200 * p)])
    hf hs (fun hal e => FRODO_SA_MLA_SUBROUTINE_SAFE.choose_spec e out tab rk st rc n
    first p pc.toNat sp ra hal hr hc.2.2) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SA_MLA_SUBROUTINE_CORRECT out tab rk st rc n first p g _ keys states pc.toNat sp ra hal
        hr hc.2.2 t ⟨h1, h2, h3, h4, h5, rfl, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩

theorem frodo_sa_mla_safe (hf : fits frodo_sa_mla_mc) :
    sa_tile_safe frodo_sa_mla_mc .Mla := by
  have safe := FRODO_SA_MLA_SUBROUTINE_SAFE
  refine ⟨fun out tab rk st rc n first p pc sp ra => trace frodo_sa_mla_mc pc (safe.choose out tab
    rk st rc n first p pc.toNat sp ra), ?_⟩
  intro out tab rk st rc n first p pc sp ra _ _ hc hs
  have hr : frodo_mla_regions out tab rk st rc (sp - 464#64) n p pc.toNat frodo_sa_mla_mc.length :=
    by regions hs
  exact safe_of (ws := [(sp - 464#64, 464), (out, 128), (st, 200 * p)])
    hf hs (fun hal e => safe.choose_spec e out tab rk st rc n first p pc.toNat sp ra hal
    hr hc.2.2) (by among) (by among)

theorem frodo_squeeze2_correct (hf : fits frodo_squeeze2_mc) :
    squeeze_correct frodo_squeeze2_mc 2 224 := by
  intro out states rc stride blocks A pc sp ra hc hs
  have hr : frodo_squeeze2_regions out stride states blocks rc (sp - 224#64) pc.toNat := by regions
    hs
  exact correct_of (ws := [(sp - 224#64, 224), (out, 2 * stride)])
    hf hs (fun hal e => FRODO_SQUEEZE2_SUBROUTINE_SAFE.choose_spec e out stride
    states blocks rc pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SQUEEZE2_SUBROUTINE_CORRECT out stride states blocks rc A pc.toNat sp ra hal hr t ⟨h1,
        h2, h3, h4, h5, hp⟩

theorem frodo_squeeze2_safe (hf : fits frodo_squeeze2_mc) :
    squeeze_safe frodo_squeeze2_mc 2 224 := by
  have safe := FRODO_SQUEEZE2_SUBROUTINE_SAFE
  refine ⟨fun out states rc stride blocks pc sp ra => trace frodo_squeeze2_mc pc (safe.choose out
    stride states blocks rc pc.toNat sp ra), ?_⟩
  intro out states rc stride blocks pc sp ra hc hs
  have hr : frodo_squeeze2_regions out stride states blocks rc (sp - 224#64) pc.toNat := by regions
    hs
  exact safe_of (ws := [(sp - 224#64, 224), (out, 2 * stride)])
    hf hs (fun hal e => safe.choose_spec e out stride states blocks rc pc.toNat sp ra
    hal hr) (by among) (by among)

theorem frodo_squeeze3_correct (hf : fits frodo_squeeze3_mc) :
    squeeze_correct frodo_squeeze3_mc 3 224 := by
  intro out states rc stride blocks A pc sp ra hc hs
  have hr : frodo_squeeze3_regions out stride states blocks rc (sp - 224#64) pc.toNat := by regions
    hs
  exact correct_of (ws := [(sp - 224#64, 224), (out, 3 * stride)])
    hf hs (fun hal e => FRODO_SQUEEZE3_SUBROUTINE_SAFE.choose_spec e out stride
    states blocks rc pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SQUEEZE3_SUBROUTINE_CORRECT out stride states blocks rc A pc.toNat sp ra hal hr t ⟨h1,
        h2, h3, h4, h5, hp⟩

theorem frodo_squeeze3_safe (hf : fits frodo_squeeze3_mc) :
    squeeze_safe frodo_squeeze3_mc 3 224 := by
  have safe := FRODO_SQUEEZE3_SUBROUTINE_SAFE
  refine ⟨fun out states rc stride blocks pc sp ra => trace frodo_squeeze3_mc pc (safe.choose out
    stride states blocks rc pc.toNat sp ra), ?_⟩
  intro out states rc stride blocks pc sp ra hc hs
  have hr : frodo_squeeze3_regions out stride states blocks rc (sp - 224#64) pc.toNat := by regions
    hs
  exact safe_of (ws := [(sp - 224#64, 224), (out, 3 * stride)])
    hf hs (fun hal e => safe.choose_spec e out stride states blocks rc pc.toNat sp ra
    hal hr) (by among) (by among)

theorem frodo_squeeze4_correct (hf : fits frodo_squeeze4_mc) :
    squeeze_correct frodo_squeeze4_mc 4 624 := by
  intro out states rc stride blocks A pc sp ra hc hs
  have hr : frodo_squeeze4_regions out stride states blocks rc (sp - 624#64) pc.toNat := by regions
    hs
  exact correct_of (ws := [(sp - 624#64, 624), (out, 4 * stride)])
    hf hs (fun hal e => FRODO_SQUEEZE4_SUBROUTINE_SAFE.choose_spec e out stride
    states blocks rc pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      FRODO_SQUEEZE4_SUBROUTINE_CORRECT out stride states blocks rc A pc.toNat sp ra hal hr t ⟨h1,
        h2, h3, h4, h5, hp⟩

theorem frodo_squeeze4_safe (hf : fits frodo_squeeze4_mc) :
    squeeze_safe frodo_squeeze4_mc 4 624 := by
  have safe := FRODO_SQUEEZE4_SUBROUTINE_SAFE
  refine ⟨fun out states rc stride blocks pc sp ra => trace frodo_squeeze4_mc pc (safe.choose out
    stride states blocks rc pc.toNat sp ra), ?_⟩
  intro out states rc stride blocks pc sp ra hc hs
  have hr : frodo_squeeze4_regions out stride states blocks rc (sp - 624#64) pc.toNat := by regions
    hs
  exact safe_of (ws := [(sp - 624#64, 624), (out, 4 * stride)])
    hf hs (fun hal e => safe.choose_spec e out stride states blocks rc pc.toNat sp ra
    hal hr) (by among) (by among)

theorem sha3_keccak_f1600_x1_scalar_correct (hf : fits sha3_keccak_f1600_x1_scalar_mc) :
    keccak_correct sha3_keccak_f1600_x1_scalar_mc 128 := by
  intro a rc A pc sp ra hs
  have hr : sha3_keccak_f1600_x1_scalar_regions a rc (sp - 128#64) pc.toNat := by regions hs
  exact correct_of (ws := [(sp - 128#64, 128), (a, 200)])
    hf hs (fun hal e => SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE.choose_spec e a
    rc pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT a rc A pc.toNat sp ra hal hr t ⟨h1, h2, h3, h4,
        h5, hp⟩

theorem sha3_keccak_f1600_x1_scalar_safe (hf : fits sha3_keccak_f1600_x1_scalar_mc) :
    keccak_safe sha3_keccak_f1600_x1_scalar_mc 128 := by
  have safe := SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE
  refine ⟨fun a rc pc sp ra => trace sha3_keccak_f1600_x1_scalar_mc pc (safe.choose a rc pc.toNat sp
    ra), ?_⟩
  intro a rc pc sp ra hs
  have hr : sha3_keccak_f1600_x1_scalar_regions a rc (sp - 128#64) pc.toNat := by regions hs
  exact safe_of (ws := [(sp - 128#64, 128), (a, 200)])
    hf hs (fun hal e => safe.choose_spec e a rc pc.toNat sp ra hal hr) (by among) (by
    among)

theorem sha3_keccak_f1600_x1_sha3_correct (hf : fits sha3_keccak_f1600_x1_sha3_mc) :
    keccak_correct sha3_keccak_f1600_x1_sha3_mc 64 := by
  intro a rc A pc sp ra hs
  have hr : sha3_keccak_f1600_x1_sha3_regions a rc (sp - 64#64) pc.toNat := by regions hs
  exact correct_of (ws := [(sp - 64#64, 64), (a, 200)])
    hf hs (fun hal e => SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE.choose_spec e a rc
    pc.toNat sp ra hal hr) (by among) fun hal t ⟨h1, h2, h3, h4, h5, hp⟩ =>
      SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT a rc A pc.toNat sp ra hal hr t ⟨h1, h2, h3, h4,
        h5, hp⟩

theorem sha3_keccak_f1600_x1_sha3_safe (hf : fits sha3_keccak_f1600_x1_sha3_mc) :
    keccak_safe sha3_keccak_f1600_x1_sha3_mc 64 := by
  have safe := SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE
  refine ⟨fun a rc pc sp ra => trace sha3_keccak_f1600_x1_sha3_mc pc (safe.choose a rc pc.toNat sp
    ra), ?_⟩
  intro a rc pc sp ra hs
  have hr : sha3_keccak_f1600_x1_sha3_regions a rc (sp - 64#64) pc.toNat := by regions hs
  exact safe_of (ws := [(sp - 64#64, 64), (a, 200)])
    hf hs (fun hal e => safe.choose_spec e a rc pc.toNat sp ra hal hr) (by among) (by
    among)

end FrodoAsm.Bridge.Arm
