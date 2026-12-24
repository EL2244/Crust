import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Model.PlanBits
import Gyre.Async.Proof.Runs.RunOutShow
import Gyre.Async.Proof.Runs.RunValues
import Gyre.Async.Proof.Signing.SignsDeal
import Gyre.Async.Proof.Signing.SignsOpen
import Gyre.Async.Witness.Keys.Def
import Gyre.Async.Witness.Keys.ValPure
open Common
noncomputable section
namespace Gyre.Async.Game.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
variable [Pick] {s : Sid ℕ U} {D : Stmts ℕ U}

theorem ctx_good : ctx.Good := good_game quiet pubAt Pick.H ones 0 0 quiet_dims ones_lies zero_lies ⟨le_rfl, (by decide : 1 ≤ 4)⟩ binds
theorem ctx_cor (q : ℕ) : ctx.cor q = false := rfl
theorem ctx_N : ctx.I.N = 256 := rfl
theorem ctx_committee : ctx.committeeOk r4 = true := by
  have h : ctx.cor = fun _ => false := rfl
  simp [Ctx.committeeOk, r4, Committee.n, h, ctx_N]
theorem ctx_strm : ctx.strm = fun s b i l κ u => quiet.draw (ones (.stream s b i l
    (if quiet.pair s i l then κ + diag (ones (.offset s b i l) 0) else κ) u)) u := rfl
theorem flat_of {σ : State ℕ U} {pids xs sh} (hS : Setting ctx σ s pids xs sh) (ht : s.hd.kind ≠ .sign → s.n' = 4)
    (hc : Ctx.counted .none s 1 D = [1, 2, 3, 4].map fun i => (i, hdOf ctx s i 0 (sh (i - 1)))) (hl : D.length = 4) :
    Flat s D := by
  set c := ctx with hcx
  have hG : c.Good := ctx_good
  have hr0 : c.committeeOk s.committee = true := by rw [hS.committee]; exact ctx_committee
  have h4 := hS.four
  have pt : ∀ i ∈ positions4, ∀ v ∈ c.layout s [], c.truePt s 0 i (hdOf c s i 0 (sh (i - 1))) v =
      c.dealTot s i [] (nOf i) (constKeys s 0) (sh (i - 1)) v := fun i hi v hv =>
    ((honestWith hr0 hS 0 hi).truePt hG hv 0).trans (Dealing.dealPt_zero hr0 (four_nOk h4 hi) v)
  have all : Ctx.countedAll .none s [D] = [[1, 2, 3, 4].map fun i => (i, hdOf c s i 0 (sh (i - 1)))] := by
    simp only [Ctx.countedAll, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, zero_add, hc]
  refine ⟨h4, hS.committee, ht, by rw [hc]; simp, hl, fun u hu => ?_⟩
  rw [← hcx] at hu ⊢
  have hrow : u / 3 < c.circ.rows s [] := by omega
  have one : ∀ i ∈ positions4, c.truePt s 0 i (hdOf c s i 0 (sh (i - 1))) (.a (u / 3)) =
      algebraMap Fq U (row (fill s) i (u / 3)) := fun i hi => by
    rw [pt i hi _ (Values.a_mem_layout c hrow)]
    show c.I.interp _ _ 0 = _
    rw [interp_congr c.I (v' := fun _ => algebraMap Fq U (row (fill s) i (u / 3))) fun l _ => ?_]
    · obtain ⟨hn, hin⟩ := Dealing.strPositions_spec hr0 (honestWith hr0 hS 0 hi).many (honestWith hr0 hS 0 hi).mem
        (four_nOk h4 hi) (.a (u / 3))
      refine interp_of_isPoly c.I hn (fun l hl => Dealing.le_N hr0 (Dealing.members_bounds (hin l hl).1).2)
        (isPoly_const (R := Fq) 0 _) (by simp [Ctx.strPositions, Val.free]) 0
    · simp only [Ctx.strPt, Ctx.stream, hcx, ctx_strm, ones, tab, Setup.draw]
      exact congrArg _ (sc_alg quiet.toSetup _)
  simp only [Ctx.wires, Plan.wireAt, Plan.placeIn, all, Values.wire_a, Ctx.rowVal, Nat.sub_self, List.take_zero,
    List.getD_cons_zero, yieldOf_none]
  rw [if_pos ⟨le_rfl, hrow, by unfold eta; simp [h4.2.1]; omega⟩, List.map_map,
    List.map_congr_left (g := fun i : ℕ => algebraMap Fq U ((i : Fq) ^ (u % 3) * row (fill s) i (u / 3))) fun i hi => by
      simp only [Function.comp, one i hi, map_mul, map_pow, map_natCast]]
  have := congrArg (algebraMap Fq U) (row_sum (fill s) (u / 3) (u % 3) (Nat.mod_lt _ (by norm_num)))
  rwa [map_list_sum, List.map_map, Nat.div_add_mod] at this
theorem ctx_circ : ctx.circ = quiet.circuit pubAt Pick.H := rfl
theorem ctx_fits : Plan.Fits ctx quiet.counts quiet.roots (quiet.whole pubAt Pick.H) :=
  have h0 := fits_encrypted quiet pubAt Pick.H ones 0 0 (fun _ _ _ _ _ _ => 0) quiet_dims ones_lies zero_lies
  { h0 with circ := ctx_circ, digestW := h0.digestW, weight := h0.weight }
attribute [local irreducible] ctx
theorem shape1_eq' : shape1 ctx s D = ctx.shape .none s 1 D := rfl
theorem true_pre (vals : List (Step × List U)) (k : ℕ) : trueVals ctx s ⟨[D], [], none, vals⟩ (.pre k) 0 =
    ctx.preVals s (ctx.shape .none s 1 D) vals k (JoinRun.trueW ctx s D) := rfl
theorem Flat.t (h : Flat s D) : s.t = 3 := by simp [Sid.t, h.committee, r4]
theorem Flat.allowed (h : Flat s D) : Plan.Allowed s (ctx.shape .none s 1 D) := by
  have hf := h.four.2.1
  refine ⟨by rw [hf, h.t]; decide, (4, 4), by simp [h.t, Sid.m, h.four.2.2], by rw [eta_four h.counted hf, hf]; rfl, ?_⟩
  simp [Ctx.shape, h.len]
theorem Flat.ones (h : Flat s D) (hk : s.hd.kind ≠ .sign) : Ones Pick.slot quiet s (ctx.shape .none s 1 D) (JoinRun.trueW ctx s D) := fun n hn => by
  have hr : ctx.circ.rows s [] = Plan.cdiv (quiet.counts.need1 s 0 true) 2 := by
    rw [ctx_circ]
    show quiet.counts.rows1 s = _
    rw [Plan.Sizes.rows1, if_neg hk, h.t, h.four.2.1]
  have := Plan.le_cdiv_mul (quiet.counts.need1 s 0 true) (y := 2) (by norm_num)
  have e := h.fresh n (by rw [hr]; unfold Plan.Sizes.need1 at this ⊢; omega)
  rw [on, own, Sc.ev_coord, eta_four h.counted h.four.2.1, Nat.zero_mul, Nat.zero_add]
  have : onFirst (JoinRun.trueW ctx s D) (Plan.wireAt (Plan.placeIn 1 3 n)) = algebraMap Fq U (fill s n) := by
    rw [← e]; rfl
  rw [this, fill, if_neg hk]
  exact sc_at _
theorem nsteps_pos (hk : s.hd.kind ≠ .sign) : 0 < quiet.counts.nsteps s := by
  cases e : s.hd.kind
  all_goals first | exact absurd e hk | (rw [nsteps_reshare _ e]; decide) | (rw [nsteps_keygen _ e]; decide)
theorem runs_of (h : Flat s D) (hk : s.hd.kind ≠ .sign) {k : ℕ} (hn : k < quiet.counts.nsteps s)
    (h0 : k = 0 ∨ s.hd.kind = .keygen) {vals : List (Step × List U)}
    (hv : vals = [] ∨ valsAt vals (.pre 0) = padded s.f (trueVals ctx s ⟨[D], [], none, []⟩ (.pre 0) 0)) : Runs s D k vals where
  reads := by rw [ctx_circ, reads_eq, if_neg hk]; exact if_pos hn
  npre := by rw [ctx_circ]; exact hn.trans_eq ((npre_eq quiet pubAt Pick.H s _).trans (if_neg hk)).symm
  runs := by
    rw [runs_eq ctx_circ hk, decide_eq_true h.allowed]
    rcases hv with rfl | hv
    · simp
    · rw [bits_pass ctx_circ hk (h.ones hk) hv]; simp
  mode := by rw [ctx_circ]; exact (mode_eq quiet pubAt Pick.H s _ k).trans (if_neg hk)
  ne := by rw [true_pre]; exact pre_ne' ctx_circ hk k h0
theorem runs_first (h : Flat s D) (hk : s.hd.kind ≠ .sign) : Runs s D 0 [] :=
  runs_of h hk (nsteps_pos hk) (.inl rfl) (.inl rfl)
theorem runs_second (h : Flat s D) (hk : s.hd.kind = .keygen) : Runs s D 1 (first s D) :=
  runs_of h (by simp [hk]) (by rw [nsteps_keygen _ hk]; decide) (.inr hk) (.inr rfl)
theorem preOn_first (h : Flat s D) (hk : s.hd.kind ≠ .sign) :
    ∀ y ∈ first s D, ctx.PreOn s (ctx.shape .none s 1 D) (JoinRun.trueW ctx s D) y.1 y.2 :=
  List.forall_mem_singleton.2 (.pre (vals := []) (by rw [(runs_first h hk).reads]; rfl) (by simp) rfl)
theorem positions_eq (h : Flat s D) (hk : s.hd.kind ≠ .sign) : s.positions' = positions4 := by rw [Sid.positions', h.target hk]; rfl
theorem outOk_keygen (h : Flat s D) (hk : s.hd.kind = .keygen) :
    OutOk ctx s D (both s D) ∧ ctx.circ.reads s (shape1 ctx s D) .give = [.pre 0, .pre 1] := by
  have hs : s.hd.kind ≠ .sign := by simp [hk]
  have hb : ¬ s.fromBlank = true := fun e => by simp [reshare_of_fromBlank e] at hk
  have rd : ∀ st, st = .give ∨ st = .coms → ctx.circ.reads s (shape1 ctx s D) st = [.pre 0, .pre 1] := by
    rintro _ (rfl | rfl) <;> rw [ctx_circ, reads_eq, if_neg hs, nsteps_keygen _ hk] <;> rfl
  have rn : ∀ st, ctx.circ.runs s (shape1 ctx s D) (both s D) st = true := fun st => by
    rw [shape1_eq', runs_eq ctx_circ hs, decide_eq_true h.allowed, bits_pass ctx_circ hs (h.ones hs) (vals := both s D) rfl,
      trits_some ctx_circ hs (h.ones hs) Pick.cube hk (v0 := first s D) (vals := both s D) rfl rfl]
    simp
  refine ⟨⟨.inl hk, fun st e => ?_, (rd _ (.inr rfl)).trans (rd _ (.inl rfl)).symm, rn _, rn _, fun j hj => ?_,
    (absurd · hb), (absurd · hb), (absurd · hb), (absurd · hb), (absurd · hb), (absurd · hb)⟩, rd _ (.inl rfl)⟩
  · rw [rd _ (.inl rfl)] at e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    exact e.elim (⟨_, ·⟩) (⟨_, ·⟩)
  · refine Plan.bitsOk ctx_fits s _ _ _ (by rw [rd _ (.inl rfl)]; rfl) (fun y hy => ?_) (rn _) j (positions_eq h hs ▸ hj)
    rcases List.mem_append.1 hy with hy | hy
    · exact preOn_first h hs y hy
    · rw [List.mem_singleton.1 hy]
      exact .pre (vals := first s D) (by rw [shape1_eq', (runs_second h hk).reads]; rfl) (preOn_first h hs) rfl
theorem outOk_reshare (h : Flat s D) (hk : s.fromBlank = true) :
    OutOk ctx s D (first s D) ∧ ctx.circ.reads s (shape1 ctx s D) .give = [.pre 0] := by
  have hh := reshare_of_fromBlank hk
  have hs : s.hd.kind ≠ .sign := by simp [hh]
  have rd : ∀ st, st = .give ∨ st = .coms ∨ st = .rho → ctx.circ.reads s (shape1 ctx s D) st = [.pre 0] := by
    rintro _ (rfl | rfl | rfl) <;> rw [ctx_circ, reads_eq, if_neg hs, nsteps_reshare _ hh] <;> simp [hk]
  have rn : ∀ l st, ctx.circ.runs s (shape1 ctx s D) (first s D ++ l) st = true := fun l st => by
    rw [shape1_eq', runs_eq ctx_circ hs, decide_eq_true h.allowed,
      bits_pass ctx_circ hs (h.ones hs) (vals := first s D ++ l) rfl]
    simp [hh]
  have rn0 := fun st => List.append_nil (first s D) ▸ rn [] st
  have g := rd _ (.inl rfl)
  refine ⟨⟨.inr hk, fun st e => ⟨0, List.mem_singleton.1 (g ▸ e)⟩, (rd _ (.inr (.inl rfl))).trans g.symm, rn0 _, rn0 _,
    fun j hj => Plan.bitsOk ctx_fits s (shape1 ctx s D) _ (first s D) (by rw [g]; rfl) (preOn_first h hs) (rn0 _) j (positions_eq h hs ▸ hj),
    fun _ => (rd _ (.inr (.inr rfl))).trans g.symm, fun _ => ?_, fun _ => rn0 _, fun _ => rn _ _, fun _ e => ?_, fun _ e => ?_⟩, g⟩
  · rw [g, ctx_circ, reads_eq, if_neg hs, nsteps_reshare _ hh]
    simp [hk]
  · rw [ctx_circ] at e
    have : ((List.range 12).map fun g => quiet.onChunks (value (2816 + g))) = [] := e
    simp at this
  · rw [ctx_circ] at e
    have e' := congrArg List.length e
    dsimp only [Setup.circuit, Plan.circ, Setup.whole] at e'
    rw [List.length_ofFn] at e'
    simp at e'
end Gyre.Async.Game.Wit
