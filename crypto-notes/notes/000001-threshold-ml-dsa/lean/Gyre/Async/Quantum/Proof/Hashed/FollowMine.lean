import Gyre.Async.Quantum.Proof.Hashed.FollowBase
import Gyre.Async.Quantum.Proof.Hashed.FollowMem
import Gyre.Async.Quantum.Proof.Hashed.FollowRel
import Gyre.Async.Quantum.Proof.Hashed.Keyed
import Gyre.Async.Quantum.Proof.Hashed.LiftRel
open Gyre.Async.Base Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}

theorem held_moved {c c' : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)} {μ : Both.Move₃ Fq (V L) ℕ} (hG : c.Good)
    (hr : c.Reachable .none σ) (hL : c.NoLuck σ) {s b D} (he : σ.Had (.echoed (.deal s b D)))
    {d} (hd : d ∈ Ctx.counted .none s b D) {v} (hv : v ∈ c.layout s d.2.prev) (h1 : c'.I = c.I) (h2 : c'.layout = c.layout)
    (h3 : μ.lay = c.layout) (h4 : c.committeeOk s.committee = true → ∀ a : V L, IsPoly Fq s.f fun h => μ.lag s h • a) :
    held c' (μ.state σ) s d.1 d.2 v = c.truePt s 0 d.1 d.2 v + μ.lag s 0 • μ.Δ s d.2.b d.1 v := by
  have hI := Dealing.inv_reach hG hr
  obtain ⟨⟨js, k1, k2, k3⟩, -⟩ := Top.countedGood c hG σ hr s b D he d hd
  have fam := (Top.oneFamily c hG σ hr hL s b D he d hd).2
  obtain ⟨x₀, hx₀, e₀⟩ := he
  have ok : c.committeeOk s.committee = true := (hI.facts x₀ hx₀ _ e₀ s b D rfl).2
  have nd : s.committee.ps.Nodup := (Output.committeeOk_spec _ ok).1
  unfold held
  dsimp only
  generalize hf : (fun j : ℕ => σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) = f
  have hf' (j : ℕ) : ((μ.state σ).procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s d.1 d.2).isSome) =
      (f j).map μ.proc := by
    rw [← hf]
    simp only [Both.Move₃.state, List.find?_map, Function.comp_def, Both.Move₃.joinedAt_proc, Both.Move₃.ptsOn_isSome,
      Option.any_map]
  simp only [hf', Option.isSome_map, h1]
  have len : s.f < (s.members.filter fun j => (f j).isSome).length := by
    obtain ⟨a1, a2⟩ := Dealing.memberSet_spec.1 k1
    refine k2.trans_le (List.subperm_of_subset a1 fun j hj => List.mem_filter.2 ⟨a2 j hj, ?_⟩).length_le
    obtain ⟨x, hx, hp, key, item, hg⟩ := k3 j hj
    obtain ⟨-, j', sh, hj', -⟩ := hI.facts x hx _ hg
    obtain rfl : j' = j := Dealing.party_inj nd (hI.facts x hx _ hj').1 hp
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨xs, hxs⟩ := Keyed.good_pts σ hr n x hn _ _ _ _ _ hg
    obtain ⟨ys, hys⟩ := Opening.ptsOn_some hxs
    rw [← hf, List.find?_isSome]
    refine ⟨x, hx, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, x.joinedAt s = some y :=
      Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, hj', by simp⟩)
    simp [hy, hys, ((hI.once x hx).2 _ _ _ _ _ (Opening.joinedAt_mem hy) hj').1]
  rw [interp_congr c.I (v' := fun j => c.truePt s j d.1 d.2 v + μ.lag s j • μ.Δ s d.2.b d.1 v) fun j hj => ?_]
  · refine interp_of_isPoly c.I ((Dealing.members_nodup.filter _).sublist (List.take_sublist ..)) (fun l hl => ?_)
      ((Opening.truePt_isPoly c s d.1 d.2 v).add (h4 ok _)) (by rw [List.length_take]; omega) 0
    have := (Dealing.members_bounds (List.mem_filter.1 (List.mem_of_mem_take hl)).1).2
    have := (Dealing.sized ok).2.2.2
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 (List.mem_of_mem_take hj)).2
    rw [hx, Option.map_some, Option.elim_some]
    rw [← hf] at hx
    have k := List.find?_some hx
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at k
    obtain ⟨⟨y, hy, rfl⟩, xs, hxs⟩ := k
    have hn := List.idxOf_lt_length_of_mem hv
    rw [Ctx.myPt, Both.Move₃.ptsOn_proc, hxs, Option.map_some, Option.getD_some,
      fam x (List.mem_of_find?_eq_some hx) _ _ xs (Opening.joinedAt_mem hy) (Opening.ptsOn_mem hxs), h2, Both.Move.position, hy]
    simp [Both.Move₂.pts, h3, List.getD_eq_getElem?_getD, hn]

theorem near_corrupt {p : Base.Setup L} {c d : Ctx Fq (V L) ℕ} (n : Base.Near c d) {s i} (hh : ¬ c.honest s i)
    (hS : ∀ b l key u, d.strm s b i l key u = c.strm s b i l key u) : Base.atZero (p.excused d) s i = c.truePt s 0 i :=
  (congrFun (congrFun n.excused.2.2.2.2.2.1 s) i).trans (corrupt_same hh hS).2.2.1
theorem lay_params (p : Game.Setup L) (u τ υ π z S τ' υ' π' S') :
    (p.params u τ υ π z S).layout = (p.params u τ' υ' π' z S').layout := rfl
theorem lay_set (q : Base.Setup L) (c : Ctx Fq (V L) ℕ) (F M W CF CM Cw Pw W' l) :
    (Luck.Vec.setMul (Luck.rp (q.excused c) F M W CF CM Cw Pw) W' l).layout = c.layout ∧
      (Luck.Vec.setMul (Luck.rp (q.excused c) F M W CF CM Cw Pw) W' l).I = c.I := ⟨rfl, rfl⟩
theorem lay_exc (q : Base.Setup L) (c : Ctx Fq (V L) ℕ) : (q.excused c).layout = c.layout := rfl
theorem mid_I (σ circ) : (mid Z σ circ).I = nodes := (lay_set ..).2
theorem hon_of {c d : Ctx Fq (V L) ℕ} {f} (h1 : c.cor = f) (h2 : d.cor = f) {s i} (h : c.honest s i) : d.honest s i := by
  simpa only [Ctx.honest, h1, h2] using h
theorem game_eq (p : Game.Setup L) (u H τ υ π) : p.game u H τ υ π = p.params u τ υ π (p.circuit u H) (strmOf p τ) := rfl
theorem circ_q (S : Scene L) : S.q.circuit S.u S.H = S.p.circuit S.u S.H := Lifts.tag_circuit ..
theorem game_circ (h : Z.Ok) : (Z.E.c Z.ω).circ = Z.S.p.circuit Z.S.u Z.S.H := by
  rw [Env.circ, show Z.ω.H = Z.S.H from h.hash]
  exact circ_q _
theorem set_calls (c : Ctx Fq (V L) ℕ) (F M W CF CM Cw Pw W' l) : let e := Luck.Vec.setMul (Luck.rp c F M W CF CM Cw Pw) W' l
    e = withCalls c e ∧ c = withCalls e c := ⟨rfl, rfl⟩
theorem mid_calls (σ circ) : mid Z σ circ = withCalls (Z.tag circ) (mid Z σ circ) ∧
    Z.tag circ = withCalls (mid Z σ circ) (Z.tag circ) := set_calls ..
theorem excused_calls {p : Base.Setup L} {c d : Ctx Fq (V L) ℕ} (h : d = withCalls c d) :
    p.excused d = withCalls (p.excused c) (p.excused d) := by rw [h]; rfl
theorem own_calls (circ) : Z.E.own Z.ω' circ = withCalls (Z.tag circ) (Z.E.own Z.ω' circ) := excused_calls (params_same ..)
theorem Akin.of_calls {c d : Ctx Fq (V L) ℕ} (h : d = withCalls c d) (hs : d.strm = c.strm) : Akin c d := by
  refine ⟨?_, ?_, ?_, ?_, hs⟩ <;> rw [h] <;> rfl
def τs (Z : Pairing I) (x : Place (V L)) : V L := if Luck.IsChain x then Z.S.τN x else Z.ω.τ x
abbrev star (Z : Pairing I) : Ctx Fq (V L) ℕ := Z.S.q.game Z.S.u Z.S.H (τs Z) Z.S.υN Z.S.π
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n)
include B hk
theorem opened : Z.O.state (Z.σ' k) = Z.sh.μ.state (Z.S.N (Z.σ k)) :=
  have := inj B; state_eq (B.placed k hk)
theorem opened_proc {x} (hx : x ∈ (Z.σ k).procs) : Z.O.proc (Z.sh.proc x) = Z.sh.μ.proc (Z.sh.m.proc (Z.S.O.proc x)) :=
  have := inj B; proc_eq (B.placed k hk x hx)
theorem star_run : (star Z).Good ∧ (star Z).Reachable .none (Z.S.N (Z.σ k)) ∧ (star Z).NoLuck (Z.S.N (Z.σ k)) := by
  have c := cover B.ok (τ := τs Z) (υ := Z.S.υN) (fun x hx => by
    unfold τs; split; exacts [(B.ok.tabs.1 x hx).symm, rfl]) (fun x hx => (B.ok.tabs.2.1 x hx).symm) (Z.j k)
  rw [← B.real k hk]
  refine ⟨good_game _ _ _ _ _ _ Z.dims (fun x => ?_) Keyed.lies_uN ⟨B.ok.ok.ok.2.2.1, B.ok.ok.ok.2.2.2.1⟩ B.ok.ok.binds,
    c.1 ▸ reach_stage _ _, c.2.2 (B.real k hk ▸ (B.on k hk).noLuck)⟩
  unfold τs
  split
  exacts [Keyed.lies_tN x, lies_inField _ _ x]
omit hk in
theorem zero_corrupt {s i} (hh : ¬ (star Z).honest s i) :
    Base.atZero (Z.tag (Z.S.p.circuit Z.S.u Z.S.H)) s i = (star Z).truePt s 0 i := by
  have n := params_near (p := Z.S.q) (u := Z.S.u) (τ := τs Z) (τ' := Z.τt) (υ := Z.S.υN) (υ' := Z.S.υN) (π := Z.S.π)
    (π' := Z.ω'.π) (fun _ _ _ _ => (if_pos trivial).trans (if_pos trivial).symm) (circ := Z.S.p.circuit Z.S.u Z.S.H) rfl
    (strmOf Z.S.q (τs Z)) fun s b i l key v => if Z.S.q.pair s i l then Z.ω'.τ' (.stream s b i l 0 v) else Z.τt (.stream s b i l key v)
  have hp (l) : ¬ Z.S.q.pair s i l := fun h => hh ((Digests.pair_iff (c := star Z) rfl).1 h).1
  rw [star, game_eq, circ_q] at hh ⊢
  refine near_corrupt n hh fun b l key v => ?_
  replace hp := hp l
  simp only [params_strm, strmOf, if_neg hp]
  refine congrArg (Z.S.q.draw · v) (((if_neg id).trans (B.ok.linked.rest _ ?_)).trans (if_neg id).symm)
  intro s' b' i' l' u' h e
  cases e
  exact hp h
omit hk in
theorem akin_own (circ) : Akin (Z.tag circ) (Z.E.own Z.ω' circ) := by
  have a := (akin_t (circ := circ) B).excused (p := Z.S.p.toSetup) (q := Z.S.q.toSetup) rfl
  have b := (akin (circ := circ) B (τ := Z.ω'.τ) (υ := Z.ω'.υ) fun _ _ _ _ _ _ => rfl).excused (p := Z.S.p.toSetup)
    (q := Z.S.q.toSetup) rfl
  exact .of_calls (own_calls circ) (b.strm.trans a.strm.symm)
omit hk in
theorem lays (σ) : let C := Z.S.p.circuit Z.S.u Z.S.H; (star Z).layout = (Z.E.c Z.ω).layout ∧
    (mid Z σ C).layout = (Z.E.c Z.ω).layout ∧ (Z.tag C).layout = (Z.E.c Z.ω).layout := by
  rw [Env.c, show Z.ω.H = Z.S.H from B.ok.hash, star, game_eq, game_eq, circ_q]
  exact ⟨lay_params .., (lay_set ..).1.trans (lay_params ..), (lay_exc ..).trans (lay_params ..)⟩
omit B hk in
theorem wires_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') : c'.wires = c.wires := by
  have e : (withCalls c c').wire = c.wire := by
    funext F s ys Ds pt w
    unfold Ctx.wire
    rfl
  rw [h]
  funext F s pub pt
  simp only [Ctx.wires, e]
  rfl
theorem mem_N {x} (hx : x ∈ (Z.σ k).procs) : Z.sh.m.proc (Z.S.O.proc x) ∈ (Z.S.N (Z.σ k)).procs :=
  List.mem_map_of_mem (List.mem_map_of_mem hx)
omit B hk in
theorem star_I : (star Z).I = nodes := rfl
omit B hk in
theorem star_cor : (star Z).cor = Z.S.p.cor := rfl
omit B hk in
theorem move_lay : Z.sh.μ.lay = (Z.E.c Z.ω).layout := rfl
omit B hk in
theorem star_lag {s : Sd L} (h : (star Z).committeeOk s.committee = true) (a : V L) : IsPoly Fq s.f fun j => Z.sh.μ.lag s j • a :=
  lag_poly (p := Z.S.q.toSetup) (c := star Z) star_I star_cor h a
omit hk in
theorem shift_off {s i} (hh : ¬ (star Z).honest s i) (b) : Z.sh.μ.Δ s b i = 0 :=
  B.ok.linked.corrupt s b i fun h => hh (hon_of (c := Z.E.c Z.ω) Ag.game_nodes.2 star_cor h)
theorem held_zero {s D d v} (hD : (Z.S.N (Z.σ k)).Had (.held (.deal s 1 D))) (hd : d ∈ Ctx.counted .none s 1 D)
    (hv : v ∈ (Z.E.c Z.ω).layout s []) : let C := Z.S.p.circuit Z.S.u Z.S.H
    held (mid Z (Z.σ' k) C) (Z.O.state (Z.σ' k)) s d.1 d.2 v = Base.atZero (Z.tag C) s d.1 d.2 v ∧
      Base.atZero (Z.tag C) s d.1 d.2 v = Base.atZero (Z.E.own Z.ω' C) s d.1 d.2 v := by
  intro C
  have on := B.on k hk
  have hG := Ag.good on
  have hI := Dealing.inv_reach hG on.now.reach
  have he := (Top.heldCounts _ hG _ on.now.reach s 1 D hD).1
  have hb : d.2.prev = [] := Output.counted_prev hd
  obtain ⟨lay, lay', -⟩ := lays B (Z.σ' k)
  rw [← hb] at hv
  have a : held (mid Z (Z.σ' k) C) (Z.O.state (Z.σ' k)) s d.1 d.2 v = Base.atZero (Z.E.own Z.ω' C) s d.1 d.2 v := by
    obtain ⟨x, hx, hh⟩ := hD
    obtain ⟨hok, hr⟩ := hI.facts x hx _ hh s 1 D rfl
    obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hd
    obtain ⟨H', hc, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [opened B hk, held_moved (c' := mid Z _ C) (μ := Z.sh.μ) hG on.now.reach on.noLuck he hd hv
      ((mid_I ..).trans Ag.game_nodes.1.symm) lay' rfl fun h => lag_poly (p := Z.S.q.toSetup) rfl rfl h]
    exact (atZero_deal on (congrArg (·.rows) (game_circ B.ok).symm)
      (Dealing.counted_dealt hI hok hr (Dealing.members_bounds hi).1 hc) v hv).symm
  by_cases hh : (star Z).honest s d.1
  · have e := congrFun (congrFun ((akin_own B C).eq.2.2.2.2.1 s d.1 (hon_of (f := Z.S.p.cor) rfl rfl hh)) d.2) v
    exact ⟨a.trans e, e.symm⟩
  · obtain ⟨g1, g2, g3⟩ := star_run B hk
    have m := held_moved (c' := mid Z (Z.σ' k) C) (μ := Z.sh.μ) g1 g2 g3 he hd (by rw [lay]; exact hv)
      ((mid_I ..).trans star_I.symm) (lay'.trans lay.symm) (move_lay.trans lay.symm) star_lag
    rw [shift_off B hh, Pi.zero_apply, smul_zero, add_zero, ← zero_corrupt B hh, ← opened B hk] at m
    exact ⟨m, m.symm.trans a⟩
theorem mine_eq {x} (hx : x ∈ (Z.σ k).procs) (s) : let C := Z.S.p.circuit Z.S.u Z.S.H; let X := Z.O.proc (Z.sh.proc x)
    mine (Z.own (Z.σ' k) C) (Z.σ' k) (Z.sh.proc x) s = Game.mine (Z.tag C) X s ∧
      Game.mine (Z.tag C) X s = Game.mine (Z.E.own Z.ω' C) X s := by
  intro C X
  have := inj B
  have R := rel_mid B (σ := Z.σ' k) (circ := C)
  have w1 : (mid Z (Z.σ' k) C).wires = (Z.tag C).wires := wires_calls (mid_calls ..).1
  have w2 : (Z.E.own Z.ω' C).wires = (Z.tag C).wires := wires_calls (own_calls _)
  have lay : (Z.tag C).layout = (Z.E.c Z.ω).layout := (lays B (Z.σ' k)).2.2
  have e : mine (Z.own (Z.σ' k) C) (Z.σ' k) (Z.sh.proc x) s = (Z.tag C).wires .none s
      ⟨(Ctx.gateDeal .none X s 1).toList, [], none, []⟩ (held (mid Z (Z.σ' k) C) (Z.O.state (Z.σ' k)) s) := by
    rw [mine, ← Keep.wires_pub R s _ fun i H => Keyed.held_map (σ' := Z.O.state (Z.σ' k)) Z.O.proc rfl (Keep.I_eq R)
      (fun _ => Keep.joinedAt_proc ..) (fun _ => Keep.ptsOn_proc ..) fun _ => Keep.myPt_proc R .., w1, Keep.gateDeal_proc]
    cases Ctx.gateDeal .none (Z.sh.proc x) s 1 <;> rfl
  rw [e, Game.mine, Game.mine, w2]
  cases hD : Ctx.gateDeal .none X s 1 with
  | none => exact ⟨Values.wire_congr fun b d hd => by simp [Ctx.countedAll] at hd,
      Values.wire_congr fun b d hd => by simp [Ctx.countedAll] at hd⟩
  | some D =>
    have hm : (Z.S.N (Z.σ k)).Had (.held (.deal s 1 D)) := ⟨_, mem_N B hk hx, Dealing.gateDeal_mem (by
      rw [← Both.Move₃.gateDeal_proc Z.sh.μ, ← opened_proc B hk hx]; exact hD)⟩
    exact ⟨wires_congr (pub := ⟨[D], [], none, []⟩) rfl fun d hd v hv => (held_zero B hk hm hd (lay ▸ hv)).1,
      wires_congr (pub := ⟨[D], [], none, []⟩) rfl fun d hd v hv => (held_zero B hk hm hd (lay ▸ hv)).2⟩
end Gyre.Async.Hashed.Follow
