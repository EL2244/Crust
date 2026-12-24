import Gyre.Async.Quantum.Proof.Hashed.FollowDeal
import Gyre.Async.Quantum.Proof.Hashed.FollowSize
open Gyre.Async.Both.Move Gyre.Async.Coupling Gyre.Async.Dealing Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {k : ℕ} {y pid} {x : Proc ℕ (V L)}

theorem calls_eq {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') : c'.gate .none = c.gate .none ∧ c'.colsOn = c.colsOn ∧
    c'.masksOn = c.masksOn ∧ c'.myPt = c.myPt := by
  have w := wires_calls h
  have e (s η msg look st) : c'.needs .none s η msg look st = c.needs .none s η msg look st :=
    h ▸ Keep.needs_re c { c' with dealTag := c.dealTag } ..
  rw [h] at w e ⊢
  refine ⟨?_, ?_, ?_, rfl⟩
  · funext x s st run
    simp only [Ctx.gate, Ctx.pubFor, e]
    rfl
  · funext F s pub st j pt
    simp only [Ctx.colsOn, Ctx.stepVals, w]
    rfl
  · funext F s pub st j pt
    simp only [Ctx.masksOn, w]
    rfl
theorem shapes_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') : c'.shapes = c.shapes := by
  rw [h]
  rfl
theorem proofOn_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') {s pub st j pt hs} {v : List ℕ}
    (hh : (s.positions.map fun l => (vecFor (c.colsOn .none s pub st j pt) (c.masksOn .none s pub st j pt) l, v.getD (l - 1) 0)) = hs)
    (hw : c'.weight s pub.deals st j hs = c.weight s pub.deals st j hs)
    (hm : c'.mulMasked s (c.shapes .none s pub.deals) pub st j hs = c.mulMasked s (c.shapes .none s pub.deals) pub st j hs) :
    c'.proofOn .none s pub st j pt v = c.proofOn .none s pub st j pt v := by
  obtain ⟨-, a2, a3, -⟩ := calls_eq h
  simp only [Ctx.proofOn, Ctx.mkProof, a2, a3, hh, wires_calls h, shapes_calls h, hw, hm]
theorem live_any (c c' : Ctx Fq (V L) ℕ) : c'.live = c.live := rfl
theorem step_grows {c : Ctx Fq (V L) ℕ} {b σ σ'} (hm : ∀ x ∈ State.procs σ, Member x)
    (h : c.step .none (.loc pid b) σ = some σ') : size σ < size σ' := by
  obtain ⟨x, r, hx, hr, rfl⟩ := Basic.step_loc h
  exact size_add hx (act_ne (hm x (Dealing.running_mem hx)) (.inl rfl) hr)
theorem member_open {O : Opn ℕ (V L)} {σ : State ℕ (V L)} (h : ∀ x ∈ σ.procs, Member x) : ∀ x ∈ (O.state σ).procs, Member x := by
  rintro _ hx s j sh hj
  obtain ⟨x, h0, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hj
  cases z <;> cases e
  exact h x h0 _ _ _ hz
theorem member_sh {T : Sh Fq (V L) ℕ} {σ : State ℕ (V L)} (h : ∀ x ∈ σ.procs, Member x) : ∀ x ∈ (T.state σ).procs, Member x := by
  rintro _ hx s j sh hj
  obtain ⟨x, h0, rfl⟩ := List.mem_map.1 hx
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hj
  cases z <;> cases e
  exact h x h0 _ _ _ hz
theorem size_N (σ) : size (Z.S.N σ) = size σ := (size_mv _).trans (size_open _)
theorem acts_at (h : Z.S.l[k]? = some y) (hp : Z.S.Passes (Z.σ k) y) {a} (ha : Z.S.lift (Z.σ k) y.1 = some a) :
    (Z.S.acts Z.n)[Z.j k]? = some a ∧ Z.j (k + 1) = Z.j k + 1 := by
  have e := acts_succ h
  rw [if_pos hp, ha] at e
  obtain ⟨t, ht⟩ := acts_prefix (S := Z.S) (List.getElem?_eq_some_iff.1 h).1 le_rfl
  refine ⟨?_, by rw [Pairing.j, e]; simp⟩
  rw [← ht, e]
  simp
variable (B : Z.Base)
include B
theorem simFor_eq (m X b) : Z.E.simFor Z.ω' m X b = Z.E.own Z.ω' (circT Z (Z.E.own Z.ω' (circ₀ Z)) m X b) := by
  unfold Env.simFor
  rw [show Z.ω'.H = Z.S.H from B.ok.hash, show Z.E.p.circuit Z.E.u Z.S.H = _ from circ_q _]
  cases b <;> rfl
theorem game_calls : Z.E.c Z.ω = withCalls Z.S.cN (Z.E.c Z.ω) := by
  rw [Env.c, show Z.ω.H = Z.S.H from B.ok.hash, B.ok.tabs.2.2.2]
  exact params_same ..
theorem read_game (s pub st j) : let X := Z.sh.m.proc (Z.S.O.proc x); let c := Z.E.c Z.ω
    c.gate .none X s st 2 = (Z.S.c.gate .none x s st 2).map Z.O.pub ∧
    c.colsOn .none s (Z.O.pub pub) st j (c.myPt X s) = Z.S.c.colsOn .none s pub st j (Z.S.c.myPt x s) ∧
    c.masksOn .none s (Z.O.pub pub) st j (c.myPt X s) = Z.S.c.masksOn .none s pub st j (Z.S.c.myPt x s) := by
  have := inj B
  obtain ⟨a1, a2, a3, a4⟩ := calls_eq (game_calls B)
  obtain ⟨b1, b2, b3, b4⟩ := calls_eq (c := Z.S.c) (c' := Z.S.mid) (Keyed.mid_calls ..)
  have R := B.lifted.rel
  simp only [a1, a2, a3, a4, ← b1, ← b2, ← b3, ← b4, pub_eq, funext (pub_eq (T := Z.sh) (O := Z.S.O))]
  exact ⟨(gate_key (Mir.rel B) ..).trans (by rw [show Z.sh.m.c = Z.S.c₁ from rfl, Keep.gate_proc R, Option.map_map]; rfl),
    (Calc.colsOn_key (Mir.rel B) ..).trans (Keep.colsOn_pub R _ _ (Keep.myPt_proc R s) ..),
    (Calc.masksOn_key (Mir.rel B) ..).trans (Keep.masksOn_pub R _ _ (Keep.myPt_proc R s) ..)⟩
theorem read_sim (σ circ s pub st j) (x : Proc ℕ (V L)) : let X := Z.O.proc x; let c := Z.tag circ; let c' := Z.own σ circ
    c.gate .none X s st 2 = (c'.gate .none x s st 2).map Z.O.pub ∧
    c.colsOn .none s (Z.O.pub pub) st j (c.myPt X s) = c'.colsOn .none s pub st j (c'.myPt x s) ∧
    c.masksOn .none s (Z.O.pub pub) st j (c.myPt X s) = c'.masksOn .none s pub st j (c'.myPt x s) := by
  have := inj B
  obtain ⟨a1, a2, a3, a4⟩ := calls_eq (mid_calls (Z := Z) σ circ).2
  have R := rel_mid B (σ := σ) (circ := circ)
  simp only [a1, a2, a3, a4]
  exact ⟨Keep.gate_proc R .., Keep.colsOn_pub R _ _ (Keep.myPt_proc R s) .., Keep.masksOn_pub R _ _ (Keep.myPt_proc R s) ..⟩
theorem send_make {s st v₀ m g} (ha : y.1 = .loc pid (.arith (.mulSend s st v₀)))
    (h : Z.Acts k y pid x (.arith (.mulSend s st (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)))))
    (hf : Coupling.Follows Z.E Z.ω Z.ω' (Z.S.N (Z.σ (k + 1))) (made Z.E Z.ω Z.a (Z.j (k + 1))) m g) :
    let b : Async.Local ℕ (V L) := .arith (.mulSend s st (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)))
    let v := (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)).mapIdx fun l w =>
      if Z.sh.μ.hon s (position x s) && Z.sh.μ.hon s (l + 1) then 0 else w
    let circ := Z.circ m (Z.σ' k) (Z.sh.proc x) (.arith (.mulSend s st v)); let X := Z.O.proc (Z.sh.proc x); let c := Z.tag circ
    Z.Mirror Z.S.mid (Z.own (Z.σ' k) circ) x (Z.sh.proc x) b (.arith (.mulSend s st v)) ∧
      ∀ z pub, (c.actMulSend .none X s st v).isSome → c.live X s = some z → c.gate .none X s st 2 = some pub →
        (mid Z (Z.σ' k) circ).proofOn .none s pub st z.1 (c.myPt X s) v = c.proofOn .none s pub st z.1 (c.myPt X s) v := by
  intro b v circ X c
  have := inj B
  have hk := Mir.le_n h
  have hx := Mir.mem_procs h
  have on := B.on k hk.le
  have on' := B.on (k + 1) hk
  have hp : Z.S.Passes (Z.σ k) y := fun _ _ _ e1 e2 _ => by
    obtain ⟨rfl, rfl⟩ := Act.loc.inj (Option.some.inj (h.2.1.symm.trans e1))
    exact ⟨nofun, nofun, nofun, nofun, nofun⟩
  obtain ⟨j1, j2⟩ := acts_at h.1 hp (a := y.1) (by rw [ha]; rfl)
  have bl : Below (Z.S.N (Z.σ k)) (Z.S.N (Z.σ (k + 1))) := by
    rw [← B.real k hk.le, ← B.real _ hk]
    exact Coupling.below (j2 ▸ Nat.le_succ _)
  have sf : Z.E.simFor Z.ω' m (Z.sh.μ.proc (Z.sh.m.proc (Z.S.O.proc x))) (.arith (.mulSend s st v)) = Z.E.own Z.ω' circ := by
    rw [simFor_eq B, ← opened_proc B hk.le hx]
    exact congrArg _ (circ_eq B hk.le hx m (.arith (.mulSend s st v))).2
  obtain ⟨t1, t2, t3, t4⟩ := calls_eq (own_calls (Z := Z) circ)
  have gt : c.gate .none X s st 2 = (Z.S.c.gate .none x s st 2).map Z.O.pub := by
    have A := agrees on on' bl hf (mem_N B hk.le hx) (.arith (.mulSend s st v))
    rw [show Z.E.move Z.ω Z.Δ = Z.sh.μ from rfl, sf] at A
    obtain ⟨d, hd⟩ := A.same.eq
    rw [← t1, ← (read_game B s ⟨[], [], none, []⟩ st 0).1, show X = _ from opened_proc B hk.le hx, hd]
    exact Both.Three.gate_eq (hd ▸ A) ..
  have gs : (Z.own (Z.σ' k) circ).gate .none (Z.sh.proc x) s st 2 = Z.S.c.gate .none x s st 2 :=
    Option.map_injective Keep.pub_inj ((read_sim B _ _ s ⟨[], [], none, []⟩ st 0 _).1.symm.trans gt)
  have l1 := Mir.live_proc Z.sh x Z.S.c (Z.own (Z.σ' k) circ) s
  have l2 := Keep.live_proc (O := Z.O) (Z.sh.proc x) (Z.own (Z.σ' k) circ) c s
  have i1 : ((Z.own (Z.σ' k) circ).actMulSend .none (Z.sh.proc x) s st v).isSome ↔
      (Z.S.c.actMulSend .none x s st (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l))).isSome := by
    rw [send_iff, send_iff, l1, gs, Mir.has_fellBack, Mir.provedIn_proc, Option.isSome_map]
  have i2 : (c.actMulSend .none X s st v).isSome ↔ ((Z.own (Z.σ' k) circ).actMulSend .none (Z.sh.proc x) s st v).isSome := by
    rw [send_iff, send_iff, l2, gt, gs, Keep.has_fell, Keep.provedIn_proc, Option.isSome_map]
  by_cases acc : (Z.S.c.actMulSend .none x s st (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l))).isSome
  swap
  · refine ⟨⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩, fun _ _ g => (acc (i1.1 (i2.1 g))).elim⟩
    rw [Mir.vecs_mid]
    simp only [b, vecs, Bool.eq_false_iff.2 acc, Bool.eq_false_iff.2 (mt i1.1 acc), filter_no, Option.bind_none,
      Option.getD_none, List.map_nil]
  obtain ⟨g1, g2, g3⟩ := send_iff.1 acc
  obtain ⟨⟨j, sh⟩, g1⟩ := Option.isSome_iff_exists.1 g1
  obtain ⟨pub, g2⟩ := Option.isSome_iff_exists.1 g2
  obtain ⟨r, pf, hr1, hr2, hr3, hr4⟩ := sending_some (D := Z.S.dig) (au := Z.S.c.auth (Z.σ k)) (way := y.2)
    (v := s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)) g1 g2 g3
  have nx := go_made h hr1 hr4
  have hs : position x s = j := by rw [position, Keep.live_joined g1]; rfl
  have fil := B.filled (k + 1) hk _ (nx ▸ List.mem_of_getElem? (Basic.add_self r h.2.2)) s st 2 j pf (by decide)
    (.inr (List.mem_append_left _ hr2))
  have vals : ∀ l ∈ s.positions, (vecFor (c.colsOn .none s (Z.O.pub pub) st j (c.myPt X s)) (c.masksOn .none s (Z.O.pub pub) st j
      (c.myPt X s)) l, v.getD (l - 1) 0) = Z.sh.μ.entry s st j l (vecFor (Z.S.c.colsOn .none s pub st j (Z.S.c.myPt x s))
        (Z.S.c.masksOn .none s pub st j (Z.S.c.myPt x s)) l, (s.positions.map fun l => Z.S.ς (s, st, positionOf x s, l)).getD (l - 1) 0) := by
    have e : Z.S.N (Z.σ (k + 1)) = (Z.E.go Z.ω y.1 (Z.S.N (Z.σ k))).getD (Z.S.N (Z.σ k)) := by
      rw [← B.real _ hk, j2, ← B.real k hk.le]
      exact script_next _ _ j1 _
    have gr : size (Z.S.N (Z.σ k)) < size (Z.S.N (Z.σ (k + 1))) := by
      rw [size_N, size_N, nx]
      exact size_add h.2.2 (List.ne_nil_of_mem hr2)
    cases e' : Z.E.go Z.ω y.1 (Z.S.N (Z.σ k)) with
    | none => rw [e, e'] at gr; exact absurd gr (lt_irrefl _)
    | some σ₁ =>
      obtain ⟨b₁, r1, r2⟩ := move_some e'
      have hX : (Z.S.N (Z.σ k)).running pid = some (Z.sh.m.proc (Z.S.O.proc x)) := by
        rw [Scene.N, running_mv, Keep.running_state, h.2.2]; rfl
      rw [ha, show Z.E.p.resolve Z.ω.τ Z.ω.ς (Z.S.N (Z.σ k)) (.loc pid (.arith (.mulSend s st v₀))) =
        ((Z.S.N (Z.σ k)).running pid).map _ from rfl, hX, Option.map_some, Digests.positionOf_proc, B.ok.tabs.2.2.1,
        show positionOf (Z.S.O.proc x) s = positionOf x s by simp only [positionOf, Keep.joinedAt_proc]] at r1
      cases r1
      obtain ⟨x₁, r₁, a1, a2, a3⟩ := Basic.step_loc r2
      obtain rfl := Option.some.inj (hX.symm.trans a1)
      have V := (values on on' hf (B.real _ hk ▸ (made_spec on.fit _).2.2.1) hX a2 (by rw [e, e', a3]; rfl)).mul
        s j sh st (Z.O.pub pub) _ rfl (by
          rw [← g1, live_any Z.S.cN]; exact (live_proc _ (Mir.rel B) s).trans (Keep.live_proc _ Z.S.c _ s))
        ((read_game B s pub st j).1.trans (by rw [g2]; rfl))
      simp only [Both.Move₂.act, position_open, show Z.E.move Z.ω Z.Δ = Z.sh.μ from rfl] at V
      rw [sf, ← opened_proc B hk.le hx, ← hs] at V
      have V' := congrArg Proof.hashes V
      simp only [Ctx.proofOn, Ctx.mkProof, Both.Move₂.proof, Both.Move₂.hashes, t2, t3, t4, hs, (read_game B s pub st j).2] at V'
      intro l hl
      have := congrArg (·[l - 1]?) V'
      simp only [List.getElem?_mapIdx, positions_map_get _ hl, Option.map_some, Option.some.injEq,
        Nat.sub_add_cancel (mem_positions.1 hl).1] at this
      exact hs ▸ this
  obtain ⟨-, s2, s3⟩ := read_sim B (Z.σ' k) circ s pub st j (Z.sh.proc x)
  refine ⟨⟨⟨(·.2.2.2.2), rfl, nofun⟩, ⟨rfl, nofun⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩, fun z pub' _ g4 g5 => ?_⟩
  · rw [Mir.vecs_mid]
    simp only [b, vecs, acc, i1.2 acc, l1, g1, gs, g2, filter_yes, Option.map_some, Option.bind_some, Option.getD_some,
      List.map_map]
    exact List.map_congr_left fun l hl => congrArg (s, st, j, l, ·) (by rw [← s2, ← s3]; exact vals l hl)
  · obtain rfl : z = _ := Option.some.inj ((g4.symm.trans l2).trans (l1.trans (by rw [g1]; rfl)))
    obtain rfl : pub' = Z.O.pub pub := Option.some.inj (g5.symm.trans (gt.trans (by rw [g2]; rfl)))
    have f := (B.lifted.fit k y pid _ x h.1 h.2.1 h.2.2).1.vec
    rw [Mir.vecs_mid] at f
    simp only [vecs, acc, g1, g2, filter_yes, Option.map_some, Option.bind_some, Option.getD_some,
      List.forall_mem_map] at f
    have hh : (s.positions.map fun l => (vecFor (c.colsOn .none s (Z.O.pub pub) st j (c.myPt X s)) (c.masksOn .none s (Z.O.pub pub) st j
        (c.myPt X s)) l, v.getD (l - 1) 0)) = Z.O.hashes s st j pf.hashes := by
      rw [hr3]
      refine List.ext_getElem (by simp only [Opn.hashes, List.length_map, List.length_mapIdx]) fun n h1 _ => ?_
      have hn : s.positions[n]'(by simpa only [List.length_map] using h1) = n + 1 := by simp [Sid.positions, Nat.add_comm]
      have hl : n + 1 ∈ s.positions := hn ▸ List.getElem_mem _
      simp only [Opn.hashes, List.getElem_map, List.getElem_mapIdx, hn, vals _ hl]
      exact congrArg _ (f _ hl (by simp [vecFor])).symm
    have R := rel_mid B (σ := Z.σ' k) (circ := circ)
    obtain ⟨m1, m2, -⟩ := mul_low (σ := Z.σ' k) (circ := circ) B fil (c.shapes .none s (Z.O.pub pub).deals) pub
    exact proofOn_calls (mid_calls (Z := Z) (Z.σ' k) circ).1 hh ((R.weight s pub.deals st j pf.hashes).trans m1.symm)
      ((R.mulMasked s _ pub st j pf.hashes).trans m2.symm)
end Gyre.Async.Hashed.Follow
