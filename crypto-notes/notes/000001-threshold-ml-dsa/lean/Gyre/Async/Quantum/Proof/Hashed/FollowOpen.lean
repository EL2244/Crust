import Gyre.Async.Quantum.Proof.Hashed.FollowAgree
import Gyre.Async.Quantum.Proof.Hashed.Keep
import Gyre.Async.Quantum.Proof.Hashed.Local
import Gyre.Async.Quantum.Proof.Hashed.Turn
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Coupling.Idx L} {Z : Pairing I}

abbrev circ₀ (Z : Pairing I) : Circ Fq (V L) ℕ := Z.S.p.circuit Z.S.u Z.S.H
abbrev playT (Z : Pairing I) (m : Rec L) := Z.S.q.play Z.S.u Z.S.H Z.τt Z.ω'.τ' Z.S.υN Z.ω'.π m
abbrev playR (Z : Pairing I) (m : Rec L) (way : Way (V L)) := play Z.S.p Z.S.u Z.S.H Z.g Z.g' Z.τ Z.ω'.τ' Z.ω'.π m way
def circT (Z : Pairing I) (c : Ctx Fq (V L) ℕ) (m : Rec L) (x : Proc ℕ (V L)) : Async.Local ℕ (V L) → Circ Fq (V L) ℕ
  | .arith a => m.circ Z.S.u c a.sid (Game.mine c x a.sid) (Z.S.p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
      (a matches .toKings _ .coms)
  | _ => circ₀ Z
theorem rec_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') (m : Rec L) (u) : m.circ u c' = m.circ u c := by
  rw [h]
  rfl
theorem rec_same {c c' : Ctx Fq (V L) ℕ} (h : c' = { withCalls c c' with dealTag := c'.dealTag }) (m : Rec L) (u) :
    m.circ u c' = m.circ u c := by
  rw [h]
  rfl
theorem auth_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') : c'.auth = c.auth := by
  rw [h]
  rfl
theorem join_calls {c c' : Ctx Fq (V L) ℕ} (h : c' = withCalls c c') (F au x s) :
    c'.act F au x (.join s) = c.act F au x (.join s) := by
  rw [h]
  rfl
section
attribute [local irreducible] Setup.own own Rec.circ Setup.circuit Ctx.act Ctx.auth Ctx.step Game.mine mine
  Setup.lag act
theorem playT_loc (m pid b σ) : playT Z m (.loc pid b) σ = (σ.running pid).bind fun x =>
    ((Z.tag (circT Z (Z.tag (circ₀ Z)) m x b)).act (flagsOf b) ((Z.tag (circ₀ Z)).auth σ) x b).map (σ.add pid x) := by
  unfold circT circ₀
  rw [← circ_q]
  cases b <;> rfl
theorem playR_loc (m way pid b σ) : playR Z m way (.loc pid b) σ = (σ.running pid).bind fun x =>
    (act Z.dig (Z.own σ (Z.circ m σ x b)) (flagsOf b) ((Z.own σ (circ₀ Z)).auth σ) x way b).map (σ.add pid x) := by
  cases b <;> rfl
theorem play_other {a : Act ℕ (V L)} (ha : ∀ pid b, a ≠ .loc pid b) (m way σ) :
    playT Z m a σ = (Z.tag (circ₀ Z)).step .none a σ ∧ playR Z m way a σ = (Z.own σ (circ₀ Z)).step .none a σ := by
  refine ⟨?_, ?_⟩
  · rw [circ₀, ← circ_q]
    cases a <;> first | rfl | exact (ha _ _ rfl).elim
  · cases a <;> first | rfl | exact (ha _ _ rfl).elim
end
theorem flags_or (b : Async.Local ℕ (V L)) : flagsOf b = .none ∨ flagsOf b = .only .joinAnyShare ∧ ∃ s, b = .join s := by
  cases b <;> first | exact .inl rfl | exact .inr ⟨rfl, _, rfl⟩
theorem act_other {D F au x way} {c : Ctx Fq (V L) ℕ} {b : Async.Local ℕ (V L)} (h : ¬ Changed b) : act D c F au x way b = c.act (flagsOf b) au x b ∨
    act D c F au x way b = c.act F au x b := by
  cases b with
  | deal a => cases a <;> first | exact (h trivial).elim | exact .inl rfl
  | arith a => cases a <;> first | exact (h trivial).elim | exact .inr rfl
  | _ => exact .inr rfl
theorem inject_same {c : Ctx Fq (V L) ℕ} {σ pid q s i n l n' y y'} (h : c.honest s i) :
    c.step .none (.inject pid q (.frame ⟨s, i, n, l, n', y⟩)) σ = c.step .none (.inject pid q (.frame ⟨s, i, n, l, n', y'⟩)) σ := by
  simp only [Ctx.step, Opening.flag_off, Bool.false_or]
  split_ifs with hq
  · have : s.party i ≠ some q := fun e => by simp [Ctx.honest, e, hq] at h
    simp [Ctx.take, Ctx.takeFrame, this, Faults.none]
  · rfl
variable (B : Z.Base) {k : ℕ} (hk : k ≤ Z.n)
include B
theorem rows_eq (m σ x b) : (Z.circ m σ x b).rows = (Z.E.c Z.ω).circ.rows := by
  rw [game_circ B.ok]
  cases b <;> rfl
include hk
theorem positioned {x} (hx : x ∈ (Z.σ k).procs) : Positioned (Z.sh.proc x) := fun s y h => by
  rw [Mir.joinedAt_proc] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (Z.S.joined B.ok.ok.ok k x hx s _ _ (Opening.joinedAt_mem hz)).2.1
theorem circ_eq {x} (hx : x ∈ (Z.σ k).procs) (m b) : let X := Z.O.proc (Z.sh.proc x); let b' := Z.O.local x.party b
    circT Z (Z.tag (circ₀ Z)) m X b' = Z.circ m (Z.σ' k) (Z.sh.proc x) b ∧
      circT Z (Z.E.own Z.ω' (circ₀ Z)) m X b' = Z.circ m (Z.σ' k) (Z.sh.proc x) b := by
  have := inj B
  cases b with
  | arith a =>
    obtain ⟨e1, e2⟩ := mine_eq B hk hx a.sid
    simp only [Opn.local, circT, Pairing.circ, ← e2, ← e1, Keep.joinedAt_proc]
    have r1 := (rec_calls (mid_calls (Z.σ' k) (circ₀ Z)).2 m Z.S.u).trans (rec_same (rel_mid B).same m Z.S.u)
    have r2 := (rec_calls (own_calls (circ₀ Z)) m Z.S.u).trans r1
    exact ⟨by rw [r1]; rfl, by rw [r2]; rfl⟩
  | deal a => cases a <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
structure Ready (Z : Pairing I) (k : ℕ) (m : Rec L) (way : Way (V L)) (x : Proc ℕ (V L)) (b : Async.Local ℕ (V L)) : Prop where
  fit : Changed b → guard (Z.own (Z.σ' k) (Z.circ m (Z.σ' k) (Z.sh.proc x) b)) (Z.sh.proc x) way Z.dig b ∧
    Fit (Z.own (Z.σ' k) (Z.circ m (Z.σ' k) (Z.sh.proc x) b)) (Z.sh.proc x) way Z.dig Z.O b
  deal : let X := Z.O.proc (Z.sh.proc x); let circ := Z.circ m (Z.σ' k) (Z.sh.proc x) b; let c := Z.tag circ
    ∀ s n ks N y prev, b = .deal (.deal s n ks N) → c.live X s = some y → c.prevFor .none X s n = some prev →
      (c.actDeal .none X s n ks N).isSome → ∀ ms e, (mid Z (Z.σ' k) circ).forms s y.1 prev N (c.mkHeader s y.1 prev N ks y.2).roots ms e =
        c.forms s y.1 prev N (c.mkHeader s y.1 prev N ks y.2).roots ms e
  send : let X := Z.O.proc (Z.sh.proc x); let circ := Z.circ m (Z.σ' k) (Z.sh.proc x) b; let c := Z.tag circ
    ∀ s st salts y pub, b = .arith (.mulSend s st salts) → (c.actMulSend .none X s st salts).isSome → c.live X s = some y →
      c.gate .none X s st 2 = some pub →
      (mid Z (Z.σ' k) circ).proofOn .none s pub st y.1 (c.myPt X s) salts = c.proofOn .none s pub st y.1 (c.myPt X s) salts
theorem open_step (hS : ∀ σ circ, Sound (Z.own σ circ) Z.dig Z.O) (m way) (a : Act ℕ (V L))
    (h : ∀ pid b x, a = .loc pid b → (Z.σ k).running pid = some x → Ready Z k m way x b) :
    playT Z m (Z.O.act (Z.σ' k) a) (Z.O.state (Z.σ' k)) = (playR Z m way a (Z.σ' k)).map Z.O.state := by
  have := inj B
  have K circ := keeps Z.O _ _ (rel_mid B (σ := Z.σ' k) (circ := circ))
  by_cases ha : ∀ pid b, a ≠ .loc pid b
  · have ha' : ∀ pid b, Z.O.act (Z.σ' k) a ≠ .loc pid b := by cases a <;> first | exact (ha _ _ rfl).elim | exact fun _ _ => nofun
    rw [(play_other ha' m way _).1, (play_other ha m way _).2, ← (K _).2.2.2 _ a ha]
    exact ((Luck.Mul.step_set _ _ ha').trans (Luck.step_rp _ _ ha')).symm
  push Not at ha
  obtain ⟨pid, b, rfl⟩ := ha
  rw [Opn.act, playT_loc, playR_loc, Keep.running_state, Mir.running_state]
  cases hx : (Z.σ k).running pid with
  | none => rfl
  | some x =>
    have hm : x ∈ (Z.σ k).procs := List.mem_of_getElem? (Basic.running_some.1 hx).1
    obtain ⟨r1, r2, r3⟩ := h pid b x rfl hx
    have r4 := rows_eq B m (Z.σ' k) (Z.sh.proc x) b
    have au := (K (circ₀ Z)).2.1 (Z.σ' k)
    rw [← auth_calls (mid_calls ..).2] at au
    simp only [Option.map_some, Option.bind_some, Option.elim_some, Mir.party_proc, (circ_eq B hk hm m b).1]
    generalize Z.circ m (Z.σ' k) (Z.sh.proc x) b = circ at r1 r2 r3 r4 ⊢
    have fl : flagsOf (Z.O.local x.party b) = flagsOf b := by
      rcases b with a | _ | _ | _ | _ | _ | _ | _ <;> (try cases a) <;> rfl
    have e : (mid Z (Z.σ' k) circ).act (flagsOf b) ((Z.tag (circ₀ Z)).auth (Z.O.state (Z.σ' k))) (Z.O.proc (Z.sh.proc x))
        (Z.O.local x.party b) = (Z.tag circ).act (flagsOf b) ((Z.tag (circ₀ Z)).auth (Z.O.state (Z.σ' k)))
          (Z.O.proc (Z.sh.proc x)) (Z.O.local x.party b) := by
      rcases flags_or b with e | ⟨e, s, rfl⟩ <;> rw [e]
      · exact mid_act B hk r4 hm _ b r2 r3
      · exact join_calls (mid_calls ..).1 ..
    rw [fl, ← e, Option.map_map]
    by_cases hb : Changed b
    · have f : flagsOf b = .none := by rcases b with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact hb.elim
      rw [f, show x.party = (Z.sh.proc x).party from rfl, ((turns Z.O _ _ Z.dig .none _ _ _ way b (rel_mid B) (hS _ _) au
        (positioned B hk hm) hb (r1 hb).2).2 (r1 hb).1), Option.map_map]
      exact congrArg (Option.map · _) (funext fun r => (K circ).2.2.1 ..)
    · have f : act Z.dig (Z.own (Z.σ' k) circ) (flagsOf b) ((Z.own (Z.σ' k) (circ₀ Z)).auth (Z.σ' k)) (Z.sh.proc x) way b = _ :=
        (act_other hb).elim id id
      rw [f, show x.party = (Z.sh.proc x).party from rfl, (K circ).1 _ _ _ _ b (flags_or b) au (positioned B hk hm) hb, Option.map_map]
      exact congrArg (Option.map · _) (funext fun r => (K circ).2.2.1 ..)
end Gyre.Async.Hashed.Follow
