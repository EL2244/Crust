import Gyre.Async.Proof.Fallback.AgreeVals
import Gyre.Async.Proof.Keygen.AgreeKeygen
import Gyre.Async.Proof.Keys.AgreeDeal
import Gyre.Async.Proof.Keys.AgreeKept
import Gyre.Async.Proof.Keys.True
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Coupling.Ag
open Gyre.Async.Fallback (AtStep₂ atStep₂)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I}
variable {σ σ' σf : State ℕ (V L)} {ms msf : List (Sd L × ℕ × ℕ)} {Δ : Shift L} {m : Rec L} {g : ISt}
variable {x : Proc ℕ (V L)} {s : Sd L} {j run : ℕ} {sh : Share (V L)} {st : Step} {pub : Pub ℕ (V L)}

def Env.simFor (E : Env L) (ω' : Ω I) (m : Rec L) (x : Proc ℕ (V L)) (b : Local ℕ (V L)) : Ctx Fq (V L) ℕ :=
  let c := E.own ω' (E.p.circuit E.u ω'.H)
  match b with
  | .arith a => E.own ω' (m.circ E.u c a.sid (mine c x a.sid) (E.p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
      (a matches .toKings _ .coms))
  | _ => c
namespace Ag
theorem simCtx (b) : SimCtx E ω' m (E.simFor ω' m x b) := by
  cases b
  case arith => exact .inr ⟨_, _, _, _, rfl⟩
  all_goals exact .inl rfl
theorem ownCirc (circ) : (E.own ω' circ).circ = circ := rfl
theorem gameCirc : (E.c ω).circ = E.p.circuit E.u ω.H := rfl
theorem ownB (circ) : (E.own ω' circ).b1 = E.u.1.part 0 256 ∧ (E.own ω' circ).b2 = E.u.1.part 256 1280 := ⟨rfl, rfl⟩
theorem gameB : (E.c ω).b1 = E.u.1.part 0 256 ∧ (E.c ω).b2 = E.u.1.part 256 1280 := ⟨rfl, rfl⟩
theorem circuit_mode (p : Game.Setup L) (u H η k) (h : s.hd.kind ≠ .sign) : (p.circuit u H).mode s η k = .mul :=
  (mode_eq p u H s η k).trans (if_neg h)
theorem rec_forms (u) (c : Ctx Fq (V L) ℕ) (y a b η ms vals) : (m.circ u c s y a b).forms s η ms vals st =
    (c.circ.forms s η ms vals st).zipIdx.map fun (φ, v) => ⟨φ.lin, φ.cst + a •
      (algebraMap Fq _ ((m.opened s (c.circ.nattempts s η) st).getD v 0) - φ.ev y)⟩ := rfl
theorem game_nodes : (E.c ω).I = nodes ∧ (E.c ω).cor = E.p.cor := ⟨rfl, rfl⟩
attribute [local irreducible] Setup.game Setup.own Setup.circuit
theorem own_chunk : (E.own ω' (E.p.circuit E.u ω'.H)).newChunk = (E.c ω).newChunk := by
  rw [hash_eq ω ω']
  exact newChunk_congr (by rw [ownCirc, gameCirc]) (by rw [ownCirc, gameCirc]) (by rw [ownCirc, gameCirc])
theorem sim_same (h : OnRun E ω ω' σ σf msf Δ) {c'} (hc : SimCtx E ω' m c') : Both.Same₃ (E.c ω) c' := by
  rcases hc with rfl | ⟨_, _, _, _, rfl⟩
  exacts [same_log h, same_sim h ..]
theorem sim_own {c'} (hc : SimCtx E ω' m c') : ∃ circ, c' = E.own ω' circ := by
  rcases hc with rfl | ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
theorem own_rows {circ} (h : Both.Same₃ (E.c ω) (E.own ω' circ)) : circ.rows = (E.c ω).circ.rows := by
  rw [← rows₃ h, ownCirc]
theorem good (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).Good := (Env.good h.fit).1
theorem luck (h : OnRun E ω ω' σ σf msf Δ) : (E.c ω).NoLuck σ := h.below.noLuck h.luck
theorem atStep (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh))
    (hg : (E.c ω).gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) : AtStep₂ (E.c ω) σ x s j st run pub :=
  atStep₂ (good h) (from_reach h.now.reach) (luck h) hx hl hg
theorem presc (h : OnRun E ω ω' σ σf msf Δ) (hu : σ.Had (.used s st run pub)) (hm : ∀ k, st ≠ .pre k) :
    run = 1 ∧ (E.c ω).Prescribed .none σ s st pub :=
  presc_one (Top.usedPrescribed _ (good h) σ h.now.reach (luck h)) hu hm

theorem mine_held (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) {D} (hD : x.heldDec s (.deal 1) = some (.deal s 1 D)) :
    mine (E.own ω' (E.p.circuit E.u ω'.H)) ((E.move ω Δ).proc x) s = E.new ω Δ s D := by
  have hh : Fact.held (.deal s 1 D) ∈ x.mem := by
    obtain ⟨y, hy, hf⟩ := List.exists_of_findSome?_eq_some hD
    split at hf
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
      exact hf.2 ▸ hy
    · cases hf
  have hI := Dealing.inv_reachF (good h) (from_reach h.now.reach)
  obtain ⟨hok, hr⟩ := hI.facts x hx _ hh s 1 D rfl
  rw [mine, gateDeal_proc hD]
  refine (wires₃ (same_log h)).trans (wires_congr (pub := ⟨[D], [], none, []⟩) rfl fun d hd v hv => ?_)
  have hb : d.2.prev = [] := Output.counted_prev hd
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hd
  obtain ⟨H', hc, rfl⟩ := Option.map_eq_some_iff.1 e
  exact atZero_deal h (own_rows (same_log h)) (Dealing.counted_dealt hI hok hr (Dealing.members_bounds hi).1 hc) v
    (by rw [hb]; exact hv)
theorem sim_at (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh))
    (hg : (E.c ω).gate .none x s st run = some pub ∨ x.startedOn s st run = some pub) {a : Calc ℕ (V L)} {b}
    (hb : (a matches .toKings _ .coms) = b) (ha : a.sid = s) :
    E.simFor ω' m ((E.move ω Δ).proc x) (.arith a) =
      Env.simWith E ω' m s (E.new ω Δ s pub.deal) (E.p.lag s j) b := by
  subst ha hb
  show E.own ω' _ = E.own ω' _
  rw [mine_held h hx (h.now.gate h.fit (luck h) hx hl hg).2.1, position_proc hl]
abbrev eff (E : Env L) (ω : Ω I) (Δ : Shift L) (s : Sd L) (pub : Pub ℕ (V L)) : Wire → V L :=
  (E.c ω).wires .none s pub fun i H v => Δ.val s H.b i v
theorem moved_wires {c'} (hs : Both.Same₃ (E.c ω) c') (hl : (E.c ω).live x s = some (j, sh))
    (ha : AtStep₂ (E.c ω) σ x s j st run pub) :
    (E.c ω).wires .none s pub (c'.myPt ((E.move ω Δ).proc x) s) = (E.c ω).wires .none s pub (E.moved ω Δ s j) := by
  rw [myPt₃ hs, myPt_proc]
  exact ha.moved hl (E.move ω Δ).toMove₂ rfl
theorem at_wires {c'} (hs : Both.Same₃ (E.c ω) c') (hl : (E.c ω).live x s = some (j, sh))
    (ha : AtStep₂ (E.c ω) σ x s j st run pub) :
    c'.wires .none s pub (c'.myPt ((E.move ω Δ).proc x) s) = c'.wires .none s pub (E.moved ω Δ s j) := by
  rw [wires₃ hs, wires₃ hs, moved_wires hs hl ha]
theorem moved_lin : (E.c ω).wires .none s pub (E.moved ω Δ s j) =
    (E.c ω).wires .none s pub ((E.c ω).truePt s j) + E.p.lag s j • eff E ω Δ s pub := wires_lin _ _ _
theorem now_eq (h1 : pub.deals = [pub.deal]) : E.now ω s pub.deal = (E.c ω).wires .none s pub ((E.c ω).truePt s 0) :=
  congrFun (wires_deals (pub' := ⟨[pub.deal], [], none, []⟩) h1.symm) _
theorem new_eq (hr : (E.c ω).committeeOk s.committee = true) (h1 : pub.deals = [pub.deal]) :
    E.new ω Δ s pub.deal = E.now ω s pub.deal + eff E ω Δ s pub := by
  rw [now_eq h1, Env.new, wires_deals (pub' := ⟨[pub.deal], [], none, []⟩) h1.symm, moved_lin,
    lag_at_zero (p := E.p.toSetup) (c := E.c ω) game_nodes.1 game_nodes.2 hr, one_smul]
theorem live_committee (h : OnRun E ω ω' σ σf msf Δ) (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh)) :
    (E.c ω).committeeOk s.committee = true :=
  ((Dealing.inv_reachF (good h) (from_reach h.now.reach)).facts x hx _ (Basic.live_some hl).2).2.1

theorem vals_sign (h : OnRun E ω ω' σ σf msf Δ) (h' : OnRun E ω ω' σ' σf msf Δ) (hf : Follows E ω ω' σ' ms m g)
    (hx : x ∈ σ.procs) (hl : (E.c ω).live x s = some (j, sh)) (hg : (E.c ω).gate .none x s st 1 = some pub)
    (hm : (E.c ω).modeOn .none s pub st ≠ .mul) (hu : σ'.Had (.used s st 1 pub)) (hk : s.hd.kind = .sign)
    (hst : (∃ k, st = .pre k) ∨ st.attemptNo ≠ none) (b) {c'} (hc : c' = Env.simWith E ω' m s (E.new ω Δ s pub.deal) (E.p.lag s j) b) :
    c'.stepVals .none s pub st (c'.myPt ((E.move ω Δ).proc x) s) = (E.c ω).stepVals .none s pub st ((E.c ω).myPt x s) := by
  have ha := atStep h hx hl (.inl hg)
  have hs : Both.Same₃ (E.c ω) c' := hc ▸ same_sim h ..
  refine open_gap₃ hs ha.one.2 hst hm (a := E.p.lag s j) (p0 := (E.c ω).truePt s 0)
    (pj := (E.c ω).truePt s j) (d := fun i H v => Δ.val s H.b i v) (y := E.new ω Δ s pub.deal)
    (want := fun u => algebraMap Fq _ ((m.opened s ((E.c ω).circ.nattempts s ((E.c ω).shapeOn .none s pub)) st).getD u 0))
    ?_ ?_ (wants h' hf hu (.inl hk)) ha.agree (moved_wires hs hl ha)
  · rw [hc, ownCirc, formMsg_eq ha.one.1, gameCirc, rec_forms, ownCirc, hash_eq ω ω']
  · rw [new_eq (live_committee h hx hl) ha.one.2, now_eq ha.one.2]
end Ag
end Gyre.Async.Coupling
