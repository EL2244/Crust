import Gyre.Async.Quantum.Proof.Hashed.Keep
import Gyre.Async.Quantum.Proof.Hashed.LiftFit
import Gyre.Async.Quantum.Proof.Hashed.LiftStep
import Gyre.Async.Quantum.Proof.Hashed.Local
import Gyre.Async.Quantum.Proof.Hashed.Opens
import Gyre.Async.Quantum.Proof.Hashed.Turn
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L} {σ : State ℕ (V L)} {x : Proc ℕ (V L)} {way : Way (V L)}
attribute [local irreducible] Scene.at'
theorem e_eq (hu : ∀ s st run j pf pf', S.last.Had (.proved s st run j pf) → S.last.Had (.proved s st run j pf') → pf = pf')
    {s st j k pf z} (h : S.last.Had (.proved s st 2 j pf)) (hz : pf.hashes[k - 1]? = some z) : S.e (s, st, j, k) = z.2 := by
  unfold Scene.e
  cases e : (S.at' S.l.length).1.procs.findSome? _ with
  | none =>
    obtain ⟨w, hw, hm⟩ := h
    have := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 e w hw) _ hm
    simp [hz] at this
  | some d =>
    obtain ⟨w, hw, e1⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨y, hy, e2⟩ := List.exists_of_findSome?_eq_some e1
    split at e2
    · simp only [Option.ite_none_right_eq_some, Prod.mk.injEq] at e2
      obtain ⟨⟨rfl, rfl, rfl⟩, e3⟩ := e2
      rw [hu _ _ _ _ _ _ ⟨w, hw, hy⟩ h, hz] at e3
      exact (Option.some.inj e3).symm
    · cases e2
theorem fill_proved (hu : ∀ s st run j pf pf', S.last.Had (.proved s st run j pf) → S.last.Had (.proved s st run j pf') → pf = pf')
    {s st j pf} (h : S.last.Had (.proved s st 2 j pf)) (hb : ∀ e ∈ pf.hashes, e.1 = []) : fill S.p S.e s st j pf.hashes = pf.hashes := by
  refine List.ext_getElem (by simp [fill]) fun k _ hk => ?_
  simp only [fill, List.getElem_mapIdx]
  split
  · rw [e_eq hu h (k := k + 1) (List.getElem?_eq_getElem hk), ← hb _ (List.getElem_mem hk)]
  · rfl
theorem bare_proved (I : Inv S σ) {s st run j pf} (h : σ.Had (.proved s st run j pf)) (hr : run ≠ 1) :
    run = 2 ∧ ∀ e ∈ pf.hashes, e.1 = [] := by
  obtain ⟨w, hw, hm⟩ := h
  obtain ⟨-, ⟨e, -⟩ | ⟨e, v, hv⟩⟩ := I.facts w hw _ hm
  exacts [absurd e hr, ⟨e, hv ▸ List.forall_mem_map.2 fun _ _ => rfl⟩]
theorem had_last {k} (hk : k ≤ S.l.length) {y} (h : (S.at' k).1.Had y) : S.last.Had y :=
  let ⟨w, hw, hm⟩ := h
  let ⟨w', h1, _, h2⟩ := grows_at hk le_rfl w hw
  ⟨w', h1, h2 _ hm⟩
theorem accepted {k y pid b r} (hy : S.l[k]? = some y) (hc : S.p.Capped (S.at' k).1) (ha : named S.p S.τ S.ς (S.at' k).1 y.1 = some (.loc pid b))
    (hx : (S.at' k).1.running pid = some x) (hr : act S.dig S.c .none (S.c.auth (S.at' k).1) x y.2 b = some r)
    (hn : ∀ s st run pub, .used s st run pub ∈ r.facts → ∃ i, st = .pre i) :
    { x with mem := r.facts ++ x.mem } ∈ (S.at' (k + 1)).1.procs := by
  have e : step S.dig S.c y.2 (.loc pid b) (S.at' k).1 = some ((S.at' k).1.add pid x r) := by simp only [step, hx, hr, Option.bind_some, Option.map_some]
  have c : S.p.Capped ((S.at' k).1.add pid x r) := capped_of hc fun s st run pub hs ⟨w, hw, hm⟩ => by
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hw
    rcases origin e hn' hm with ⟨w, h1, h2⟩ | ⟨w, fs, rfl, h1, ⟨r', h2, rfl⟩, h3, -⟩
    · exact ⟨w, List.mem_of_getElem? h1, h2⟩
    · cases hx.symm.trans h1
      cases hr.symm.trans h2
      exact (hn _ _ _ _ h3).elim fun i e => absurd e (hs i)
  rw [S.at_succ hy, Scene.go, move, ha, Option.bind_some, e, Option.filter_some, if_pos (decide_eq_true c)]
  exact List.mem_of_getElem? (add_self r hx)
theorem mulSend_pre {s st salts r} (h : mulSend S.dig S.c x s st salts = some r) :
    ∀ s st run pub, .used s st run pub ∈ r.facts → ∃ i, st = .pre i := fun s' st' run pub' hm => by
  obtain ⟨y, pub, ts, ms, -, hp, -, -, h2⟩ := mulSend_some h
  rcases h2 _ hm with k | k | k | k | k
  · cases k
    exact Hiding.pre_of_mul _ ((Opening.gate_spec hp).2.2.2.1.resolve_left (by decide)).2
  · cases k
  · cases k
  all_goals rcases Opening.mem_toAll k with e | ⟨_, e⟩ <;> cases e
theorem act_old {c : Ctx Fq (V L) ℕ} {au b} (h : ¬ Changed b) : act S.dig c .none au x way b = c.act .none au x b := by
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try rfl
  · cases a <;> first | exact absurd trivial h | rfl
  · cases a <;> first | exact absurd trivial h | rfl
variable (hS : S.Ok) (hu : ∀ s st run j pf pf', S.last.Had (.proved s st run j pf) → S.last.Had (.proved s st run j pf') → pf = pf')
  {k : ℕ} {y : Act ℕ (V L) × Way (V L)} (hy : S.l[k]? = some y) (I : Inv S (S.at' k).1) (U : Pull S.c (S.at' k).1)
include hu I U in
theorem filled (hk : k ≤ S.l.length) {s st run j pf} (hx : x ∈ (S.at' k).1.procs) (hr : run ≠ 1)
    (h : .proofHeld s st run j pf ∈ x.mem ∨ .proved s st run j pf ∈ x.mem) : fill S.p S.e s st j pf.hashes = pf.hashes := by
  by_cases hj : S.p.pair s j j
  swap
  · exact fill_corrupt S hj
  have hp : (S.at' k).1.Had (.proved s st run j pf) := h.elim (fun h => (U.held x hx _ _ _ _ _ h).2 (pair_iff.1 hj).1) fun h => ⟨x, hx, h⟩
  obtain ⟨rfl, hb⟩ := bare_proved I hp hr
  exact fill_proved hu (had_last hk hp) hb
include hS hu hy I U
theorem fit {pid b} (ha : named S.p S.τ S.ς (S.at' k).1 y.1 = some (.loc pid b)) (hx : (S.at' k).1.running pid = some x) :
    Fit S.mid x y.2 S.dig S.O b ∧
      act S.dig S.c .none (S.c.auth (S.at' k).1) x y.2 b = act S.dig S.mid .none (S.mid.auth (S.at' k).1) x y.2 b := by
  have hk := (List.getElem?_eq_some_iff.1 hy).1
  have hm := Dealing.running_mem hx
  have inD {z} (h : z ∈ (S.at' (k + 1)).2) : (z, S.h z) ∈ S.D := mem_D.2 ⟨record_mono hk le_rfl h, rfl⟩
  have pts {z} (h : z ∈ actPts S.p S.h S.c x y.2 b) : (z, S.h z) ∈ S.D :=
    inD (by rw [S.at_succ hy, reads_loc ha hx]; exact List.mem_append_left _ h)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := (opens S.p S.c S.h S.D tabled).2 hS.apart
  have wp {z} (h : z ∈ wayPts S.p S.h S.c x y.2 b) := pts ((mem_actPts ..).2 (.inl h))
  have leaf {s i H l lf} (hz : (s, i, H, l, lf) ∈ tested S.c x b) (hv : valid S.dig S.c y.2 s i H l lf.h lf = true) :=
    have hs := small (summed_ok U hm (Turn.summed_of (List.mem_append_left _ hz)))
    have all := fun w hw => wp (way_leaf hz hv hs w hw)
    o3 y.2 s i H l (stub S.dig lf) hs (Turn.valid_spec hv).2.1
      (all _ (List.mem_append_left _ (.tail _ (.head _)))) fun w hw => all w (List.mem_append_right _ hw)
  have stb {s i H l z} (hz : (s, i, H, l, z) ∈ stubs x b) (hv : leads S.dig y.2 s i H l z = true) :=
    have hs := small (summed_ok U hm (Turn.summed_of (c := S.c) (List.mem_append_right _ hz)))
    have all := fun w hw => wp (way_stub hz hv hs w hw)
    o3 y.2 s i H l z hs hv (all _ (.head _)) fun w hw => all w (.tail _ hw)
  have F : Fit S.c x y.2 S.dig S.O b := by
    refine ⟨fun g ⟨s, n, i, l, r⟩ hz hl => ?_, fun ⟨s, n, i, l, zs⟩ hz => ?_, fun ⟨s, i, H, l, lf⟩ hz hv => ?_,
      fun ⟨s, i, H, l, z⟩ hz hv => ⟨(stb hz hv).1, ?_⟩, fun ⟨s, i, H, l⟩ hz h1 h2 hr => ?_, fun g ⟨s, i, H, l, j, κ⟩ hz => ?_,
      fun ⟨s, st, j, i, e⟩ hz hn => o6 s st j i e hn (pts ?_), fun s ks H z l h1 h2 h3 h4 => ?_,
      fun s z h => (Dealing.members_bounds (U.position x hm _ _ _ (joinedAt_some h)).2.1).1, fun s st j pf h => ?_⟩
    · have all : ∀ w ∈ rootPts S.p S.h s r, (w, S.h w) ∈ S.D := fun w hw => pts ((mem_actPts ..).2 (.inr (.inl
        (List.mem_ite_nil_right.2 ⟨g, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hz, hw⟩)⟩))))
      rcases trees_cases hz with ⟨_, _, _, z, _, -, h, -, -, rfl, -, -, -, rfl⟩ | ⟨_, z, _, _, _, -, h, -, -, rfl, rfl⟩ <;>
        exact o1 _ _ _ _ _ _ _ (small (U.position x hm _ _ _ (live_some h).2).2.2.1) hl (cols_lt U hm hS (live_some h).2 _) all
    · have all : ∀ w ∈ sumPts S.p S.h s zs, (w, S.h w) ∈ S.D := fun w hw =>
        pts ((mem_actPts ..).2 (.inr (.inr (.inl (List.mem_flatMap.2 ⟨_, hz, hw⟩)))))
      unfold sums at hz
      split at hz
      swap
      · cases hz
      simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff,
        Prod.mk.injEq] at hz
      obtain ⟨z, ⟨h, -⟩, prev, -, rfl, rfl, rfl, rfl, rfl⟩ := hz
      obtain ⟨-, k1, k2, -⟩ := U.position x hm _ _ _ (live_some h).2
      exact o2 _ _ _ _ _ _ _ (small k2) k1 all
    · obtain ⟨_, _, hj⟩ := summed_joined U hm (Turn.summed_of (List.mem_append_left _ hz))
      have len := (Turn.valid_spec hv).2.2.1
      simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq] at len
      have e := o4 lf (len.1 ▸ cols_lt U hm hS hj _) fun w hw =>
        wp (way_leaf hz hv (small (U.position x hm _ _ _ hj).2.2.1) w (List.mem_append_left _ hw))
      exact ⟨(leaf hz hv).1.trans (congrArg some e), e⟩
    · obtain ⟨-, -, e1, -, -, e2⟩ := Turn.leads_spec hv
      show ({ openStub S.D z with frag := [] } : Leaf ℕ (V L)) = _
      rw [openStub, if_pos e2, ← e1, ← e2]
      rfl
    · by_cases he : S.c.itemVals s i H.prev H.N l = []
      · rw [rooted, if_pos he] at hr
        exact (if_pos he).trans (congrArg some (of_decide_eq_true hr).symm)
      · have hs := small (summed_ok U hm hz)
        have len := hr
        rw [rooted, if_neg he] at len
        have all := fun w hw => wp (way_total hz ((of_decide_eq_true len).2.1.le.trans (lg_le hs)) w hw)
        exact o5 y.2 s i H l hs h1 h2 hr (all _ (.head _)) fun w hw => all w (.tail _ hw)
    · have k := pts ((mem_actPts ..).2 (.inr (.inl (List.mem_ite_nil_right.2 ⟨g, List.mem_append_left _
        (List.mem_map_of_mem hz)⟩))))
      rcases keyed_cases hz with ⟨lf, h1, rfl, -⟩ | ⟨z, h1, rfl⟩
      · have a := g.1 _ h1
        exact (leaf h1 a).2 κ k
      · have a := g.2.1 _ h1
        exact (stb h1 a).2 κ k
    · exact (mem_actPts ..).2 (.inr (.inr (.inr (.inl (List.mem_map_of_mem hz)))))
    · obtain ⟨e1, -, e2, -⟩ := U.position x hm _ _ _ (joinedAt_some h2)
      obtain ⟨-, sh, k1, k2⟩ := I.facts x hm _ h1
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
      obtain ⟨-, -, rfl⟩ := U.one n n x x hn hn s _ _ _ _ k1 (joinedAt_some h2) (.inr rfl)
      rw [e1] at k2
      have k3 := (I.facts x hm _ (k2 l h3 h4)).2.2.2.1
      have k4 := (S.met hS.ok k).made x hm _ _ _ _ _ (k2 l h3 h4)
      rw [show positionOf x s = z.1 by simp [positionOf, h2]] at k4
      rw [Keep.rootOf_hd rfl, k3, e1]
      exact o1 _ _ _ _ _ _ _ (small e2) h3 (cols_lt U hm hS (joinedAt_some h2) _)
        fun w hw => mem_D.2 ⟨record_mono hk.le le_rfl (k4 w hw), rfl⟩
    · obtain ⟨⟨pay, h1, h2⟩, h3⟩ := U.held x hm _ _ _ _ _ h
      cases pay <;> simp only [Opening.proves, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h1
      · omega
      obtain ⟨rfl, -, rfl⟩ := h1
      exact ((I.facts x hm _ h2).2 _ _ rfl).elim (fun hj => (bare_proved I (h3 hj) (by decide)).2) id
  rw [mid_set]
  refine ⟨fit_set F, ?_⟩
  · show _ = act _ _ _ (S.c.auth _) _ _ _
    refine (act_set (fun s st salts z pub hb h1 h2 h3 => same_of S ?_) fun s st run j pf hr h =>
      same_of S (filled hu I U hk.le hm hr (.inl (Opening.heldProof_mem h)))).symm
    subst hb
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h3
    obtain ⟨z', pub', ts, ms, k1, k2, -, k3, -⟩ := mulSend_some hr
    cases h1.symm.trans k1
    cases h2.symm.trans k2
    exact fill_proved hu (had_last hk ⟨_, accepted hy I.cap ha hx hr (mulSend_pre hr), List.mem_append_left _ k3⟩) (List.forall_mem_map.2 fun _ _ => rfl)
theorem first_step (R : S.O.Rel S.mid S.c₁) {a} (ha : named S.p S.τ S.ς (S.at' k).1 y.1 = some a) (hp : S.Passes (S.at' k).1 y) :
    S.c₁.step .none (S.O.act (S.at' k).1 a) (S.O.state (S.at' k).1) = (step S.dig S.c y.2 a (S.at' k).1).map S.O.state := by
  obtain ⟨k1, k2, k3, k4⟩ := keeps S.O S.mid S.c₁ R
  have := Keep.inj_of R
  by_cases hl : ∃ pid b, a = .loc pid b
  swap
  · have hl pid b (e : a = .loc pid b) := hl ⟨pid, b, e⟩
    rw [k4 _ _ hl, step_mid S _ _ hl, step_old hl]
  obtain ⟨pid, b, rfl⟩ := hl
  simp only [Opn.act, Ctx.step, step]
  rw [Keep.running_state]
  cases hx : (S.at' k).1.running pid with
  | none => rfl
  | some x =>
    obtain ⟨F, e⟩ := fit hS hu hy I U ha hx
    have X : Positioned x := fun s z h => (U.position x (Dealing.running_mem hx) _ _ _ (joinedAt_some h)).1
    have key : S.c₁.act .none (S.c₁.auth (S.O.state (S.at' k).1)) (S.O.proc x) (S.O.local x.party b) =
        (act S.dig S.mid .none (S.mid.auth (S.at' k).1) x y.2 b).map (S.O.res x.party) := by
      by_cases hb : Changed b
      · exact (turns S.O S.mid S.c₁ S.dig .none _ _ x y.2 b R (Opening.sound tabled) (k2 _) X hb F).2
          (mid_set S ▸ guard_set.2 (hp pid b x ha hx hb))
      · rw [act_old hb]
        exact k1 _ _ _ x b (.inl rfl) (k2 _) X hb
    simp only [Option.map_some, Option.bind_some, Option.elim_some, key, e, Option.map_map]
    exact congrArg (Option.map · _) (funext fun r => k3 _ pid x r)
end Gyre.Async.Hashed.Lifts
