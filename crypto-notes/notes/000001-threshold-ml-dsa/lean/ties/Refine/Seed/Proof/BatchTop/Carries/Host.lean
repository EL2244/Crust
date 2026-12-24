import Refine.Seed.Proof.BatchTop.Carries.Counts
import Refine.Seed.Proof.BatchTop.Carries.Steady
import Refine.Seed.Proof.BatchTop.Carries.Replay

/-! # The wrapper under the game with real digests answers as the machine on bytes does -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed.Phase (Types Env Move myKey noted_is round_cases joinsIn_mem)

/-! ## What each round keeps -/

section Machine
variable {τ : Types} {q : Plan F τ} {H : _root_.Seed.Phase.Tables F τ} {e : Env F τ} {m n : Member F τ} {x : Inbox F τ} {o}
theorem tidy_round (ht : Tidy q.committee m) (h : _root_.Seed.Phase.round q H e m x = some (n, o)) : Tidy q.committee n := by
  have sub : ∀ {k : Member F τ} {i}, i ∈ active q k → i ∈ q.committee := fun h => (SessionTop.Proof.Machine.in_sdiff.1 h).1
  obtain ⟨s, t, en⟩ := noted_is (q := q) (m := m) x
  rcases round_cases h with ⟨-, rfl, -⟩ | ⟨-, ⟨-, -, rfl⟩ | ⟨_, -, -, rfl | ⟨_, -, -, rfl⟩⟩⟩ | ⟨k, s, y, ps, sl, mv, rfl, -⟩
  · exact ⟨nofun, nofun, by simp [_root_.Seed.Phase.next]⟩
  · obtain ⟨J, _, _, k, hJ⟩ := _root_.Seed.Phase.catchUp_eq q m x
    rw [k]
    refine ⟨ht.held, ?_, ht.went⟩
    rcases hJ with rfl | ⟨J, rfl, hJ⟩
    · exact ht.joins
    · rintro _ ⟨⟩ i hi; exact sub (hJ i hi)
  · rw [en]; exact ⟨ht.held, ht.joins, ht.went⟩
  · rw [en]; exact ⟨ht.held, ht.joins, ht.went⟩
  rw [en] at mv
  have w := ht.went
  cases mv
  case deal l _ _ k =>
    subst k
    refine ⟨ht.held, ?_, by simpa [show m.last = _ from l] using w⟩
    rintro _ ⟨⟩ i hi
    exact sub (joinsIn_mem (Option.isSome_iff_exists.1 hi).choose_spec).1
  case state l =>
    refine ⟨fun i hi => by_contra fun c => ?_, ht.joins,
      by simpa [show m.last = _ from l, _root_.Seed.Phase.received] using w⟩
    simp only [_root_.Seed.Phase.received, _root_.Seed.Phase.receive, if_pos (mt sub c)] at hi
    cases hi
  case digits => exact ⟨ht.held, ht.joins, by simp⟩
  case reveal u l c _ _ =>
    refine ⟨ht.held, ht.joins, ?_⟩
    rw [show m.last = _ from l] at w
    cases u <;> first | simpa using w | cases c
  all_goals exact ⟨ht.held, ht.joins, by simpa [show m.last = _ from ‹_›] using w⟩
theorem join_round (h : _root_.Seed.Phase.round q H e m x = some (n, o)) (hl : n.last = some .join) :
    nameOf q n = nameOf q m ∧ (m.last = some .join ∧ o = none ∨ ∃ c ps sl, o = some (c, .join (myKey q H e m), ps, sl)) := by
  obtain ⟨s, t, en⟩ := noted_is (q := q) (m := m) x
  rcases round_cases h with ⟨-, rfl, -⟩ | ⟨rfl, ⟨l, -, rfl⟩ | ⟨_, -, -, rfl | ⟨_, -, -, rfl⟩⟩⟩ | ⟨k, s, y, ps, sl, mv, rfl, rfl⟩
  · cases hl
  · obtain ⟨J, _, _, k, -⟩ := _root_.Seed.Phase.catchUp_eq q m x
    rw [k] at hl
    cases l.symm.trans hl
  · rw [en] at hl ⊢; exact ⟨rfl, .inl ⟨hl, rfl⟩⟩
  · rw [en] at hl ⊢; exact ⟨rfl, .inl ⟨hl, rfl⟩⟩
  cases hl
  rw [en] at mv
  cases mv
  exact ⟨rfl, .inr ⟨_, _, _, rfl⟩⟩
theorem step_open (g : Host F τ) {σ : Scene F τ} {E j}
    (h : g.filtered { σ with exposed := E } x = g.filtered σ x) (k : g.out σ j x = some (n, o)) {a}
    (ha : (g.step σ (.round j x)).secret = a) :
    g.step σ (.round j x) = { g.step { σ with exposed := E } (.round j x) with exposed := σ.exposed, secret := a } := by
  subst ha
  have e0 : g.out { σ with exposed := E } j x = g.out σ j x := by unfold Host.out; rw [h]
  have e1 : g.heard { σ with exposed := E } j x = g.heard σ j x := by unfold Host.heard; rw [h]
  have e2 : g.Timely { σ with exposed := E } j x = g.Timely σ j x := by unfold Host.Timely; rw [e1, h]; rfl
  have e3 : g.Jammed { σ with exposed := E } j x = g.Jammed σ j x := by unfold Host.Jammed; rw [e1, h]
  unfold Host.step
  dsimp only
  rw [e0, k, e1, h]
  simp only [e2, e3]
theorem step_corrupt {g g' : Host F τ} {σ σ' : Scene F τ} (h1 : g'.plan.committee = g.plan.committee)
    (h2 : g'.first = g.first) (h3 : g'.limit = g.limit) (h4 : σ'.corrupt = σ.corrupt) (h5 : σ'.wiped = σ.wiped)
    (h6 : σ'.exposed = σ.exposed) (l : F) : let a := g'.step σ' (.corrupt l); let b := g.step σ (.corrupt l)
    a.corrupt = b.corrupt ∧ a.wiped = b.wiped ∧ a.exposed = b.exposed ∧ a.mem = σ'.mem ∧ b.mem = σ.mem := by
  unfold Host.step
  simp only [h1, h2, h3, h4, h5, h6]
  split_ifs <;> simp only [h4, h5, h6, and_self]
end Machine

variable {st : setup.Setup} {G : Given st} {z : CDraws G} {g : Ghost G} {s : ShadowOf (Y G) (τ G)}

/-! ## Writing -/

section Writing
variable {h h' : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st} {known : List (Part F (τ G))}
  {m n : Member F (τ G)} {j : F} {o : Post F (τ G)} {u u' : F → _root_.Seed.Phase.Shares F (τ G)} {v v' : (τ G).V → F}
theorem writes_lift : partsOf (lift u' v' n) o = partsOf n o ∧ partIn known (lift u v m) = partIn known m ∧
    postIn h (lift u v m) = postIn h m ∧ ctxDown Nm (lift u v m) = ctxDown Nm m ∧
    headOf h T known (lift u v m) j (lift u' v' n) o = headOf h T known m j n o ∧
    toSign h T Nm known (lift u v m) j (lift u' v' n) o = toSign h T Nm known m j n o ∧
    sealed h T known (lift u v m) j (lift u' v' n) o = sealed h T known m j n o := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem headOf_eq (k : ∀ p ∈ partsOf n o, h' (partIn (made o ++ known) m p) = h (partIn (made o ++ known) m p)) :
    headOf h' T known m j n o = headOf h T known m j n o := by
  unfold headOf Log.headOf
  congr 2
  exact List.flatMap_congr fun p hp => congrArg Log.bytesOf (k p hp)
end Writing

theorem plain_hosted (T : Posts) (Nm : Names st) (sd : Holder → Key) (c : CCall G) (s : ShadowOf (Y G) (τ G)) :
    Plain (hosted T Nm sd c s) := by
  cases c with
  | game c => exact Plain.ite trivial (Plain.map (Plain.call _))
  | round j b =>
    refine Plain.ite trivial (Plain.ite trivial ((plain_settle _ _ _).bind fun _ => (Plain.call _).bind fun o => ?_))
    rcases o with _ | _ | o
    · trivial
    · trivial
    · exact (plain_learn _ _).bind fun _ => (plain_learn _ _).bind fun _ => trivial
  | fix k b => exact Plain.ite (Plain.map (Plain.call _)) trivial
  | _ => trivial

theorem follows_start (y y₀ : Y G) : Follows y { y := y₀, σ := .start G.first } { σ := .start G.first } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨0, 0, (_root_.Seed.Phase.lift_zero _).symm⟩, fun _ => ⟨nofun, nofun, by simp⟩, nofun⟩

theorem Follows.same {y} {s' : ShadowOf (Y G) (τ G)} {g' : Ghost G} (h : Follows y s g) (h1 : s'.σ.corrupt = g'.σ.corrupt)
    (h2 : s'.σ.wiped = g'.σ.wiped) (h3 : s'.σ.exposed = g'.σ.exposed) (h4 : s'.trail = g'.trail) (h5 : s'.known = g'.known)
    (h6 : s'.σ.mem = s.σ.mem) (h7 : g'.σ.mem = g.σ.mem) (h8 : s'.own = s.own) : Follows y s' g' :=
  ⟨h1, h2, h3, h4, h5, by rw [h6, h7]; exact h.near, by rw [h7]; exact h.tidy, by rw [h7, h8]; exact h.own⟩

theorem host_round (ok : Ok G) (h : Follows z.1 s g) {j : F} {b : Slice U8}
    (hf : ∀ a, ¬ Forged z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g a (.round j b)) (hg : ¬ g.forged)
    (hm : ¬ (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g (.round j b)).met) :
    ∃ s', ev (dS z.1) (hosted z.2.2.1 z.2.2.2 z.2.1 (.round j b) s) g.σ =
      ((mReply z g (.round j b), s'), (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g (.round j b)).σ) ∧
      Follows z.1 s' (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g (.round j b)) := by
  obtain ⟨y, sd, T, Nm⟩ := z
  obtain ⟨u, v, em⟩ := h.near j
  dsimp only at *
  unfold mReply mNext at *
  unfold hosted
  dsimp only
  have gate : Closed (keysOf G sd) j s.σ ↔ Closed (keysOf G sd) j g.σ := by
    unfold Closed
    rw [h.corrupt, h.wiped, em]
    rfl
  rw [ev_ite, if_congr gate rfl rfl]
  by_cases c1 : Closed (keysOf G sd) j g.σ
  · have o : outcome T Nm (keysOf G sd) j (Rust.nats b.val) y g = .closed := if_pos c1
    rw [if_pos c1]
    simp only [answer, moved, o]
    exact ⟨s, rfl, h⟩
  rw [if_neg c1, ev_ite, em, h.trail, h.known, (fields ..).1]
  by_cases c2 : (g.σ.mem j).last ≠ none ∧ Log.entriesFrom (Rust.nats b.val) 0 = none
  · have o : outcome T Nm (keysOf G sd) j (Rust.nats b.val) y g = .broken := (if_neg c1).trans (if_pos c2)
    rw [if_pos c2]
    simp only [answer, moved, o]
    exact ⟨s, rfl, h.same h.corrupt h.wiped h.exposed h.trail h.known rfl rfl rfl⟩
  rw [if_neg c2, ev_bind, show wants T Nm (keysOf G sd) g.known (lift u v (g.σ.mem j)) (g.trail j) j (Rust.nats b.val) =
    wants T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) from funext fun _ => wants_lift]
  obtain ⟨y₁, e1, k1⟩ : ∃ y', ev (dS y) (settle (wants T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j
      (Rust.nats b.val)) 7 s.y) g.σ = (y', g.σ) ∧
      Settled T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y y' := by
    by_cases l : (g.σ.mem j).last = some .reveal
    · exact settle_reveal (h.tidy j) l _ _
    · exact settle_steady (Batch.Proof.width_pos ok.2.2.1) (Log.Proof.nats_lt _) (h.tidy j)
        (fun w c => c1 (.inr (.inr (.inr (.inr ⟨w, c⟩))))) l _ _
  rw [e1]
  dsimp only
  rw [inbox_lift, k1.inbox]
  have oc : outcome T Nm (keysOf G sd) j (Rust.nats b.val) y g =
      match (host y).out (unfiltered g.σ) j (inboxOf T Nm (keysOf G sd) j (Rust.nats b.val) y g) with
      | none => .stays | some (m', o) => .moves m' o := (if_neg c1).trans (if_neg c2)
  have nm : ¬ Meets T Nm (keysOf G sd) j (Rust.nats b.val) y g := fun c => hm (by
    simp only [moved]
    split
    · rename_i o
      rw [oc] at o
      split at o <;> cases o
    all_goals exact .inr ⟨hg, c⟩)
  have f1 := filtered_eq ok hf nm
  have f2 := unfiltered_eq (T := T) (Nm := Nm) (vk := keysOf G sd) (y := y) (g := g) ok j b
  have kp := k1.posts
  have kr := k1.round
  dsimp only at kr
  unfold inboxOf at f1 f2 oc
  have ei : inboxOf T Nm (keysOf G sd) j (Rust.nats b.val) y g =
    inbox T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y := rfl
  generalize inbox T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y = i at f1 f2 oc kr ei ⊢
  have op : (j ∈ committee st ∧ j ∉ G.first) ∧ j ∉ g.σ.corrupt ∧ (j ∉ g.σ.wiped ∨ (g.σ.mem j).last = some .gatherKeys) :=
    ⟨Finset.mem_sdiff.1 (by_contra fun c => c1 (.inl c)), fun c => c1 (.inr (.inl c)),
      by_contra fun c => c1 (.inr (.inr (.inl ((not_or.1 c).imp not_not.1 id))))⟩
  have o1 : (host y).out g.σ j i = _root_.Seed.Phase.round (host y).plan ((host y).tablesOf (g.σ.mem j) i) ((host y).env j)
      (g.σ.mem j) i := by
    unfold Host.out; rw [f1]; exact if_pos ⟨SessionTop.Proof.Machine.in_sdiff.2 op.1, op.2⟩
  have o2 : (host y).out (unfiltered g.σ) j i = (host y).out g.σ j i := by
    rw [o1]; unfold Host.out; rw [f2]; exact if_pos ⟨SessionTop.Proof.Machine.in_sdiff.2 op.1, op.2⟩
  rw [o2] at oc
  rw [ev_bind, ask, ev_call, show dS y (.act (.round j i)) g.σ = (((host y).out g.σ j i).map (·.2),
    (host y).step g.σ (.round j i)) from rfl]
  rcases hr : (host y).out g.σ j i with _ | ⟨n, o⟩ <;> rw [hr] at oc
  · have : (host y).step g.σ (.round j i) = g.σ := by unfold Host.step; simp only [hr]
    simp only [answer, moved, oc, this]
    exact ⟨_, rfl, h.same h.corrupt h.wiped h.exposed rfl rfl rfl rfl rfl⟩
  have hn := o1.symm.trans hr
  obtain ⟨u', v', en⟩ := kr (s.own j) u v n o (h.own j) hn
  have es : (host y).step g.σ (.round j i) = (moved T Nm (keysOf G sd) y g
      (fun k => Proof G T (keysOf G sd) (rootOf G k)) (.round j b)).σ := by
    simp only [moved, oc, ei]
    refine step_open (E := Finset.univ) _ (f2.trans f1.symm) hr ?_
    unfold Host.step
    simp only [hr]
    congr <;> exact Subsingleton.elim ..
  have et : trailTo T Nm (keysOf G sd) g.known (lift u v (g.σ.mem j)) (g.trail j) j (Rust.nats b.val) y₁ (lift u' v' n) =
      trailTo T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y n := by
    unfold trailTo
    simp only [postAt_lift, contexts_lift, kp, fields]
  have fo : ∀ {y' kn ow}, kn = (o.map made).getD [] ++ g.known → (∀ l, l ≠ j → ow l = s.own l) →
      (n.last = some .join → ow j = myKey (host y).plan ((host y).tablesOf (g.σ.mem j) i) ((host y).env j) (g.σ.mem j)) →
      Follows y ⟨y', { s.σ with mem := Function.update s.σ.mem j (lift u' v' n) }, Function.update g.trail j
        (trailTo T Nm (keysOf G sd) g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y n), kn, ow⟩
        (moved T Nm (keysOf G sd) y g (fun k => Proof G T (keysOf G sd) (rootOf G k)) (.round j b)) := by
    intro y' kn ow a1 a2 a3
    have m1 : ((host y).step g.σ (.round j i)).mem j = n := by
      unfold Host.step; simp only [hr, Function.update_self]
    have m2 : ∀ l, l ≠ j → ((host y).step g.σ (.round j i)).mem l = g.σ.mem l := fun l c => by
      unfold Host.step; simp only [hr]; exact @Function.update_of_ne _ _ (_) _ _ c _ _
    have m3 : ((host y).step g.σ (.round j i)).corrupt = g.σ.corrupt ∧ ((host y).step g.σ (.round j i)).wiped = g.σ.wiped ∧
        ((host y).step g.σ (.round j i)).exposed = g.σ.exposed := by unfold Host.step; simp only [hr, and_self]
    refine ⟨by rw [← es, m3.1]; exact h.corrupt, by rw [← es, m3.2.1]; exact h.wiped,
      by rw [← es, m3.2.2]; exact h.exposed, by simp only [moved, oc], by simp only [moved, oc, a1],
      fun l => ?_, fun l => ?_, fun l => ?_⟩ <;> rw [← es] <;> by_cases c : l = j
    · subst c; rw [m1]; exact ⟨u', v', Function.update_self ..⟩
    · rw [m2 l c]; dsimp only; rw [Function.update_of_ne c]; exact h.near l
    · subst c; rw [m1]; exact tidy_round (q := (host y).plan) (h.tidy _) hn
    · rw [m2 l c]; exact h.tidy l
    · subst c
      rw [m1]
      intro a
      dsimp only [seedOf]
      rw [(join_round hn a).1]
      exact a3 a
    · rw [m2 l c]; dsimp only; rw [a2 l c]; exact h.own l
  dsimp only [Option.map_some]
  rw [en, et, es]
  rcases o with _ | o
  · refine ⟨_, ?_, fo (y' := y₁) rfl (fun _ _ => rfl) fun a => ?_⟩
    · simp only [answer, oc, ei]
      rfl
    · rcases (join_round hn a).2 with ⟨l, -⟩ | ⟨_, _, _, c⟩
      · exact h.own j l
      · cases c
  dsimp only
  obtain ⟨w1, w2, w3, w4, -⟩ := writes_lift (h := y.2.2.1) (T := T) (Nm := Nm) (known := made o ++ g.known)
    (m := g.σ.mem j) (n := n) (j := j) (o := o) (u := u) (u' := u') (v := v) (v' := v')
  have w5 := fun h => writes_lift (h := h) (T := T) (Nm := Nm) (known := g.known)
    (m := g.σ.mem j) (n := n) (j := j) (o := o) (u := u) (u' := u') (v := v) (v' := v')
  simp only [w1, w2, w4, fun h => (w5 h).2.2.1, fun h => (w5 h).2.2.2.2.1, fun h => (w5 h).2.2.2.2.2.1,
    fun h => (w5 h).2.2.2.2.2.2]
  obtain ⟨y₂, e2, p2, k2⟩ := ev_learn (y := y) (l := (partsOf n o).map fun p =>
    .hash (partIn (made o ++ g.known) (g.σ.mem j) p)) (List.forall_mem_map.2 fun _ _ => trivial) y₁
  rw [ev_bind, e2]
  dsimp only
  have mk : ∀ {y' y''}, Keeps y y' y'' → Marked y.2.2.1 y'.2.2.1 → Marked y.2.2.1 y''.2.2.1 := fun p a =>
    ⟨p (.hash _) a.1, p (.hash _) a.2, p (.hash _) a.3, p (.hash _) a.4⟩
  replace k2 := List.forall_mem_map.1 k2
  rw [headOf_eq k2, postIn_eq (mk p2 k1.marked)]
  obtain ⟨y₃, e3, p3, k3⟩ := ev_learn (y := y) (l := (postIn y.2.2.1 (g.σ.mem j) (contextOf st (ctxDown Nm (g.σ.mem j) o.1))
    j.val (headOf y.2.2.1 T g.known (g.σ.mem j) j n o)).toList.map .hash) (List.forall_mem_map.2 fun _ _ => trivial) y₂
  rw [ev_bind, e3, ev_pure]
  have hd : headOf y₃.2.2.1 T g.known (g.σ.mem j) j n o = headOf y.2.2.1 T g.known (g.σ.mem j) j n o :=
    headOf_eq fun p hp => p3 (.hash _) (k2 p hp)
  have ts : toSign y₃.2.2.1 T Nm g.known (g.σ.mem j) j n o = toSign y.2.2.1 T Nm g.known (g.σ.mem j) j n o := by
    unfold toSign
    rw [hd, post_eq (mk p3 (mk p2 k1.marked)) fun a ha => List.forall_mem_map.1 k3 a (Option.mem_toList.2 ha)]
  dsimp only
  refine ⟨_, congrArg₂ Prod.mk (congrArg₂ Prod.mk ?_ rfl) rfl, fo rfl (fun l c => ?_) fun a => ?_⟩
  · simp only [answer, asked, oc, ts, sealed, hd, Option.map_some, Option.join_some]
  · cases o.2.1
    case join => exact Function.update_of_ne c ..
    all_goals rfl
  · rcases (join_round hn a).2 with ⟨-, c⟩ | ⟨_, _, _, c⟩ <;> cases c
    exact Function.update_self ..

theorem host_step (ok : Ok G) (h : Follows z.1 s g) {c : CCall G}
    (hf : ∀ a, ¬ Forged z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g a c) (hg : ¬ g.forged)
    (hm : ¬ (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c).met) :
    ∃ s', ev (dS z.1) (hosted z.2.2.1 z.2.2.2 z.2.1 c s) g.σ =
      ((mReply z g c, s'), (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c).σ) ∧
      Follows z.1 s' (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c) := by
  have keep : ∀ l, Follows z.1 s { g with signed := l } := fun l =>
    h.same h.corrupt h.wiped h.exposed h.trail h.known rfl rfl rfl
  cases c with
  | round j b => exact host_round ok h hf hg hm
  | game c =>
    unfold mReply mNext hosted
    simp only [answer, moved]
    by_cases hb : Bare c
    · rw [if_pos hb, if_pos hb, if_pos hb]
      exact ⟨s, rfl, h⟩
    rw [if_neg hb, if_neg hb, if_neg hb, ev_map, ask, ev_call]
    refine ⟨_, rfl, ?_⟩
    have kn : noted s.known c = noted g.known c := by rw [h.known]
    rcases c with (l | l | _ | _) | _ | _ | _ | _
    · obtain ⟨a1, a2, a3, a4, a5⟩ := step_corrupt (g := host z.1) (g' := host s.y) rfl rfl rfl h.corrupt h.wiped h.exposed l
      exact h.same a1 a2 a3 h.trail kn a4 a5 rfl
    · exact h.same h.corrupt (by simp only [Host.step, serveD, h.wiped]) h.exposed h.trail kn rfl rfl rfl
    · exact absurd trivial hb
    · exact absurd trivial hb
    all_goals exact h.same h.corrupt h.wiped h.exposed h.trail kn rfl rfl rfl
  | fix k b =>
    unfold mReply mNext hosted at *
    rw [ev_ite]
    simp only [moved] at hm ⊢
    by_cases hp : Proof G z.2.2.1 (keysOf G z.2.1) (rootOf G k) b
    · rw [if_pos hp, if_pos hp, ev_map, ask, ev_call]
      refine ⟨s, ?_, h.same h.corrupt h.wiped h.exposed h.trail h.known rfl rfl rfl⟩
      have := signers_of (y := z.1) ok hf (fun c => hm (.inr ⟨hg, c⟩)) hp
      refine Prod.ext rfl ((if_pos this).trans ?_)
      congr
      refine forall_congr fun l => ?_
      congr <;> exact Subsingleton.elim ..
    · rw [if_neg hp, if_neg hp]
      exact ⟨s, rfl, h.same h.corrupt h.wiped h.exposed h.trail h.known rfl rfl rfl⟩
  | signSeed a =>
    refine ⟨s, ?_, keep _⟩
    have : Read s.σ a ↔ Read g.σ a := by unfold Read; rw [h.corrupt, h.exposed]
    unfold mReply hosted
    simp only [answer, this]
    rfl
  | _ => exact ⟨s, rfl, keep _⟩

end Refine.Seed.BatchTop.Proof.Wrap
