import Graupel.Adaptive.Quantum.Proof.Strong.MirrorLog
import Graupel.Adaptive.Quantum.Proof.Strong.MirrorNotes
/-! # A point that is spent below was picked by a released attempt of the real game -/
noncomputable section
namespace Graupel.Adaptive.Strong.Mirroring
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Falls.Mirror Graupel.Proof
open Graupel.Falls.Wide (Memory)
open Graupel.Falls.Mirror.World
open Graupel.OneMore (unpack)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Yields yields_digest)
open Graupel.Proof.Sign.Low (yields_mapM)
open Graupel.Release.Marks.Up (pointVal yields_point)
open scoped ENNReal
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood
variable {E : Evaluator}

/-! ## The picked points at a fixed table -/
section
variable (F : Primitives E) (T N : ℕ) (g : (z : Query) → z.Ans) (w : Log (scheme F T N)) (l : List Mark) (h : Threshold.Holding types)
  (msg : Bytes)
def eventPoints (μ : Bytes) : Event (scheme F T N) → List Bytes
  | .step c run (.inr (.openers o)) (.valueShares _) _ => (requestOf F T N w c run).elim [] fun (r, rid) =>
      (bodiesOf F T N w c rid).elim [] fun x => (List.finRange 56).filterMap fun a =>
        if r.share = h ∧ r.msg = msg ∧ (∃ z, ReleasedOn F T N w l r o a z) ∧ IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest w h j} c
        then pointVal (fun z => g (.inl z)) w.pub.A μ r.signers rid x o a else none
  | _ => []
def pickedVal : List Bytes := (w.events.map (eventPoints F T N g w l h msg (muOf (fun y => g (.inl (.H y))) w.pub.pk msg))).flatten
theorem fixed_picked : fixed g (picked F T N w l h msg) = .pure (pickedVal F T N g w l h msg) := by
  let ev (p : Code E (List Bytes)) := fixed g (p.via (answers F fun _ => 0))
  have u (z) : Yields ev (oracle z) (g (.inl z)) := fun _ => rfl
  refine (congrArg ev (bind_pure _).symm).trans (Yields.bind (yields_digest (v := fun y => g (.inl (.H y))) (fun y => u (.H y)) _ _)
    (Yields.map _ (yields_mapM (f' := eventPoints F T N g w l h msg _) (fun e => ?_) _)) pure)
  unfold eventPoints
  split
  swap
  · next no => split; exacts [(no _ _ _ _ _ rfl).elim, .pure _]
  next c run o _ _ =>
  dsimp only
  cases requestOf F T N w c run with
  | none => exact .pure _
  | some q =>
    obtain ⟨r, rid⟩ := q
    dsimp only [Option.elim]
    cases bodiesOf F T N w c rid with
    | none => exact .pure _
    | some x => exact (Yields.each fun a => by split_ifs; exacts [yields_point u _ _ _ _ _ _ _, .pure _]).map _
end
/-- The verdict of the real game with its checks. -/
def leftLast (F : Primitives E) (T N : ℕ) (f : Forgery types) (s : Real F T N) : Prog Query Query.Ans Bool := do
  let ok ← beyondGoal F T N (s.entries.map (·, none)) f s.g
  let μ (m : Bytes) := digest ask s.g.log.pub.pk m
  let own ← μ f.msg; let os ← (others F T N s.g.log f.msg).mapM μ
  pure (decide (ok ∧ Graupel.Apart F s.hashed ∧ s.strings.Nodup ∧ own ∉ os))
theorem fixed_last {F : Primitives E} {T N : ℕ} (g : (z : Query) → z.Ans) (f) (s : Real F T N) :
    let μ := muOf (fun y => g (.inl (.H y))) s.g.log.pub.pk
    fixed g (leftLast F T N f s) = .pure (decide (((model F T N).Protects s.g.log true f.origin ∧ ∃ e ∈ unpack f.sig.ct,
      μ f.msg ++ w1Encode e.1 ∉ pickedVal F T N g s.g.log (s.entries.map (·, none)) f.origin f.msg) ∧ Graupel.Apart F s.hashed ∧
      s.strings.Nodup ∧ μ f.msg ∉ (others F T N s.g.log f.msg).map μ)) := by
  have u {δ : Type} (pk m) : Yields (fixed g : Prog Query Query.Ans δ → _) (digest ask pk m) (muOf (fun y => g (.inl (.H y))) pk m) :=
    yields_digest (fun _ _ => rfl) pk m
  have p {δ : Type} (w l h m) : Yields (fixed g : Prog Query Query.Ans δ → _) (picked F T N w l h m) (pickedVal F T N g w l h m) :=
    fun k => (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_picked ..)).trans (PMF.pure_bind ..))
  intro μ
  have b : Yields (fixed g : Prog Query Query.Ans Bool → _) (beyondGoal F T N (s.entries.map (·, none)) f s.g)
      ((model F T N).Protects s.g.log true f.origin ∧ ∃ e ∈ unpack f.sig.ct,
        μ f.msg ++ w1Encode e.1 ∉ pickedVal F T N g s.g.log (s.entries.map (·, none)) f.origin f.msg) :=
    fun _ => (congrArg _ (Law.bind_assoc ..)).trans ((u _ _ _).trans ((congrArg _ (Law.bind_assoc ..)).trans (p _ _ _ _ _)))
  exact (b _).trans ((u _ _ _).trans ((yields_mapM (u _) _ _).trans (congrArg PMF.pure (decide_eq_decide.2 Iff.rfl))))

/-! ## The last step -/
variable {G : World E} {m : Memory E} {γ : Gate.Record} {s : Real G.F G.T G.N} {h : Falls.Holding G.F G.T G.N}
theorem picked_of_spent (r : G.Rel s h m γ) (kept : Kept s) (apart : Graupel.Apart G.F s.hashed) {msg : Bytes} {y}
    (lone : G.D.mu G.P.T.pk msg ∉ (others G.F G.T G.N h.log msg).map (G.D.mu G.P.T.pk))
    (spent : Spent G m (G.D.mu G.P.T.pk msg ++ w1Encode y)) : G.D.mu G.P.T.pk msg ++ w1Encode y ∈
      pickedVal G.F G.T G.N G.D.query h.log (s.entries.map (·, none)) ⟨G.P.T.pk, committee G.T G.N⟩ msg := by
  obtain ⟨k₀, _, a, o, ⟨w, asked, point⟩, ⟨W, v', ct, hv, l', rfl, seen, hl, all⟩, least⟩ := spent
  have hk₀ : k₀ ∈ W.t.signers \ m.book.marked := mem_sdiff.2 least.1
  have data (k) (hk : k ∈ W.t.signers \ m.book.marked) : ∃ y ∈ m.live k W.toFixed a, Wide.frees G.P G.κ y l' ∧
      (m.tries k W.toFixed a).closed = some (v', l') ∧ y.onLock G.P v' l' = .lock W o v' a ct hv := by
    obtain ⟨sent, y, live, fr⟩ := all k hk
    have := (r.low.good.pads.sent _ k sent)
    rw [Memory.Sent, if_neg nofun] at this
    have i : m.input G.P k W.toFixed a .lock = _ := this.1
    simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at i
    obtain ⟨y', l1, v, c, q⟩ := i
    cases l1.symm.trans live
    have v1 : v.1 = v' := (Wide.Input.lock.inj q).2.2.1
    have v2 : v.2 = l' := Option.some.inj ((r.low.good.chain.closed c).2.symm.trans (v1 ▸ hl))
    exact ⟨_, live, fr, by rw [c, ← v1, ← v2], by rw [← q, v1, v2]⟩
  have pick (k) {y} (live : m.live k W.toFixed a = some y) (q : y.onLock G.P v' l' = .lock W o v' a ct hv) :
      y.W = W ∧ y.o = o ∧ y.a = a ∧ some y.pick = G.D.steer G.P W.μ ((W.x a).1 - ∑ j ∈ W.t.signers,
        ((G.D.passes (.w (W.rid G.P) a j) (((W.x a).2 j).getD 0) ((o a j).getD 0)).getD 0).2) := by
    obtain ⟨q1, q2, -, q3, -⟩ := Wide.Input.lock.inj q
    obtain ⟨-, -, -, -, -, -, t, st⟩ := r.low.good.chain.live live
    obtain ⟨w, e1, z, e2⟩ := r.low.picked _ _ _ _ st
    obtain rfl : w.1 = W := by rw [Option.mem_def.1 e1] at t; exact (Option.some.inj t).trans q1
    rw [q2] at e2
    unfold Data.steered at e2
    dsimp only at e2
    split_ifs at e2
    exact ⟨q1, q2, q3, (Option.some.inj e2).symm⟩
  obtain ⟨y₀, live₀, -, -, q₀⟩ := data k₀ hk₀
  obtain ⟨p1, -, -, p4⟩ := pick k₀ live₀ q₀
  have took₀ : took m k₀ W.toFixed a = some W := p1 ▸ (r.low.good.chain.live live₀).2.2.2.2.2.2.1
  obtain rfl : W = w.1 := by rw [took, Option.mem_def.1 asked] at took₀; exact (Option.some.inj took₀).symm
  have same : G.D.mu G.P.T.pk msg = w.1.μ := by
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 point
    obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 e
    exact (commitment_inj e).1.symm
  let z := ((Wide.Input.lock w.1 o v' a ct hv).context G.P, (Wide.Input.response w.1 o v' a (G.P.T.ctResponse y₀.pick.2)).context G.P)
  have one (k) (hk : k ∈ w.1.t.signers \ m.book.marked) : ∃ run x, G.Began h.log k run w.1 msg ∧
      .step k run (.inr (.openers o)) (.valueShares x) [] ∈ h.log.events ∧
      Released G.F G.T G.N s.entries h.log (w.1.view G.P, o, v') z k (G.request w.1 msg) := by
    obtain ⟨y, live, fr, c, q⟩ := data k hk
    obtain ⟨u1, u2, u3, u4⟩ := pick k live q
    obtain ⟨run, msg', e1, e2, e3, e4, e5⟩ := r.logged.closed _ _ _ _ c y live
    have e6 := e5 fr
    rw [q, Wide.Live.onResponse, u1, u2, u3, Option.some.inj (u4.trans p4.symm)] at e6
    rw [u1] at e1 e2; rw [u2] at e3
    obtain rfl : msg' = msg := by_contra fun c => let ⟨_, _, b⟩ := e2
      lone (List.mem_map.2 ⟨msg', List.mem_filterMap.2 ⟨_, b, if_neg c⟩, (r.low.asked _ _ _ _ e1).2.1.symm.trans same.symm⟩)
    exact ⟨run, _, e2, e3.choose_spec,
      ⟨⟨a, Option.isSome_of_mem hl⟩, run, _, _, e2.started.1, e2.started.2, e3.choose_spec, e4.choose_spec⟩, run, e2.started.1, e6⟩
  have honest (k) : (model G.F G.T G.N).Honest h.log ⟨G.P.T.pk, committee G.T G.N⟩ k ↔ k ∉ m.book.marked :=
    (honest_iff ..).trans (not_congr (r.marked k)).symm
  obtain ⟨-, -, view, -, -, n, u, -⟩ := r.low.took took₀
  obtain ⟨u, u'⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨⟨y, y1, y2⟩, -⟩ := r.low.good.slots.bound (Wide.at'_data u').2.2.2.1
  have inside := (r.low.tasks _ (r.low.good.slots.fit y1).2.2.2).2
  rw [← (r.low.good.slots.toss y1 y2).1] at inside
  have released : ReleasedOn G.F G.T G.N h.log (s.entries.map (·, none)) (G.request w.1 msg) o a z := by
    unfold ReleasedOn
    rw [List.map_map, show ((·.1) ∘ (·, none) : Release.Entry → _) = id from rfl, List.map_id]
    refine ⟨w.1.view G.P, v', rfl, n.trans (card_le_card fun k v => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside k v⟩, ?_⟩),
      fun k v c => (one k (mem_sdiff.2 ⟨v, (honest k).1 c⟩)).choose_spec.choose_spec.2.2⟩
    by_cases c : k ∈ m.book.marked
    exacts [.inr fun w => (honest k).1 w c, .inl (one k (mem_sdiff.2 ⟨v, c⟩)).choose_spec.choose_spec.2.2]
  obtain ⟨run, x, ⟨_, _, began⟩, second, -⟩ := one k₀ hk₀
  obtain ⟨_, _, _, b, μ, ⟨⟩, ⟨⟩, bodies, e, b1, b2⟩ := kept.signed _ _ _ _ _ _ _ (r.log ▸ began)
  obtain rfl : w.1.x = b := (HashInput.bodies.inj (apart _ view.2.1 _ b1 (HashInput.request.inj (apart _ view.2.2 _ b2 e)).1)).2
  rw [r.log] at bodies
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem second, ?_⟩
  simp only [eventPoints, requestOf_eq r.logged.once began rfl, bodies, Option.elim]
  refine List.mem_filterMap.2 ⟨a, List.mem_finRange _, (if_pos ⟨rfl, rfl, ⟨z, released⟩, ?_⟩).trans ?_⟩
  · rw [r.pub]; exact (congrArg (pointVal _ _ · _ _ _ _ _) same).trans point
  · exact ⟨⟨least.1.1, (honest _).2 least.1.2⟩, fun j c => least.2 ⟨c.1, (honest j).1 c.2⟩⟩
theorem pure_le_ind {b : Bool} {p : Prop} (h : b = true → p) : PMF.pure b true ≤ ind p := by
  cases b
  · exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  · rw [ind_pos (h rfl)]; exact PMF.coe_le_one ..
theorem last_le (r : G.Rel s h m γ) (kept : Kept s) (v) (f : Forgery types) (few : Common.weight f.sig.h ≤ 55) :
    fixed G.D.query (leftLast G.F G.T G.N f s) true ≤
      ind (Beats G (Spent G m) (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) (m, γ, v)) := by
  have pk : s.g.log.pub.pk = G.P.T.pk := by rw [r.log, r.pub]
  rw [fixed_last, if_pos few]
  refine pure_le_ind fun win => ?_
  obtain ⟨⟨⟨born, -⟩, e, listed, new⟩, apart, -, lone⟩ := @of_decide_eq_true _ (_) win
  have org : f.origin = ⟨G.P.T.pk, committee G.T G.N⟩ := by
    rcases born with b | ⟨c, -, i, -, run, _, -, x, o, n, e, q⟩
    · exact pk ▸ b
    · obtain ⟨_, _, -, -, e⟩ := r.logged.noted _ _ _ _ _ (r.log ▸ e) _ q; cases e
  rw [org, pk, r.log] at new; rw [pk, r.log] at lone
  exact ⟨⟨_, rfl, e, listed, fun u => new (picked_of_spent r kept apart lone u)⟩, by simp [r.low.flags.1], by simp [r.low.flags.2.1],
    by simp [r.low.flags.2.2]⟩
end Graupel.Adaptive.Strong.Mirroring
