import Rime.Proof.Adaptive.Guess
import Rime.Reasons.Proof.Adaptive.Base
import Rime.Reasons.Statement.AdaptiveReductions
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act Kept Side Rel Out there twice serve_bind serve_serve map_map' map_bind' bind_map' bind_assoc' fitted final')
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type} {Φ : Face (signer ρ W)} (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

abbrev low (Φ : Face (signer ρ W)) := Reasons.host (reasons W) x Φ
abbrev joint : (y : Φ.O ⊕ Act ρ W) → Kept ρ W × Model.State ρ W → Prog Φ.Z Φ.V (Replies Φ y × (Kept ρ W × Model.State ρ W)) :=
  twice (reach tr x) (low x Φ)
def opening' : Prog Φ.Z Φ.V (Model.Keys ρ W × (Kept ρ W × Model.State ρ W)) :=
  (setup.via Φ.text) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (start tr y.1).serve (low x Φ) y.2
theorem guess_on (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) :
    Reasons.chance (reasons W) x Φ k least weak (guess tr x A) =
      (Game.on Φ.ν (opening' tr x) (joint tr x) (final' k least weak)).chance A := by
  unfold Reasons.chance Reasons.game
  rw [chance_on, chance_on]
  congr 2
  unfold play opening' final' guess
  simp only [bind_assoc', map_bind', bind_map', map_map', Adaptive.serve_map, serve_bind, serve_serve]

theorem heard_shown (q : Prog Φ.O Φ.Rep α) (w : Option Why) :
    (q.via fun o => (call (Sum.inl o) : Prog _ (Model.Replies Φ) _)).serve heard w =
      (·, w) <$> q.via fun o => (call (Sum.inl o) : Below Φ _) := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask o k ih => exact congrArg _ (funext ih)
theorem heard_here (p : X (signer ρ W) α) (w : Option Why) : (Adaptive.here tr p).serve heard w = (·, w) <$> here tr p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show (((tr z).via fun o => call (Sum.inl o)) >>= fun r => Adaptive.here tr (k r)).serve heard w =
      (·, w) <$> (((tr z).via fun o => call (Sum.inl o)) >>= fun r => here tr (k r))
    rw [serve_bind, heard_shown, map_bind', bind_map']
    exact congrArg _ (funext ih)
theorem low_shown (q : Prog Φ.O Φ.Rep α) (t : Model.State ρ W) :
    (q.via fun o => (call (Sum.inl o) : Below Φ _)).serve (low x Φ) t = (·, t) <$> q.via Φ.shown := by
  induction q with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask o k ih =>
    show ((fun r => (r, t)) <$> Φ.shown o) >>= (fun r => ((k r.1).via fun o => call (Sum.inl o)).serve (low x Φ) r.2) =
      (fun b => (b, t)) <$> (Φ.shown o >>= fun r => (k r).via Φ.shown)
    rw [map_bind', bind_map']
    exact congrArg _ (funext fun r => ih r)
variable {tr} (htr : ∀ z, (tr z).via Φ.shown = Φ.text z)
include htr in
theorem low_here (p : X (signer ρ W) α) (t : Model.State ρ W) : (here tr p).serve (low x Φ) t = (·, t) <$> p.via Φ.text := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show (((tr z).via fun o => call (Sum.inl o)) >>= fun r => here tr (k r)).serve (low x Φ) t =
      (fun b => (b, t)) <$> (Φ.text z >>= fun r => (k r).via Φ.text)
    rw [serve_bind, low_shown, map_bind', bind_map', ← htr z]
    exact congrArg _ (funext fun r => ih r)
variable {G : (z : Φ.Z) → Φ.V z} {g : Control.Table (signer ρ W)} (hg : ∀ z, fixed G (Φ.text z) = .pure (g z))
include hg in
theorem fixed_heard (p : Prog (Φ.O ⊕ Move ρ W) (Model.Replies Φ) α) : ∀ (w : Option Why) (t : Model.State ρ W),
    fixed G ((fun r => (r.1.1, r.2)) <$> (p.serve heard w).serve (low x Φ) t) = fixed G (p.serve (Model.host x Φ) t) := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun w t => congrArg q.bind (funext fun b => ih b w t)
  | ask y k ih =>
    intro w t
    rcases y with o | y
    · show fixed G (_ <$> (((·, t) <$> Φ.shown o) >>= fun r => ((k r.1).serve heard w).serve (low x Φ) r.2)) =
        fixed G (((·, t) <$> Φ.shown o) >>= fun r => (k r.1).serve (Model.host x Φ) r.2)
      rw [bind_map', fixed_bind, fixed_bind]
      exact congrArg _ (funext fun r => ih r.1 w r.2)
    · show fixed G (_ <$> (low x Φ (.inr y) t >>= fun r => ((k r.1.1).serve heard r.1.2).serve (low x Φ) r.2)) =
        fixed G (Model.host x Φ (.inr y) t >>= fun r => (k r.1).serve (Model.host x Φ) r.2)
      rw [bind_map', fixed_bind, fixed_bind, fixed_below x hg, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 _ r.2)
theorem sure_mine (y : Act ρ W) (k : Kept ρ W) : Live.Sure (mine y k) := by
  have b {α β : Type} {p : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} := Live.Sure.bind (p := p) (f := f)
  rcases y with (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i
  · trivial
  · exact b (.test _) fun _ => .pure _
  · exact b (.need _) fun _ => b (.need _) fun _ => b (.need _) fun _ => b (.test _) fun _ => b (sure_roundKeys ..) fun _ => sure_roundWhy ..
  · exact b (.need _) fun _ => b (.test _) fun _ => b (sure_attempt (Control.sure_unboxed ..)) fun _ => sure_recoverWhy ..
  · exact b (.test _) fun _ => .pure _
  · exact b (.need _) fun _ => b (.need _) fun _ => b (.test _) fun _ => sure_sessionWhy ..
  · trivial
include htr hg
theorem fixed_tail (y : Act ρ W) (k k' : Kept ρ W) (r : y.Reply) (w : Option Why) (t : Model.State ρ W) :
    fixed G ((fun u => (u.1.1, u.1.2, u.2)) <$> (((fun v => ((r, v), k')) <$>
      if refused y r then (· <|> w) <$> here tr (mine y k).run else pure none : Below Φ (Told y × Kept ρ W))).serve (low x Φ) t) =
    .pure ((r, if refused y r then Live.val g (mine y k) <|> w else none), k', t) := by
  split
  · rw [Adaptive.serve_map, Adaptive.serve_map, low_here x htr, map_map', map_map', map_map', fixed_map, Sim.fixed_via hg,
      Live.fixed_of_noDraw g (sure_mine y k), PMF.pure_map]
    rfl
  · rfl
theorem joint_here {y : Act ρ W} {k : Kept ρ W} (t : Model.State ρ W) {q : X (signer ρ W) β} {f : β → y.Reply × Kept ρ W}
    (e : Model.Adaptive.reach tr x (.inr y) k = f <$> Adaptive.here tr q) : fixed G (joint tr x (.inr y) (k, t)) =
    (fixed G (Model.Adaptive.joint tr x (.inr y) (k, t))).map fun r =>
      ((r.1, if refused y r.1 then Live.val g (mine y k) else none), r.2) := by
  simp only [joint, Model.Adaptive.joint, twice, reach, e]
  rw [Adaptive.serve_map, heard_here, map_map', map_bind', serve_bind, low_here x htr, map_bind', bind_map', fixed_bind,
    Adaptive.serve_map, serve_here x htr, map_map', map_map', fixed_map, PMF.map_comp, PMF.map]
  refine congrArg _ (funext fun b => (fixed_tail x htr hg y k _ _ none t).trans ?_)
  rw [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_none]; rfl
theorem joint_below {y : Act ρ W} {k : Kept ρ W} (t : Model.State ρ W) {y' : Move ρ W} {f : y'.Reply → y.Reply × Kept ρ W}
    (e : Model.Adaptive.reach tr x (.inr y) k = f <$> Adaptive.below y') (same : ∀ r, refused y (f r).1 = refuses y' r)
    (none : Live.val g (mine y k) = none) : fixed G (joint tr x (.inr y) (k, t)) =
    (fixed G (Model.Adaptive.joint tr x (.inr y) (k, t))).map fun r =>
      ((r.1, if refused y r.1 then Live.val g (why W.C y' t) else .none), r.2) := by
  have a : (Adaptive.below (Φ := Φ) y').serve heard .none = call (Sum.inr y') := rfl
  have b : (call (Sum.inr y') : Below Φ _).serve (low x Φ) t = low x Φ (.inr y') t := bind_pure (low x Φ (.inr y') t)
  simp only [joint, Model.Adaptive.joint, twice, reach, e]
  rw [Adaptive.serve_map, a, map_bind', serve_bind, b, bind_map', fixed_bind, fixed_below x hg, PMF.bind_map,
    Adaptive.serve_map, serve_below, map_map', fixed_map, PMF.map_comp, PMF.map]
  refine congrArg _ (funext fun r => (fixed_tail x htr hg y k _ _ _ r.2).trans ?_)
  simp only [none, same, comp_apply]
  split <;> rfl

theorem joint_said (y : Act ρ W) {s : State ρ W} {u : Kept ρ W × Model.State ρ W} (hb : ¬ Adaptive.Out s) (hr : Adaptive.Rel s u) :
    fixed G (joint tr x (.inr y) u) = (fixed G (Model.Adaptive.joint tr x (.inr y) u)).map fun r => ((r.1, said g y s r.1), r.2) := by
  obtain ⟨s, B⟩ := s
  obtain ⟨k, t⟩ := u
  have hsub : B.bad ⊆ W.C := not_not.1 hb
  have hpar : k.params = s.description := hr.params
  have hpar' : t.description = s.description := hr.paramsOut
  have hgone : k.gone = B.bad := hr.gone
  have own {β : Type} {q : X (signer ρ W) β} {f : β → y.Reply × Kept ρ W} (e : Model.Adaptive.reach tr x (.inr y) k = f <$> Adaptive.here tr q)
      (v : Live.val g (mine y k) = Live.val g (reason y (s, B))) : fixed G (joint tr x (.inr y) (k, t)) =
      (fixed G (Model.Adaptive.joint tr x (.inr y) (k, t))).map fun r => ((r.1, said g y (s, B) r.1), r.2) := by
    rw [joint_here x htr hg t e, v]; rfl
  have idle {a : y.Reply × Kept ρ W} (e : Model.Adaptive.reach tr x (.inr y) k = pure a) :=
    own (q := pure ()) (f := fun _ => a) e
  have pass {y' : Move ρ W} {f : y'.Reply → y.Reply × Kept ρ W} (e : Model.Adaptive.reach tr x (.inr y) k = f <$> Adaptive.below y')
      (same : ∀ r, refused y (f r).1 = refuses y' r) (n : Live.val g (mine y k) = none)
      (v : Live.val g (why W.C y' t) = Live.val g (reason y (s, B))) : fixed G (joint tr x (.inr y) (k, t)) =
      (fixed G (Model.Adaptive.joint tr x (.inr y) (k, t))).map fun r => ((r.1, said g y (s, B) r.1), r.2) := by
    rw [joint_below x htr hg t e same n, v]; rfl
  have out {j} (hC : j ∉ W.C) : j ∉ B.bad := fun h => hC (hsub h)
  rcases y with (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩) | i
  · by_cases c : k.params = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ k.gone, k.vk j = some (p.keys j)
    · exact pass (y' := .name p) (by simp only [Model.Adaptive.reach, if_pos c]; rfl) (fun _ => rfl) rfl rfl
    · exact idle (by simp only [Model.Adaptive.reach, if_neg c]; rfl) rfl
  · rcases hp : s.description with _ | p
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp]; rfl) (by simp [mine, reason, why, whyWith, hpar, hp, Live.val_test])
    by_cases hj : j ∈ B.bad
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, if_true]; rfl)
        (by simp [mine, reason, why, whyWith, hgone, hj, Live.val_test])
    by_cases hC : j ∈ W.C
    · exact own (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, hC, if_true, if_false]; rfl)
        (by simp [mine, reason, why, whyWith, hpar, hgone, hC, Live.val_test])
    · exact pass (y' := .start j) (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, hC, if_false]; rfl) (fun _ => rfl)
        (by simp [mine, hC, Live.val_test]) (by simp [reason, why, whyWith, hpar', hj, hC, Live.val_test])
  · have hruns : k.runs = s.runs.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none) := hr.runs
    have hruns' : t.runs = s.runs.filter (·.1 ∉ W.C) := hr.runsOut
    have hkm : k.runs[m]? = s.runs[m]?.map fun r => (r.1, if r.1 ∈ W.C then some r.2 else none) := by
      rw [hruns, List.getElem?_map]
    rcases hp : s.description with _ | p
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp]; rfl) (by simp [mine, reason, why, whyWith, hpar, hp])
    rcases hm : s.runs[m]? with _ | ⟨j, a⟩
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp, hkm, hm, Option.map_none]; rfl)
        (by simp [mine, reason, why, whyWith, hkm, hm])
    rw [hm] at hkm
    by_cases hC : j ∈ W.C
    · simp only [Option.map_some, hC, if_true] at hkm
      have v : Live.val g (mine (.move (.deliver m r)) k) = Live.val g (reason (.move (.deliver m r)) (s, B)) := by
        simp [mine, reason, why, whyWith, hpar, hgone, hkm, hm]
      rcases a with _ | a
      · exact idle (by simp only [Model.Adaptive.reach, hpar, hp, hkm]; rfl) v
      by_cases hj : j ∈ B.bad
      · exact idle (by simp only [Model.Adaptive.reach, hpar, hp, hkm, hgone, hj, if_true]; rfl) v
      · exact own (by simp only [Model.Adaptive.reach, hpar, hp, hkm, hgone, hj, if_false]; rfl) v
    · simp only [Option.map_some, hC, if_false] at hkm
      have htm : t.runs[there k.runs m]? = some (j, a) := by
        rw [hruns, there_map (·.1) (·.2) s.runs m, hruns']
        exact Lists.getElem?_filter _ s.runs m (j, a) hm (by simp [hC])
      exact pass (y' := .deliver (there k.runs m) r) (by simp only [Model.Adaptive.reach, hpar, hp, hkm]; rfl) (fun _ => rfl)
        (by simp [mine, hkm]) (by simp [reason, why, whyWith, hpar', htm, hm, hC, out hC, Live.val_test])
  · rcases hp : s.description with _ | p
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp]; rfl) (by simp [mine, reason, why, whyWith, hpar, hp])
    by_cases hj : j ∈ B.bad
    · exact idle (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, if_true]; rfl)
        (by simp [mine, reason, why, whyWith, hgone, hj, Live.val_test])
    by_cases hC : j ∈ W.C
    · exact own (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, hC, if_true, if_false]; rfl)
        (by simp [mine, reason, why, whyWith, hpar, hgone, hC, show k.seed j = s.seed j from hr.seedIn j hC])
    · exact pass (y' := .recover j r) (by simp only [Model.Adaptive.reach, hpar, hp, hgone, hj, hC, if_false]; rfl) (fun _ => rfl)
        (by simp [mine, hC, Live.val_test])
        (by simp [reason, why, whyWith, hpar', hj, hC, Live.val_test, show t.seed j = s.seed j from hr.seedOut j hC])
  · by_cases hj : j ∈ B.bad
    · exact idle (by simp only [Model.Adaptive.reach, hgone, hj, if_true]; rfl) (by simp [mine, reason, why, whyWith, hgone, hj, Live.val_test])
    by_cases hC : j ∈ W.C
    · exact own (by simp only [Model.Adaptive.reach, hgone, hj, hC, if_true, if_false]; rfl)
        (by simp [mine, reason, why, whyWith, hgone, hC, Live.val_test])
    · exact pass (y' := .ack j gid) (by simp only [Model.Adaptive.reach, hgone, hj, hC, if_false]; rfl) (fun _ => rfl)
        (by simp [mine, hC, Live.val_test]) (by simp [reason, why, whyWith, hj, hC, Live.val_test])
  · have hprocs : k.procs = s.processes.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := hr.procs
    have hprocs' : t.processes = s.processes.filter (·.2.i ∉ W.C) := hr.procsOut
    have hkm : k.procs[m]? = s.processes[m]?.map fun v => (v.2.i, if v.2.i ∈ W.C then some v else none) := by
      rw [hprocs, List.getElem?_map]
    rcases hm : s.processes[m]? with _ | ⟨c, a⟩
    · exact idle (by simp only [Model.Adaptive.reach, hkm, hm, Option.map_none]; rfl) (by simp [mine, reason, why, whyWith, hkm, hm])
    rw [hm] at hkm
    by_cases hC : a.i ∈ W.C
    · simp only [Option.map_some, hC, if_true] at hkm
      have hk : k.kept m = s.kept m := hr.keptIn m fun v hv => by
        obtain rfl : (c, a) = v := Option.some.inj (hm.symm.trans hv)
        exact hC
      have v : Live.val g (mine (.move (.request m y)) k) = Live.val g (reason (.move (.request m y)) (s, B)) := by
        simp [mine, reason, why, whyWith, hgone, hkm, hm, hk]
      by_cases hj : a.i ∈ B.bad
      · exact idle (by simp only [Model.Adaptive.reach, hkm, hgone, hj, if_true]; rfl) v
      · exact own (by simp only [Model.Adaptive.reach, hkm, hgone, hj, if_false]; rfl) v
    · simp only [Option.map_some, hC, if_false] at hkm
      have htm : t.processes[there k.procs m]? = some (c, a) := by
        rw [hprocs, there_procs, hprocs']
        exact Lists.getElem?_filter _ s.processes m (c, a) hm (by simp [hC])
      have hk : t.kept (there k.procs m) = s.kept m := hr.keptOut m (c, a) hm hC
      exact pass (y' := .request (there k.procs m) y) (by simp only [Model.Adaptive.reach, hkm]; rfl) (fun _ => rfl)
        (by simp [mine, hkm]) (by simp [reason, why, whyWith, htm, hm, hk, hC, out hC, Live.val_test])
  · exact idle rfl rfl
omit hg
theorem within_le_guess (st : Φ.Steady) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) :
    (judged Φ x fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak W.C s gid msg).chance A ≤
      Reasons.chance (reasons W) x Φ k least weak (guess tr x A) := by
  have : ∀ z, Countable (Φ.V z) := st.1
  rw [guess_on]
  refine on_le_until Φ.ν Adaptive.Out (fun _ s u => Adaptive.Rel s u) (fun G F F' h => ?_) (fun G y s b r hr => ?_)
    (lost Φ c k least weak) (fun G y s u F F' b r e z => ?_)
    (fun G f s u b r => last_at Φ G c k least weak f s u b r) A
  all_goals choose g hg using fun z => Sim.Drawless.pure G (st.2.2 z)
  · refine (first_at Φ tr x htr st.2.2 G F F' h).trans_eq (congrArg (avg · F') ?_)
    unfold Model.Adaptive.opening' opening' start
    rw [fixed_bind, fixed_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [fixed_map, ← fixed_heard x hg _ none, ← fixed_map, Adaptive.serve_map, map_map']
  · rcases y with o | y
    · exact stays Φ x G (.inl o) s b r hr
    · rw [fixed_host x hg] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact stays Φ x G (.inr y) s b r' hr'
  · rcases y with o | y
    · exact step_all Φ tr x htr G (.inl o) s u F F' b r e z
    · rw [fixed_host x hg, joint_said x htr hg y b r, avg_map, avg_map]
      exact step_all Φ tr x htr G (.inr y) s u _ _ b r (fun _ _ _ b' r' => e _ _ _ b' r') fun _ _ b' => z _ _ b'
end Rime.Reasons.Adaptive
