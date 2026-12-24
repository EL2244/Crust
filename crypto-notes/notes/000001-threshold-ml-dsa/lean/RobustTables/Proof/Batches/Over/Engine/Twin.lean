import RobustTables.Proof.Batches.Over.Engine.Frame

/-! # Each quiet call of the functionality gets the same answer from the copy -/
noncomputable section
namespace RobustTables.Batch.Over.Engine
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (coupled_maps)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : Rules F C C'} {c : Guess F}
  {f : (F.setting C C').Func} {rid : F.Dg} {B : (F.setting C C').Record}

/-! ## Roles -/
theorem role_cases (o : Request F) (L : F.Layout C C') (y : F.Spot) : (o.program L).role y = .idle ∨ (∃ S φ, (o.program L).role y = .kept S φ) ∨
    ∃ S φ how, (o.program L).role y = .opened S φ how := by
  by_cases h : o.Has y.item
  · cases y <;> first | exact .inl rfl | exact .inr (.inl ⟨_, _, if_pos h⟩) | exact .inr (.inr ⟨_, _, _, if_pos h⟩)
  · cases y <;> first | exact .inl rfl | exact .inl (if_neg h)
/-- An entry shows nothing, and notes the public values alone. -/
theorem enter_eq {o : Request F} {L} (q : B.req.prog = o.program L) (t x i r e y a u) :
    B.enter t x i r e y a u = (0, { B with given := put B.given i r (some e) }) := by
  unfold Record.enter
  rw [q]
  refine Prod.ext (funext fun z => ?_) ?_
  · rcases role_cases o L z with h | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> simp only [h] <;> split_ifs <;> rfl
  · dsimp only
    congr 1 <;> funext z <;> rcases role_cases o L z with h | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> simp only [h] <;> split_ifs <;> rfl

/-! ## What shows -/
theorem pub_before {G : Setting} (P : G.Program) (r e) : P.pub (P.before r e) = P.before r (P.pub e) := funext fun y => by
  simp only [Program.pub, Program.before]; split <;> simp
variable (vs : ValuesShown) (ok : F.Ok) (S : Sound X f)
include vs ok S in
theorem values (e : f.records rid = some B) (t x) : let P := B.req.prog
    (∀ y how, P.Opens y how → P.round y ≤ B.stage + 1 → P.truth (B.hand t) (B.privs x) (B.run t x) y = shown t 0 y) ∧ (∀ y, ¬ P.Loose y) ∧
    (∀ y, P.pub (B.run t x) y = if P.round y ≤ B.stage ∧ ∃ how, P.Opens y how then shown t 0 y else 0) ∧ ∀ y how, P.Opens y how → Shows y := by
  obtain ⟨-, -, _, o, -, -, q⟩ := S.request rid B e
  obtain ⟨a, b, d, u⟩ := vs p F C C' (X.layout o) o (B.hand t) (B.privs x) B.named B.stage ok
  unfold Record.run
  rw [q]; exact ⟨a, b, d, fun y how h => ((u y).1 ⟨how, h⟩).2⟩
include vs ok S in
theorem allows_iff (e : f.records rid = some B) {t t' : F.Streams} (h : ∀ y, Shows y → shown t 0 y = shown t' 0 y) (x v) :
    B.Allows t x v ↔ B.Allows t' x v := by
  have pr : B.req.prog.pub (B.run t x) = B.req.prog.pub (B.run t' x) := funext fun y => by
    rw [(values vs ok S e t x).2.2.1, (values vs ok S e t' x).2.2.1]
    split_ifs with u
    · obtain ⟨-, how, u⟩ := u
      exact h y ((values vs ok S e t x).2.2.2 y how u)
    · rfl
  obtain ⟨-, own, _, o, -, -, q⟩ := S.request rid B e
  have nl : ¬ B.req.prog.Linked := by rw [q]; exact not_nonempty_empty
  unfold Record.Allows
  simp only [pub_before _ _ (B.run t x), pub_before _ _ (B.run t' x), pr, own, nl, reduceCtorEq, false_imp_iff, implies_true, IsEmpty.forall_iff]

/-! ## The calls -/
variable {h st md} (T : Twin c f (alt f h st md)) (g : (z : (F.setting C C').Hash) → Setting.Hash.Ans _ z)
variable (X c f h st md) in
/-- The functionality and its copy answer the call alike, unless the guess fails. -/
def Alike (z : (F.setting C C').Adv) : Prop := Coupled (fun a b => Dead c a.2 ∨ (a.1 = b.1 ∧ After X c f a.2 b.2)) 1 0
  (fixed g (adversary matching z f)) (fixed g (adversary matching z (alt f h st md)))
theorem alike_pure {z : (F.setting C C').Adv} {a a' f₁ g₁} (e : adversary matching z f = pure (a, f₁))
    (e' : adversary matching z (alt f h st md) = pure (a', g₁)) (r : Dead c f₁ ∨ (a = a' ∧ After X c f f₁ g₁)) : Alike X c f h st md g z := by
  rw [Alike, e, e']; exact Coupled.pure r
theorem same {β : Type} {D A : Prop} (a : β) (r : D ∨ A) : D ∨ (a = a ∧ A) := r.imp_right (⟨rfl, ·⟩)
include S T
theorem still : Dead c f ∨ After X c f f (alt f h st md) := after S T (.refl f) T.stand T.made
theorem both_stand {i n s'} (v) (u : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) (hs : s' = .over ∨ ∃ r, s' = .going rid r) :
    Dead c { f with stand := put f.stand i n s', went := v } ∨ After X c f { f with stand := put f.stand i n s', went := v }
      (alt { f with stand := put f.stand i n s', went := v } h (put (G := F.setting C C') st i n s') md) :=
  after S T (move_stand v u hs) (stand_put T.stand (by rcases hs with rfl | ⟨_, rfl⟩ <;> rfl)) T.made
theorem alike_hash (z) : Alike X c f h st md g (.hash z) := Coupled.pure (same _ (still S T))
theorem alike_points : Alike X c f h st md g .points := alike_pure g rfl rfl (same _ (still S T))
theorem alike_go (i n) : Alike X c f h st md g (.go i n) := by
  refine alike_pure g rfl rfl (same () ?_)
  have s : StandRel (f.stand i n) (st i n) := T.stand i n
  dsimp only [alt]
  rcases e : f.stand i n with _ | rid | _ | _ | _ <;> rcases e' : st i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at s <;>
    first | exact still S T | cases s | skip
  dsimp only
  rcases a : f.records rid with _ | B
  · exact still S T
  dsimp only
  split_ifs
  exacts [both_stand S T _ (.inl e) (.inr ⟨1, rfl⟩), still S T]
theorem alike_name (rid v) : Alike X c f h st md g (.name rid v) := by
  refine alike_pure g rfl rfl (same () ?_)
  dsimp only [alt]
  rcases a : f.records rid with _ | B
  · exact still S T
  dsimp only
  split_ifs with u
  · have n : B.first = none := by
      obtain ⟨-, -, _, o, -, -, q⟩ := S.request rid B a
      by_contra v
      have := S.first rid B a v
      have w := u.2
      rw [q] at w; exact absurd w (not_lt.2 this)
    exact after S T (move_note a ⟨rfl, rfl, rfl, rfl, id, fun z v => (by cases n.symm.trans v), .inl⟩) T.stand T.made
  · exact still S T
theorem alike_spoil (rid) : Alike X c f h st md g (.spoil rid) := by
  refine alike_pure g rfl rfl ?_
  dsimp only [alt]
  rcases a : f.records rid with _ | B
  · exact same _ (still S T)
  dsimp only
  split_ifs with u
  · have M : Move f (f.note rid { B with spoiled := True }) :=
      move_note a ⟨rfl, rfl, rfl, rfl, id, fun z v => (by cases u.2.2.symm.trans v), .inl⟩
    refine (after S T M T.stand T.made).imp_right fun r => ⟨?_, r⟩
    obtain ⟨b, -, sp, -, e, -⟩ := r.2.1.link rid _ ((note_records ..).trans (if_pos rfl))
    have e' : f.hid rid = h rid := e (sp trivial)
    simp only [matching, Func.streams, Setting.pick, Frame.plus_eq, if_true, e']
  · exact same _ (still S T)
omit S in
theorem going {i n r} (e : f.stand i n = .going rid r ∨ st i n = .going rid r) : st i n = f.stand i n := by
  have s : StandRel (f.stand i n) (st i n) := T.stand i n
  rcases e with e | e <;> rw [e] at s ⊢
  · cases u : st i n <;> rw [u] at s <;> first | exact s.symm | exact s.elim
  · cases u : f.stand i n <;> rw [u] at s <;> first | exact s.symm | exact s.elim
omit S T in
theorem enter_stays {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n}
    (u : ∀ rid r y B x, f.stand i n = .going rid r → f.entry i n = some y → f.records rid = some B → B.priv i ≠ some x) (e o) :
    adversary M (.enter i n e o) f = pure (0, f) := by
  simp only [adversary]
  repeat' split
  all_goals first | rfl | exact (u _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›).elim
omit S T in
theorem enter_goes {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid r y} {B : G.Record} {x} (st : f.stand i n = .going rid r)
    (en : f.entry i n = some y) (a : f.records rid = some B) (b : B.priv i = some x) (e o) :
    adversary M (.enter i n e o) f = if i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 then
      (fun u => let z := B.enter (f.streams B.req.prog rid) x i r (B.extend i r e) (y (B.req.prog.early i (Program.held i (f.streams B.req.prog rid)))) o u
        (z.1, { f.note rid z.2 with stand := put f.stand i n (.going rid (r + 1)), entry := put f.entry i n none })) <$> sample (unif G.Replies)
    else pure (0, f) := by simp only [adversary, st, en, a, b]
theorem alike_enter (i n v o) : Alike X c f h st md g (.enter i n v o) := by
  by_cases u : ∀ rid r y B x, f.stand i n = .going rid r → f.entry i n = some y → f.records rid = some B → B.priv i ≠ some x
  · exact alike_pure g (enter_stays _ u ..) (enter_stays (f := alt f h st md) _ (fun rid r y B x e => u rid r y B x ((going T (.inr (show st i n = _ from e))).symm.trans e)) ..) (same _ (still S T))
  push Not at u
  obtain ⟨rid, r, y, B, x, e, en, a, b⟩ := u
  have e' : (alt f h st md).stand i n = .going rid r := (going T (.inl e)).trans e
  obtain ⟨-, -, _, od, -, -, q⟩ := S.request rid B a
  rw [Alike, enter_goes _ e en a b, enter_goes (f := alt f h st md) _ e' en a b]
  split_ifs
  · rw [fixed_map, fixed_map, fixed_sample]
    refine coupled_maps _ fun u _ => ?_
    dsimp only
    rw [enter_eq q, enter_eq q]
    exact same _ (after S T (move_enter e a _ _) (stand_put T.stand rfl) T.made)
  · exact Coupled.pure (same _ (still S T))
include vs ok in
theorem alike_show (rid places) : Alike X c f h st md g (.show rid places) := by
  refine alike_pure g rfl rfl ((still S T).imp_right fun r => ⟨funext fun y => ?_, r⟩)
  rcases a : f.records rid with _ | B
  · rw [show (alt f h st md).records rid = none from a]
  rw [show (alt f h st md).records rid = some B from a]
  dsimp only
  split_ifs with u
  · obtain ⟨w, nl, -, sh⟩ := values vs ok S a (f.streams B.req.prog rid) ()
    obtain ⟨how, op⟩ := u.2.2.2.1.resolve_left (nl y)
    obtain ⟨-, -, -, -, -, eq⟩ := T.link rid B a
    exact (w y how op u.2.2.1).trans ((eq y (sh y how op)).trans ((values vs ok S a _ ()).1 y how op u.2.2.1).symm)
  · rfl
omit S T in
theorem judge_still {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n}
    (h : f.stand i n = .idle ∨ f.stand i n = .over ∨ ∃ u, f.stand i n = .passed u) (v) : adversary M (.judge i n v) f = pure ((), f) := by
  rcases h with h | h | ⟨_, h⟩ <;> simp only [adversary, h]
omit S T in
theorem judge_goes {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid r} {B : G.Record} {x}
    (st : f.stand i n = .going rid r) (a : f.records rid = some B) (b : B.priv i = some x) (d v got y) :
    adversary M (.judge i n (some (d, v, got, y))) f = pure ((), if B.Allows (f.streams B.req.prog rid) x v ∧ (B.first.elim (f.made d = none) fun a => a.1 = d) then
      { f.note rid { B with first := some (d, (B.first.map (·.2)).getD y) } with
        stand := put f.stand i n (.passed (B.result (f.streams B.req.prog rid) x rid i d got ((B.first.map (·.2)).getD y)))
        made := update f.made d (some (B.outputs (f.streams B.req.prog rid) x rid)), holds := fun j g' => f.holds j g' ∨ (j = i ∧ g' = d) }
      else { f with stand := put f.stand i n .over }) := by simp only [adversary, st, a, b]
omit S T in
theorem judge_fails {G : Setting} [G.Chosen] (M : G.Program → G.Matching) {f : G.Func} {i n rid v}
    (h : f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r ∧ (v = none ∨ ∀ B, f.records rid = some B → B.priv i = none)) :
    adversary M (.judge i n v) f = pure ((), { f with stand := put f.stand i n .over }) := by
  rcases h with h | ⟨r, h, rfl | u⟩
  · simp only [adversary, h]
  · simp only [adversary, h]
  · rcases v with _ | ⟨d, v, got, y⟩ <;> simp only [adversary, h]
    rcases a : f.records rid with _ | B
    · rfl
    · simp only [u B a]
include vs ok in
theorem alike_judge (i n v) : Alike X c f h st md g (.judge i n v) := by
  have s : StandRel (f.stand i n) ((alt f h st md).stand i n) := T.stand i n
  rcases e : f.stand i n with _ | rid | ⟨rid, r⟩ | _ | _ <;> rcases e' : (alt f h st md).stand i n with _ | rid' | _ | _ | _ <;> rw [e, e'] at s <;>
    first
      | exact alike_pure g (judge_still _ (.inl e) v) (judge_still _ (.inl e') v) (same _ (still S T))
      | exact alike_pure g (judge_still _ (.inr (.inl e)) v) (judge_still _ (.inr (.inl e')) v) (same _ (still S T))
      | exact alike_pure g (judge_still _ (.inr (.inr ⟨_, e⟩)) v) (judge_still _ (.inr (.inr ⟨_, e'⟩)) v) (same _ (still S T))
      | cases s | skip
  · exact alike_pure g (judge_fails _ (.inl e)) (judge_fails _ (.inl e')) (same _ (both_stand S T f.went (.inl e) (.inl rfl)))
  have fail := both_stand S T f.went (.inr ⟨r, e⟩) (.inl rfl)
  rcases v with _ | ⟨d, v, got, y⟩
  · exact alike_pure g (judge_fails _ (.inr ⟨r, e, .inl rfl⟩)) (judge_fails _ (.inr ⟨r, e', .inl rfl⟩)) (same _ fail)
  by_cases u : ∀ B, f.records rid = some B → B.priv i = none
  · exact alike_pure g (judge_fails _ (.inr ⟨r, e, .inr u⟩)) (judge_fails _ (.inr ⟨r, e', .inr u⟩)) (same _ fail)
  push Not at u
  obtain ⟨B, a, b⟩ := u
  obtain ⟨x, b⟩ := Option.ne_none_iff_exists'.1 b
  have md' : (alt f h st md).made d = none ↔ f.made d = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, show (f.made d).isSome = _ from T.made d]
  obtain ⟨-, -, -, -, -, eq⟩ := T.link rid B a
  have iff : (B.Allows ((alt f h st md).streams B.req.prog rid) x v ∧ B.first.elim ((alt f h st md).made d = none) fun a => a.1 = d) ↔
      B.Allows (f.streams B.req.prog rid) x v ∧ B.first.elim (f.made d = none) fun a => a.1 = d := by rw [← allows_iff vs ok S a eq, md']
  by_cases u : B.Allows (f.streams B.req.prog rid) x v ∧ B.first.elim (f.made d = none) fun a => a.1 = d
  · obtain ⟨-, -, _, o, -, -, q⟩ := S.request rid B a
    have dp : F.depth ≤ B.stage := by have := u.1.2.1; rwa [q] at this
    refine alike_pure g ((judge_goes _ e a b ..).trans (congrArg (fun z => pure ((), z)) (if_pos u)))
      ((judge_goes (f := alt f h st md) _ e' a b ..).trans (congrArg (fun z => pure ((), z)) (if_pos (iff.2 u)))) (same _ ?_)
    refine after S T ⟨rfl, rfl, rfl, rfl, rfl, keep_note a ⟨rfl, rfl, rfl, rfl, id, fun z w => ⟨?_, rfl, rfl⟩, fun _ => .inr ⟨dp, u.1.1⟩⟩,
      turns_put rfl ⟨rid, .inr ⟨r, e⟩, .inr (.inr ⟨_, _, _, got, (note_records ..).trans (if_pos rfl), put_self .., rfl, rfl⟩)⟩⟩
      (stand_put T.stand trivial) fun d' => ?_
    · have := u.2
      rw [w] at this ⊢
      exact congrArg some (Prod.ext this.symm rfl)
    · simp only [update_apply]; split_ifs
      exacts [rfl, T.made d']
  · exact alike_pure g ((judge_goes _ e a b ..).trans (congrArg (fun z => pure ((), z)) (if_neg u)))
      ((judge_goes (f := alt f h st md) _ e' a b ..).trans (congrArg (fun z => pure ((), z)) (if_neg (mt iff.1 u)))) (same _ fail)

end RobustTables.Batch.Over.Engine
