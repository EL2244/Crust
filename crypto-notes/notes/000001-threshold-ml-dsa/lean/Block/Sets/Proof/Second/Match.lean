import Block.Proof.Second.Match
import Block.Sets.Statement
import Block.Sets.Proof.Second.Logs
import Common.Hops.Proof.LawVal
/-! # From the middle game to the core -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {α : Type}

/-- The log of the reduction's game, as a log of the middle game. -/
def down (g : Table) (w : Log (shadow Q)) : Log (middle g Q) :=
  ⟨w.pub, w.events.map fun | .step i n x o l => .step i n x o l | .corrupt i => .corrupt i⟩
theorem down_started {w : Log (shadow Q)} : (down g w).Started = w.Started := by
  funext i n c
  refine propext ⟨fun ⟨o, l, h⟩ => ?_, fun ⟨o, l, h⟩ => ⟨o, l, List.mem_map.2 ⟨_, h, rfl⟩⟩⟩
  obtain ⟨e, h, q⟩ := List.mem_map.1 h
  cases e <;> cases q; exact ⟨o, l, h⟩
theorem down_corrupt {w : Log (shadow Q)} : (down g w).Corrupt = w.Corrupt := by
  funext i
  refine propext ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
  obtain ⟨e, h, q⟩ := List.mem_map.1 h
  cases e <;> cases q; exact h
abbrev Both (Q : Caps) := Config (shadow Q) × Public × Secrets
def Both.joint (z : Both Q) : Joint := .of z.1.shared z.2
def Both.mid (g : Table) (z : Both Q) : Config (middle g Q) := ⟨down g z.1.log, z.1.state, z.joint.mid⟩
structure Fine (g : Table) (bad : ℕ → Prop) (z : Both Q) : Prop where
  log : Logged g Q bad (down g z.1.log) z.joint
  inv : z.joint.Inv g bad Q (said (down g z.1.log))
  sound : ∀ i, ¬ bad i → Sound g bad z.joint (said (down g z.1.log)) i (z.1.state i) ((down g z.1.log).Started i)
/-- The two games agree, and the facts hold after. -/
def Match (g : Table) (bad : ℕ → Prop) (p : PMF ((α × Config (shadow Q)) × Public × Secrets)) (p' : PMF (α × Config (middle g Q))) : Prop :=
  p.map (fun r => (r.1.1, Both.mid g (r.1.2, r.2))) = p' ∧ ∀ r ∈ p.support, Fine g bad (r.1.2, r.2)
theorem Match.pure {a : α} {z : Both Q} (F : Fine g bad z) {p p'} (e : p = .pure ((a, z.1), z.2)) (e' : p' = .pure (a, z.mid g)) :
    Match g bad p p' := by
  subst e e'; exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact F⟩
/-- From a run on the resources to a move of the game. -/
theorem Match.of {β : Type} {z : Both Q} {q : Cored (β × (shadow Q).Shared)} {q' : Prog Oracle Oracle.Answer (β × (middle g Q).Shared)}
    {P : β → Joint → Prop} (a : Agree (onCore g Q z.joint q) (fixed g q') P) (f : β → α) (w : β → Log (shadow Q)) (st : β → ℕ → Machine)
    (h : ∀ b J', P b J' → Fine g bad (⟨w b, st b, J'.sh⟩, J'.p, J'.u)) :
    Match g bad (srv g Q ((fun r => (f r.1, ⟨w r.1, st r.1, r.2⟩)) <$> q) z.2)
      (fixed g ((fun r => (f r.1, ⟨down g (w r.1), st r.1, r.2⟩)) <$> q')) := by
  rw [srv_map, fix_map, ← a.1]
  refine ⟨by simp only [onCore, PMF.map_comp]; rfl, fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h _ _ (a.2 (x.1.1, .of x.1.2 x.2) ((PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩))

theorem match_ideal (hQ : Q.names = 1) {z : Both Q} (F : Fine g bad z) (c y) :
    Match g bad (srv g Q ((capped (shadow Q) Q).answer (.ideal c (.inl y)) z.1) z.2) (fixed g ((model g Q).answer (.ideal c (.inl y)) (z.mid g))) := by
  have e : z.1.log.Corrupt = bad := down_corrupt.symm.trans F.log.corrupt
  have e' : (z.mid g).log.Corrupt = bad := F.log.corrupt
  show Match g bad (srv g Q (if ∀ i ∈ c, z.1.log.Corrupt i then _ <$> (shadow Q).ideal z.1.log.Corrupt c (.inl y) z.1.shared else _) _)
    (fixed g (if ∀ i ∈ c, (z.mid g).log.Corrupt i then _ <$> (middle g Q).ideal (z.mid g).log.Corrupt c (.inl y) (z.mid g).shared else _))
  rw [e, e']
  by_cases h : ∀ i ∈ c, bad i
  swap; · rw [if_neg h, if_neg h]; exact .pure F rfl rfl
  rw [if_pos h, if_pos h]
  have legal : Legal g bad (said (down g z.1.log)) z.joint c y := by
    rcases y with (_ | _ | _ | _) | _ | _
    exacts [trivial, .inl h, .inl h, trivial, fun i hi => .inl (h i hi), trivial]
  refine Match.of (agree hQ F.inv c y legal) some (fun _ => z.1.log) (fun _ => z.1.state) fun b J' q =>
    ⟨F.log.grows q.2.1, q.1, fun i hon => (F.sound i hon).mono q.2.1 (.refl _) (fun _ _ => id) ?_⟩
  rintro _ _ _ _ ⟨t, S, v⟩
  exact ⟨t, S, by rw [← q.2.1.sent _ _ fun w => hon (h i w)]; exact v⟩

def tailShadow (Q : Caps) : Shown → Prog (Core.Call ⊕ (shadow Q).Ask) (Two Core.Call.Reply (shadow Q).Ans) Shown
  | ((some (sid, sd, l), notes), m) => .ask (.inr (.inr sid)) fun d => .ret ((some (sid, sd, l + d), notes), m)
  | ((none, notes), m) => pure ((none, notes), m)
def tailMiddle (g : Table) (Q : Caps) : Shown → Prog (Oracle ⊕ (middle g Q).Ask) (Two Oracle.Answer (middle g Q).Ans) Shown
  | ((some (sid, sd, l), notes), m) => .ask (.inr (.inr (sid, sd))) fun d => .ret ((some (sid, sd, l + d), notes), m)
  | ((none, notes), m) => pure ((none, notes), m)
theorem step_shadow (i n x m) : (shadow Q).step i n x () m = inShadow Q (Sets.step i n m x) >>= tailShadow Q :=
  congrArg (inShadow Q (Sets.step i n m x) >>= ·) (funext fun ⟨⟨o, _⟩, _⟩ => by rcases o with _ | ⟨_, _, _⟩ <;> rfl)
theorem step_middle (i n x m) : (middle g Q).step i n x () m = inMiddle g Q (Sets.step i n m x) >>= tailMiddle g Q :=
  congrArg (inMiddle g Q (Sets.step i n m x) >>= ·) (funext fun ⟨⟨o, _⟩, _⟩ => by rcases o with _ | ⟨_, _, _⟩ <;> rfl)
theorem Match.coin {k : Unit → Cored _} {k' : Unit → Prog Oracle Oracle.Answer _} {σ} (h : Match (α := α) (Q := Q) g bad (srv g Q (k ()) σ) (fixed g (k' ()))) :
    Match g bad (srv g Q (sample (.pure ()) >>= k) σ) (fixed g (sample (.pure ()) >>= k')) := by
  rwa [srv_bind, srv_sample, PMF.pure_map, PMF.pure_bind, fix_bind, fix_sample, PMF.pure_bind]
theorem match_step (hQ : Q.names = 1) {z : Both Q} (F : Fine g bad z) (i n x) :
    Match g bad (srv g Q ((capped (shadow Q) Q).answer (.step i n x) z.1) z.2) (fixed g ((model g Q).answer (.step i n x) (z.mid g))) := by
  have e : z.1.log.Corrupt = bad := down_corrupt.symm.trans F.log.corrupt
  have e' : (z.mid g).log.Corrupt = bad := F.log.corrupt
  have e'' : (z.mid g).log.Started = z.1.log.Started := down_started
  simp only [Model.answer, model, capped, e, e', e'']
  split_ifs with h
  swap; · exact .pure F rfl rfl
  obtain ⟨hon, cap, new⟩ := h
  let w := down g z.1.log; let m := z.1.state i; let s := soon w i m x
  let cmd (n' : ℕ) (c : Command τ) := w.Started i n' c ∨ (i = i ∧ n' = n ∧ x = .inl c)
  have tried {s : Said} (h : ∀ j c, s.started j c → x = .inl c ∨ ∃ j n, w.Started j n c) : s.tried.encard ≤ Q.attempts :=
    tried_le h (by rw [show w.Started = _ from down_started]; exact cap)
  have inv := F.inv.later (le_soon (i := i) (x := x) m) (tried fun j c q => q.elim (fun ⟨k, q, _⟩ => .inr ⟨j, k, q⟩) fun q => .inl q.2.1)
  have sound : Sound g bad z.joint s i m cmd := (F.sound i hon).mono (.refl none) (le_soon m) (fun _ _ => .inl) fun _ _ _ _ => id
  have one := Safe.agree hQ (Sets.step i n m x) inv (sound.step inv x fun c q => ⟨.inr ⟨rfl, rfl, q⟩, fun t => .inr ⟨rfl, q, t⟩⟩)
  have two : Agree (onCore g Q z.joint (((shadow Q).step i n x () m).serve ((shadow Q).link bad i) z.joint.sh))
      (fixed g (((middle g Q).step i n x () m).serve ((middle g Q).link bad i) z.joint.mid))
      fun r J' => J'.Inv g bad Q s ∧ z.joint.Grows g bad (some i) J' ∧ ∃ o, Done g bad s i n cmd (Takes m x) ((o, r.1.2), r.2) J' := by
    rw [step_shadow, step_middle, serve_seq, serve_seq, onCore_bind, fix_bind]
    refine one.bind (k := fun r J' => onCore g Q J' (Prog.serve ((shadow Q).link bad i) (tailShadow Q r) J'.sh))
      (k' := fun r σ => fixed g (Prog.serve ((middle g Q).link bad i) (tailMiddle g Q r) σ)) ?_
    rintro ⟨⟨_ | ⟨sid, sd, l⟩, notes⟩, m'⟩ J' ⟨a, b, d⟩
    · exact .pure (PMF.pure_map ..) rfl ⟨a, b, _, d⟩
    · refine .pure (a := ((some (sid, sd, l + J'.n.lack bad J'.b sid i), notes), m')) (J' := J') (PMF.pure_map ..) ?_ ⟨a, b, _, d⟩
      rw [a.lack (d.lists _ _ _ rfl)]; rfl
  have fin := Match.of (bad := bad) two (fun r => some r.1) (fun r => z.1.log.add (.step i n x r.1.1 r.1.2)) 
    (fun r => @update _ _ (fun a b => propDecidable (a = b)) z.1.state i r.2) ?_
  · rw [map_eq_pure_bind, map_eq_pure_bind] at fin
    exact Match.coin fin
  rintro ⟨⟨o, notes⟩, m'⟩ J' ⟨a, b, o', d⟩
  let w' := w.add (.step i n x o notes)
  have ec : cmd = w'.Started i := funext fun _ => funext fun _ => propext started_add.symm
  rw [ec] at d
  have ext := extends_add (w := w) (i := i) (notes := notes) (n := n) (o := o) F.log.corrupt (m := m) d.release.2
  refine ⟨(F.log.grows b).add (by rw [show (down g z.1.log).Started = _ from down_started]; exact new) (fun r q t => ?_) d,
    a.later ext.le (tried fun j c ⟨k, q, _⟩ => (started_add.1 (show w'.Started j k c from q)).symm.imp (·.2.2) fun q => ⟨j, k, q⟩), fun j hj => ?_⟩
  · subst q
    obtain ⟨h, S, msg, aux⟩ := r
    cases aux <;> first | exact t.elim | skip
    obtain ⟨⟨bb, ld, -, rfl⟩, -⟩ := t
    obtain ⟨S', k, q, mem, -⟩ := sound.loaded _ _ ld
    rw [q]; exact mem
  · by_cases c : j = i
    · subst c; simp only [update_self]; exact d.sound _ ext
    · show Sound g bad J' (said w') j (@update _ _ (fun a b => propDecidable (a = b)) z.1.state i m' j) (w'.Started j)
      rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c]
      refine (F.sound j hj).mono b ⟨fun k y q => ext.le.1 k y (.inl q), ext.le.2⟩ (fun a c q => show w'.Started j a c from started_add.2 (.inl q)) ?_
      rintro _ _ _ _ ⟨t, S, v⟩
      exact ⟨t, S, by rw [← b.sent _ _ fun w => c (Option.some.inj w).symm]; exact v⟩

theorem match_move (hQ : Q.names = 1) {z : Both Q} (F : Fine g bad z) (x : Move (scheme Q)) :
    Match g bad (srv g Q ((toShadow Q x).serve (capped (shadow Q) Q).answer z.1) z.2) (fixed g ((toMiddle g Q x).serve (model g Q).answer (z.mid g))) := by
  cases x with
  | oracle y => exact .pure F rfl rfl
  | step i n x => simp only [toShadow, toMiddle]; erw [serve_call, serve_call]; exact match_step hQ F i n x
  | ideal c y => simp only [toShadow, toMiddle]; erw [serve_call, serve_call]; exact match_ideal hQ F c y
  | corrupt i =>
    simp only [toShadow, toMiddle]; erw [serve_call, serve_call]
    exact .pure (a := none) F (congrArg (fun r => PMF.pure (r, z.2)) (if_neg fun h => h.1)) (congrArg PMF.pure (if_neg fun h => h.1))
theorem match_run (hQ : Q.names = 1) (p : Prog (Move (scheme Q)) Move.Reply α) : ∀ {z : Both Q}, Fine g bad z →
    Match g bad (srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer z.1) z.2)
      (fixed g ((p.via (toMiddle g Q)).serve (model g Q).answer (z.mid g))) := by
  simp only [serve_via]
  induction p with
  | ret a => exact fun F => .pure F rfl rfl
  | draw d k ih =>
    intro z F
    refine ⟨(PMF.map_bind d _ _).trans (congrArg d.bind (funext fun b => (ih b F).1)), fun r hr => ?_⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b F).2 r hr
  | ask x k ih =>
    intro z F
    obtain ⟨a, b⟩ := match_move hQ F x
    show Match g bad (srv g Q (_ >>= _) _) (fixed g (_ >>= _))
    rw [srv_bind, fix_bind, ← a]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [PMF.bind_map, PMF.map_bind]
      refine PMF.ext fun y => tsum_congr fun r => ?_
      by_cases c : srv g Q ((toShadow Q x).serve (capped (shadow Q) Q).answer z.1) z.2 r = 0
      · simp only [c, zero_mul]
      · exact congrArg (fun v : PMF _ => _ * v y) (ih r.1.1 (b r c)).1
    · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih y.1.1 (b y hy)).2 r hr
end Block.Sets.Middle.OnCore
