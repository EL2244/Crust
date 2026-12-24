import Rime.Counted.Proof.Forgery.Party
import Rime.Counted.Proof.Forgery.Tool
import Rime.Counted.Proof.Protocol.Opt
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Mark)
variable {x : Caps} {α β : Type}

abbrev Mid (x : Caps) := Keygen.Low x.T
def signs : (c : Sg x.G ⊕ Ora x.T ⊕ Cell x.G) → Mid x (Two (Signing x.G.W.identity (HonestParty x.G)) (Below x.T) c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none)) | .inr z => call z
theorem via_full (p : Full x.T α) : p.via (full x) = (p.via signs).via (low x) :=
  ((_root_.Cost.via_via signs (low x) p).trans (congrArg (Prog.via · p) (funext fun c => by cases c; exacts [rfl, Sim.bind_ret _]))).symm
theorem low_signs (p : Mid x α) : (Shell.low p).via signs = p := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask _ _ ih => exact congrArg _ (funext ih)
def working (c : Rime.Call x.T) (s : Kept x) : Mid x (c.Reply × Kept x) := (fun y => (y.1, note x c y.1 s.1, y.2)) <$> (work' c s.2).via signs
def serving (c : Rime.Call x.T) (s : Kept x) : Mid x (c.Reply × Kept x) := (fun y => (y.1, note x c y.1 s.1, y.2)) <$> (Shell.serve c s.2).via signs
def innerMid : (c : Rime.Call x.T ⊕ Empty) → Unit × Unit × Kept x → Mid x (Two Rime.Call.Reply Nothing c × Unit × Unit × Kept x)
  | .inl c, s => (fun y => (y.1, (), (), y.2)) <$> serving c s.2.2 | .inr e, _ => e.elim
theorem inner_mid : inner x = fun c s => (innerMid c s).via (low x) := funext₂ fun
  | .inl c, s => by rw [inner, via_full, innerMid, serving, map_map, via_map]
  | .inr e, _ => e.elim
theorem serving_eq {c : Rime.Call x.T} (h : ¬ c.isOra) (s : Kept x) : serving c s = if s.2.2.forged.isSome then pure (noCall x c, s) else
    (brought s.2.1 c).run.via base >>= fun l => (spot s.2 l).elim (working c s) fun f => pure (noCall x c, s.1, s.2.1, { s.2.2 with forged := f }) := by
  have r : ∀ t : Now x.T, ((fun y => (y.1, note x c y.1 s.1, y.2)) <$> ((·, t) <$> refused c).via signs : Mid x _) = pure (noCall x c, s.1, t) := fun t => by
    cases c <;> first | exact absurd rfl h | rfl
  rw [serving, Shell.serve]
  by_cases e : s.2.2.forged.isSome
  · rw [if_pos (.inr e), if_pos e]; exact r _
  rw [if_neg (by simp [h, e]), if_neg e]
  refine (congrArg _ ((_root_.Cost.via_bind _ _ _).trans (congrArg (Prog.bind · _) (low_signs _)))).trans ((bind_bind _ _ _).trans (congrArg _ (funext fun l => ?_)))
  cases spot s.2 l
  exacts [rfl, r _]
theorem answer_eq {c : Rime.Call x.T} (h : ¬ c.isOra) (s) : answer₁ c s = (Rime.answer c s).via (priv (partyOf s c)) := by rw [answer₁, if_neg h]
variable (s : Kept x)
theorem working_name (p) : working (.name p) s = pure ((), s.1, if s.2.1.description = none ∧ p ∉ s.2.1.away ∧ Injective p.keys ∧
    ∀ i, Honest i → s.2.1.vk i = some (p.keys i) then { s.2.1 with description := p } else s.2.1, s.2.2) := by
  change _ <$> Prog.via _ (_ <$> _) = _
  rw [via_map, low_signs, map_map, answer_eq (by exact Bool.false_ne_true), Rime.answer]
  exact congrArg Prog.ret (by simp only [note]; congr)
theorem working_start (i) : ∃ g : Option (Message x.G × Run x.G) → List (Past x.G), working (.start i) s = s.2.1.description.elim (pure (none, s)) fun p =>
    if Honest i ∧ s.2.1.runs.length < x.W.qRun ∧ (i = x.W.h → s.2.1.runs.countP (·.1 = i) < x.W.qG) then
      (fun r => (r.map (·.1), s.1, { s.2.1 with runs := s.2.1.runs ++ [(i, r.map (·.2))] }, { s.2.2 with past := g r })) <$>
        (start p (s.2.1.seed i) i).run.via (priv i) else pure (none, s) := by
  refine ⟨fun r => match r with | some (_, .one a b e) => s.2.2.past ++ [⟨i, a, b, e, []⟩] | _ => s.2.2.past, ?_⟩
  obtain ⟨r₀, ⟨_, _, p, _, insts, _⟩, _⟩ := s
  rw [working, work', via_map, low_signs, map_map, answer_eq (by exact Bool.false_ne_true), Rime.answer]
  cases p with
  | none => exact congrArg Prog.ret (by simp [note])
  | some p =>
    simp only [Option.elim]
    split_ifs
    · refine (congrArg _ (via_map _ _ _)).trans ((map_map _ _ _).trans (congrArg₂ _ (funext fun r => ?_) rfl))
      rcases r with _ | ⟨_, _ | _ | _ | _⟩ <;> simp [note]
    · exact congrArg Prog.ret (by simp [note])
theorem working_recover (i r) : working (.recover i r) s = s.2.1.description.elim (pure ((false, []), s)) fun p => if Honest i then
    (recover p (s.2.1.seed i) i r).run.via (priv i) >>= fun o => (fun b => ((o.isSome, b.getD []),
      if o.isSome ∧ Whole.Half r.publicValues.rho then s.1.or (some r) else s.1, { s.2.1 with signers := s.2.1.signers ++ o.toList }, s.2.2)) <$>
      o.elim ((unboxed p (s.2.1.seed i) i r).run.via (priv i)) fun _ => pure none else pure ((false, []), s) := by
  change _ <$> Prog.via _ (_ <$> _) = _
  obtain ⟨r₀, ⟨_, _, p, _⟩, _⟩ := s
  rw [via_map, low_signs, map_map, answer_eq (by exact Bool.false_ne_true), Rime.answer]
  cases p with
  | none => exact congrArg Prog.ret (by simp [note])
  | some p =>
    simp only [Option.elim]
    split_ifs
    · refine (congrArg _ (_root_.Cost.via_bind _ _ _)).trans ((bind_bind _ _ _).trans (congrArg _ (funext fun o => ?_)))
      cases o
      exacts [(congrArg (Prog.bind · _) (via_map _ _ _)).trans (map_map _ _ _), rfl]
    · exact congrArg Prog.ret (by simp [note])
theorem working_request (n l y) : working (.request n l y) s = s.2.1.signers[n]?.elim (pure (none, s)) fun a =>
    (fun r => (r.1, s.1, { s.2.1 with links := update s.2.1.links (n, l) r.2.1, log := r.2.2.map (a.1.gid, a.2.i, ·) ++ s.2.1.log }, s.2.2)) <$>
      ((Masked.step a.1 a.2.toShare (Rime.room s.2.1.log a.1.gid) y (s.2.1.links (n, l))).via (a.2.answer (T := x.T))).via base := by
  change _ <$> Prog.via _ (_ <$> _) = _
  rw [via_map, low_signs, map_map, answer_eq (by exact Bool.false_ne_true), Rime.answer]
  cases s.2.1.signers[n]? with
  | none => rfl
  | some a =>
    refine (congrArg _ (via_map _ _ _)).trans ((map_map _ _ _).trans (congrArg _ ?_))
    exact (_root_.Cost.via_via _ _ _).trans ((congrArg (Prog.via · _) (funext fun c => by cases c <;> rfl)).trans (_root_.Cost.via_via _ _ _).symm)
abbrev markOf (c : String) (d : Dig) (rnd : Key) : Mark Bytes := (((context c, d.bytes), rnd), none)
def given : Option (Job x.G.W.identity β) → Option β | none => none | some (.done b) => some b | some (.sign c d rnd k) => some (k (markOf c d rnd))
def signedBy (i : Party x.G) : Option (Job x.G.W.identity β) → List (Party x.G × Signed) | some (.sign c d _ _) => [(i, context c, d.bytes)] | _ => []
theorem job_signs {vk : Option (B 2592)} {i : Party x.G} (h : Honest i) (k : vk.isSome) (j : Option (Job x.G.W.identity β)) :
    (Job.run (T := x.T) vk i j).via signs = pure (given j, signedBy i j) := by
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 k
  rcases j with _ | _ | ⟨c, d, rnd, k⟩
  exacts [rfl, rfl, by rw [Job.run, dif_pos h]; exact congrArg (fun o => Prog.ret (Option.map k o, _)) (Option.filter_some_pos (by simp))]
theorem working_ack {i d rnd} (k : Honest i → (s.2.1.vk i).isSome) : working (.away i (.ack d rnd)) s = if Honest i then
    pure (some (markOf "ack" d rnd), s.1, s.2.1, { s.2.2 with signed := (i, context "ack", d.bytes) :: s.2.2.signed }) else pure (none, s) := by
  rw [working, work']
  by_cases h : Honest i
  · rw [if_pos ⟨h, fun _ _ => nofun⟩, if_pos h]
    exact congrArg _ ((_root_.Cost.via_bind _ _ _).trans (congrArg (Prog.bind · _) (job_signs h (k h) _)))
  · rw [if_neg (fun e => h e.1), if_neg h]; rfl
abbrev Planned (x : Caps) := Option (Job x.G.W.identity (Message x.G × Option (Run x.G)) × Dig)
theorem working_step {m r} (k : ∀ i a, s.2.1.runs[m]? = some (i, a) → Honest i ∧ (s.2.1.vk i).isSome) :
    ∃ g : Planned x → List (Past x.G), working (.step m r) s = s.2.1.description.elim (pure (none, s)) fun p =>
    s.2.1.runs[m]?.elim (pure (none, s)) fun z => z.2.elim (pure (none, s)) fun a => (plan p z.1 a r).run.via (priv z.1) >>= fun j =>
      (fun y => (y, s.1, { s.2.1 with runs := s.2.1.runs.set m (z.1, (given (j.map (·.1))).bind (·.2)) },
        { s.2.2 with signed := signedBy z.1 (j.map (·.1)) ++ s.2.2.signed, past := g j })) <$>
      (given (j.map (·.1))).elim ((a.spill z.1 r).run.via (priv z.1)) fun y => pure (some y.1) := by
  obtain ⟨r₀, ⟨_, _, p, _, insts, _⟩, gh⟩ := s
  rw [working, work']
  cases p with
  | none => exact ⟨fun _ => [], rfl⟩
  | some p =>
    dsimp only at k ⊢
    rcases e : insts[m]? with _ | ⟨i, _ | a⟩
    · exact ⟨fun _ => [], rfl⟩
    · exact ⟨fun _ => [], rfl⟩
    refine ⟨fun j => (given (j.map (·.1))).elim gh.past fun y => gh.past.modify m fun q =>
      { q with steps := q.steps ++ [(a, r, y.1, (j.map (·.2)).getD 0)] }, (congrArg _ ((_root_.Cost.via_bind _ _ _).trans (congrArg (Prog.bind · _) (low_signs _)))).trans ((bind_bind _ _ _).trans
      (congrArg _ (funext fun j => ?_)))⟩
    refine (congrArg (Prog.bind · _) ((_root_.Cost.via_bind _ _ _).trans (congrArg (Prog.bind · _) (job_signs (k i _ e).1 (k i _ e).2 _)))).trans ?_
    refine (congrArg (Prog.bind · _) (_root_.Cost.via_bind _ _ _)).trans ((bind_bind _ _ _).trans (congrArg (Prog.bind · _) ?_))
    cases given (j.map (·.1))
    exacts [low_signs _, rfl]
theorem via_safe (i : Party x.G) : ∀ {p : X x.T α} {n}, Law.Plain safe p n → p.via (party true i) = p.via (priv i)
  | .ret _, _, _ => rfl
  | .ask z k, _, h => by
    have : party true i z = priv i z := by
      rcases z with z | _ | _ | _
      cases z
      all_goals first | rfl | cases h.1
    exact (congrArg (Prog.bind · _) this).trans (congrArg _ (funext fun r => via_safe i (h.2.2 r)))
theorem step_given (p : Description x.G) (i a r) :
    (fun j : Planned x => given (j.map (·.1))) <$> (plan p i a r).run.via (priv i) = (a.step p 0 i r).run.via (party true i) := by
  rw [step_plan, ← via_safe i (pl_plan p i a r)]
  refine Eq.symm ((_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun j => ?_)))
  rcases j with _ | ⟨_ | ⟨c, d, rnd, k⟩, _⟩
  · rfl
  · rfl
  · change Prog.via _ (OptionT.run (k <$> identitySign 0 c d rnd)) = _
    rw [Protocol.hostSign_eq]; rfl
def markIn (i : Party x.G) : Option (Message x.G × Option (Run x.G)) → List (Party x.G × Signed)
  | some (.two (_, s), _) | some (.certification _ _ (_, s), _) => [(i, s.1.1)] | _ => []
theorem leaves_opt {P : Option β → Prop} {p : Y x.T α} {k : α → Y x.T β} (h : P none) (h' : ∀ a, Leaves P (k a).run) : Leaves P (p >>= k).run :=
  leaves_bind (leaves_all (fun | none => h | some a => h' a) _)
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (g : (z : Q) → Prog Q' R' (R z)) :
    ∀ {p : Prog Q R α}, Leaves P p → Leaves P (p.via g)
  | .ret _, h => h | .draw _ _, h => fun b => leaves_via g (h b) | .ask _ _, h => leaves_bind (leaves_all (fun r => leaves_via g (h r)) _)
theorem plan_marks (p : Description x.G) (i a r) :
    Leaves (fun j : Planned x => signedBy i (j.map (·.1)) = markIn i (given (j.map (·.1)))) (plan (T := x.T) p i a r).run := by
  have k : ∀ {q : Y x.T (Message x.G × Option (Run x.G))}, Leaves (fun o => [] = markIn i o) q.run →
      Leaves (fun j : Planned x => signedBy i (j.map (·.1)) = markIn i (given (j.map (·.1)))) ((fun y => (Job.done y, (0 : Dig))) <$> q).run :=
    fun h => leaves_bind (h.mono fun | none, _ => rfl | some _, e => e)
  cases a <;> cases r <;> first | exact rfl | skip
  · rw [plan]; repeat' first | exact rfl | refine leaves_opt rfl fun _ => ?_
  · refine k ?_; rw [Run.step]; repeat' first | exact rfl | refine leaves_opt rfl fun _ => ?_ | split
  · refine k ?_; rw [Run.step]; repeat' first | exact rfl | refine leaves_opt rfl fun _ => ?_ | split
  · rw [plan]; repeat' first | exact rfl | refine leaves_opt rfl fun _ => ?_
end Rime.Counted.Forgery
