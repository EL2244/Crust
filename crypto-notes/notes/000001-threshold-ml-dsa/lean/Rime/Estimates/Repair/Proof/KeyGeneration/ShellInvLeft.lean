import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufPlan
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvStep
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRel
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (g : (z : Ora T ⊕ Cell G) → Below T z)
def plainly (z : Ora T) : z.Ans := g (.inl z)
def logOf (l : List (Ora T ⊕ Cell G)) : Seen (Below T) := (l.filter watch).map fun z => ⟨z, g z⟩
theorem mem_logOf {l : List (Ora T ⊕ Cell G)} {z} (h : z ∈ l) (w : watch z) : ⟨z, g z⟩ ∈ logOf g l :=
  List.mem_map.2 ⟨z, List.mem_filter.2 ⟨h, w⟩, rfl⟩
theorem low_back (p : Low T α) : (low p).via signer = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem eval_plainly (p : X T α) : Hop.eval g (p.via base) = Hop.eval (plainly g) p := eval_via g base p
theorem eval_priv (i : Party G) (p : X T α) : Hop.eval g (p.via (priv i)) = Hop.eval (reads g i) p := eval_via g (priv i) p
theorem priv_still (i : Party G) (z : Ora T) : NoDraw (priv i z) := by unfold priv; split <;> exact noDraw_call _
theorem Pl.base {p : Y T α} {n} (h : Pl p n) : NoDraw (p.run.via Keygen.base) := noDraw_via (plain_noDraw h) fun _ => noDraw_call _
theorem Pl.priv {p : Y T α} {n} (h : Pl p n) (i : Party G) : NoDraw (p.run.via (Keygen.priv i)) := noDraw_via (plain_noDraw h) (priv_still i)
def jobOf (vk : Option G.W.identity.VK) (i : Party G) : Option (Job G.W.identity β) → Option β × List (Party G × Signed)
  | none => (none, [])
  | some (.done b) => (some b, [])
  | some (.sign c m rnd k) => if Honest i then
      let s := G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 (context c) m.bytes rnd
      ((s.filter fun s => ∃ v ∈ vk, G.W.identity.verify v (context c) m.bytes s).map k, s.toList.map fun _ => (i, context c, m.bytes))
    else (none, [])
theorem job_run (vk : Option G.W.identity.VK) (i : Party G) (j : Option (Job G.W.identity β)) :
    NoDraw ((Job.run (T := T) vk i j).via signer) ∧ Hop.eval g ((Job.run (T := T) vk i j).via signer) = jobOf g vk i j := by
  rcases j with _ | _ | _
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · simp only [Job.run, jobOf]; split_ifs
    · exact ⟨fun _ => trivial, rfl⟩
    · exact ⟨trivial, rfl⟩
def bare (x : Call T) (s : Now T) : Low T (x.Reply × Now T) := (serve x s).via signer
def hands (x : Call T) (s : Now T) : Low T (x.Reply × Now T) := (work' x s).via signer
def spotted (s : Now T) (x : Call T) : Option (Forged G) := spot s (Hop.eval (plainly g) (brought s.1 x).run)
def refusal (x : Call T) : Low T x.Reply := (refused x).via signer
theorem bare_eq {x : Call T} {s : Now T} (o : ¬ x.isOra) (f : s.2.forged = none) : bare x s = (brought s.1 x).run.via base >>= fun l =>
    (spot s l).elim (hands x s) fun f => (·, s.1, { s.2 with forged := f }) <$> refusal x := by
  unfold bare serve; rw [if_neg (by simp [o, f]), Hop.via_bind, low_back]
  congr 1; funext l; cases spot s l
  · rfl
  · exact Hop.via_map ..
theorem bare_stop {x : Call T} {s : Now T} (o : x.isOra ∨ s.2.forged.isSome) : bare x s = (·, s) <$> refusal x := by
  unfold bare serve; rw [if_pos o]; exact Hop.via_map ..
theorem left_eq {x : Call T} (o : ¬ x.isOra) (S : Kept T) :
    left x S = (fun r => (r.1.1, r.1.2, r.2)) <$> (bare x S.1).serve (logger watch) S.2 := if_neg o
theorem serve_bind' {σ Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (h : (z : Z) → σ → Prog Z' V' (V z × σ)) (p : Prog Z V α)
    (f : α → Prog Z V β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind ..
theorem noDraw_logged {p : Low T α} (h : NoDraw p) (l) : NoDraw (p.serve (logger watch) l) := noDraw_serve (r := logger watch) h (fun _ _ _ => trivial) l
def looked (S : Kept T) (x : Call T) : Seen (Below T) := logOf g (asked g ((brought S.1.1 x).run.via base)) ++ S.2
theorem left_hands {x : Call T} {S : Kept T} (o : ¬ x.isOra) (f : S.1.2.forged = none) (n : spotted g S.1 x = none) :
    fixed g (left x S) = fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (hands x S.1).serve (logger watch) (looked g S x)) := by
  rw [left_eq o, bare_eq o f, serve_bind', fixed_map, fixed_map, fixed_bind, fixed_eval g (noDraw_logged (pl_brought ..).base _),
    PMF.pure_bind, eval_logger, eval_plainly]
  rw [show spot S.1 _ = none from n]; rfl
theorem left_spot {x : Call T} {S : Kept T} (o : ¬ x.isOra) (f : S.1.2.forged = none) {y} (n : spotted g S.1 x = some y) :
    fixed g (left x S) = .pure (Hop.eval g (refusal x), (S.1.1, { S.1.2 with forged := y }), looked g S x) := by
  rw [left_eq o, bare_eq o f, serve_bind', fixed_map, fixed_bind, fixed_eval g (noDraw_logged (pl_brought ..).base _),
    PMF.pure_bind, eval_logger, eval_plainly]
  rw [show spot S.1 _ = some y from n]
  cases x <;> first | exact absurd rfl o | exact PMF.pure_map ..
theorem left_stop {x : Call T} {S : Kept T} (o : ¬ x.isOra) (f : S.1.2.forged.isSome) :
    fixed g (left x S) = .pure (Hop.eval g (refusal x), S) := by
  rw [left_eq o, bare_stop (.inr f), fixed_map]
  cases x <;> first | exact absurd rfl o | exact PMF.pure_map ..
theorem fixed_hands {x : Call T} {s : Now T} (n : NoDraw (hands x s)) (l) :
    fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (hands x s).serve (logger watch) l) =
    .pure ((Hop.eval g (hands x s)).1, (Hop.eval g (hands x s)).2, logOf g (asked g (hands x s)) ++ l) := by
  rw [fixed_map, fixed_eval g (noDraw_logged n _), PMF.pure_map, eval_logger]; rfl

theorem hands_name (p : Description G) (s : Now T) : hands (.name p) s = pure ((), (if s.1.description = none ∧ p ∉ s.1.away ∧ Injective p.keys ∧
    ∀ i, Honest i → s.1.vk i = some (p.keys i) then { s.1 with description := p } else s.1), s.2) := rfl
def stepped (s : Now T) (m : ℕ) (i : Party G) (a : Repair.Run G) (r : Reply G) (j : Option (Job G.W.identity (Message G × Option (Repair.Run G)) × Dig)) :
    Option (Message G) × Now T :=
  let o := jobOf g (s.1.vk i) i (j.map (·.1))
  (o.1.elim (Hop.eval (reads g i) (a.spill (T := T) i r).run) fun x => some x.1, { s.1 with runs := s.1.runs.set m (i, o.1.bind (·.2)) }, { s.2 with
    signed := o.2 ++ s.2.signed
    past := o.1.elim s.2.past fun x => s.2.past.modify m fun q => { q with steps := q.steps ++ [(a, r, x.1, (j.map (·.2)).getD 0)] } })
theorem hands_step {s : Now T} {m p i a} (hp : s.1.description = some p) (hm : s.1.runs[m]? = some (i, some a)) (r : Reply G) :
    NoDraw (hands (.step m r) s) ∧ Hop.eval g (hands (.step m r) s) = stepped g s m i a r (Hop.eval (reads g i) (plan p i a r).run) ∧
    asked g ((plan (T := T) p i a r).run.via (priv i)) ⊆ asked g (hands (.step m r) s) := by
  have sp (o : Option (Message G × Option (Repair.Run G))) : NoDraw ((o.elim (as i (a.spill (T := T) i r)) fun x => pure (some x.1)).via signer) ∧
      Hop.eval g ((o.elim (as i (a.spill (T := T) i r)) fun x => pure (some x.1)).via signer) =
      o.elim (Hop.eval (reads g i) (a.spill (T := T) i r).run) fun x => some x.1 := by
    cases o
    · simp only [Option.elim_none, as, low_back]; exact ⟨(pl_spill ..).priv i, eval_priv ..⟩
    · exact ⟨trivial, rfl⟩
  simp only [as] at sp
  simp only [hands, work', hp, hm, as, Hop.via_bind, low_back, Hop.via_pure]
  refine ⟨noDraw_bind ((pl_plan ..).priv i) fun _ => noDraw_bind (job_run g ..).1 fun _ => noDraw_bind (sp _).1 fun _ => trivial, ?_, ?_⟩
  · simp only [eval_bind, eval_priv, (job_run g ..).2, (sp _).2, eval_pure, stepped, hp]
  · rw [asked_bind]; exact List.subset_append_right ..
theorem hands_idle {s : Now T} {m} (h : ¬ ∃ p i a, s.1.description = some p ∧ s.1.runs[m]? = some (i, some a)) (r : Reply G) :
    hands (.step m r) s = pure (none, s) := by
  simp only [hands, work']; split
  · exact (h ⟨_, _, _, ‹_›, ‹_›⟩).elim
  · rfl
theorem hands_away {s : Now T} {i} {x : Away G} (h : Honest i ∧ ∀ p ∈ s.1.description, x.root ≠ some (.inl p)) :
    NoDraw (hands (.away i x) s) ∧ (let o := jobOf g (s.1.vk i) i (Hop.eval (reads g i) (planAway (s.1.vk i) x).run)
      Hop.eval g (hands (.away i x) s) = (o.1, { s.1 with away := (x.root.bind Sum.getLeft?).toList ++ s.1.away },
        { s.2 with signed := o.2 ++ s.2.signed })) ∧
    asked g ((planAway (T := T) (s.1.vk i) x).run.via (priv i)) ⊆ asked g (hands (.away i x) s) := by
  simp only [hands, work', if_pos h, as, Hop.via_bind, low_back, Hop.via_pure]
  refine ⟨noDraw_bind ((pl_away ..).priv i) fun _ => noDraw_bind (job_run g ..).1 fun _ => trivial, ?_, ?_⟩
  · simp only [eval_bind, eval_priv, (job_run g ..).2, eval_pure]
  · rw [asked_bind]; exact List.subset_append_right ..
theorem hands_home {s : Now T} {i} {x : Away G} (h : ¬ (Honest i ∧ ∀ p ∈ s.1.description, x.root ≠ some (.inl p))) :
    hands (.away i x) s = pure (none, s) := by simp only [hands, work', if_neg h, Hop.via_pure]
theorem hands_recover {s : Now T} {p i} (hp : s.1.description = some p) (h : Honest i) (r : RecoveryData G) : hands (.recover i r) s =
    (Repair.recover p (s.1.seed i) i r).run.via (priv i) >>= fun y => (fun b => ((y.isSome, b.getD []), { s.1 with signers := s.1.signers ++ y.toList }, s.2)) <$>
      (y.elim (unboxed p (s.1.seed i) i r).run fun _ => pure none).via (priv i) := by
  simp only [hands, work', answer₁, Still.answer, hp, if_pos h, Hop.via_map, Hop.via_bind, low_back, Call.isOra, partyOf, Bool.false_eq_true, if_false,
    Functor.map_map]
  exact (_root_.map_bind ..).trans (congrArg _ (funext fun _ => Functor.map_map ..))
theorem hands_recovered {s : Now T} {p i} (hp : s.1.description = some p) (h : Honest i) (r : RecoveryData G) : NoDraw (hands (.recover i r) s) ∧
    (let y := Hop.eval (reads g i) (Repair.recover (T := T) p (s.1.seed i) i r).run
     Hop.eval g (hands (.recover i r) s) = ((y.isSome, (y.elim (Hop.eval (reads g i) (unboxed (T := T) p (s.1.seed i) i r).run) fun _ => none).getD []),
      { s.1 with signers := s.1.signers ++ y.toList }, s.2)) ∧
    asked g ((Repair.recover (T := T) p (s.1.seed i) i r).run.via (priv i)) ⊆ asked g (hands (.recover i r) s) := by
  rw [hands_recover hp h]
  refine ⟨noDraw_bind ((pl_recover ..).priv i) fun y => noDraw_map _ ?_, ?_, ?_⟩
  · cases y
    · exact (pl_opened ..).priv i
    · trivial
  · simp only [eval_bind, eval_map, eval_priv]; cases Hop.eval (reads g i) (Repair.recover (T := T) p (s.1.seed i) i r).run <;> rfl
  · rw [asked_bind]; exact List.subset_append_right ..
theorem hands_none {s : Now T} {i} (h : s.1.description = none ∨ ¬ Honest i) (r : RecoveryData G) : hands (.recover i r) s = pure ((false, []), s) := by
  rcases hp : s.1.description with _ | p
  · simp only [hands, work', answer₁, Still.answer, hp]; rfl
  · simp only [hands, work', answer₁, Still.answer, hp, if_neg (h.resolve_left (by simp [hp]))]; rfl
theorem hands_request (s : Now T) (n l : ℕ) (x : T.Req) :
    hands (.request n l x) s = (fun r => (r.1, r.2, s.2)) <$> answer₁ (.request n l x) s.1 := by
  simp only [hands, work', Hop.via_map, low_back]
theorem hands_spare (s : Now T) (n : ℕ) (o : Option ℕ) (q : Party G) :
    hands (.spare n o q) s = pure (s.1.spared (¬ Honest q) n o q, s) := by
  simp only [hands, work', answer₁, Still.answer, Hop.via_map, low_back, Hop.via_pure]; rfl
theorem hands_adopt (s : Now T) (r : RecoveryData G) (q : Party G) (l : List (Offer G)) :
    hands (.adopt r q l) s = (fun y => (y.1, y.2, s.2)) <$> answer₁ (.adopt r q l) s.1 := by
  simp only [hands, work', Hop.via_map, low_back]
theorem hands_adopted {s : Now T} {p q} {l : List (Offer G)} (hp : s.1.description = some p) (h : Honest q)
    (hl : l.length ≤ G.n * G.width) (r : RecoveryData G) : NoDraw (hands (.adopt r q l) s) ∧
    Hop.eval g (hands (.adopt r q l) s) = (Hop.eval (reads g G.W.h) (check (T := T) p r).run).elim ((false, [], []), s.1, s.2) (fun x =>
      let y := Hop.eval (reads g G.W.h) (install (T := T) q r.publicValues (l.filterMap (s.1.value x.gid)))
      ((y.1.isSome, y.2), { s.1 with signers := s.1.signers ++ y.1.toList.map (x, ·) }, s.2)) ∧
    asked g ((check (T := T) p r).run.via (priv G.W.h)) ⊆ asked g (hands (.adopt r q l) s) ∧
    ∀ x, Hop.eval (reads g G.W.h) (check (T := T) p r).run = some x →
      asked g ((install (T := T) q r.publicValues (l.filterMap (s.1.value x.gid))).via (priv G.W.h)) ⊆ asked g (hands (.adopt r q l) s) := by
  rw [hands_adopt]
  simp only [answer₁, Still.answer, hp, if_pos (And.intro h hl), Call.isOra, partyOf, Bool.false_eq_true, if_false,
    Hop.via_bind, Hop.via_map]
  refine ⟨noDraw_map _ (noDraw_bind ((pl_check ..).priv _) fun o => ?_), ?_, ?_, fun x ex => ?_⟩
  · cases o
    · trivial
    · exact noDraw_via (noDraw_map _ (plain_noDraw (pl_install ..))) (priv_still _)
  · simp only [eval_map, eval_bind, eval_priv]
    cases Hop.eval (reads g G.W.h) (check (T := T) p r).run <;> simp only [eval_map, Option.elim_none, Option.elim_some] <;> rfl
  · rw [asked_map, asked_bind]; exact List.subset_append_right ..
  · rw [asked_map, asked_bind, eval_priv, ex]
    intro z hz; refine List.mem_append_left _ ?_
    simpa only [Hop.via_map, asked_map] using hz
theorem hands_unadopted {s : Now T} {q} {l : List (Offer G)} (h : s.1.description = none ∨ ¬ (Honest q ∧ l.length ≤ G.n * G.width))
    (r : RecoveryData G) : hands (.adopt r q l) s = pure ((false, [], []), s) := by
  rcases hp : s.1.description with _ | p
  · simp only [hands, work', answer₁, Still.answer, hp]; rfl
  · simp only [hands, work', answer₁, Still.answer, hp, if_neg (h.resolve_left (by simp [hp]))]; rfl
def oneOf (o : (z : Ora T) → z.Ans) (p : Description G) (i : Party G) (sigma : Dig) : FirstEntry :=
  let rs : Dig := o (.h (.draw sigma (pidOf o p) .role))
  ⟨o (.h (.draw sigma (pidOf o p) .nonce)), o (.h (.coin (pidOf o p) i (o (.h (.dealDraw rs .coin))))),
    (above i).map fun j => o (.h (.dealDigest (pidOf o p) i j (payloadOf o rs i j)))⟩
def startRest (pid : Dig) (i : Party G) (r : Key) : Y T (Message G × Repair.Run G) := do
  let sigma ← H (.run 0 pid r); let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
theorem noDraw_startRest (pid : Dig) (i : Party G) (r : Key) : NoDraw (startRest (T := T) pid i r).run := by
  have h (x : Point G) : NoDraw (H (T := T) x).run := fun _ => trivial
  unfold startRest dealSeeds
  exact noDraw_optionBind (h _) fun _ => noDraw_optionBind (h _) fun _ => noDraw_optionBind (h _) fun _ => noDraw_optionBind (h _) fun _ =>
    noDraw_optionBind (h _) fun _ => noDraw_optionBind (noDraw_optionMapM fun _ => noDraw_optionBind (noDraw_optionMapM fun _ => h _)
      fun _ => h _) fun _ => trivial
def started (s : Now T) (p : Description G) (i : Party G) (r : Key) : Option (Message G) × Now T :=
  let sigma : Dig := g (.inr (.seed i (.run (at' g (.description p)) r))); let rs : Dig := at' g (.draw sigma (at' g (.description p)) .role)
  let e := oneOf (plainly g) p i sigma
  (some (.one e), { s.1 with runs := s.1.runs ++ [(i, some (.one sigma rs e))] }, { s.2 with past := s.2.past ++ [⟨i, sigma, rs, e, []⟩] })
def Starts (s : Now T) (i : Party G) : Prop := Honest i ∧ s.1.runs.length < G.W.qRun ∧ (i = G.W.h → s.1.runs.countP (·.1 = i) < G.W.qG)
theorem left_start {S : Kept T} {p i} (f : S.1.2.forged = none) (z : S.1.1.seed = 0) (hp : S.1.1.description = some p) (h : Starts S.1 i) :
    fixed g (left (.start i) S) = (unif Key).map fun r => ((started g S.1 p i r).1, (started g S.1 p i r).2,
      logOf g (asked g ((startRest (at' g (.description p)) i r).run.via (priv i))) ++ ⟨.inl (.h (.description p)), at' g (.description p)⟩ :: S.2) := by
  rw [left_hands g (by simp [Call.isOra]) f rfl]
  have h' : Honest i ∧ S.1.1.runs.length < G.W.qRun ∧ (i = G.W.h → S.1.1.runs.countP (·.1 = i) < G.W.qG) := h
  simp only [hands, work', answer₁, Still.answer, hp, if_pos h', Hop.via_map, low_back, Call.isOra, partyOf, Bool.false_eq_true, if_false,
    Functor.map_map, z, Pi.zero_apply, fixed_map]
  have e (F) : fixed g ((F <$> (Repair.start (T := T) p 0 i).run.via (priv i) : Low T (Option (Message G) × Now T)).serve (logger watch) (looked g S (.start i))) =
    (unif Key).bind fun r => fixed g ((F <$> (startRest (at' g (.description p)) i r).run.via (priv i)).serve (logger watch)
      (⟨.inl (.h (.description p)), at' g (.description p)⟩ :: S.2)) := rfl
  rw [e, PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1; funext r
  have n := noDraw_via (noDraw_startRest (T := T) (at' g (.description p)) i r) (priv_still i)
  rw [fixed_eval g (noDraw_logged (noDraw_map _ n) _), PMF.pure_map, eval_logger, eval_map,
    asked_map, eval_priv]
  simp only [startRest, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_seedId, eval_hostSign, List.getElem?_concat_length, started, comp, hp, z]
  rfl
theorem hands_full {s : Now T} {i} (h : s.1.description = none ∨ ¬ Starts s i) :
    hands (.start i) s = pure (none, s) := by
  rcases hp : s.1.description with _ | p
  · simp only [hands, work', answer₁, Still.answer, hp, Hop.via_pure, low, map_pure, List.getElem?_length]
  · have h' : ¬ (Honest i ∧ s.1.runs.length < G.W.qRun ∧ (i = G.W.h → s.1.runs.countP (·.1 = i) < G.W.qG)) := h.resolve_left (by simp [hp])
    simp only [hands, work', answer₁, Still.answer, hp, if_neg h', Hop.via_pure, low, map_pure, List.getElem?_length]
end Rime.Estimates.Repair.Still.Keygen.Shell
