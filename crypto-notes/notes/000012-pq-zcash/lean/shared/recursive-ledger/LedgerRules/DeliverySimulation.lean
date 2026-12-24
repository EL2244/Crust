import LedgerRules.HostileRunInvariant
import LedgerRules.DeliveredNoteApart
import LedgerRules.WitnessedChains
/-! The simulation proof with deliveries: More follows from a class on events. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.Age
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
theorem wch_at {ls i n} (h : Wch E w ls i n) : w.nodes[i]? = some n := by cases h <;> assumption
def crd : Ev → Option (Acct × NRef × Nat × Bool) | .credit a i t b => some (a, i, t, b) | _ => none
theorem step_cr {m} (h : step E w m = some v) : ∃ e, v.ev = e :: w.ev ∧ match crd e with
    | some (a, i, t, true) => ∃ n, noteAt w i = some n ∧ v.credits = (a, n, t) :: w.credits | _ => v.credits = w.credits := by
  have blk : ∀ {tip b tab held vs hon}, addBlock E w tip b tab held vs hon = v → ∃ e, v.ev = e :: w.ev ∧ crd e = none ∧ v.credits = w.credits := fun e => by
    unfold addBlock at e; split at e
    · subst e; exact ⟨_, rfl, rfl, rfl⟩
    · dsimp only at e; generalize hw : World.nameChg w _ = w1 at e
      obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
      subst e; exact ⟨_, rfl, rfl, rfl⟩
  cases m <;> simp only [step] at h
  case credit =>
    obtain ⟨_, _, h⟩ := bind_some h; generalize hm : Option.filter _ _ = m at h
    cases m with
    | none => cases h; exact ⟨_, rfl, rfl⟩
    | some m =>
      generalize Option.getD _ _ = k at h; obtain ⟨_ | _, _⟩ := k <;> cases h
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, m, (Option.filter_eq_some_iff.1 hm).1, rfl⟩
  case plan =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    split at h; · cases h; exact ⟨_, rfl, rfl⟩
    split at h; · cases h; exact ⟨_, rfl, rfl⟩
    generalize hw : List.foldl _ _ _ = w1 at h
    obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h; exact ⟨_, rfl, rfl⟩
  case join =>
    obtain ⟨_, _, h⟩ := bind_some h; generalize hw : List.foldl _ w _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h; exact ⟨_, rfl, rfl⟩
  case prove =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact ⟨_, rfl, rfl⟩
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h; exact ⟨_, rfl, rfl⟩
  case mine =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; split at h
    · cases h; exact ⟨_, rfl, rfl⟩
    · obtain ⟨e, a, b, d⟩ := blk (Option.some.inj h); exact ⟨e, a, by rw [b]; exact d⟩
  case forge => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨e, a, b, d⟩ := blk (Option.some.inj h); exact ⟨e, a, by rw [b]; exact d⟩
  case deliver => obtain ⟨_, _, h⟩ := bind_some h; unchg h w; cases h; exact ⟨_, rfl, rfl⟩
  all_goals (repeat' first | (obtain ⟨_, _, h⟩ := bind_some h) | split at h) <;> cases h <;> exact ⟨_, rfl, rfl⟩
end
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' accts roles}
theorem low_cr {e} (h : crd e = none) : (CoreLeakView.lowerEv g s e).t.credits = s.t.credits := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, (CoreLeakView.put? u k x n e o).t.credits = u.t.credits := fun u k x n e o => by unfold CoreLeakView.put?; split <;> rfl
  cases e <;> first | cases h; done | (simp only [CoreLeakView.lowerEv]; (repeat' split) <;> first | rfl | exact p ..)
def CI (w : World (cD lt P two Kc)) (s : CoreLeakView.S) : Prop :=
  All2 (fun (y : Acct × Nat × Nat) (z : Acct × Note Term × Nat) => y.1 = z.1 ∧ y.2.2 = z.2.2 ∧ ∃ n, NM w s n z.2.1 ∧ n.id = y.2.1) s.t.credits w.credits
theorem ci_step {m} (p : SimP E w s) (q : s = CoreLeakView.run g w.ev.reverse) (h : CI w s) (st : step E w m = some v) (ag : CoreLeakView.agrees g v.ev.reverse = true)
    (x : Ext w s τ v (CoreLeakView.run g v.ev.reverse) τ') : CI v (CoreLeakView.run g v.ev.reverse) := by
  have o := all2_imp h fun y z (k : _ ∧ _ ∧ ∃ n, NM w s n z.2.1 ∧ n.id = y.2.1) => And.intro k.1 (And.intro k.2.1 (k.2.2.imp fun n a => And.intro (x.nm _ _ a.1) a.2))
  obtain ⟨e, ev, k⟩ := step_cr st; unfold CI
  cases c : crd e with
  | none => rw [c] at k; rw [k, show (CoreLeakView.run g v.ev.reverse).t.credits = s.t.credits by rw [run_cons ev, ← q, low_cr c]]; exact o
  | some y =>
    cases e <;> cases c; rename_i a i t b; obtain ⟨b', lo, hb⟩ := low_credit (g := g) (s := s) a i t b
    obtain rfl : b' = b := Option.some.inj (agree_last (r := s.ok) ev ag rfl (by rw [← q, lo]; cases b' <;> rfl))
    have : (CoreLeakView.run g v.ev.reverse).t.credits = if b' then (a, (CoreLeakView.ref s i).1.id, t) :: s.t.credits else s.t.credits := by
      rw [run_cons ev, ← q, lo]; cases b' <;> rfl
    rw [this]
    cases b'
    · rw [show v.credits = w.credits from k]; exact o
    · obtain ⟨n, e, k⟩ := k; rw [k]; exact .cons ⟨rfl, rfl, _, x.nm _ _ ⟨i, Prod.ext rfl (hb rfl).1, e⟩, rfl⟩ o
theorem ci_out {G} (i : Inv E w G) (h : Sim E g w s τ) (u : Uq E w s) (c : CI w s) {a k} {tip : Nat} {n} (t : w.nodes[tip]? = some n) :
    s.t.credited tip a (CoreLeakView.ref s (.got k)) = ((noteAt w (.got k)).filter fun m => (inboxAt w a.1 n).contains (a, m)).any (credited w n a) := by
  have r := h.p.ref (.got k); unfold Tab.credited
  cases e : noteAt w (.got k) with
  | none => rw [r, e]; rfl
  | some m =>
    rw [e] at r; have rf : CoreLeakView.ref s (.got k) = (_, true) := Prod.ext rfl r; have nm : NM w s _ m := ⟨_, rf, e⟩
    rw [r, (h.k.node tip n t).1, Bool.eq_iff_iff]
    simp only [Option.isSome_some, Bool.true_and, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, Option.any_eq_true,
      Option.filter_eq_some_iff, credited_iff]
    constructor
    · rintro ⟨y, my, ⟨rfl, id⟩, pa⟩; obtain ⟨⟨_, m', _⟩, mz, rfl, rfl, n', q, id'⟩ := all2_l c y my
      obtain ⟨z, gz, zz⟩ := PassiveNames.ref_got.1 rf; have gz := List.mem_of_getElem? gz; have sc := PassiveNames.ref_sc h.p.ok q.choose_spec.1
      have ie : n'.id = z.2.id := by rw [id', id, zz]
      obtain ⟨z', gz', rfl⟩ := PassiveNames.sc_adv h.p.ok sc ((PassiveNames.id_key h.p.ok sc (PassiveNames.sc_got gz) ie).1 ▸ PassiveNames.got_cls h.p.ok gz)
      obtain rfl : m' = m := (u.nm _ _ _ _ q nm).1 ((((h.p.ok.got z' gz').2 z gz).1.1 ie).trans zz)
      obtain ⟨_, n1, _, _, t1, _, _, ⟨j, pj, bx⟩, _⟩ := i.credit _ mz; obtain ⟨ls, W⟩ := i.node tip n t; obtain ⟨_, n2, _, W', _, _, sf⟩ := W.anc pa
      obtain rfl : n1 = n2 := Option.some.inj (t1.symm.trans (wch_at W'))
      exact ⟨_, ⟨rfl, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨bx, by simpa using sf.subset pj⟩, rfl⟩⟩, _, pa, mz⟩
    · rintro ⟨_, ⟨⟨⟩, _⟩, j, pa, mz⟩; obtain ⟨y, my, e1, e2, n', q, id'⟩ := all2_r c _ mz
      exact ⟨y, my, ⟨e1, by rw [← id', (u.nm _ _ _ _ q nm).2 rfl]⟩, e2 ▸ pa⟩
/-- a first delivery names nothing known and comes while every live plan has been proved -/
def calmE (s : CoreLeakView.S) (l : List Ev) : Ev → Bool
  | .deliver _ N _ => s.t.got.any (·.1.id = N.id) || N.ref == some (.got s.t.got.length) &&
      (List.range s.t.plans.length).all fun r => (s.t.plan r).no != 0 || l.any fun e => (prv e).any (·.1 == r)
  | _ => true
def calm (g : CoreLeakView.Dial) : List Ev → Bool | [] => true | e :: l => calmE (CoreLeakView.run g l.reverse) l e && calm g l
theorem calm_back {x y : List Ev} (l : x <:+ y) (p : calm g y = true) : calm g x = true := by
  obtain ⟨z, rfl⟩ := l; induction z with | nil => exact p | cons e r ih => exact ih (Bool.and_eq_true_iff.1 p).2
theorem calm_out {m} (p : SimP E w (CoreLeakView.run g w.ev.reverse)) (st : step E w m = some v) (gi : GI E v (CoreLeakView.run g v.ev.reverse)) (a : actd g v.ev = true)
    (c : calm g v.ev = true) : Calm w v := fun b N tip ev => by
  have a := act_headD rfl ev a; rw [ev] at c; replace c := (Bool.and_eq_true_iff.1 c).1; have ln := all2_len p.got.m
  rw [run_cons ev] at gi; generalize CoreLeakView.run g w.ev.reverse = s at p a c gi ln
  rcases step_ng st with ⟨_, n, _, rfl⟩ | ⟨k, _⟩
  case inr => exact .inl (k.2 ▸ fun _ => id)
  have F : v.got = w.got ++ [n] := by obtain ⟨_, _, st⟩ := bind_some st; unchg st w; cases st; rfl
  cases f : s.t.got.find? (·.1.id = N.id) with
  | some y =>
    obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some f); have yi : s.t.got[j].1.id = N.id := by simpa using List.find?_some f
    have at_ : All2 _ (s.t.got ++ [(N, _)]) v.got := gi.at_; rw [F] at at_ ⊢
    obtain ⟨⟨_, p1, _, p3⟩, _⟩ := all2_at at_ j _ _ ((List.getElem?_append_left lj).trans (List.getElem?_eq_getElem lj))
      ((List.getElem?_append_left (ln ▸ lj)).trans (List.getElem?_eq_getElem (ln ▸ lj)))
    obtain ⟨⟨_, q1, _, q3⟩, _⟩ := all2_at at_ s.t.got.length _ _ ((get_snoc ..).trans (if_pos rfl)) ((get_snoc ..).trans (if_pos ln))
    rw [yi, q1] at p1; cases p1
    exact .inl fun m u => (List.mem_append.1 u).elim id fun u => by cases List.mem_singleton.1 u; exact Option.some.inj (p3.symm.trans q3) ▸ List.getElem_mem _
  | none =>
    simp only [actD, dlvOk, f, Bool.and_eq_true, beq_iff_eq] at a
    simp only [calmE, List.any_eq_false.2 (List.find?_eq_none.1 f), Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at c
    refine .inr ⟨a.1, ln ▸ c.1, fun r x e => ?_⟩
    have n0 := (p.yes r x e).st.1; have := c.2 r (PassiveNames.no_lt n0)
    simp only [n0, bne_self_eq_false, Bool.false_or, List.any_eq_true, Option.any_eq_true, beq_iff_eq] at this
    obtain ⟨y, u, ⟨_, f⟩, q, rfl⟩ := this; exact ⟨y, u, f, q⟩
/-- The invariant with deliveries, from classes on events and any I that yields Obey and agrees. -/
theorem sim_indC (d : DialOk g P) (law : ChainCircuits.Sound (symOps lt) P (hGap P two Kc)) {ms} {I : List (Move (cD lt P two Kc)) → World (cD lt P two Kc) → Prop} (i0 : I [] (World.start _))
    (is : ∀ a u τ m v, I a u → run (symEnv accts roles lt) (World.start _) a = some u → Sim (symEnv accts roles lt) g u (CoreLeakView.run g u.ev.reverse) τ →
      Uq (symEnv accts roles lt) u (CoreLeakView.run g u.ev.reverse) → step (symEnv accts roles lt) u m = some v → actd g v.ev = true ∧ fair .any v = true → Le v w →
      (∃ b, ms = a ++ m :: b) → More u (CoreLeakView.run g u.ev.reverse) v m →
      (Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true) ∧ I (a ++ [m]) v)
    (r : run (symEnv accts roles lt) (World.start _) ms = some w) (p : actd g w.ev = true ∧ fair .any w = true) (c : calm g w.ev = true) : FolD accts roles g w :=
  sim_indD (I := fun a u => I a u ∧ AI u ∧ CI u (CoreLeakView.run g u.ev.reverse)) d ⟨i0, ⟨nofun, nofun, nofun, nofun, nofun⟩, .nil⟩
    (fun a u τ m v i ra sm uq st pv le e => by
      obtain ⟨_, rv⟩ := reach_step ⟨a, ra⟩ st; have gi := gi_of rv pv.1
      have ai := ai_step d.ok (run_inv ra) (run_noV d.ok d.lay.2.2 (hGap_pub ..) law ra) gi.nd i.2.1 st (actd_tape pv.1) (calm_out sm.p st gi pv.1 (calm_back le.ev c))
      have mo : More u (CoreLeakView.run g u.ev.reverse) v m := ⟨ai.ap, fun _ _ _ _ _ _ t => ci_out (run_inv ra) sm uq i.2.2 t⟩
      have k := is a u τ m v i.1 ra sm uq st pv le e mo
      obtain ⟨_, _, _, _, _, _, x, _⟩ := post_all ⟨d, ⟨a, ra⟩, rfl, sm, uq, st, pv, k.1, mo⟩
      exact ⟨k.1, mo, k.2, ai, ci_step sm.p rfl i.2.2 st k.1.2 x⟩) r p
theorem sim_runC (d : DialOk g P) (law : ChainCircuits.Sound (symOps lt) P (hGap P two Kc)) {ms mde} (r : run (symEnv accts roles lt) (World.start _) ms = some w)
    (p : actd g w.ev = true) (c : calm g w.ev = true) (f : fair mde w = true) (o : Obeys (symEnv accts roles lt) g ms) : FolD accts roles g w :=
  sim_indC (I := fun _ _ => True) d law trivial (fun a u _ m v _ ra _ _ st _ _ ⟨b, e⟩ _ => ⟨o a m b u v e ra st, trivial⟩) r ⟨p, fair_any f⟩ c
#print axioms sim_runC
end LedgerRules.Priv.DeliverySim.PostAnswers
