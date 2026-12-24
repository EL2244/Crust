import RobustTables.Proof.PassesJoined.Orders

/-! # What the steps of a run do -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTools (Committing)
set_option linter.unusedSectionVars false
namespace Unrolling
variable {U : Sets p.Party p.f} (w : Hid J C) (c : Links J C)

/-- The functions for code with no further call. -/
def links' : (z : Empty ⊕ J.R.Extra C) → Two (fun _ : Empty => Unit) Course.Extra.Val z | .inl z => z.elim | .inr z => c z
/-- The tools as a host. -/
def tooling : (z : (Empty ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J C → PMF (Two (Two (fun _ : Empty => Unit) Course.Extra.Val) Course.Tool.Reply z × Seats J C)
  | .inl z, u => .pure (links' c z, u)
  | .inr z, u => fixed (links' c) (Course.trueTools w.1 w.2 z u)
theorem turned_eq (x : J.R.Turn C) (s : J.Inside C) : turned U w c s x =
    lawWith (tooling w c) (Course.running (Q := Empty) (A := fun _ => Unit) U s.1.1.1 (blanked (opened s.1.1)) s.1.2.1 x) s.2 := by
  rw [turned, stepping, fixed_via c _ (links' c) (by rintro (z | z); exacts [z.elim, rfl]), Pairs.fixed_serve]
  congr 1
  funext z u
  rcases z with z | z <;> rfl
theorem gives_extra (z : J.R.Extra C) : Gives (tooling w c) (Course.extra z) (c z) := fun u => lawWith_call (tooling w c) (.inl (.inr z)) u
theorem gives_send (y : (J.R.words C).Send) : Gives (tooling w c) (Course.tool (.inl y)) (Wording.real w.1 y) := fun u =>
  lawWith_call (tooling w c) (.inr (.inl y)) u
theorem law_act (x : (J.R.tallying C).commits.Act (J.R.tallying C).Own) (u : Seats J C) : lawWith (tooling w c) (Course.tool (.inr x)) u =
    fixed (fun z => c (.inr z)) (Tallying.steps (fun x _ => .pure (Tallying.real w.2 x, ())) (fun _ _ _ _ _ => True) False x u) :=
  (lawWith_call (tooling w c) (.inr (.inr x)) u).trans (fixed_via (links' c) _ _ (fun _ => rfl) _)
variable {w c} {s : J.Inside C} {j : p.Party} {b : Name}
theorem on_ready (k : s.1.2.1.known ≠ none) (o : s.1.2.1.offers b ≠ none) (r : s.1.1.1.stage j b = .ready) (v : Course.Under) :
    ∃ G, ∀ (β : Type 1) (no : β) f, Course.onBatch s.1.1.1 v s.1.2.1 j b no f = f G := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 k
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 o
  exact ⟨_, fun _ _ _ => by simp only [Course.onBatch, hk, ho, if_pos r]; rfl⟩
theorem mem_ask {z : J.R.Extra C} (h : ∀ n x, z = .inl (.name (n, x)) → s.1.2.1.offers n ≠ none) {r} (hr : r ∈ (turned U w c s (.ask z)).support) :
    r.1.1 = some (c z) ∧ r.1.2.2 = none := by
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rw [if_neg fun ⟨n, x, e, f⟩ => h n x e f, lawWith_map, lawWith_map, gives_extra w c z, PMF.pure_map, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  rw [hr]; exact ⟨rfl, rfl⟩
section
variable (k : s.1.2.1.known ≠ none) (o : s.1.2.1.offers b ≠ none) (ready : s.1.1.1.stage j b = .ready)
include k o ready
theorem mem_start {x : Bytes} (run : s.1.2.1.runs j b = none) (str : ∀ y ∈ s.1.2.1.string b, y = x) {r} (hr : r ∈ (turned U w c s (.start j b x)).support) :
    let g : J.R.Dg := c (.inl (.name (b, x)))
    ∃ m, r = ((some m, { s.1.2.1.put j b ⟨g, g, []⟩ .talking with string := update s.1.2.1.string b (some x) }, none), s.2) := by
  obtain ⟨G, yes⟩ := on_ready k o ready (blanked (opened s.1.1))
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rw [yes, if_pos ⟨run, str⟩, (gives_extra w c _).seq, (gives_send w c _).seq] at hr
  exact ⟨_, mem_lawWith_pure.1 hr⟩
/-- The view after a reply. -/
def after (c : Links J C) (v : J.R.Sight) (y : J.R.Reply) : J.R.Sight :=
  let a : J.R.Dg × J.R.Coins := c (.inl (.step (v.said.length + 1) v.last y)); { v with last := a.1, said := v.said ++ [(y, a.2)] }
theorem mem_reply {v : J.R.Sight} {y : J.R.Reply} (run : s.1.2.1.runs j b = some (v, .talking)) (due : v.Takes b y) (hj : j ∈ X.crew b \ C) {r}
    (hr : r ∈ (turned U w c s (.reply j b y)).support) : let v' := after c v y
    (r.1.2.1 = s.1.2.1.put j b v' .over ∧ ((∃ z ∈ v'.said, SeedEngine.Meets J.R.node z.2.2) ∨ s.2.1.seat v'.last j ≠ none)) ∨
    (v'.said.length < Course.Sight.rounds J.R b ∧ ∃ m, r = ((some (.inl m), s.1.2.1.put j b v' .talking, none), s.2)) ∨
    (¬ v'.said.length < Course.Sight.rounds J.R b ∧ ∃ m salt t, r = ((some (.inr (c (.inr (.commit v'.last j m salt)))), s.1.2.1.put j b v' .committed, none),
      Committing.State.put { s.2.1 with tight := t } v'.last j ⟨⟨X.crew b, univ, v'.name⟩, m, salt, none, False, False, False⟩, ())) := by
  obtain ⟨G, yes⟩ := on_ready k o ready (blanked (opened s.1.1))
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rw [yes] at hr
  simp only [run] at hr
  rw [if_pos due, (gives_extra w c _).seq] at hr
  intro v'
  change r ∈ (lawWith _ (if (∃ g, y = Course.Reply.level g) ∧ SeedEngine.Meets J.R.node (c (.inl (.step (v.said.length + 1) v.last y))).2.2 then
    pure (none, s.1.2.1.put j b v' .over, none) else if v'.said.length < Course.Sight.rounds J.R b then _ else _) _).support at hr
  split_ifs at hr with h₁ h₂
  · rw [mem_lawWith_pure.1 hr]
    exact .inl ⟨rfl, .inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h₁.2⟩⟩
  · rw [(gives_send w c _).seq] at hr
    exact .inr (.inl ⟨h₂, _, mem_lawWith_pure.1 hr⟩)
  · obtain ⟨⟨h, u⟩, hh, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    obtain ⟨⟨s₁, T, br⟩, S, ⟨⟩⟩ := s
    rw [law_act] at hh
    simp only [Tallying.steps] at hh
    split_ifs at hh with q
    · obtain ⟨e, he, hh⟩ := Pairs.mem_seq.1 hh
      rw [fixed_sample, PMF.mem_support_pure_iff] at he
      subst he
      obtain ⟨a, ha, hh⟩ := Pairs.mem_seq.1 hh
      obtain ⟨salt, -, ha⟩ := Pairs.mem_seq.1 ha
      obtain ⟨d, hd, ha⟩ := Pairs.mem_seq.1 ha
      obtain rfl : d = c (.inr (.commit v'.last j _ salt)) := (PMF.mem_support_pure_iff _ _).1 hd
      rw [Pairs.mem_pure.1 ha] at hh
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Pairs.mem_pure.1 hh)
      exact .inr (.inr ⟨h₂, _, salt, _, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Pairs.mem_pure.1 hh)
      exact .inl ⟨rfl, .inr fun e => q ⟨by simpa only [mem_sdiff] using hj, e, univ_nonempty⟩⟩
theorem mem_root {v : J.R.Sight} {ρ : J.R.Dg} (run : s.1.2.1.runs j b = some (v, .committed)) {x} (seat : s.2.1.seat v.last j = some x) (root : x.root = none) (here : ¬ x.gone) {r}
    (hr : r ∈ (turned U w c s (.root j b ρ)).support) :
    ∃ t, r = ((some (x.m, x.salt), s.1.2.1, none), s.2.1.put v.last j { x with root := some ρ, full := t }, ()) := by
  obtain ⟨G, yes⟩ := on_ready k o ready (blanked (opened s.1.1))
  rw [turned_eq] at hr
  simp only [Course.running] at hr
  rw [yes] at hr
  simp only [run] at hr
  obtain ⟨⟨s₁, T, br⟩, S, ⟨⟩⟩ := s
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
  rw [law_act] at ha
  rw [Pairs.mem_pure.1 ha]
  dsimp only at seat
  simp only [Committing.State.reveal, seat, if_pos (And.intro root here)]
  exact ⟨_, rfl⟩
end
theorem put_seat (u : (J.R.tallying C).commits.State) (κ j x κ' j') : (u.put κ j x).seat κ' j' = if κ' = κ ∧ j' = j then some x else u.seat κ' j' := by
  by_cases e : κ' = κ <;> simp [Committing.State.put, e, update_apply]
theorem put_runs (T : J.R.Track) (j b v ph j' b') : (T.put j b v ph).runs j' b' = if j' = j ∧ b' = b then some (v, ph) else T.runs j' b' := by
  by_cases e : j' = j <;> simp [Course.Track.put, e, update_apply]
/-- The reply of the clerk has the form that is due. -/
theorem takes_reply {K : Finset Name} (hK : K ⊆ (X.attempts b).toFinset) {v : J.R.Sight} (h : v.said.length < Course.Sight.rounds J.R b) (m) : v.Takes b (replyTo b K v m) := by
  unfold replyTo
  split_ifs with h₁ h₂
  · exact ⟨by rw [h₁]; rfl, hK⟩
  · exact ⟨List.length_pos_iff.2 h₁, h₂⟩
  · refine ⟨?_, h⟩
    have := List.length_pos_iff.2 h₁
    unfold Course.Sight.rounds at h
    cases e : J.R.blocks b <;> simp only [e, Option.elim, Option.getD] at h h₂ ⊢ <;> omega
end Unrolling

end RobustTables.Passes.Onward
