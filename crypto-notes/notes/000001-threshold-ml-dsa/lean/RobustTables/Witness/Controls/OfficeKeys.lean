import RobustTables.Witness.Controls.OfficeAhead
import RobustTables.Witness.Names.InBatch

/-! # Control on progress: points of single keys that do not fit go to accounts -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Batch Sound.Examine Names Names.Batch
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {a b : Name} {j : p.Party} {α : Type}

/-- The twist that adds 1 to each term key in (A1). -/
abbrev lie (X : Firm p) : Twist X := { keys := 1 }
/-- Cheaters that follow the steps, but add 1 to each term key that they show in (A1) and send 1 as each point of single keys, where the true points are zero. -/
def liar (X : Firm p) (C : Finset p.Party) (k : Public) : X.Cheats :=
  { cheat C k (lie X) with act := fun
    | .round _ (.single _) _, M => pure (fun _ => some 1, M)
    | w, M => (cheat C k (lie X)).act w M }

variable (C C' Q key g) in
/-- A run beside these cheaters under fixed functions, with or without luck. -/
abbrev Goes (A : X.Office α) (u : Here C key (lie X)) (x : α) (u' : Here C key (lie X)) : Prop :=
  Path (fun z => Carries C C' Q key g (liar X C key.pub) (.inl z)) A u x u'
variable {u u' : Here C key (lie X)}
/-- Before single keys and roots these are the cheaters of `Names`, and no order meets luck. -/
theorem Goes.runs {A : X.Office α} (hA : Only Plain A) {x} (h : Goes C C' Q key g A u x u') : Runs C C' Q key g (cheat C key.pub (lie X)) A u x u' := by
  refine path_only (fun z s r t hz h => ?_) hA h
  have mk : making (X := X) (liar X C key.pub) = making (cheat C key.pub (lie X)) := by funext y; cases y <;> rfl
  rcases z with z | z
  · exact hz.elim
  cases z
  case make b => exact ⟨by have := h; unfold Carries network at this ⊢; rw [mk] at this; exact this, trivial⟩
  case round S y => cases y <;> first | exact ⟨h, trivial⟩ | exact hz.elim
  case early z => cases z <;> first | exact ⟨h, fun _ _ _ => id⟩ | exact hz.elim
  case account S c => exact ⟨h, fun i _ _ _ _ e => by have := hz i; rw [e] at this; cases this⟩
  all_goals first | exact ⟨h, trivial⟩ | exact hz.elim

/-- What the event of the first batch holds: with the test the cheater alone, and without it an honest holder. -/
def Blamed (r : Tests) (j : p.Party) (e : Event p) : Prop := (r.keys → e.named = {j} ∧ e.late = ∅) ∧ (¬ r.keys → ∃ l ∈ e.named, l ≠ j)
theorem other_member (fine : X.Fine C C' ε) (a : Name) : ∃ l ∈ members a, l ∉ C := by
  have : #(p.narrow a 0) ≤ #(members a) := card_le_card subset_union_right
  have := (fine.ok.profile.panels a).2 0; have := fine.ok.profile.sizes.2.2.2; have := card_le_card fine.sub; have := fine.card
  exact exists_mem_notMem_of_card_lt_card (by omega)
variable {u u' : Here {j} key (lie X)}
/-- The test on single keys ends with such an event. -/
theorem goes_single (r : Tests) (fine : X.Fine {j} C' ε) {K : Finset Name} (hK : a ∈ K) (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) (pass : Passed {j} b K u.2.1) (zero : Zero u.2)
    {c : p.Party → X.Claimed} (hc : ∀ l ∈ members a, (c l).η = g.keys a (.inl l)) {x}
    (h : Goes {j} C' Q key g (do
      let z : p.Party → X.Keys ← round (X.crew b) (.single a)
      if r.keys ∧ ¬ ∀ o ∈ owners a, Fits X.R.ptsK (X.crew b) (z · o) then accounts (X.crew b) fun j => .inl (.keys a (z j))
      let k o := valueAt X.R.ptsK 0 (X.crew b) (z · o)
      raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} } : X.Work Unit).run u x u') :
    ∃ e, x = .error e ∧ Blamed r j e := by
  have one {x v} (h : Goes {j} C' Q key g (round (X.crew b) (.single a)).run u x v) : ∃ z, x = .ok z ∧ z j = 1 ∧
      (∀ i ∈ X.crew b \ {j}, z i = keyPoints C' (u.2.1.points a) a (g.keys a) i ∧ Sent' v.2 i (.inl (.keys a (z i)))) ∧ v.2.1.points = u.2.1.points := by
    have h : Runs {j} C' Q key g (liar X {j} key.pub) (round (X.crew b) (.single a)).run u x v :=
      path_only (P := fun z => z = .inr (.round (X.crew b) (.single a))) (c := (round (X.crew b) (.single a)).run) (by rintro _ s r t rfl h; exact ⟨h, trivial⟩)
        (And.intro rfl fun _ => by show Only _ (raise _ >>= _ : X.Work _).run; unfold raise; split <;> trivial) h
    obtain ⟨y, h, w⟩ := round_ok h
    have s := single_round (Z := liar X {j} key.pub) fine.ok hK ha pass h
    have c : y j = some 1 := by
      obtain ⟨c, s, r, -, h2, e, -⟩ := runs_says h
      exact (e j (mem_singleton_self j)).trans (tell_holds h2 drawn_none (fun y => y.1 j = some 1) rfl)
    obtain ⟨z, e, got⟩ := w (all_answer (fun j hj => (s.2 j hj).1.trans_ne nofun) fun i hi => by rw [mem_singleton.1 hi, c]; nofun)
    have hon (i) (hi : i ∈ X.crew b \ {j}) := Option.some.inj ((got i (mem_sdiff.1 hi).1).symm.trans (s.2 i hi).1)
    obtain ⟨T, -, q⟩ := s.1
    exact ⟨z, e, Option.some.inj ((got j hj).symm.trans c), fun i hi => ⟨hon i hi, by rw [Sent', hon i hi]; exact (s.2 i hi).2⟩, by rw [q.front]⟩
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h, rfl⟩ | ⟨z, v, h, h'⟩
  · obtain ⟨_, e, -⟩ := one h; cases e
  obtain ⟨_, e, said, hz, pts⟩ := one h
  cases e
  have mine : keyPoints C' (u.2.1.points a) a (g.keys a) j = 0 := (trueAhead p X _ C' Q ε key g (lie X) fine u.2 zero j (fine.sub (mem_singleton_self j)) a).2.2.1.symm
  have off {o} (ho : o ∈ owners a) : valueAt X.R.ptsK 0 (X.crew b) (z · o) ≠ g.keys a o := by
    have t := value_keys fitsTrue fine (fine.ok.crews b) (u.2.1.points a) a (g.keys a) (z := keyPoints C' (u.2.1.points a) a (g.keys a)) (fun _ _ => rfl) ho (.inr fun _ _ => rfl)
    have w : IsUnit (X.R.ptsK.weight 0 (X.crew b) j) := IsUnit.prod_iff.2 fun l hl =>
      (fine.ok.rings.zero.1 l).mul (isUnit_ringInverse.2 (X.R.ptsK.apart j l fun e => by simp [e] at hl))
    rw [← t, valueAt, valueAt, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, said, mine,
      sum_congr rfl fun i hi => by rw [(hz i (by simpa [and_comm] using hi)).1]]
    simpa using w.ne_zero
  obtain ⟨l, hl, ln⟩ := other_member fine a
  have own : (.inl l : Owner p) ∈ owners a := by simpa [owners] using hl
  replace h' := path_run_ite.1 h'
  rcases h' with ⟨cd, h'⟩ | ⟨cd, h'⟩
  · have ends {x w} (h : Goes {j} C' Q key g (accounts (X.crew b) fun j => .inl (.keys a (z j))).run v x w) : ∃ e, x = .error e ∧ Blamed r j e := by
      obtain ⟨e, w, h0, h2⟩ := path_run_lift_bind.1 (h.runs only_accounts)
      obtain ⟨y, h1, rfl⟩ := path_map.1 h0
      obtain ⟨τ, e₁, e₂⟩ := saysJudged p X _ C' Q ε key g _ fine v w _ _ y h1 j (by simpa using hj)
      have no : ¬ τ := fun t => by
        have := e₂.1 t
        rw [True', pts, mine, said] at this
        exact one_ne_zero (congrFun this (.inl l))
      have yes (i) (hi : i ∈ X.crew b) (n : i ≠ j) : y i = some True := have m : i ∈ X.crew b \ {j} := by simp [hi, n]
        ((runs_account h1).2.2 i hi).1 (by simpa using n) (by rw [True', pts]; exact (hz i m).1) (hz i m).2
      have named : ({i ∈ X.crew b | ∃ t ∈ y i, ¬ t} : Finset p.Party) = {j} := by
        ext i
        by_cases n : i = j
        · rw [n]; exact iff_of_true (mem_filter.2 ⟨hj, τ, e₁, no⟩) (mem_singleton_self j)
        · simp only [mem_filter, mem_singleton, n, iff_false, not_and]
          intro hi; simp [yes i hi n]
      have late : ({i ∈ X.crew b | y i = none} : Finset p.Party) = ∅ := filter_eq_empty_iff.2 fun i hi => by
        by_cases n : i = j
        · simp [n, e₁]
        · simp [yes i hi n]
      obtain ⟨-, ⟨rfl, -⟩ | ⟨-, none⟩⟩ := runs_raise h2
      · exact ⟨_, rfl, fun _ => ⟨named, late⟩, fun n => (n cd.1).elim⟩
      · exact (notMem_empty j (none ▸ mem_union_left _ (named ▸ mem_singleton_self j))).elim
    replace h' := path_run_bind.1 h'
    rcases h' with ⟨e, h', rfl⟩ | ⟨_, w, h', -⟩
    · exact ends h'
    · obtain ⟨_, e, -⟩ := ends h'; cases e
  · have lax : ¬ r.keys := fun k => off own (value_keys fitsTrue fine (fine.ok.crews b) _ a _ (fun i hi => (hz i hi).1) own
      (.inl (not_not.1 (fun n => cd ⟨k, n⟩) _ own)))
    have m := mem_filter (p := fun j => (c j).η ≠ valueAt X.R.ptsK 0 (X.crew b) (z · (.inl j)) ∨
      ∃ l ∈ (members a).erase j, (c j).keys l ≠ valueAt X.R.ptsK 0 (X.crew b) (z · (.inr s(j, l)))).2 ⟨hl, .inl (by rw [hc l hl]; exact (off own).symm)⟩
    obtain ⟨-, ⟨rfl, -⟩ | ⟨-, none⟩⟩ := runs_raise (Goes.runs (only_raise _) h')
    · exact ⟨_, rfl, fun k => (lax k).elim, fun _ => ⟨l, m, by simpa using ln⟩⟩
    · exact (notMem_empty l (none ▸ mem_union_left _ m)).elim
variable {K : Finset Name} {s : Salt} {slot : Name → X.R.Slot} {roots : p.Party → Dig} {o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)}
  {y : p.Party → Name → X.Sums}
/-- The tests on one attempt end with such an event, or the cheater is no member and nothing has changed. -/
theorem goes_examine (r : Tests) (fine : X.Fine {j} C' ε) (B : Before {j} C' key g (lie X) b K s slot roots o y u) (hK : a ∈ K) (hj : j ∈ X.crew b)
    {w w' : Here {j} key (lie X)} (q : Firm.Quiet g (cheat {j} key.pub (lie X)) u w) {x}
    (h : Goes {j} C' Q key g (examineBy r (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)).run w x w') :
    (∃ e, x = .error e ∧ Blamed r j e) ∨ x = .ok () ∧ j ∉ members a ∧ Firm.Quiet g (cheat {j} key.pub (lie X)) u w' := by
  have tw := q.told
  have ab := List.mem_toFinset.1 (B.sub hK)
  rw [B.slots a ab, ← q.front] at h
  have zero := zero_told tw B.zero
  have crew {j} (hj : j ∈ members a) := members_crew fine.ok ab hj
  have hon (i) (hi : i ∈ members a \ {j}) : ((o i).2 a).2 = g.truth C' w.2.1 w.2.2.2 a i := by
    have m := mem_sdiff.1 hi
    have := B.opened i (mem_sdiff.2 ⟨crew m.1, m.2⟩) a (mem_leaves.2 ⟨ab, m.1⟩)
    rw [if_pos hK] at this
    rw [this, truth_told tw]
  have bad (i) (hi : i ∈ members a) (m : i ∈ ({j} : Finset _)) : ((o i).2 a).2 = { shown g a i with keys := fun l => (shown g a i).keys l + 1 } :=
    congrArg Prod.snd (B.opens i (mem_inter.2 ⟨crew hi, m⟩) a (mem_leaves.2 ⟨ab, hi⟩)).2
  have tr (i) (hi : i ∈ X.crew b) : True' C' key g w.2 i (.inl (.sums a K s (y i a))) := by
    by_cases m : i ∈ ({j} : Finset _)
    · rw [B.sums i (mem_inter.2 ⟨hi, m⟩)]; exact (trueAhead p X _ C' Q ε key g (lie X) fine w.2 zero i (fine.sub m) a).2.2.2 K s
    · exact (true_told tw (B.told i (mem_sdiff.2 ⟨hi, m⟩) a hK)).2
  replace h := path_run_lift_bind.1 h
  obtain ⟨χ, v, h₁, h⟩ := h
  obtain ⟨rfl, rfl, -⟩ := runs_early (Goes.runs (only_order (by trivial)) h₁)
  have meet (i) (hi : i ∈ members a) : ((o i).2 a).2.Meets a (v.2.1.at' (some (.attempt a))).slot (g.early (.blend a K s)) i (y i a) := by
    have := meets (C' := C') fine.ok (v.2.1.at' (some (.attempt a))) (v.2.1.points a) a (v.2.2.2.nonces a).x (v.2.2.2.nonces a).mask (g.keys a) (g.early (.blend a K s)) i
    rw [show y i a = _ from tr i (crew hi)]
    by_cases m : i ∈ ({j} : Finset _)
    · rw [bad i hi m, ← (trueAhead p X _ C' Q ε key g (lie X) fine v.2 zero i (fine.sub m) a).1]; exact this
    · rw [hon i (mem_sdiff.2 ⟨hi, m⟩)]; exact this
  have keys (i) (hi : i ∈ members a) : ((o i).2 a).2.η = g.keys a (.inl i) ∧
      ∀ l ∈ (members a).erase i, ((o i).2 a).2.keys l = g.keys a (.inr s(i, l)) + if i ∈ ({j} : Finset _) then 1 else 0 := by
    by_cases m : i ∈ ({j} : Finset _)
    · rw [bad i hi m, if_pos m]; exact ⟨rfl, fun l hl => congrArg (· + 1) (if_pos hl)⟩
    · rw [hon i (mem_sdiff.2 ⟨hi, m⟩), if_neg m]; exact ⟨rfl, fun l hl => (if_pos hl).trans (add_zero _).symm⟩
  have rest {v₁ : Here {j} key (lie X)} (q₁ : Firm.Quiet g (cheat {j} key.pub (lie X)) v v₁) {P : p.Party → Prop} [DecidablePred P] (hP : ∀ j ∈ members a, ¬ P j) {c : Prop} [Decidable c]
      (hc : (∃ j ∈ members a, ∃ l ∈ (members a).erase j, ((o j).2 a).2.keys l ≠ ((o l).2 a).2.keys j) → c) {T : X.Work Unit}
      (hT : ∀ x w', Goes {j} C' Q key g T.run v₁ x w' → ∃ e, x = .error e ∧ Blamed r j e)
      (h0 : Goes {j} C' Q key g (do raise { named := {j ∈ members a | P j} }; if c then T : X.Work Unit).run v₁ x w') :
      (∃ e, x = .error e ∧ Blamed r j e) ∨ x = .ok () ∧ j ∉ members a ∧ Firm.Quiet g (cheat {j} key.pub (lie X)) u w' := by
    replace h0 := path_run_bind.1 h0
    rcases h0 with ⟨e, h0, rfl⟩ | ⟨_, v₂, h0, h'⟩
    · cases raise_ok (Goes.runs (only_raise _) h0) fun j hj => by simp only [Event.all, union_empty, mem_filter] at hj; exact hP j hj.1 hj.2
    obtain ⟨rfl, -⟩ := runs_raise (Goes.runs (only_raise _) h0)
    replace h' := path_run_ite.1 h'
    rcases h' with ⟨-, h'⟩ | ⟨n, rfl, rfl⟩
    · exact .inl (hT _ _ h')
    · refine .inr ⟨rfl, fun hj => n (hc ?_), q.trans q₁⟩
      obtain ⟨l, hl, n⟩ := other_member fine a
      have ne : l ≠ j := by simpa using n
      refine ⟨j, hj, l, mem_erase.2 ⟨ne, hl⟩, ?_⟩
      rw [(keys j hj).2 l (mem_erase.2 ⟨ne, hl⟩), if_pos (mem_singleton_self j), (keys l hl).2 j (mem_erase.2 ⟨ne.symm, hj⟩), if_neg n, Sym2.eq_swap (a := l)]
      simp
  have single {v₁ : Here {j} key (lie X)} (q₁ : Firm.Quiet g (cheat {j} key.pub (lie X)) v v₁) (x w') := goes_single (Q := Q) (x := x) (u := v₁) (u' := w') r fine hK ab hj
    (by rw [q₁.front, q.front]; exact B.passed) (zero_told q₁.told zero) fun l hl => (keys l hl).1
  replace h := path_run_ite.1 h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have sent := fun i hi => (true_told tw (B.told i hi a hK)).1
    replace h := path_run_bind.1 h
    rcases h with ⟨e, h, rfl⟩ | ⟨_, v₁, h, h'⟩
    · cases accounts_ok fine (Goes.runs only_accounts h) sent tr
    · have q₁ := (runs_accounts (Goes.runs only_accounts h) fun j hj => ⟨tr j (mem_sdiff.1 hj).1, sent j hj⟩).1
      exact rest q₁ (fun j hj => not_not.2 (meet j hj)) .inl (single q₁) h'
  · exact rest (.refl _) (fun j hj => not_not.2 (meet j hj)) .inl (single (.refl _)) h
/-- A batch with an audit, in which the cheater is a member of each attempt, ends with such an event. -/
theorem goes_prepare (r : Tests) (fine : X.Fine {j} C' ε) {size} (i : Begins {j} key g (lie X) Q b size u) (one : 1 ≤ size) (each : ∀ a ∈ X.attempts b, j ∈ members a) {x}
    (h : Goes {j} C' Q key g (prepareBy r key.1.2 b size).run u x u') : ∃ e, x = .error e ∧ Blamed r j e := by
  obtain ⟨rest, e⟩ := prepareBy_eq r key.1.2 b size
  rw [e] at h
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h, rfl⟩ | ⟨z, v, h, h'⟩
  · obtain ⟨_, _, _, _, _, _, e, -⟩ := gathered_before fine i (Goes.runs (only_gather ..) h); cases e
  obtain ⟨K, s, slot, roots, o, y, e, card, B⟩ := gathered_before fine i (Goes.runs (only_gather ..) h)
  cases e
  obtain ⟨a, all⟩ : K.Nonempty := card_pos.1 (card ▸ one)
  have ha := List.mem_toFinset.1 (B.sub all)
  have hj := each a ha
  have loop (l : List Name) (sub : ∀ a ∈ l, a ∈ K) (m : a ∈ l) (w) (q : Firm.Quiet g (cheat {j} key.pub (lie X)) v w) {x w'} (h : Goes {j} C' Q key g
      (l.forM fun a => examineBy r (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)).run w x w') : ∃ e, x = .error e ∧ Blamed r j e := by
    induction l generalizing w with
    | nil => cases m
    | cons c l ih =>
      have one {x w'} (h) := goes_examine (Q := Q) (x := x) (w' := w') r fine B (sub c List.mem_cons_self) (members_crew fine.ok ha hj) q h
      rcases path_run_bind.1 (show Goes {j} C' Q key g (_ >>= fun _ => l.forM _ : X.Work Unit).run w x w' from h) with ⟨e, h1, rfl⟩ | ⟨_, w₁, h1, h2⟩
      · exact (one h1).resolve_right fun n => nomatch n.1
      · obtain ⟨-, n, q₁⟩ := (one h1).resolve_left fun ⟨_, e, _⟩ => nomatch e
        exact ih (fun a ha => sub a (List.mem_cons_of_mem _ ha)) ((List.mem_cons.1 m).resolve_left fun e => n (e ▸ hj)) w₁ q₁ h2
  rcases path_run_bind.1 h' with ⟨e, h1, rfl⟩ | ⟨_, _, h1, -⟩ <;> obtain ⟨_, e, bl⟩ := loop _ (fun _ => mem_toList.1) (mem_toList.2 all) v (.refl _) h1 <;> cases e
  exact ⟨_, rfl, bl⟩

variable {d : MoulinTables.Chains}
/-- The rule that names one batch at each step, with `size` audited attempts. -/
def once (b : Name) (size : ℕ) (_ : Books p) : Turn p := .batch b size
/-- The rule is refused once its batch has begun. -/
theorem once_rests {r : Tests} {B : Books p} (l : b ∈ B.batches.map (·.1)) (k Q size m) : sessionBy (X := X) r k Q (once b size) m B = pure B := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sessionBy, if_neg fun a => a.1 l, pure_bind]; exact ih
/-- The books at each end of a run. -/
theorem ends_blamed (r : Tests) (h : Met p d X) (fine : X.Fine {j} C' (MoulinCores.bits 256)) (hQ : 36 ≤ Q) (crew : #(X.crew b) = p.T₂) (hj : j ∈ X.crew b) {size n : ℕ}
    (one : 1 ≤ size) (few : size ≤ 36) (hn : 1 ≤ n) (H ν) (hk : KeyTest key.2) :
    ∀ z ∈ (endsBy r {j} (liar X {j} key.pub) C' Q H ν key (once b size) n).support, ∃ e, Blamed r j e ∧ z.1.1.named = e.named ∧ z.1.1.late ⊆ e.late := by
  have len : (X.attempts b).length = 36 := by simp [h.laid.attempts]
  have each (a) (ha : a ∈ X.attempts b) : j ∈ members a := by
    have all : p.narrow a 0 = X.crew b :=
      eq_of_subset_of_card_le (fun l hl => members_crew fine.ok ha (mem_union_right _ hl)) (by have := (fine.ok.profile.panels a).2 0; omega)
    exact mem_union_right _ (all ▸ hj)
  suffices z : mean (endsBy r {j} (liar X {j} key.pub) C' Q H ν key (once b size) n)
      (fun z => ind (¬ ∃ e, Blamed r j e ∧ z.1.1.named = e.named ∧ z.1.1.late ⊆ e.late)) ≤ 0 by
    rw [mean_ind, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at z
    exact fun x hx => not_not.1 (Set.disjoint_left.1 z hx)
  rw [endsBy, Luck.flat]
  refine (Luck.lazy_le_sum_of_fixed (ι := Unit) _ ∅ _ (fun _ => pure ()) _ (fun _ => 0) fun g => ?_).trans (by simp)
  refine mean_le _ fun z hz => (ind_neg (not_not.2 ?_)).le.trans zero_le
  obtain ⟨⟨⟨B, N⟩, s⟩, run, hz⟩ := mem_fixed_bind.1 hz
  obtain ⟨m, -, rfl⟩ := mem_fixed_bind.1 hz |>.imp fun _ h => h.imp_right mem_fixed_pure.1
  rw [Luck.played_eq] at run
  have run : Goes {j} C' Q key g (coordinatorBy r X Q (once b size) n) ({ own := (cheat {j} key.pub (lie X)).start }, {}, {}, {}) B (N, s) :=
    path_serve.1 (mem_fixed_serve.1 run)
  obtain ⟨k, u, h1, h2⟩ := path_bind.1 run
  replace h1 := Goes.runs (only_order (by trivial)) h1
  obtain rfl := start_key hk h1
  obtain ⟨-, i⟩ := (Session.start (next := once b size) Sound.keeps fine h1).resolve_left nofun
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Option.elim, sessionBy_batch r (b := b) rfl List.not_mem_nil (fun _ => by simp [Books.active]) (few.trans len.ge) (by rw [len]; show 0 + 36 ≤ Q; omega)] at h2
  obtain ⟨_, w, h3, h4⟩ := path_bind.1 h2
  obtain ⟨x, h5, rfl⟩ := path_map.1 h3
  obtain ⟨e, rfl, bl⟩ := goes_prepare (Q := Q) r fine ⟨i.set, staysZero p X _ C' Q _ key g _ fine _ _ _ _ _ (runs_plain.2 h1) ⟨nofun, rfl⟩, i.fresh b List.not_mem_nil, few.trans len.ge,
    (Nat.add_le_add_right i.tries _).trans (by rw [len]; show 0 + 36 ≤ Q; omega)⟩ one each h5
  rw [once_rests (by exact List.mem_cons_self)] at h4
  rw [h4.1]
  exact ⟨e, bl, empty_union _, fun i hi => by simpa using (mem_sdiff.1 hi).1⟩

/-- **Played with the accounts on single keys dropped.** Take a setting that meets `Met` with `T₂ = T`, as on all eight profiles of specs/frazil-robust.md, a key that passes its test, and one cheater
that shows false term keys in (A1) and sends false points of single keys. Let `T` holders with the cheater among them prepare one batch, and let the rule audit one or more of its 36 attempts,
under a cap of 36 or more and for one or more steps. No step follows this batch. Each preparer is a member of each attempt, which fails if more holders prepare, as specs/frazil-robust.md asks for progress. Without the test each end of the run has an honest holder named. The true coordinator names the cheater alone, at each end. -/
theorem honest_named (h : Met p d X) (hT : p.T₂ = p.T) (fine : X.Fine {j} C' (MoulinCores.bits 256)) (hQ : 36 ≤ Q) {S : Finset p.Party} (hS : #S = p.T) (hj : j ∈ S) :
    ∃ b, X.crew b = S ∧ ∀ size n : ℕ, 1 ≤ size → size ≤ 36 → 1 ≤ n → ∀ (H : Bytes → Out) (ν : Shares → PMF Pair), KeyTest key.2 →
    (∀ r ∈ (endsBy { keys := False } {j} (liar X {j} key.pub) C' Q H ν key (once b size) n).support, ∃ l ∈ r.1.1.named, l ≠ j) ∧
      ∀ r ∈ (ends {j} (liar X {j} key.pub) C' Q H ν key (once b size) n).support, r.1.1.named = {j} ∧ r.1.1.late = ∅ := by
  obtain ⟨b, crew⟩ := (h.laid.often S hS.ge).nonempty
  replace crew : X.crew b = S := crew
  refine ⟨b, crew, fun size n one few hn H ν hk => ⟨fun r hr => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨e, bl, a, -⟩ := ends_blamed _ h fine hQ (by rw [crew, hS, hT]) (crew ▸ hj) one few hn H ν hk r hr
    exact a ▸ bl.2 id
  · obtain ⟨e, bl, a, c⟩ := ends_blamed {} h fine hQ (by rw [crew, hS, hT]) (crew ▸ hj) one few hn H ν hk r (endsBy_all _ _ ▸ hr)
    exact ⟨a.trans (bl.1 trivial).1, subset_empty.1 ((bl.1 trivial).2 ▸ c)⟩

end RobustTables.Witness.Controls
