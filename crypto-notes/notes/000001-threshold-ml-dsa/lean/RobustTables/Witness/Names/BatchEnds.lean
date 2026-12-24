import RobustTables.Witness.Names.Batch

/-! # How a batch ends beside the cheaters -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Batch Sound.Examine
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {t : Twist X} {a b : Name} {u u' : Here C key t}
namespace Batch
/-- A loop that may end with an event, with a fact for each entry if it does not. -/
theorem path_run_all {Q β σ ε : Type} {R : Q → Type} {step : (x : Q) → σ → R x → σ → Prop} {f : β → ExceptT ε (Prog Q R) Unit} {l : List β} {I : σ → Prop}
    {E : Prop} {G : β → Prop} (h : ∀ x ∈ l, ∀ s r t, I s → Path step (f x).run s r t → I t ∧ (∀ e, r = .error e → E) ∧ (r = .ok () → G x)) {s t : σ} {r}
    (hx : Path step (l.forM f).run s r t) (i : I s) : I t ∧ (∀ e, r = .error e → E) ∧ (r = .ok () → ∀ x ∈ l, G x) := by
  induction l generalizing s with
  | nil => obtain ⟨rfl, rfl⟩ := hx; exact ⟨i, nofun, fun _ _ => nofun⟩
  | cons x l ih =>
    rcases path_run_bind.1 (show Path step (f x >>= fun _ => l.forM f).run s r t from hx) with ⟨e, h1, rfl⟩ | ⟨a, w, h1, h2⟩
    · exact ⟨(h x List.mem_cons_self _ _ _ i h1).1, (h x List.mem_cons_self _ _ _ i h1).2.1, nofun⟩
    · have a := h x List.mem_cons_self _ _ _ i h1
      have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) h2 a.1
      exact ⟨b.1, b.2.1, fun e y hy => (List.mem_cons.1 hy).elim (fun c => c ▸ a.2.2 rfl) (b.2.2 e y)⟩
/-- An event with no party does not end the code. -/
theorem raise_ok {e : Event p} {r} (h : Runs C C' Q key g _ (raise e).run u r u') (z : ∀ j, j ∉ e.all) : r = .ok () := by
  obtain ⟨-, ⟨-, j, hj⟩ | ⟨e, -⟩⟩ := runs_raise h
  exacts [(z j hj).elim, e]
/-- Accounts on true statements clear all provers. -/
theorem accounts_ok (fine : X.Fine C C' ε) {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {x} (h : Runs C C' Q key g _ (accounts S c).run u x u')
    (sent : ∀ j ∈ S \ C, Sent' u.2 j (c j)) (tr : ∀ j ∈ S, True' C' key g u.2 j (c j)) : x = .ok () := by
  replace h := path_run_lift_bind.1 h
  obtain ⟨e, w, h1, h2⟩ := h
  replace h1 := path_map.1 h1
  obtain ⟨r, h1, rfl⟩ := h1
  have all (j) (hj : j ∈ S) : ∃ τ : Prop, r j = some τ ∧ τ := by
    by_cases m : j ∈ C
    · exact (saysJudged p X C C' Q ε key g t fine u w S c r h1 j (mem_inter.2 ⟨hj, m⟩)).imp fun τ e => ⟨e.1, e.2.2 (tr j hj)⟩
    · exact ⟨True, ((runs_account h1).2.2 j hj).1 m (tr j hj) (sent j (mem_sdiff.2 ⟨hj, m⟩)), trivial⟩
  refine raise_ok h2 fun j hj => ?_
  simp only [Event.all, mem_union, mem_filter] at hj
  rcases hj with ⟨hj, τ, e, n⟩ | ⟨hj, e⟩ <;> obtain ⟨τ', e', y⟩ := all j hj
  · cases e'.symm.trans e; exact n y
  · cases e'.symm.trans e
/-- Statements that were sent leave the named points alone. -/
theorem zero_told (h : Told g _ u u') (z : Zero u.2) : Zero u'.2 := by obtain ⟨T, -, q⟩ := h; unfold Zero; rw [q.front]; exact z
/-- Two members own a term key of the attempt. -/
theorem pair_owned {j l : p.Party} (hj : j ∈ members a) (hl : l ∈ (members a).erase j) : (.inr s(j, l) : Owner p) ∈ owners a := by
  have := mem_erase.1 hl
  simp only [owners, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff, Sym2.mem_iff]
  exact ⟨this.1.symm, by rintro _ (rfl | rfl); exacts [hj, this.2]⟩
variable (X) in
/-- The test on single keys. -/
def singly (b a : Name) (c : p.Party → X.Claimed) : X.Work Unit := do
  let z : p.Party → X.Keys ← round (X.crew b) (.single a)
  if ¬ ∀ o ∈ owners a, Fits X.R.ptsK (X.crew b) (z · o) then accounts (X.crew b) fun j => .inl (.keys a (z j))
  let k o := valueAt X.R.ptsK 0 (X.crew b) (z · o)
  raise { named := {j ∈ members a | (c j).η ≠ k (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ k (.inr s(j, l))} }
/-- All points of single keys are true, so this test names the members whose claims differ from the true keys. -/
theorem runs_singly (fine : X.Fine C C' ε) {K : Finset Name} (hK : a ∈ K) (ha : a ∈ X.attempts b) (pass : Passed C b K u.2.1) (zero : Zero u.2) {c r}
    (h : Runs C C' Q key g _ (singly X b a c).run u r u') : let e : Event p :=
      { named := {j ∈ members a | (c j).η ≠ g.keys a (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ g.keys a (.inr s(j, l))} }
    r = .error e ∧ e.all.Nonempty ∨ r = .ok () ∧ e.all = ∅ := by
  have one {x v} (h : Runs C C' Q key g (cheat C key.pub t) (round (X.crew b) (.single a)).run u x v) : ∃ z, x = .ok z ∧
      (∀ j ∈ X.crew b, z j = keyPoints C' (u.2.1.points a) a (g.keys a) j) ∧ (∀ j ∈ X.crew b \ C, Sent' v.2 j (.inl (.keys a (z j)))) ∧ v.2.1.points = u.2.1.points := by
    obtain ⟨y, h, w⟩ := round_ok h
    have s := single_round fine.ok hK ha pass h
    have c := (saysAhead p X C C' Q ε key g t fine u v b _).2.2.2.2 a y h
    obtain ⟨z, e, got⟩ := w (all_answer (fun j hj => (s.2 j hj).1.trans_ne nofun) fun j hj => (c j hj).trans_ne nofun)
    have hon (j) (hj : j ∈ X.crew b \ C) := Option.some.inj ((got j (mem_sdiff.1 hj).1).symm.trans (s.2 j hj).1)
    refine ⟨z, e, fun j hj => ?_, fun j hj => by rw [Sent', hon j hj]; exact (s.2 j hj).2, by obtain ⟨T, -, q⟩ := s.1; rw [q.front]⟩
    by_cases m : j ∈ C
    · exact (Option.some.inj ((got j hj).symm.trans (c j m))).trans (trueAhead p X C C' Q ε key g t fine u.2 zero j (fine.sub m) a).2.2.1
    · exact hon j (mem_sdiff.2 ⟨hj, m⟩)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h, rfl⟩ | ⟨z, v, h, h'⟩
  · obtain ⟨_, e, -⟩ := one h; cases e
  obtain ⟨_, e, hz, sent, pts⟩ := one h
  cases e
  have val {o} (ho : o ∈ owners a) := value_keys fitsTrue fine (fine.ok.crews b) _ a _ (fun j hj => hz j (mem_sdiff.1 hj).1) ho (.inr hz)
  have same : ({j ∈ members a | (c j).η ≠ valueAt X.R.ptsK 0 (X.crew b) (z · (.inl j)) ∨
      ∃ l ∈ (members a).erase j, (c j).keys l ≠ valueAt X.R.ptsK 0 (X.crew b) (z · (.inr s(j, l)))} : Finset p.Party) =
      {j ∈ members a | (c j).η ≠ g.keys a (.inl j) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ g.keys a (.inr s(j, l))} := filter_congr fun j hj => by
    rw [val (o := .inl j) (by simpa [owners] using hj)]
    exact or_congr_right (exists_congr fun l => and_congr_right fun hl => by rw [val (pair_owned hj hl)])
  replace h' := path_run_ite.1 h'
  rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
  · have ok {x w} (h : Runs C C' Q key g (cheat C key.pub t) (accounts (X.crew b) fun j => .inl (.keys a (z j))).run v x w) :=
      accounts_ok fine h sent fun j hj => by rw [True', pts]; exact hz j hj
    replace h' := path_run_bind.1 h'
    rcases h' with ⟨e, h', rfl⟩ | ⟨_, w, -, h''⟩
    · cases ok h'
    · exact same ▸ (runs_raise h'').2
  · exact same ▸ (runs_raise h').2
variable {K : Finset Name} {s : Salt} {slot : Name → X.R.Slot} {roots : p.Party → Dig} {o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)}
  {y : p.Party → Name → X.Sums}
/-- The tests on one attempt: all sums are true and all shares meet them, so the test on single keys alone can name a member. -/
theorem runs_examine (fine : X.Fine C C' ε) (B : Before C C' key g t b K s slot roots o y u) (hK : a ∈ K) {w w' : Here C key t} (tw : Told g _ u w) {r}
    (h : Runs C C' Q key g _ (examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)).run w r w') :
    Told g _ u w' ∧ (∀ e, r = .error e → t.keys ≠ 0) ∧ (r = .ok () → t.keys ≠ 0 → Disjoint (members a) C) := by
  have ab := List.mem_toFinset.1 (B.sub hK)
  have f : w.2.1.chosen = u.2.1.chosen ∧ w.2.1.stage = u.2.1.stage ∧ w.2.1.at' = u.2.1.at' := by
    obtain ⟨T, -, q⟩ := tw; rw [q.front]; exact ⟨rfl, rfl, rfl⟩
  rw [B.slots a ab, ← f.2.2] at h
  have pass : Passed C b K w.2.1 := by unfold Passed; rw [f.1, f.2.1]; exact B.passed
  have zero := zero_told tw B.zero
  have crew {j} (hj : j ∈ members a) := members_crew fine.ok ab hj
  have hon (j) (hj : j ∈ members a \ C) : ((o j).2 a).2 = g.truth C' w.2.1 w.2.2.2 a j := by
    have m := mem_sdiff.1 hj
    have := B.opened j (mem_sdiff.2 ⟨crew m.1, m.2⟩) a (mem_leaves.2 ⟨ab, m.1⟩)
    rw [if_pos hK] at this
    rw [this, truth_told tw]
  have bad (j) (hj : j ∈ members a) (m : j ∈ C) : ((o j).2 a).2 = { shown g a j with keys := fun l => (shown g a j).keys l + t.keys } :=
    congrArg Prod.snd (B.opens j (mem_inter.2 ⟨crew hj, m⟩) a (mem_leaves.2 ⟨ab, hj⟩)).2
  have tr (j) (hj : j ∈ X.crew b) : True' C' key g w.2 j (.inl (.sums a K s (y j a))) := by
    by_cases m : j ∈ C
    · rw [B.sums j (mem_inter.2 ⟨hj, m⟩)]; exact (trueAhead p X C C' Q ε key g t fine w.2 zero j (fine.sub m) a).2.2.2 K s
    · exact (true_told tw (B.told j (mem_sdiff.2 ⟨hj, m⟩) a hK)).2
  refine ⟨tw.trans (examines_of fitsTrue p X C C' Q ε key g _ fine b K s a _ _ w r w' hK ab pass hon (fun j hj => true_told tw (B.told j hj a hK)) h).1, ?_⟩
  replace h := path_run_lift_bind.1 h
  obtain ⟨χ, v, h₁, h⟩ := h
  obtain ⟨rfl, rfl, -⟩ := runs_early h₁
  have meet (j) (hj : j ∈ members a) : ((o j).2 a).2.Meets a (v.2.1.at' (some (.attempt a))).slot (g.early (.blend a K s)) j (y j a) := by
    have := meets (C' := C') fine.ok (v.2.1.at' (some (.attempt a))) (v.2.1.points a) a (v.2.2.2.nonces a).x (v.2.2.2.nonces a).mask (g.keys a) (g.early (.blend a K s)) j
    rw [show y j a = _ from tr j (crew hj)]
    by_cases m : j ∈ C
    · rw [bad j hj m, ← (trueAhead p X C C' Q ε key g t fine v.2 zero j (fine.sub m) a).1]; exact this
    · rw [hon j (mem_sdiff.2 ⟨hj, m⟩)]; exact this
  have keys (j) (hj : j ∈ members a) : ((o j).2 a).2.η = g.keys a (.inl j) ∧
      ∀ l ∈ (members a).erase j, ((o j).2 a).2.keys l = g.keys a (.inr s(j, l)) + if j ∈ C then t.keys else 0 := by
    by_cases m : j ∈ C
    · rw [bad j hj m, if_pos m]; exact ⟨rfl, fun l hl => congrArg (· + t.keys) (if_pos hl)⟩
    · rw [hon j (mem_sdiff.2 ⟨hj, m⟩), if_neg m]; exact ⟨rfl, fun l hl => (if_pos hl).trans (add_zero _).symm⟩
  have rest {v₁ : Here C key t} (q : Quiet g _ v v₁) {P : p.Party → Prop} [DecidablePred P] (hP : ∀ j ∈ members a, ¬ P j) {c : Prop} [Decidable c]
      (hc : (∃ j ∈ members a, ∃ l ∈ (members a).erase j, ((o j).2 a).2.keys l ≠ ((o l).2 a).2.keys j) → c)
      (h0 : Runs C C' Q key g _ (do raise { named := {j ∈ members a | P j} }; if c then singly X b a fun j => ((o j).2 a).2 : X.Work Unit).run v₁ r w') :
      (∀ e, r = .error e → t.keys ≠ 0) ∧ (r = .ok () → t.keys ≠ 0 → Disjoint (members a) C) := by
    replace h0 := path_run_bind.1 h0
    rcases h0 with ⟨e, h0, rfl⟩ | ⟨_, v₂, h0, h'⟩
    · cases raise_ok h0 fun j hj => by simp only [Event.all, union_empty, mem_filter] at hj; exact hP j hj.1 hj.2
    obtain ⟨rfl, -⟩ := runs_raise h0
    have other {j} (m : j ∈ C) : ∃ l ∈ (members a).erase j, l ∉ C := by
      have : #(p.narrow a 0) ≤ #(members a) := card_le_card subset_union_right
      have := (fine.ok.profile.panels a).2 0; have := fine.ok.profile.sizes.2.2.2; have := card_le_card fine.sub; have := fine.card
      obtain ⟨l, hl, n⟩ := exists_mem_notMem_of_card_lt_card (show #C < #(members a) by omega)
      exact ⟨l, mem_erase.2 ⟨fun e => n (e ▸ m), hl⟩, n⟩
    replace h' := path_run_ite.1 h'
    rcases h' with ⟨-, h'⟩ | ⟨n, rfl, -⟩
    · rcases runs_singly fine hK ab (q.front ▸ pass) (zero_told q.told zero) h' with ⟨rfl, j, hj⟩ | ⟨rfl, e⟩
      · refine ⟨fun _ _ z => ?_, nofun⟩
        simp only [Event.all, union_empty, mem_filter] at hj
        rcases hj with ⟨hj, n | ⟨l, hl, n⟩⟩
        exacts [n (keys j hj).1, n (by rw [(keys j hj).2 l hl, z, ite_self, add_zero])]
      · refine ⟨nofun, fun _ z => disjoint_left.2 fun j hj m => ?_⟩
        obtain ⟨l, hl, -⟩ := other m
        refine notMem_empty j (e ▸ mem_union_left _ (mem_filter.2 ⟨hj, .inr ⟨l, hl, ?_⟩⟩))
        rw [(keys j hj).2 l hl, if_pos m]; simpa using z
    · refine ⟨nofun, fun _ z => disjoint_left.2 fun j hj m => n (hc ?_)⟩
      obtain ⟨l, hl, n⟩ := other m
      refine ⟨j, hj, l, hl, ?_⟩
      rw [(keys j hj).2 l hl, if_pos m, (keys l (mem_of_mem_erase hl)).2 j (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, hj⟩), if_neg n, Sym2.eq_swap (a := l)]
      simpa using z
  replace h := path_run_ite.1 h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have sent := fun j hj => (true_told tw (B.told j hj a hK)).1
    replace h := path_run_bind.1 h
    rcases h with ⟨e, h, rfl⟩ | ⟨_, v₁, h, h'⟩
    · cases accounts_ok fine h sent tr
    · exact rest (runs_accounts h fun j hj => ⟨tr j (mem_sdiff.1 hj).1, sent j hj⟩).1 (fun j hj => not_not.2 (meet j hj)) .inl h'
  · exact rest (.refl _) (fun j hj => not_not.2 (meet j hj)) .inl h
/-- How the tests end. -/
theorem runs_tests (fine : X.Fine C C' ε) (B : Before C C' key g t b K s slot roots o y u) {r} (h : Runs C C' Q key g _ (tests key.1.2 b K s slot roots o y).run u r u') :
    (∀ e, r = .error e → t.keys ≠ 0 ∨ t.commit ≠ 0) ∧ ∀ x, r = .ok x → u'.1.roots = u.1.roots ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K) ∧
      (t.keys ≠ 0 → ∀ a ∈ K, Disjoint (members a) C) ∧ (t.commit ≠ 0 → ∀ a ∈ X.attempts b, a ∉ K → Disjoint (members a) C) := by
  have loop {r v} (h1 : Runs C C' Q key g _ (K.toList.forM fun a => examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)).run u r v) :=
    path_run_all (I := Told g _ u) (fun a ha w r w' tw hp => runs_examine fine B (mem_toList.1 ha) tw hp) h1 (Quiet.refl u).told
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h1, rfl⟩ | ⟨_, v, h1, h⟩
  · exact ⟨fun _ _ => .inl ((loop h1).2.1 e rfl), nofun⟩
  obtain ⟨tv, -, ex⟩ := loop h1
  obtain ⟨iv, -, -, av⟩ := B.set.runs Sound.keeps keepsNet fine h1
  replace h := path_run_lift_bind.1 h
  obtain ⟨again, _, h2, h⟩ := h
  obtain ⟨e, ag⟩ := path_each_still (P := fun j r => Again C g v.1.asked key.1.2 b K j (o j) r) (fun j a t hp => runs_rootOf hp) h2
  obtain rfl := e.symm
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h3, rfl⟩ | ⟨_, _, h3, h⟩
  · refine ⟨fun _ _ => by_contra fun n => ?_, nofun⟩
    rw [not_or, not_not, not_not] at n
    refine absurd (raise_ok h3 fun j hj => ?_) nofun
    simp only [Event.all, union_empty, mem_filter] at hj
    refine hj.2 ?_
    by_cases m : j ∈ C
    · have c := mem_inter.2 ⟨hj.1, m⟩
      rw [(ag j).1, (B.stood j c).2.2.2]
      refine congrArg (fun l => (g.early (.root b j l) : Dig)) (List.map_congr_left fun a ha => ?_)
      obtain ⟨e₁, e₂⟩ := B.opens j c a ha
      simp only [n.1, n.2, add_zero] at e₁ e₂
      rw [leafOf, e₁, e₂]
      exact ite_self _
    · exact again_honest (ag j) (B.rooted j (mem_sdiff.2 ⟨hj.1, m⟩)) (B.opened j (mem_sdiff.2 ⟨hj.1, m⟩))
  obtain ⟨e, ⟨e', -⟩ | ⟨-, none⟩⟩ := runs_raise h3
  · cases e'
  obtain rfl := e.symm
  have held : v.2.2.1 = u.2.2.1 := by obtain ⟨T, -, q⟩ := tv; exact q.held
  have mem {a} (ha : a ∈ (X.attempts b).filter (· ∉ K)) : a ∈ X.attempts b ∧ a ∉ K := by simpa using ha
  obtain ⟨rfl, -, s₂, -⟩ := runs_takes (f := fun a => X.stocked key.1.2 a fun j => ((o j).1 a).2) Sound.keeps keepsNet (takes_of Sound.keeps keepsNet) fine
    ((nodup_attempts fine.ok b).filter _) (fun a ha => (mem ha).1) iv (fun a ha => held ▸ B.waits a (mem ha).1 (mem ha).2) h
  refine ⟨nofun, ?_⟩
  rintro _ ⟨⟩
  refine ⟨((told_same tv).trans s₂).2, by rw [List.map_map]; exact List.map_id' _, fun z a ha => ex rfl a (mem_toList.2 ha) z, fun z a ab aK => disjoint_left.2 fun j hj m => ?_⟩
  have c := mem_inter.2 ⟨members_crew fine.ok ab hj, m⟩
  have la := mem_leaves.2 ⟨ab, hj⟩
  obtain ⟨-, -, kn, rt⟩ := B.stood j c
  have all : again j = root key g b j := rt ▸ by_contra fun n => notMem_empty j (none ▸ mem_union_left _ (mem_filter.2 ⟨(mem_inter.1 c).1, n⟩))
  have := again_known (ag j) m aK iv.net.holds B.set.net.holds av (all ▸ kn.1) (by
    rw [leafs, List.zip_map_right]
    exact List.mem_map.2 ⟨(a, a), by rw [List.zip_eq_zipWith, List.zipWith_self]; exact List.mem_map_of_mem la, rfl⟩) (kn.2 a la)
  rw [(B.opens j c a la).1] at this
  exact z (by simpa using this)
end Batch
open Batch

/-- With true keys and true Commits the batch ends with no event. -/
theorem batchPasses_of (sz : StaysZero) : BatchPasses := by
  intro p X C C' Q ε key g t fine hk hc b size u r u' i h
  obtain ⟨K, s, slot, roots, o, y, w, B, h⟩ := before sz fine i h
  obtain ⟨e, ok⟩ := runs_tests fine B h
  cases r with
  | error x => exact ((e x rfl).elim (· hk) (· hc)).elim
  | ok x => exact ⟨⟨x, rfl⟩, fun j hj => by rw [(ok x rfl).1]; exact ⟨(B.stood j hj).1, (B.stood j hj).2.1⟩⟩
/-- With false keys the batch ends with an event, or no cheater is a member of an audited attempt. -/
theorem batchKeys_of (sz : StaysZero) : BatchKeys := by
  intro p X C C' Q ε key g t fine hk b size u r u' i h x e a ha n
  obtain ⟨K, s, slot, roots, o, y, w, B, h⟩ := before sz fine i h
  obtain ⟨-, xs, ok, -⟩ := (runs_tests fine B h).2 x e
  exact ok hk a (by_contra fun m => n (xs ▸ List.mem_filter.2 ⟨ha, decide_eq_true m⟩))
/-- With false Commits the batch ends with an event, or no cheater is a member of an attempt that it gives. -/
theorem batchCommit_of (sz : StaysZero) : BatchCommit := by
  intro p X C C' Q ε key g t fine hc b size u r u' i h x e z hz
  obtain ⟨K, s, slot, roots, o, y, w, B, h⟩ := before sz fine i h
  obtain ⟨-, xs, -, ok⟩ := (runs_tests fine B h).2 x e
  have := List.mem_filter.1 (xs ▸ List.mem_map_of_mem hz)
  exact ok hc _ this.1 (of_decide_eq_true this.2)

end RobustTables.Witness.Names
