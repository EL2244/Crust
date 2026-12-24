import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTakeBack
import Refine.MoulinMajorityFull.Proof.ClaimTie
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

def Keyed (X : Tables) (p : Proc G) (A : Dig → Prop) (marks : Bytes → Prop) : Prop :=
  ∀ x ∈ p.approved, A (X.hashOf "approval" [x.1, x.2]) ↔ marks x.2
def RunsOnline (p : Proc G) (q : SignerQ B W) : Prop :=
  ∀ e ∈ p.runs, e.2.kind = 5 → (q.party.waiting e.1).isSome → (q.party.phases e.1).isSome

section
variable {X : Tables} {hist : List Point} {d : Approvals.Hosts G} {h : Party G} {p : Proc G} {q : SignerQ B W}

theorem keyed_marked (hA : ApprovedTied X hist d h p q) (m : Bytes)
    (hsep : ∀ x ∈ p.approved, ∀ nm ∈ p.approved.map Prod.fst,
      X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [nm, m] → x.2 = m) : Keyed X p (Marked X q m) (· = m) := by
  intro x hx
  constructor
  · rintro ⟨n, a', v, hv, e⟩
    obtain ⟨m0, hm0, -, -⟩ := hA.held a' (n, v) hv
    exact hsep x hx (List.ofFn n) (List.mem_map.2 ⟨_, hm0, rfl⟩) e
  · intro e
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hA.pairs x hx)
    obtain ⟨m0, hm0, ea, -⟩ := hA.held _ v' hv'
    have := hA.inj x hx _ hm0 ea
    refine ⟨v'.1, _, v'.2, hv', ?_⟩
    show X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [List.ofFn fun i => v'.1 i, m]
    rw [← show x.2 = m from e]; congr 2; exact congrArg Prod.fst this

theorem keyed_vouched (hA : ApprovedTied X hist d h p q) : Keyed X p (Vouched X q) fun m => m.take 1 = [255] := by
  intro x hx
  constructor
  · rintro ⟨n, a', hv, hq, e⟩
    obtain ⟨m0, hm0, -, c⟩ := hA.held a' (n, some hv) hq
    rcases c with ⟨c1, -⟩ | ⟨c1, c2⟩
    · cases c1
    · simp only [Option.some.injEq] at c1
      subst c1
      have := hA.inj x hx _ hm0 (by rw [e]; rfl)
      rw [this]; exact c2
  · intro e
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 (hA.pairs x hx)
    obtain ⟨m0, hm0, ea, c⟩ := hA.held _ v' hv'
    have := hA.inj x hx _ hm0 ea
    rcases c with ⟨-, c2⟩ | ⟨c1, -⟩
    · exact absurd (by rw [← (Prod.mk.inj this).2]; exact e) c2
    · refine ⟨v'.1, _, m0, by rw [hv', ← c1], ?_⟩
      show X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [List.ofFn fun i => v'.1 i, m0]
      rw [this]

theorem takeBack_waiting {A : Dig → Prop} {c : ℕ} {y} (hc : (Words.takeBack q A).party.waiting c = some y) :
    q.party.waiting c = some y ∧ ∀ a, q.party.phases c = some a → ¬ A a := by
  change (match q.party.phases c with
    | some a => if A a then none else q.party.waiting c
    | none => q.party.waiting c) = some y at hc
  cases hw : q.party.phases c with
  | none => rw [hw] at hc; exact ⟨hc, fun a e => by cases e⟩
  | some a =>
    rw [hw] at hc
    by_cases hA : A a
    · simp [hA] at hc
    · simp only [hA, if_false] at hc
      exact ⟨hc, fun a' e => by cases e; exact hA⟩
theorem takeBack_dropped {A : Dig → Prop} {c : ℕ} (hc : (Words.takeBack q A).party.waiting c = none)
    (hs : (q.party.waiting c).isSome) : ∃ a, q.party.phases c = some a ∧ A a := by
  change (match q.party.phases c with
    | some a => if A a then none else q.party.waiting c
    | none => q.party.waiting c) = none at hc
  cases hw : q.party.phases c with
  | none => rw [hw] at hc; simp only at hc; rw [hc] at hs; cases hs
  | some a =>
    rw [hw] at hc
    by_cases hA : A a
    · exact ⟨a, rfl, hA⟩
    · simp only [hA, if_false] at hc; rw [hc] at hs; cases hs

theorem dropped_iff {A : Dig → Prop} {marks : Bytes → Prop} (hA : ApprovedTied X hist d h p q) (hk : Keyed X p A marks)
    (hw : RunsOnline p q) (hn : (p.runs.map Prod.fst).Nodup) {e : ℕ × RunOf G} (he : e ∈ p.runs)
    (hs : (q.party.waiting e.1).isSome) :
    (e.2.kind = 5 ∧ marks e.2.msg) ↔ ∃ a, q.party.phases e.1 = some a ∧ A a := by
  constructor
  · rintro ⟨h5, hm⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hw e he h5 hs)
    obtain ⟨e', he', e1, -, e3⟩ := hA.phases e.1 a ha hs
    obtain rfl := List.inj_on_of_nodup_map hn he' he e1
    exact ⟨a, ha, by rw [e3]; exact (hk _ (hA.phasesHeld _ a ha hs e' he rfl h5)).2 hm⟩
  · rintro ⟨a, ha, hAa⟩
    obtain ⟨e', he', e1, e2, e3⟩ := hA.phases e.1 a ha hs
    obtain rfl := List.inj_on_of_nodup_map hn he' he e1
    rw [e3] at hAa
    exact ⟨e2, (hk _ (hA.phasesHeld _ a ha hs e' he rfl e2)).1 hAa⟩

theorem mem_takeBack_runs {marks : Bytes → Prop} {e : ℕ × RunOf G} :
    e ∈ (p.takeBack marks).runs ↔ e ∈ p.runs ∧ ¬ (e.2.kind = 5 ∧ marks e.2.msg) := by
  simp only [Proc.takeBack, List.mem_filter, decide_eq_true_eq]

theorem runsTied_takeBack {pq : QParts B W} {rs : List (ℕ × Bytes × Bytes)} {K : Kem} {os : OnState G} {A : Dig → Prop} {marks : Bytes → Prop}
    (hr : RunsTied pq K X rs os p q.party) (hA : ApprovedTied X hist d h p q) (hk : Keyed X p A marks) (hw : RunsOnline p q)
    (hn : (p.runs.map Prod.fst).Nodup) : RunsTied pq K X rs os (p.takeBack marks) (Words.takeBack q A).party := by
  intro c o f ch hc
  obtain ⟨h1, h2⟩ := takeBack_waiting hc
  obtain ⟨rr, hrr, e1, e2⟩ := hr c o f ch h1
  refine ⟨rr, mem_takeBack_runs.2 ⟨hrr, fun hm => ?_⟩, e1, e2⟩
  subst e1
  obtain ⟨a, ha, hAa⟩ := (dropped_iff hA hk hw hn hrr (by rw [h1]; rfl)).1 hm
  exact h2 a ha hAa

theorem kept_unwaiting {A : Dig → Prop} {marks : Bytes → Prop} (hA : ApprovedTied X hist d h p q) (hk : Keyed X p A marks)
    (hw : RunsOnline p q) (hn : (p.runs.map Prod.fst).Nodup) {e : ℕ × RunOf G} (he : e ∈ (p.takeBack marks).runs)
    (hc : (Words.takeBack q A).party.waiting e.1 = none) : q.party.waiting e.1 = none := by
  obtain ⟨he, hm⟩ := mem_takeBack_runs.1 he
  by_contra hs
  have hs' : (q.party.waiting e.1).isSome := Option.isSome_iff_ne_none.2 hs
  exact hm ((dropped_iff hA hk hw hn he hs').2 (takeBack_dropped hc hs'))

theorem runsOnline_takeBack {A : Dig → Prop} {marks : Bytes → Prop} (hw : RunsOnline p q) :
    RunsOnline (p.takeBack marks) (Words.takeBack q A) := by
  intro e he h5 hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  exact hw e (mem_takeBack_runs.1 he).1 h5 (by rw [(takeBack_waiting hy).1]; rfl)

theorem mem_takeBack_approved {marks : Bytes → Prop} {x : Bytes × Bytes} :
    x ∈ (p.takeBack marks).approved ↔ x ∈ p.approved ∧ ¬ marks x.2 := by
  simp only [Proc.takeBack, List.mem_filter, decide_eq_true_eq]

theorem approvedTied_takeBack {hist' : List Point} {A : Dig → Prop} {marks : Bytes → Prop} (hA : ApprovedTied X hist d h p q)
    (hh : ∀ z ∈ hist, z ∈ hist') (hk : Keyed X p A marks) (m : Bytes)
    (hm : ∀ m', (m' = m ∨ m = [255] ∧ m'.take 1 = m) ↔ marks m') :
    ApprovedTied X hist' (withdrawn d h m) h (p.takeBack marks) (Words.takeBack q A) where
  names := fun x hx => hA.names x (mem_takeBack_approved.1 hx).1
  pairs := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_takeBack_approved.1 hx
    show (if A (X.hashOf "approval" [x.1, x.2]) then none else q.messages (X.hashOf "approval" [x.1, x.2])).isSome
    rw [if_neg fun u => h2 ((hk x h1).1 u)]; exact hA.pairs x h1
  held := fun a v hv => by
    change (if A a then none else q.messages a) = some v at hv
    split_ifs at hv with hA'
    obtain ⟨m0, hm0, ea, c⟩ := hA.held a v hv
    exact ⟨m0, mem_takeBack_approved.2 ⟨hm0, fun e => hA' (by rw [ea]; exact (hk _ hm0).2 e)⟩, ea, c⟩
  party := fun a => by
    show (q.party.messages a && !decide (A a)) = (if A a then none else q.messages a).isSome
    by_cases hA' : A a
    · simp [hA']
    · simp [hA', hA.party a]
  duty := fun nm m' => by
    rw [mem_takeBack_approved, hA.duty nm m']
    simp only [withdrawn, List.mem_filter, decide_eq_true_eq, true_and, hm]
  seen := fun x hx => hh _ (hA.seen x (mem_takeBack_approved.1 hx).1)
  inj := fun x hx x' hx' e => hA.inj x (mem_takeBack_approved.1 hx).1 x' (mem_takeBack_approved.1 hx').1 e
  phases := fun r a hw hs => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨h1, h2⟩ := takeBack_waiting hy
    have hs' : (q.party.waiting r).isSome := by rw [h1]; rfl
    obtain ⟨e, he, e1, e2, e3⟩ := hA.phases r a hw hs'
    refine ⟨e, mem_takeBack_runs.2 ⟨he, fun u => h2 a hw ?_⟩, e1, e2, e3⟩
    rw [e3]; exact (hk _ (hA.phasesHeld r a hw hs' e he e1 e2)).2 u.2
  lens := fun x hx => hA.lens x (mem_takeBack_approved.1 hx).1
  size := (List.length_filter_le _ _).trans hA.size
  phasesHeld := fun r a hw hs e he e1 e2 => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨he, hn⟩ := mem_takeBack_runs.1 he
    exact mem_takeBack_approved.2 ⟨hA.phasesHeld r a hw (by rw [(takeBack_waiting hy).1]; rfl) e he e1 e2, fun u => hn ⟨e2, u⟩⟩
  runsOnline := runsOnline_takeBack hA.runsOnline

theorem approvedTied_other {hist' : List Point} {h' : Party G} (hA : ApprovedTied X hist d h' p q) (hh : ∀ z ∈ hist, z ∈ hist')
    (e : h' ≠ h) (m : Bytes) : ApprovedTied X hist' (withdrawn d h m) h' p q :=
  { hA with
    duty := fun nm m' => by
      rw [hA.duty nm m']; simp [withdrawn, List.mem_filter, e]
    seen := fun x hx => hh _ (hA.seen x hx) }
end
end Refine.MoulinMajorityFull
