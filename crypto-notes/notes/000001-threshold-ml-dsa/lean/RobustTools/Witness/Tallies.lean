import RobustTools.Witness.Entries
import RobustTools.Proof.CommitsTools
import SeedEngine.Proof.ChainTable
/-! A whole tally among three senders, against the honest steps and against the simulation. -/
noncomputable section
namespace RobustTools.Witness.Tally
open Finset Function Classical Common Tallying Proof Proof.Entries
open Committing (State Act Hash)
open Places (hides_lone)

theorem fixed_serve {Z Q σ α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih => exact (Commit.fixed_seq g (k x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

theorem mem_ask {Q σ α : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {x : Q} {k : R x → Prog Q R α} {s : σ} {r}
    (hr : r ∈ (lawWith g (.ask x k) s).support) : ∃ y ∈ (g x s).support, r ∈ (lawWith g (k y.1) y.2).support :=
  (PMF.mem_support_bind_iff ..).1 hr

theorem mem_oracle {H α : Type} [Fintype H] {S : Committing H} {p : S.Code α} {r : α} (hr : r ∈ (S.oracle.law p).support) :
    ∃ h, r ∈ (fixed h p).support := by
  obtain ⟨T, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨fun z => (y.2 z).getD (Classical.arbitrary _), (SeedEngine.Proof.Chain.support_fixed p T y hy).2 _ fun z a e => by simp [e]⟩

variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} (κ : G.Key) (a : G.Frame) (i j l : H)
/-- One of three values by holder, and `z` for all others. -/
def byHolder {A : Type} (x y y' z : A) (k : H) : A := if k = i then x else if k = j then y else if k = l then y' else z
/-- Holders `j` and `l` commit. The program enters `m` for the corrupt holder `i`, forms the root, takes both reveals and gives the list to
`j`. Then the blinds open, and `l` shows its entry. -/
def wholeTally (d d' : G.Own) (m : G.Entry) (s : G.Salt) : G.Caller (Option Prop × Option G.Entry) :=
  .ask (.commit κ j a d) fun h => .ask (.commit κ l a d') fun h' => .ask (.hash (.commit κ i m s)) fun h₀ =>
    .ask (.hash (.root κ (byHolder i j l (some h₀) h h' none))) fun ρ => .ask (.root κ j ρ) fun e => .ask (.root κ l ρ) fun e' =>
      .ask (.list κ j (byHolder i j l (m, s) (e.getD (0, s)) (e'.getD (0, s)) (0, s))) fun ok =>
        .ask (.free a.blind) fun _ => .ask (.give κ l) fun g => .ret (ok, g)
/-- The senders are the corrupt `i` and the honest `j` and `l`, and some ring is in use. -/
structure Trio : Prop where
  senders : ∀ k, k ∈ a.P ↔ k = i ∨ k = j ∨ k = l
  (first : i ∈ G.corrupt) (second : j ∉ G.corrupt) (third : l ∉ G.corrupt) (apart : j ≠ l) (used : a.rings.Nonempty)

variable {κ a i j l} (ok : Trio a i j l) {τ : Type} {src : (x : G.Ask) → τ → PMF (x.Ans × τ)}
  {tight : τ → G.Key → H → G.Frame → G.Own → Prop} {strict : Prop} {h : G.commits.Hash → G.Dg}
include ok in
theorem Trio.honest {k : H} : k ∈ a.P \ G.corrupt ↔ k = j ∨ k = l := by
  rw [mem_sdiff, ok.senders]
  exact ⟨fun e => e.1.resolve_left fun c => e.2 (c ▸ ok.first), fun e => ⟨.inr e, e.elim (· ▸ ok.second) (· ▸ ok.third)⟩⟩
include ok in
theorem Trio.sum {A : Type} [AddCommMonoid A] (φ : H → A) : ∑ k ∈ a.P \ G.corrupt, φ k = φ j + φ l := by
  rw [← sum_pair ok.apart]
  exact sum_congr (Finset.ext fun k => by rw [ok.honest, mem_insert, mem_singleton]) fun _ _ => rfl

theorem mem_commit {d s L r} (o : s.Open κ j a) (hr : r ∈ (fixed h (steps src tight strict (.commit κ j a d) (s, L))).support) :
    ∃ y ∈ (src (.enter κ j a d) L).support, ∃ z, r = (some (h (.commit κ j y.1 z)),
      State.put { s with tight := update s.tight κ (tight L κ j a d) } κ j ⟨a, y.1, z, none, False, False, False⟩, y.2) := by
  simp only [steps, if_pos o] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact ⟨y, hy, z, (PMF.mem_support_pure_iff ..).1 hr⟩

theorem mem_root {s : G.commits.State} {x ρ L r} (e : s.seat κ j = some x) (new : x.root = none ∧ ¬ x.gone)
    (hr : r ∈ (fixed h (steps src tight strict (.root κ j ρ) (s, L))).support) :
    r = (some (x.m, x.salt), s.put κ j { x with root := some ρ, full := s.Others κ x.frame.P j }, L) := by
  simp only [steps, State.reveal, e, if_pos new] at hr
  exact (PMF.mem_support_pure_iff ..).1 hr

theorem put_self {s : G.commits.State} {x} : (s.put κ j x).seat κ j = some x := by simp [State.put]
theorem put_ne {s : G.commits.State} {x} (e : j ≠ l) : (s.put κ l x).seat κ j = s.seat κ j := by simp [State.put, e]

theorem mem_list {s : G.commits.State} {x ρ E L r} (hr : r ∈ (fixed h (steps src tight strict (.list κ j E) (s, L))).support)
    (e : s.seat κ j = some x) (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone)
    (fits : fixed h (Committing.fits κ x.frame ρ (update E j (x.m, x.salt))) = .pure True) (may : s.May κ x) :
    r = (some True, s.put κ j { x with listed := True }, L) := by
  simp only [steps, State.test, e, root, if_pos new, map_eq_pure_bind, Commit.fixed_seq, fits, PMF.pure_bind, eq_true may, implies_true,
    and_self] at hr
  rw [← root] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  exact (PMF.mem_support_pure_iff ..).1 hr

theorem mem_refused {s : G.commits.State} {x ρ E L r} (hr : r ∈ (fixed h (steps src tight True (.list κ j E) (s, L))).support)
    (e : s.seat κ j = some x) (root : x.root = some ρ) (new : ¬ x.listed ∧ ¬ x.gone) (may : ¬ s.May κ x) : r.1 = some False := by
  simp only [steps, State.test, e, root, if_pos new, map_eq_pure_bind, Commit.fixed_seq, eq_false may, imp_false, not_true_eq_false,
    and_false] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  rw [(PMF.mem_support_pure_iff ..).1 hr]

include ok in
/-- The run passes and shows an entry, if the two entries sum to minus `m` and the second commit fixes the sum. -/
theorem whole_run {d d' m z₀} {L₀ : τ} {Good : τ → Prop}
    (two : ∀ y ∈ (src (.enter κ j a d) L₀).support, ∀ y' ∈ (src (.enter κ l a d') y.2).support,
      (∀ c ∈ a.rings, m c + (y.1 c + y'.1 c) = 0) ∧ tight y.2 κ l a d' ∧ ∀ y₃ ∈ (src (.open a.blind) y'.2).support, Good y₃.2)
    {r} (hr : r ∈ (fixed h ((wholeTally κ a i j l d d' m z₀).serve (steps src tight strict) (.start _, L₀))).support) :
    r.1.1 = some True ∧ r.1.2 ≠ none ∧ Good r.2.2 := by
  have ne := ok.apart
  have ne' := ne.symm
  have ij : j ≠ i := fun e => ok.second (e ▸ ok.first)
  have il : l ≠ i := fun e => ok.third (e ▸ ok.first)
  rw [fixed_serve] at hr
  obtain ⟨_, h₁, hr⟩ := mem_ask hr
  obtain ⟨y, hy, z, rfl⟩ := mem_commit ⟨ok.honest.2 (.inl rfl), rfl, ok.used⟩ h₁
  obtain ⟨_, h₂, hr⟩ := mem_ask hr
  obtain ⟨y', hy', z', rfl⟩ := mem_commit ⟨ok.honest.2 (.inr rfl), by simp [State.put, State.start, ne'], ok.used⟩ h₂
  obtain ⟨sum, fix, good⟩ := two y hy y' hy'
  obtain ⟨_, h₃, hr⟩ := mem_ask hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₃
  obtain ⟨_, h₄, hr⟩ := mem_ask hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₄
  obtain ⟨_, h₅, hr⟩ := mem_ask hr
  obtain rfl := mem_root (x := ⟨a, y.1, z, none, False, False, False⟩) (by simp [State.put, ne]) ⟨rfl, id⟩ h₅
  obtain ⟨_, h₆, hr⟩ := mem_ask hr
  obtain rfl := mem_root (x := ⟨a, y'.1, z', none, False, False, False⟩) (by simp [State.put, ne']) ⟨rfl, id⟩ h₆
  obtain ⟨_, h₇, hr⟩ := mem_ask hr
  have lists := trueLists _ G.commits h κ a (byHolder i j l (m, z₀) (y.1, z) (y'.1, z') (0, z₀)) fun c hc => by
    rw [← sum c hc, ← sum_sdiff (s₁ := {i}) (singleton_subset_iff.2 ((ok.senders i).2 (.inl rfl))), sum_singleton, add_comm,
      show a.P \ {i} = {j, l} from Finset.ext fun k => by simp only [mem_sdiff, ok.senders, mem_insert, mem_singleton]; grind, sum_pair ne]
    simp [byHolder, ij, il, ne']
  have e₁ : (fun k => if k ∈ a.P then some (h (.commit κ k (byHolder i j l (m, z₀) (y.1, z) (y'.1, z') (0, z₀) k).1
      (byHolder i j l (m, z₀) (y.1, z) (y'.1, z') (0, z₀) k).2)) else none) =
      byHolder i j l (some (h (.commit κ i m z₀))) (some (h (.commit κ j y.1 z))) (some (h (.commit κ l y'.1 z'))) none := by
    funext k; simp only [byHolder, ok.senders]; split_ifs <;> grind
  have e₂ : update (byHolder i j l (m, z₀) (y.1, z) (y'.1, z') (0, z₀)) j (y.1, z) = byHolder i j l (m, z₀) (y.1, z) (y'.1, z') (0, z₀) :=
    update_eq_self_iff.2 (by simp [byHolder, ij])
  rw [e₁] at lists
  conv at lists => enter [1, 2, 4]; rw [← e₂]
  obtain rfl := mem_list h₇ ((put_ne ne).trans put_self) rfl ⟨id, id⟩ lists
    ⟨fun k hk => by
      rw [(ok.honest.1 (mem_of_mem_erase hk)).resolve_left (ne_of_mem_erase hk)]
      simp [State.put], .inr ⟨by simpa [State.put] using fix, fun k hk => by
      rcases ok.honest.1 hk with e | e <;> simp [e, State.put, ne]⟩⟩
  obtain ⟨_, h₈, hr⟩ := mem_ask hr
  obtain ⟨y₃, hy₃, h₈⟩ := (PMF.mem_support_bind_iff ..).1 h₈
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₈
  obtain ⟨_, h₉, hr⟩ := mem_ask hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₉
  obtain rfl := mem_lawWith_pure.1 hr
  exact ⟨rfl, by simp [State.give, State.put, ne'], good y₃ hy₃⟩

include ok in
/-- **A true tally passes.** Take three senders, one of them corrupt, at `f ≤ 1`. Let the tested values be zero, and let the corrupt entry
be minus the honest terms. Then `j` passes and `l` shows its entry after the opening, both against the honest steps and in the simulation,
which marks no foul. -/
theorem talliesPlay (hides : Hides G.corrupt G.hidden) (many : 2 * f + 1 ≤ #a.P) (d : H → G.Own) (s : G.Salt)
    (zero : ∀ c ∈ a.rings, (d j).e c + (d l).e c = 0) :
    (∀ r ∈ (G.played (wholeTally κ a i j l (d j) (d l) (-((d j).t + (d l).t)) s)).support, r.1 = some True ∧ r.2 ≠ none) ∧
    ∀ r ∈ (G.simulated (wholeTally κ a i j l (d j) (d l) (-((d j).t + (d l).t)) s)).support, r.1.1 = some True ∧ r.1.2 ≠ none ∧ ¬ r.2.2.foul := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨h, hy⟩ := mem_oracle hy
    refine (whole_run ok (Good := fun _ => True) (fun y₁ h₁ y₂ h₂ => ⟨fun c hc => ?_, trivial, fun _ _ => trivial⟩) hy).imp id And.left
    have z := sum_hid wordSpan hides c many (w.1 κ c)
    have z' : ∑ i, w.2 a.blind c i * ((d j).e c + (d l).e c) i = 0 := by rw [zero c hc]; simp
    rw [ok.sum] at z
    rw [(PMF.mem_support_pure_iff ..).1 h₁, (PMF.mem_support_pure_iff ..).1 h₂]
    simp only [real_enter, if_pos hc, Pi.neg_apply, Pi.add_apply, mul_add, sum_add_distrib] at z' ⊢
    linear_combination z + z'
  · obtain ⟨h, hr⟩ := mem_oracle hr
    refine whole_run ok (Good := fun L => ¬ L.foul) (fun y₁ h₁ y₂ h₂ => ?_) hr
    have fair := enters_fair κ a d many [j, l] (by simp [ok.apart]) 0 .start
      (fun k hk => ⟨ok.honest.2 (by simpa using hk), rfl⟩) (fun _ _ _ e => by cases e) id (_, y₂.2)
      ((PMF.mem_support_bind_iff ..).2 ⟨y₁, h₁, (PMF.mem_support_bind_iff ..).2
        ⟨y₂, h₂, mem_lawWith_pure.2 rfl⟩⟩)
    obtain ⟨u₁, -, e₁⟩ := (PMF.mem_support_map_iff ..).1 h₁
    obtain ⟨m₁, rfl⟩ : ∃ m₁, y₁ = (m₁, note .start κ j a (d j) m₁) := ⟨_, e₁.symm⟩
    obtain ⟨u₂, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
    have last : (note (.start : G.Log) κ j a (d j) m₁).Others κ a.P l := fun k hk => by
      obtain rfl := (ok.honest.1 (mem_of_mem_erase hk)).resolve_right (ne_of_mem_erase hk)
      simp [note]
    have z (c) (hc : c ∈ a.rings) : tested (note (.start : G.Log) κ j a (d j) m₁) κ (d l) c = 0 := by
      rw [tested, note_total rfl]
      simpa [Log.total, Log.start, add_comm] using zero c hc
    refine ⟨fun c hc => ?_, ⟨last, (Tallies.tight_iff rfl).2 z⟩, fun y₃ h₃ => ?_⟩
    · have := Tallies.entry_zero (d := d l) ((note (.start : G.Log) κ j a (d j) m₁).total κ (·.2)) u₂ rfl hc last (z c hc)
      rw [note_total rfl, note_total rfl] at this
      simp only [note_total (L := (.start : G.Log)) rfl, this]
      simp [Log.total, Log.start]
      ring
    · simp only [ideal] at h₃
      split at h₃
      · rwa [(PMF.mem_support_pure_iff ..).1 h₃]
      · obtain ⟨β, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₃; exact fair

include ok in
/-- **A false tally fails in the simulation.** If a tested value is not zero in some ring in use, then `j` does not pass, whatever the
corrupt entry is. -/
theorem talliesRefuse (d d' : G.Own) (m : G.Entry) (s : G.Salt) {c} (hc : c ∈ a.rings) (ne : d.e c + d'.e c ≠ 0) :
    ∀ r ∈ (G.simulated (wholeTally κ a i j l d d' m s)).support, r.1.1 = some False := by
  intro r hr
  obtain ⟨h, hr⟩ := mem_oracle hr
  rw [fixed_serve] at hr
  obtain ⟨_, h₁, hr⟩ := mem_ask hr
  obtain ⟨y, hy, z, rfl⟩ := mem_commit ⟨ok.honest.2 (.inl rfl), rfl, ok.used⟩ h₁
  obtain ⟨_, h₂, hr⟩ := mem_ask hr
  obtain ⟨y', -, z', rfl⟩ := mem_commit ⟨ok.honest.2 (.inr rfl), by simp [State.put, State.start, ok.apart.symm], ok.used⟩ h₂
  obtain ⟨u₁, -, e₁⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨m₁, rfl⟩ : ∃ m₁, y = (m₁, note .start κ j a d m₁) := ⟨_, e₁.symm⟩
  have loose : ¬ Committing.Goal.Tight (S := G.commits) ((note (.start : G.Log) κ j a d m₁).goal κ a d') a.rings := fun t => by
    have := (Tallies.tight_iff rfl).1 t c hc
    rw [tested, note_total rfl] at this
    exact ne (by simpa [Log.total, Log.start, add_comm] using this)
  obtain ⟨_, h₃, hr⟩ := mem_ask hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₃
  obtain ⟨_, h₄, hr⟩ := mem_ask hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₄
  obtain ⟨_, h₅, hr⟩ := mem_ask hr
  obtain rfl := mem_root (x := ⟨a, m₁, z, none, False, False, False⟩) (by simp [State.put, ok.apart]) ⟨rfl, id⟩ h₅
  obtain ⟨_, h₆, hr⟩ := mem_ask hr
  obtain rfl := mem_root (x := ⟨a, y'.1, z', none, False, False, False⟩) (by simp [State.put, ok.apart.symm]) ⟨rfl, id⟩ h₆
  obtain ⟨r₇, h₇, hr⟩ := mem_ask hr
  have no := mem_refused h₇ ((put_ne ok.apart).trans put_self) rfl ⟨id, id⟩ fun may =>
    may.2.elim id fun t => loose (by simpa [State.put] using t.1 : _ ∧ _).2
  obtain ⟨_, -, hr⟩ := mem_ask hr
  obtain ⟨_, -, hr⟩ := mem_ask hr
  obtain rfl := mem_lawWith_pure.1 hr
  exact no

/-- **The premises can be met** among four holders with one corrupt. -/
theorem talliesMeet : tallyLone.Ok ∧ Trio trio 0 1 2 ∧ 2 * 1 + 1 ≤ #trio.P :=
  ⟨tallyFour_ok (hides_lone 0), ⟨fun k => by simp [trio], by simp, by simp, by simp, by decide, univ_nonempty⟩, by decide⟩

end RobustTools.Witness.Tally
