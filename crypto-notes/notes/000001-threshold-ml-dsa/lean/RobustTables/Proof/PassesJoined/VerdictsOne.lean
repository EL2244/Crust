import RobustTables.Proof.PassesJoined.VerdictsTools
import RobustTables.Proof.Joined.Game.Fits
import RobustTables.Proof.Joined.FormsRounds

/-! # Verdicts: one prover -/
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
set_option linter.unusedSectionVars false
namespace Verdict
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {s : X.State} {F : X.Front} {O : Set Name} {u u' : Sim J C}

/-- With no clash of digests, the answers under the digest of a summary are those on this summary. -/
theorem lined (i : On U w key g s F O u) {z : J.Summary C} (a : Asked g u.note (.summary z)) {l} (h : u.log.said z.prover (more g (.summary z)) l ≠ none) :
    Blame.Lined (Y := J.Y) C (u.log.said z.prover (more g (.summary z))) z.prover (pointsOf U g u z) := by
  obtain ⟨z', -, b, e, -, k⟩ := i.up.said _ _ l h
  obtain rfl : z' = z := by
    by_contra c
    exact i.good (.inl ⟨_, b, _, a, fun x => c (by cases x; rfl), nofun, congrArg some e⟩)
  exact k
variable (K : Kit J C U ε)
include K
theorem Kit.few : #C ≤ p.f := K.fine.card ▸ card_le_card K.fine.sub
/-- All honest holders answer. -/
theorem Kit.answers {z : J.Summary C} {σ a} (h : Runs' U w Q key g (each p.N fun l => if l ∈ univ \ C then Knit.does (.answer l z σ) else pure none) u a u')
    (i : On U w key g s F O u) (stands : J.Y.Stands F z.sources) (runs : ∀ n ∈ z.runs, n ∈ O) (caps : Allowed C z.claim)
    (len : z.talk.length = Checks.depth (G := (J.accounting C).toChecks) (flat C z.claim) + 2)
    (pass : Blame.Passes u.book z.prover (textOf g z) σ) :
    On U w key g s F O u' ∧ More u u' ∧ ∀ l ∉ C, ∃ v, a l = some v ∧ u'.log.said z.prover (more g (.summary z)) l = some v := by
  have := Blame.Verdict.path_each_grow (I := fun v : Sim J C => On U w key g s F O v ∧ Blame.Passes v.book z.prover (textOf g z) σ) (L := More) More.refl (fun _ _ _ => More.trans)
    (P := fun l (a : Option J.Y.Vals) v => l ∉ C → ∃ y, a = some y ∧ v.log.said z.prover (more g (.summary z)) l = some y) (μ := fun _ => 0) (w := fun _ => 0)
    (fun l a v v' k m hl => (k hl).imp fun y e => ⟨e.1, m.said _ _ _ _ e.2⟩) (fun l v a v' i h => ?_) h ⟨i, pass⟩
  · exact ⟨this.1.1, this.2.1, this.2.2.1⟩
  rcases path_ite.1 h with ⟨m, h⟩ | ⟨m, rfl, rfl⟩
  · have h := path_call.1 h
    obtain ⟨e₁, -, e₃, k⟩ := K.answer p X J C U w Q ε key g K.fine K.ok v v' l z σ a i.1.up h.1
    obtain ⟨b, c⟩ := K.step h i.1 trivial (congrArg (·.1.1.1) e₃) (congrArg (·.1.1.front) e₁)
    refine ⟨⟨b, c.passes i.2⟩, c, fun hl => ?_, le_rfl⟩
    obtain ⟨y, d, e, -⟩ := (k hl (i.1.stands stands runs) caps len i.2).resolve_left h.2
    exact ⟨y, d, e⟩
  · exact ⟨i, .refl _, fun hl => (m (mem_sdiff.2 ⟨mem_univ _, hl⟩)).elim, le_rfl⟩
/-- The quorum gives the values of the polynomials through the honest answers. -/
theorem Kit.values {a : p.Party → Option J.Y.Vals} {y : (c : Ring) → p.Party → J.Y.carrier c} (lies : ∀ c, Lies (J.Y.points c) Set.univ p.f (y c))
    (h : ∀ l ∉ C, ∃ v, a l = some v ∧ ∀ c, y c l = v c) :
    let T := Ledger.quorum a fun T => ∀ c, Firm.Fits (J.Y.points c) T fun l => (a l).getD 0 c
    T ≠ ∅ ∧ ∀ l c, valueAt (J.Y.points c) ((J.Y.points c).x l) T (fun l => (a l).getD 0 c) = y c l := by
  have q (c) := K.quorum p _ (J.Y.points c) C (y c) (fun l => (a l).getD 0 c) K.fine.ok.holders.1 K.few (lies c) fun l hl => by
    obtain ⟨v, e, e'⟩ := h l hl
    rw [e, e']; rfl
  have ex : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Firm.Fits (J.Y.points c) T fun l => (a l).getD 0 c :=
    ⟨univ \ C, (q .key).1.1, fun l hl => by obtain ⟨v, e, -⟩ := h l (mem_sdiff.1 hl).2; simp [e], fun c => (q c).1.2⟩
  intro T
  obtain ⟨a₁, -, a₃⟩ : 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Firm.Fits (J.Y.points c) T fun l => (a l).getD 0 c := by
    have := ex.choose_spec
    rwa [show ex.choose = T from (dif_pos ex).symm] at this
  exact ⟨fun e => by simp [e] at a₁, fun l c => ((q c).2 T a₁ (a₃ c)).1 l⟩
/-- If the points of a corrupt prover are zero on a chain that is caught, its rows are zero. -/
theorem Kit.cleared (i : On U w key g s F O u) {j} {c : J.Matter} {d t} (hj : j ∈ C) (proper : Proper' c)
    (valid : Groups.Valid (G := (J.accounting C).toChecks) (claimOf (low g) u.front j c)) (named : u.chains.2 (j, c) ≠ none)
    (leads : Leads u.chains.1 (j, c) (more g (.name j c)) d t)
    (len : t.length = Checks.depth (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.front j c)) + 2)
    (zero : ∀ r, pointsOf U g u (summaryAt g u.front j c t) j r = 0) : Cleared U g u j c := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 named
  obtain rfl := (i.up.vals _ _ hv).2 proper
  have safe : Safe' j _ _ t := by_contra fun n => i.good (.inr (.inl ⟨_, _, _, _, _, leads, hv, n⟩))
  have free := (joinedRounds _ _ t _ (Knitting.fine_of K.ok).1 valid ((safe valid).1 hj)).1
  obtain ⟨-, -, -, f₄⟩ := Knitting.fits p X J C U ε (streams u.oath).2 K.fine K.ok
  refine ⟨(trueVal U g u (j, c)).2 (more g (.name j c)), fun r => Checks.said (G := (J.accounting C).toChecks) t r 0, fun _ => rfl,
    fun r => by_contra fun n => free ⟨valid, len, r, n, ?_⟩⟩
  obtain ⟨y, y₁, y₂⟩ := f₄ j (sourcesOf c).1 (sourcesOf c).2 (more g (.name j c)) (claimOf (low g) u.front j c) t
    (worldAt g u (sourcesOf c).1 (sourcesOf c).2) (more g (.summary (summaryAt g u.front j c t)))
  obtain ⟨q, -, q₁, q₂⟩ := y₁ r
  have := (y₂ 0 j r).symm.trans (zero r)
  rwa [show y j r = 0 from (q₂ j trivial).symm.trans q₁, add_zero, Knitting.Fitting.masked_mem _ _ _ _ hj] at this
omit K in
theorem cleared_back (i : On U w key g s F O u) (i' : On U w key g s F O u') (m : More u u') {j} {c : J.Matter} (a : J.Y.Stands F (sourcesOf c).1)
    (b : ∀ n ∈ (sourcesOf c).2, n ∈ O) (h : Cleared U g u' j c) : Cleared U g u j c := by
  unfold Cleared at h ⊢
  rwa [world_more i i' m a b, i'.front, ← i.front] at h
/-- The verdict on one prover. -/
theorem Kit.verdict {Z : J.Cheats C} {j} {c : J.Matter} {m} {N N' : J.Net Z.σ} {r} (h : Runs' U w Q key g (Knit.verdict Z j c m N) u (r, N') u') (i : On U w key g s F O u)
    (front : N.front = F) (begun : N.begun = O) (off : N.off ⊆ C) (named : ∀ y, F.names (some y) ≠ none → y ∈ N.fixed) (shown : ∀ j ∈ C, j ∈ u.book.shown)
    (proper : Proper' c) (adm : Allowed C (claimOf (low g) F j c))
    (given : j ∉ C → (J.Y.Stands F (sourcesOf c).1 ∧ ∀ n ∈ (sourcesOf c).2, n ∈ O) ∧ ∃ t, m.1 = t.map (·.1) ∧ Given g u j c t m.2) :
    On U w key g s F O u' ∧ More u u' ∧ N'.front = F ∧ N'.begun = O ∧ N'.fixed = N.fixed ∧ N'.off ⊆ C ∧ (j ∉ C → r = some True) ∧
      (j ∈ C → ∀ t ∈ r, t → (J.Y.Stands F (sourcesOf c).1 ∧ ∀ n ∈ (sourcesOf c).2, n ∈ O) ∧ Cleared U g u j c) ∧ (r ≠ none → u.count.2.2 + 1 ≤ u'.count.2.2) := by
  rcases path_ite.1 h with ⟨n, e, rfl⟩ | ⟨stands, h⟩
  · cases e
    exact ⟨i, .refl _, front, begun, rfl, off, fun hj => (n (by rw [Net.Stands, front, begun]; exact (given hj).1)).elim, fun _ => nofun, fun x => (x rfl).elim⟩
  rw [not_not, Net.Stands, front, begun] at stands
  simp only [path_bind] at h
  obtain ⟨_, u₁, h₁, st, u₂, h₂, t, u₃, h₃, h⟩ := h
  obtain ⟨i₁, m₁, rfl⟩ := K.claimed h₁ i
  obtain ⟨i₂, m₂, rfl, -, s₂⟩ := K.ask (z := .name j c) nofun h₂ i₁ (i₁.stands stands.1 stands.2)
  have rec₂ := (K.recorded p X J C U w Q ε key g K.fine K.ok _ _ _ _ s₂).2.2.2.2
  have val₂ : u₂.chains.2 (j, c) ≠ none := by rw [rec₂]; dsimp only; rw [update_self]; cases u₁.chains.2 _ <;> simp
  have cell : u₂.chains.1 (.name (j, c)) = some (more g (.name j c)) := by
    have b : u₂.chains.1 (.name (j, c)) ≠ none := by rw [rec₂]; dsimp only; rw [update_self]; cases u₁.chains.1 _ <;> simp [full]
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
    exact hy.trans (i₂.up.table _ _ hy).symm
  rw [front] at h₃ h
  have same {v : Sim J C} (k : On U w key g s F O v) : claimOf (low g) F j c = claimOf (low g) v.state.1 j c := claimOf_congr _ k.names ..
  obtain ⟨i₃, m₃, whole, again⟩ := K.talk _ h₃ i₂ (.base cell)
  have m₃' := (m₁.trans m₂).trans m₃
  have honest (hj : j ∉ C) : ∃ t', t = some t' ∧ Given g u₃ j c t' m.2 := by
    obtain ⟨-, t', e, k⟩ := given hj
    obtain ⟨d, hd⟩ := k.leads
    exact ⟨t', again t' d (by rw [same i]; exact k.length) e hd (by rw [same i]; exact k.goes), given_more i i₃ m₃' k⟩
  rcases t with _ | t
  · obtain ⟨e, rfl⟩ := h
    cases e
    exact ⟨i₃, m₃', front, begun, rfl, off, fun hj => (by obtain ⟨_, e, -⟩ := honest hj; cases e), fun _ => nofun, fun x => (x rfl).elim⟩
  obtain ⟨⟨d, leads⟩, len⟩ := whole t rfl
  simp only [Option.elim_some, path_bind] at h
  obtain ⟨sm, u₄, h₄, k, u₅, h₅, h⟩ := h
  obtain ⟨i₄, m₄, rfl, note, -⟩ := K.ask (z := .summary (summaryAt g F j c t)) nofun h₄ i₃ trivial
  obtain ⟨i₅, m₅, rfl, count⟩ := K.keys h₅ i₄
  have m₅' := (m₃'.trans m₄).trans m₅
  have count' : u.count.2.2 + 1 ≤ u₅.count.2.2 := le_trans (Nat.succ_le_succ (m₃'.trans m₄).count) count
  have text {v : Sim J C} (k : On U w key g s F O v) : summaryAt g v.state.1 j c t = summaryAt g F j c t := by rw [summaryAt, summaryAt, same k]
  have signed (hj : j ∉ C) : Blame.Passes u₃.book j (textOf g (summaryAt g F j c t)) m.2 := by
    obtain ⟨_, e, k⟩ := honest hj
    cases e
    exact text i₃ ▸ k.passes
  rcases path_ite.1 h with ⟨pass, h⟩ | ⟨fail, e, rfl⟩
  swap
  · cases e
    exact ⟨i₅, m₅', front, begun, rfl, off, fun hj => (fail (m₄.passes (signed hj)).1).elim, fun _ => nofun, fun x => (x rfl).elim⟩
  simp only [Knit.gather, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, u₆, h₆, ⟨b, N₁⟩, u₇, h₇, rfl, rfl⟩, e, rfl⟩ := h
  obtain ⟨i₆, m₆, said⟩ := K.answers (z := summaryAt g F j c t) h₆ i₅ stands.1 stands.2 adm
    (show t.length = Checks.depth (G := (J.accounting C).toChecks) (flat C (claimOf (low g) F j c)) + 2 by simpa using len) (by
    by_cases hj : j ∈ C
    · exact ⟨by rw [m₅.key]; exact pass, .inl (m₅'.shown (shown j hj))⟩
    · exact (m₄.trans m₅).passes (signed hj))
  obtain ⟨i₇, m₇, o, T, eN⟩ := K.tell h₇ i₆ front begun named
  obtain rfl : N₁ = _ := eN
  obtain ⟨x, hx⟩ : (univ \ C).Nonempty := card_pos.1 (by
    have := (K.quorum p _ (J.Y.points .key) C 0 0 K.fine.ok.holders.1 K.few ⟨0, by simp⟩ fun _ _ => rfl).1.1; omega)
  obtain ⟨v, -, hv⟩ := said x (mem_sdiff.1 hx).2
  have line := lined i₇ (z := summaryAt g F j c t) (((m₅.trans m₆).trans m₇).note (by rw [note]; exact List.mem_cons_self))
    (l := x) (by rw [m₇.said _ _ _ _ hv]; nofun)
  choose y lies onC atJ onSaid using line
  obtain ⟨ne, value⟩ := K.values (a := fun l => if l ∈ univ ∩ C then b l else a l) lies fun l hl => by
    obtain ⟨v, e, e'⟩ := said l hl
    exact ⟨v, by rw [if_neg (by simp [hl]), e], fun c => (onSaid c l v (m₇.said _ _ _ _ e')).2⟩
  obtain ⟨er, eN⟩ := Prod.mk.inj e
  rw [if_neg ne] at er
  subst er eN
  refine ⟨i₇, (m₅'.trans m₆).trans m₇, front, begun, rfl, union_subset off fun l hl => by_contra fun c => ?_,
    fun hj => congrArg some (eq_true fun c => (value j c).trans (atJ c hj)), fun hj x hx zero => ⟨stands, ?_⟩, fun _ => count'.trans (m₆.trans m₇).count⟩
  · obtain ⟨v, e, e'⟩ := said l c
    refine (mem_filter.1 hl).2.elim (fun k => ?_) fun k => k ?_
    · dsimp only at k
      rw [if_neg (by simp [c]), e] at k; cases k
    · funext r
      rw [value l r, (onSaid r l v (m₇.said _ _ _ _ e')).2]
      dsimp only
      rw [if_neg (by simp [c]), e]; rfl
  · cases hx
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 val₂
    have m' := (((m₃.trans m₄).trans m₅).trans m₆).trans m₇
    refine cleared_back i i₇ ((m₅'.trans m₆).trans m₇) stands.1 stands.2 (K.cleared i₇ hj proper (by rw [i₇.front]; exact adm.1) (by rw [m'.vals _ _ hv]; nofun)
      (leads.mono (((m₄.trans m₅).trans m₆).trans m₇).table) (by rw [i₇.front]; simpa using len) fun r => ?_)
    rw [i₇.front, ← onC r j hj, ← value j r]
    exact zero r

end Verdict

end RobustTables.Passes.Onward
