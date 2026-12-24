import RobustTables.Proof.Blame.VerdictsTools
import RobustTables.Proof.Sworn.Fits
import RobustTables.Proof.Sworn.Shapes
import RobustTools.Proof.FormsRounds

/-! # Verdicts: one prover -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Verdict
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {s : X.State} {F : X.Front} {u u' : Sim Y C}

/-- With no clash of digests, the answers under the digest of a summary are those on this summary. -/
theorem lined (i : On C' key g s F u) {z : Y.Summary C} (a : Asked g u.note (.summary z)) {l} (h : u.log.said z.prover (more g (.summary z)) l ≠ none) :
    Lined C (u.log.said z.prover (more g (.summary z))) z.prover (pointsOf C' g u z) := by
  obtain ⟨z', -, b, e, -, k⟩ := i.up.said _ _ l h
  obtain rfl : z' = z := by
    by_contra c
    exact i.good (.inl ⟨_, b, _, a, fun x => c (by cases x; rfl), nofun, congrArg some e⟩)
  exact k
theorem proper_of {l c} (h : Placed (X := X) l c) : Proper' c := by
  rcases c with _ | _ | _
  exacts [trivial, trivial, h.2.1]
variable (K : Kit X Y C C' ε)
include K
theorem Kit.few : #C ≤ p.f := K.fine.card ▸ card_le_card K.fine.sub
/-- All honest holders answer. -/
theorem Kit.answers {z : Y.Summary C} {σ a} (h : Runs C' Q key g (each p.N fun l => if l ∈ univ \ C then Ledger.does (.answer l z σ) else pure none) u a u')
    (i : On C' key g s F u) (stands : Y.Stands F z.sources) (valid : Checks.Valid (G := (Y.accounting C).toChecks) z.claim)
    (straight : Checks.Straight (G := (Y.accounting C).toChecks) z.claim) (len : z.talk.length = Checks.depth (G := (Y.accounting C).toChecks) z.claim + 2)
    (pass : Passes u.book z.prover (textOf g z) σ) :
    On C' key g s F u' ∧ More u u' ∧ ∀ l ∉ C, ∃ v, a l = some v ∧ u'.log.said z.prover (more g (.summary z)) l = some v := by
  have := path_each_grow (I := fun w : Sim Y C => On C' key g s F w ∧ Passes w.book z.prover (textOf g z) σ) (L := More) More.refl (fun _ _ _ => More.trans)
    (P := fun l (a : Option Y.Vals) w => l ∉ C → ∃ v, a = some v ∧ w.log.said z.prover (more g (.summary z)) l = some v) (μ := fun _ => 0) (w := fun _ => 0)
    (fun l a w w' k m hl => (k hl).imp fun v e => ⟨e.1, m.said _ _ _ _ e.2⟩) (fun l w a w' i h => ?_) h ⟨i, pass⟩
  · exact ⟨this.1.1, this.2.1, this.2.2.1⟩
  rcases path_ite.1 h with ⟨m, h⟩ | ⟨m, rfl, rfl⟩
  · have h := path_call.1 h
    obtain ⟨e₁, -, e₃, k⟩ := K.answer p X Y C C' Q ε key g K.fine K.ok w w' l z σ a i.1.up h.1
    obtain ⟨b, c⟩ := K.step h i.1 trivial e₃ (congrArg (·.1.1) e₁)
    refine ⟨⟨b, c.passes i.2⟩, c, fun hl => ?_, le_rfl⟩
    obtain ⟨v, d, e, -⟩ := (k hl (i.1.front ▸ stands) valid straight len i.2).resolve_left h.2
    exact ⟨v, d, e⟩
  · exact ⟨i, .refl _, fun hl => (m (mem_sdiff.2 ⟨mem_univ _, hl⟩)).elim, le_rfl⟩
/-- The quorum gives the values of the polynomials through the honest answers. -/
theorem Kit.values {a : p.Party → Option Y.Vals} {w : (c : Ring) → p.Party → Y.carrier c} (lies : ∀ c, Lies (Y.points c) Set.univ p.f (w c))
    (h : ∀ l ∉ C, ∃ v, a l = some v ∧ ∀ c, w c l = v c) :
    let T := Ledger.quorum a fun T => ∀ c, Firm.Fits (Y.points c) T fun l => (a l).getD 0 c
    T ≠ ∅ ∧ ∀ l c, valueAt (Y.points c) ((Y.points c).x l) T (fun l => (a l).getD 0 c) = w c l := by
  have q (c) := K.quorum p _ (Y.points c) C (w c) (fun l => (a l).getD 0 c) K.fine.ok.holders.1 K.few (lies c) fun l hl => by
    obtain ⟨v, e, e'⟩ := h l hl
    rw [e, e']; rfl
  have ex : ∃ T : Finset p.Party, 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Firm.Fits (Y.points c) T fun l => (a l).getD 0 c :=
    ⟨univ \ C, (q .key).1.1, fun l hl => by obtain ⟨v, e, -⟩ := h l (mem_sdiff.1 hl).2; simp [e], fun c => (q c).1.2⟩
  intro T
  obtain ⟨a₁, -, a₃⟩ : 2 * p.f + 1 ≤ #T ∧ (∀ l ∈ T, a l ≠ none) ∧ ∀ c, Firm.Fits (Y.points c) T fun l => (a l).getD 0 c := by
    have := ex.choose_spec
    rwa [show ex.choose = T from (dif_pos ex).symm] at this
  exact ⟨fun e => by simp [e] at a₁, fun l c => ((q c).2 T a₁ (a₃ c)).1 l⟩
/-- If the points of a corrupt prover are zero on a chain that is caught, its claim is true. -/
theorem Kit.true_of (i : On C' key g s F u) {j l c d t} (hj : j ∈ C) (placed : Placed l c) (laid : ∀ x ∈ l, Laid s.2.1.desk x) (named : u.chains.2 (j, c) ≠ none)
    (leads : Leads u.chains.1 (j, c) (more g (.name j c)) d t)
    (len : t.length = Checks.depth (G := (Y.accounting C).toChecks) (statementOf Y (low g) u.state.1 j c) + 2)
    (zero : ∀ r, pointsOf C' g u (summaryAt g u.state.1 j c t) j r = 0) : True' C' key (low g) s j c := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 named
  obtain rfl := (i.up.vals _ _ hv).2 (proper_of placed)
  have valid := (shapes p X Y C C' ε (low g) u.state.1 j c K.fine K.ok).1
  have safe : Safe' j _ _ t := by_contra fun n => i.good (.inr (.inl ⟨_, _, _, _, _, leads, hv, n⟩))
  have free := (RobustTools.Proof.accountRounds _ _ t _ K.ok.fine.1 valid ((safe valid).1 hj)).1
  obtain ⟨-, -, f₃, f₄⟩ := fits p X Y C C' ε (streams u.oath).2 K.fine K.ok
  refine (calm_true i.calm _ j c).1 (K.converse p X Y C C' 0 ε key g K.fine K.ok u.state l j c (streams u.oath).1
    ((trueVal C' key g u (j, c)).2 (more g (.name j c))) (fun r => Checks.said (G := (Y.accounting C).toChecks) t r 0) i.up.kept placed
    (fun x hx => (calm_laid i.calm x).2 (laid x hx)) (fun _ => rfl) fun r => by_contra fun n => free ⟨valid, len, r, n, ?_⟩)
  obtain ⟨y, y₁, y₂⟩ := f₄ j (sourcesOf c) (more g (.name j c)) (statementOf Y (low g) u.state.1 j c) t
    (worldOf key (low g) (keysIn g) u.state.1 u.state.2.2 (sourcesOf c) (streams u.oath).1) (more g (.summary (summaryAt g u.state.1 j c t)))
  have e := congrFun (f₃ (summaryAt g u.state.1 j c t) key (low g) (keysIn g) u.state.1 u.front u.state.2.2 (streams u.oath).1
    (more g (.summary (summaryAt g u.state.1 j c t))) i.up.tracks.1 i.up.tracks.2.1 j hj) r
  obtain ⟨q, -, q₁, q₂⟩ := y₁ r
  have := (y₂ 0 j r).symm.trans (e.trans (zero r))
  rwa [show y j r = 0 from (q₂ j trivial).symm.trans q₁, add_zero, Fitting.masked_mem _ _ _ _ hj] at this
/-- The verdict on one prover. -/
theorem Kit.verdict {Z : Y.Cheats C} {j l c m} {N N' : Y.Net Z.σ} {r} (h : Runs C' Q key g (Ledger.verdict Z j c m N) u (r, N') u') (i : On C' key g s F u)
    (front : N.front = F) (off : N.off ⊆ C) (named : ∀ y, F.names (some y) ≠ none → y ∈ N.fixed) (shown : ∀ j ∈ C, j ∈ u.book.shown)
    (placed : Placed l c) (laid : ∀ x ∈ l, Laid s.2.1.desk x) (given : j ∉ C → Y.Stands F (sourcesOf c) ∧ ∃ t, m.1 = t.map (·.1) ∧ Given g u j c t m.2) :
    On C' key g s F u' ∧ More u u' ∧ N'.front = F ∧ N'.fixed = N.fixed ∧ N'.off ⊆ C ∧ (j ∉ C → r = some True) ∧
      (j ∈ C → ∀ t ∈ r, t → True' C' key (low g) s j c) ∧ (r ≠ none → u.count.2.2 + 1 ≤ u'.count.2.2) := by
  rcases path_ite.1 h with ⟨n, e, rfl⟩ | ⟨stands, h⟩
  · cases e
    exact ⟨i, .refl _, front, rfl, off, fun hj => (n (front ▸ (given hj).1)).elim, fun _ => nofun, fun x => (x rfl).elim⟩
  rw [not_not, front] at stands
  simp only [path_bind, path_map] at h
  obtain ⟨_, u₁, ⟨_, h₁, rfl⟩, st, u₂, h₂, t, u₃, h₃, h⟩ := h
  obtain ⟨i₁, m₁, rfl⟩ := K.statement h₁ i
  obtain ⟨i₂, m₂, rfl, -, s₂⟩ := K.ask (z := .name j c) nofun h₂ i₁ (by show Y.Stands _ _; rw [i₁.front]; exact stands)
  have rec₂ := (K.recorded p X Y C C' Q ε key g K.fine K.ok _ _ _ _ s₂).2.2.2.2
  have val₂ : u₂.chains.2 (j, c) ≠ none := by rw [rec₂]; dsimp only; rw [update_self]; cases u₁.chains.2 _ <;> simp
  have cell : u₂.chains.1 (.name (j, c)) = some (more g (.name j c)) := by
    have b : u₂.chains.1 (.name (j, c)) ≠ none := by rw [rec₂]; dsimp only; rw [update_self]; cases u₁.chains.1 _ <;> simp [full]
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
    exact hy.trans (i₂.up.table _ _ hy).symm
  have same {w : Sim Y C} (k : On C' key g s F w) : statementOf Y (low g) N.front j c = statementOf Y (low g) w.state.1 j c :=
    statement_congr (front ▸ k.names) ..
  simp only [Option.getD_some] at h₃ h
  obtain ⟨i₃, m₃, whole, again⟩ := K.talk _ h₃ i₂ (.base cell)
  have m₃' := (m₁.trans m₂).trans m₃
  have honest (hj : j ∉ C) : ∃ t', t = some t' ∧ Given g u₃ j c t' m.2 := by
    obtain ⟨-, t', e, k⟩ := given hj
    obtain ⟨d, hd⟩ := k.leads
    exact ⟨t', again t' d (by rw [same i]; exact k.length) e hd (by rw [same i]; exact k.goes), given_more i i₃ m₃' k⟩
  rcases t with _ | t
  · obtain ⟨e, rfl⟩ := h
    cases e
    exact ⟨i₃, m₃', front, rfl, off, fun hj => (by obtain ⟨_, e, -⟩ := honest hj; cases e), fun _ => nofun, fun x => (x rfl).elim⟩
  obtain ⟨⟨d, leads⟩, len⟩ := whole t rfl
  simp only [Option.elim_some, path_bind] at h
  obtain ⟨sm, u₄, h₄, k, u₅, h₅, h⟩ := h
  obtain ⟨i₄, m₄, rfl, note, -⟩ := K.ask (z := .summary _) nofun h₄ i₃ trivial
  obtain ⟨i₅, m₅, rfl, count⟩ := K.keys h₅ i₄
  have m₅' := (m₃'.trans m₄).trans m₅
  have count' : u.count.2.2 + 1 ≤ u₅.count.2.2 := le_trans (Nat.succ_le_succ (m₃'.trans m₄).count) count
  have text {w : Sim Y C} (k : On C' key g s F w) : summaryAt g w.state.1 j c t =
      ⟨j, sourcesOf c, more g (.name j c), statementOf Y (low g) N.front j c, t, fun _ => [], fun _ => (0, 0)⟩ := by rw [summaryAt, same k]
  rw [← text i₃] at h note
  rcases path_ite.1 h with ⟨pass, h⟩ | ⟨fail, e, rfl⟩
  swap
  · cases e
    refine ⟨i₅, m₅', front, rfl, off, fun hj => (fail ?_).elim, fun _ => nofun, fun x => (x rfl).elim⟩
    obtain ⟨_, e, k⟩ := honest hj
    cases e
    exact (m₄.passes k.passes).1
  simp only [Ledger.gather, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, u₆, h₆, ⟨b, N₁⟩, u₇, h₇, rfl, rfl⟩, e, rfl⟩ := h
  obtain ⟨valid, straight, -⟩ := shapes p X Y C C' ε (low g) u₃.state.1 j c K.fine K.ok
  obtain ⟨i₆, m₆, said⟩ := K.answers (z := summaryAt g u₃.state.1 j c t) h₆ i₅ stands valid straight
    (show t.length = Checks.depth (G := (Y.accounting C).toChecks) (statementOf Y (low g) u₃.state.1 j c) + 2 by rw [← same i₃]; simpa using len) (by
    by_cases hj : j ∈ C
    · exact ⟨by rw [m₅.key]; exact pass, .inl (m₅'.shown (shown j hj))⟩
    · obtain ⟨_, e, k⟩ := honest hj
      cases e
      exact (m₄.trans m₅).passes k.passes)
  obtain ⟨i₇, m₇, o, T, eN⟩ := K.tell h₇ i₆ front named
  obtain rfl : N₁ = _ := eN
  obtain ⟨x, hx⟩ : (univ \ C).Nonempty := card_pos.1 (by
    have := (K.quorum p _ (Y.points .key) C 0 0 K.fine.ok.holders.1 K.few ⟨0, by simp⟩ fun _ _ => rfl).1.1; omega)
  obtain ⟨v, -, hv⟩ := said x (mem_sdiff.1 hx).2
  have line := lined i₇ (z := summaryAt g u₃.state.1 j c t) (((m₅.trans m₆).trans m₇).note (by rw [note]; exact List.mem_cons_self))
    (l := x) (by rw [m₇.said _ _ _ _ hv]; nofun)
  choose w lies onC atJ onSaid using line
  obtain ⟨ne, value⟩ := K.values (a := fun l => if l ∈ univ ∩ C then b l else a l) lies fun l hl => by
    obtain ⟨v, e, e'⟩ := said l hl
    exact ⟨v, by rw [if_neg (by simp [hl]), e], fun c => (onSaid c l v (m₇.said _ _ _ _ e')).2⟩
  obtain ⟨er, eN⟩ := Prod.mk.inj e
  rw [if_neg ne] at er
  subst er eN
  refine ⟨i₇, (m₅'.trans m₆).trans m₇, front, rfl, union_subset off fun l hl => by_contra fun c => ?_,
    fun hj => congrArg some (eq_true fun c => (value j c).trans (atJ c hj)), fun hj x hx zero => ?_, fun _ => count'.trans (m₆.trans m₇).count⟩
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
    refine K.true_of i₇ hj placed laid (by rw [m'.vals _ _ hv]; nofun) (leads.mono (((m₄.trans m₅).trans m₆).trans m₇).table)
      (by rw [← same i₇]; simpa using len) fun r => ?_
    rw [text i₇, ← text i₃, ← onC r j hj, ← value j r]
    exact zero r

end Verdict
end RobustTables.Blame
