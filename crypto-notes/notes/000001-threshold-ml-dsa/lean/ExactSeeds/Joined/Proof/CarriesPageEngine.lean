import ExactSeeds.Joined.Proof.CarriesPageMid
/-! # A call of the simulated engine does not raise the worth, after an earlier batch -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

namespace Data
variable (D : Data)
abbrev Mid := D.S.Pages (D.h _) × D.Low
/-- Only the two batches have a page. -/
def Paged (pages : D.S.Pages (D.h _)) : Prop := ∀ rid y, rid ≠ D.old → pages rid = some y → D.Is rid ∧ y.R.req.prog = D.P
/-- The openings: those of the page, or uniform ones if there is none yet. -/
def opened (pages : D.S.Pages (D.h _)) : PMF Batch.Opened :=
  (D.ν.bind fun p => if p.2 = D.old then none else pages p.2).elim (Batch.openings D.S.D.batch D.z.r) fun y => .pure y.o
def Ψ (u : D.Mid) : ℝ≥0∞ := if D.Paged u.1 then mean (D.opened u.1) (D.Φ · u.2) else ⊤

variable {D} (w : D.Keeper) (ends : D.S.Table → ℕ → D.S.E.Dg → D.S.E.Str → D.S.Offer (D.h _) → Prop) (want : Option D.S.E.Dg)
theorem opened_at {pages rid} (is : D.Is rid) (ne : rid ≠ D.old) :
    D.opened pages = (pages rid).elim (Batch.openings D.S.D.batch D.z.r) fun y => .pure y.o := by
  obtain ⟨p, e, rfl⟩ := is
  rw [opened, show D.ν = some p from e, Option.bind_some, if_neg ne]
theorem opened_old (pages y) : D.opened (update pages D.old y) = D.opened pages := by
  unfold opened
  congr 2
  funext p
  split_ifs with c
  exacts [rfl, update_of_ne c ..]
theorem exists_kept {μ : PMF Batch.Opened} {u : D.Low} (h : mean μ (D.Φ · u) ≠ ⊤) : ∃ o, D.Kept o u := by
  by_contra! c
  exact h ((mean_congr _ fun o _ => if_neg (c o)).trans (mean_const ..))
/-- A program that keeps the pages. -/
theorem keeps_pages {Q α : Type} {R : Q → Type} {g : (c : Q) → D.Low → PMF (R c × D.Low)} {p : Prog Q R (α × D.S.Pages (D.h _))}
    {pages} (ok : D.Paged pages) (h : ∀ o, Lasts g (D.Φ o) p fun r => r.2 = pages) (u : D.Low) :
    mean (lawWith g p u) (fun r => D.Ψ (r.1.2, r.2)) ≤ mean (D.opened pages) (D.Φ · u) :=
  le_trans (mean_mono _ fun r _ => by
    split
    · rename_i e; rw [e]; exact (if_pos ok).le
    · exact le_top) (Page.Lasts.mean h _ u)

theorem simulator_le (c : D.S.E.Adv) {pages} (ok : D.Paged pages) (u : D.Low) :
    mean (lawWith (side w ends want) (Prep.simulator D.K D.L D.S.D.A D.S.matching c pages) u) (fun r => D.Ψ (r.1.2, r.2)) ≤
      mean (D.opened pages) (D.Φ · u) := by
  have pass {c : Prep.Ask D.S.E (D.S.ρ (D.h _))} (p : Plain c) := keeps_pages (p := (·, pages) <$> call (R := Prep.Ask.Ans) c) ok
    (fun _ => ((side_plain w ends want p).mono fun _ _ => rfl).map) u
  have rest : mean (lawWith (side w ends want) (call (R := Prep.Ask.Ans) .look >>= fun s : D.S.E.Func =>
      match (about s c).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
      | none => ((adversary D.S.matching c (mix s pages)).via fun z => call (R := Prep.Ask.Ans) (.hash z)) >>= fun x =>
        handed c s x.2 (pure ()) >>= fun _ => pure (x.1, pages)
      | some (rid, R) => (pages rid).elim (sample (opens D.K D.L D.S.D.A s rid R)) pure >>= onPage c s pages rid) u)
      (fun r => D.Ψ (r.1.2, r.2)) ≤ mean (D.opened pages) (D.Φ · u) := by
    by_cases top : mean (D.opened pages) (D.Φ · u) = ⊤
    · exact le_top.trans top.ge
    obtain ⟨o, k⟩ := exists_kept top
    have look : side w ends want .look u = .pure (Prep.bare u.1.state.1, u) := PMF.pure_map ..
    rw [mean_lawWith_call_seq, look, mean_pure]
    split
    · exact keeps_pages ok (fun o => (play_lasts w ends want c _).bind fun _ _ =>
        (handed_lasts w ends want _ _ _ _ fun _ _ _ _ _ _ => .pure trivial).bind fun _ _ => .pure rfl) u
    rename_i rid R e
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rid, at', R, hR, -, rfl, rfl⟩ := e
    obtain ⟨B, hB, eR⟩ := Option.map_eq_some_iff.1 hR
    by_cases ne : rid = D.old
    · subst ne
      refine le_trans (mean_mono _ fun r _ => ?_) (Page.Lasts.mean (P := fun r => ∃ y', r.2 = update pages D.old (some y'))
        (fun o => Lasts.bind (P := fun _ => True) ?_ fun y _ =>
          (onPage_lasts w ends want c _ pages _ y (fun ne => (ne rfl).elim) at').mono fun _ h => h.imp fun _ h => h.1) _ u)
      · split
        swap
        · exact le_top
        obtain ⟨y', e⟩ := ‹∃ _, _›
        have ok' : D.Paged (update pages D.old (some y')) := fun r z ne hz => ok r z ne ((update_of_ne ne _ pages).symm.trans hz)
        rw [e, Ψ, if_pos ok', opened_old]
      · cases pages D.old
        exacts [.sample _, .pure trivial]
    obtain ⟨is, prog, -⟩ := k.records _ _ ne hB
    have page (y : Prep.Page D.K) (p : y.R.req.prog = D.P) :
        mean (lawWith (side w ends want) (onPage c (Prep.bare u.1.state.1) pages rid y) u) (fun r => D.Ψ (r.1.2, r.2)) ≤
          D.Φ y.o u := by
      refine le_trans (mean_mono _ fun r _ => ?_) (onPage_lasts w ends want c _ pages rid y (fun _ => ⟨rfl, p⟩) at' u)
      split
      swap
      · exact le_top
      obtain ⟨y', e, eo, p'⟩ := ‹∃ _, _›
      have ok' : D.Paged (update pages rid (some y')) := fun r z nr hz => by
        by_cases c : r = rid
        · subst c; cases (update_self r _ pages).symm.trans hz; exact ⟨is, p' ▸ p⟩
        · exact ok r z nr ((update_of_ne c _ pages).symm.trans hz)
      rw [e, Ψ, if_pos ok', opened_at is ne]
      simp only [update_self, ← eo]
      exact (mean_pure ..).le
    rw [opened_at is ne]
    cases hy : pages rid with
    | some y => exact (page y (ok _ _ ne hy).2).trans (Eq.ge (mean_pure ..))
    | none =>
      have prog : R.req.prog = D.P := eR ▸ prog
      have ok := D.set.batches.design
      refine (mean_lawWith_sample_seq ..).le.trans ((mean_opens _ _ _ _ _ _ _ (D.Φ · u) ⟨ExactSeeds.Proof.forms.1,
        ExactSeeds.Proof.forms.2.2.1 _ ok.most.1 ok.most.2.1, ok.cover⟩ fun y e => page y (e ▸ prog)).trans ?_)
      rw [prog, D.req]; rfl
  cases c with
  | hash z => exact pass (c := .hash z) trivial
  | fix k => exact pass (c := .fix k) trivial
  | points => exact pass (c := .points) trivial
  | go i n => exact pass (c := .go i n) trivial
  | _ =>
    refine le_of_eq_of_le (congrArg (fun p => mean (lawWith _ p u) _) ?_) rest
    unfold Prep.simulator
    dsimp only
    refine congrArg _ (funext fun s => ?_)
    generalize Option.bind _ _ = t
    rcases t with _ | ⟨rid, R⟩ <;> rfl

/-- All that stands below the simulator of the engine. -/
abbrev mid := under (low w ends want) middle
/-- A start is on the input of the batch. -/
def Fair : D.S.E.Both → Prop
  | .inl (.start _ x _) => ∃ rid, D.ν = some (x, rid)
  | _ => True
theorem mid_user {c : D.S.E.User} (ok : Fair (.inl c)) (u : D.Mid) : ∀ r ∈ (mid w ends want (.inl c) u).support, D.Ψ r.2 ≤ D.Ψ u := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
  rw [lawWith_call] at hy'
  obtain ⟨z, hz, rfl⟩ := mem_under hy'
  unfold Ψ
  dsimp only
  split_ifs
  swap
  · exact le_rfl
  refine mean_mono _ fun o _ => ?_
  by_cases k : D.Kept o u.2
  · exact user_calm w ends want c (fun _ _ _ e => by subst e; exact ok) u.2 k z hz
  · exact le_top.trans (if_neg k).ge
theorem mid_le (c : D.S.E.Both) (ok : Fair c) (u : D.Mid) : mean (mid w ends want c u) (fun r => D.Ψ r.2) ≤ D.Ψ u := by
  rcases c with c | c
  · exact mean_le _ (mid_user w ends want ok u)
  by_cases p : D.Paged u.1
  swap
  · exact le_top.trans (if_neg p).ge
  rw [Ψ, if_pos p]
  refine le_trans (le_of_eq ?_) (simulator_le w ends want c p u.2)
  rw [mid, under, mean_map, middle, lawWith_via]
  simp only [lawWith_call]

theorem only_acts {α : Type} (p : D.S.E.Acts α) : Only Fair (SeedEngine.Setting.acts p) :=
  (Only.all (ok := fun _ => True) (fun _ => trivial) p).via fun _ _ => .call trivial
theorem only_front (c : D.S.E.Call) (ok : ∀ i x p, c = .start i x p → ∃ rid, D.ν = some (x, rid)) (sim) :
    Only Fair (SeedEngine.Setting.frontBy D.S.X D.S.matching D.S.sampled c sim) := by
  cases c with
  | start i x p =>
    refine ⟨ok i x p rfl, fun a => ?_⟩
    rcases a with _ | ⟨rid, n⟩
    exacts [trivial, (only_acts _).map _]
  | fix | aside | verdict => exact only_acts _
  | join | reply => exact ⟨trivial, fun _ => only_acts _⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
variable (D) in
/-- The worth of a state of the reduction over the ideal game. -/
def Θ (k : D.Keeper) (u : Under D.J D.h) : ℝ≥0∞ := D.Ψ (k.inner.pages, k.inner.desk, u)
theorem law_engine (k : D.Keeper) (c : D.S.E.Call) (u : Under D.J D.h) : lawWith D.below (k.engine D.W c) u =
    (lawWith (mid k (Ends k.inner.desk.state.1 k.inner.pages) (wanted k.inner.sim c)) (SeedEngine.Setting.frontBy D.S.X D.S.matching D.S.sampled c k.inner.sim)
      (k.inner.pages, k.inner.desk, u)).map fun r => ((r.1.1, { k with inner := ⟨r.1.2, r.2.1, r.2.2.1⟩ }), r.2.2.2) :=
  ext_mean fun φ => by
    have e : layers c k.inner = (SeedEngine.Setting.frontBy D.S.X D.S.matching D.S.sampled c k.inner.sim).serve middle k.inner.pages := by unfold layers; congr 1
    rw [Clerk.engine, simulate, e, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_map]
theorem engine_le (k : D.Keeper) (c : D.S.E.Call) (ok : ∀ i x p, c = .start i x p → ∃ rid, D.ν = some (x, rid)) (u) :
    mean (lawWith D.below (k.engine D.W c) u) (fun r => D.Θ r.1.2 r.2) ≤ D.Θ k u := by
  rw [law_engine, mean_map]
  exact (only_front c ok _).potential (Inv := fun _ => True) (Ψ := D.Ψ) (fun _ _ _ _ _ _ => trivial)
    (fun c s f _ => mid_le _ _ _ c f s) trivial
/-- A start asks nothing of the ideal game, and does not raise the worth on any path. -/
theorem engine_start (k : D.Keeper) (i x p) (ok : ∃ rid, D.ν = some (x, rid)) (u) :
    ∀ r ∈ (lawWith D.below (k.engine D.W (.start i x p)) u).support, D.Θ r.1.2 r.2 ≤ D.Θ k u ∧ r.2 = u := by
  have only : Only (fun c : D.S.E.Both => c = .inl (.start i x p)) (SeedEngine.Setting.frontBy D.S.X D.S.matching D.S.sampled (.start i x p) k.inner.sim) := by
    refine ⟨rfl, fun a => ?_⟩
    rcases a with _ | ⟨rid, n⟩
    · trivial
    · refine Only.map _ ?_
      unfold SeedEngine.Setting.acts SeedEngine.Setting.simulator
      dsimp only
      split
      exacts [trivial, fun _ => trivial]
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [law_engine] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact only.inv (Inv := fun s => D.Ψ s ≤ D.Θ k u) (fun c s e i y hy => by subst e; exact (mid_user _ _ _ (c := .start _ x p) ok s y hy).trans i)
      le_rfl y hy
  · refine Only.inv (ok := fun _ => False) (Inv := (· = u)) ?_ (fun _ _ f => f.elim) rfl r hr
    unfold Clerk.engine simulate layers
    refine Only.map _ (Only.map _ (Only.serve (ok := fun c => c = Sum.inl (User.start i x p)) (only.serve (fun c _ e => ?_) _)
      (fun c d e => ?_) _))
    · subst e; exact ⟨rfl, fun _ => trivial⟩
    subst e
    refine Only.map _ (Only.serve (ok := fun z => z = Hash.name x) (Only.map _ ?_) (fun z d e => ?_) _)
    · simp only [user]
      split
      exacts [.pure _, .ite ⟨rfl, fun _ => trivial⟩ (.pure _)]
    · subst e
      unfold answers
      split
      exacts [.pure _, ((Only.sample _).map _).map _]
/-- The answer to a call of the oracle stands in the table. -/
theorem engine_hash (k : D.Keeper) (z) (u) :
    ∀ r ∈ (lawWith D.below (k.engine D.W (.hash z)) u).support, r.1.2.inner.desk.table z = some r.1.1 := by
  intro r hr
  rw [law_engine] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y₁, h₁, rfl⟩ := mem_lawWith_map.1 hy
  rw [lawWith_call] at h₁
  obtain ⟨y₂, h₂, rfl⟩ := mem_under h₁
  simp only [middle, Prep.simulator, via_map, via_call] at h₂
  obtain ⟨y₃, h₃, rfl⟩ := mem_lawWith_map.1 h₂
  rw [lawWith_call] at h₃
  obtain ⟨y₄, h₄, rfl⟩ := mem_under h₃
  simp only [base, preparing, serve_map, serve_call] at h₄
  obtain ⟨y₅, h₅, rfl⟩ := mem_lawWith_map.1 h₄
  obtain ⟨y₆, h₆, rfl⟩ := mem_lawWith_map.1 h₅
  exact (answers_same k _ z _ _ y₆ h₆).2.2
end Data
end ExactSeeds.Joined.Proof.Carry.Paging
