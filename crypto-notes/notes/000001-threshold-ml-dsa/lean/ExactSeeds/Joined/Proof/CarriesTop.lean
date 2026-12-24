import ExactSeeds.Joined.Proof.CarriesTools
import ExactSeeds.Joined.Proof.SignsTop
import ExactSeeds.Joined.Proof.PointsBook
/-! # Honest parties sign on a carried part, from the steps -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
open Classical Finset Function Common Setup Shape
open Shares (Engine)
open Shares.Proof (signedOnly)
open SeedEngine.Setting (real)
open ExactSeeds.Proof.Runs (output)
open LowerBounds.Exact (law)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {z : (J a.2).Second} {k' l : ℕ} {e : ℝ≥0∞}
  {u : Left J h a} {v : Right J h a} {rid g g' : (J a.2).E.Dg} {w : Held (rule J h)} {F : Completes.Outcome → ℝ≥0∞}

theorem short_books (R : Rel H C s u v) (one : OneInput x u.1) (j) : (u.1.party j).books.length ≤ 1 := by
  by_contra c
  obtain ⟨name, -, all⟩ := one
  have n (i) (hi : i < (u.1.party j).books.length) : v.1.number j i = v.1.names.idxOf name :=
    ((R.party j).number (List.getElem?_eq_getElem hi)).trans (by rw [((all j).2 _ (List.getElem_mem hi)).1])
  exact absurd ((R.party j).minds.inj 0 (by omega) 1 (by omega) ((n 0 (by omega)).trans (n 1 (by omega)).symm)) (by omega)
/-- What a book with a result shows of its batch on both sides. -/
theorem behind_book (R : Rel H C s u v) {j n B o} (hB : (u.1.party j).books[n]? = some B) (ho : o ∈ B.out) :
    u.2.2.1.desk.table (.name B.x) = some B.rid ∧ ∃ B' ∈ v.1.inner.desk.state.1.records B.rid, ∃ y ∈ v.1.inner.desk.state.2 B.rid,
      ¬ B'.spoiled ∧ (∃ T ∈ v.2.1.2.batches[v.1.number j n]?, T.going = true) ∧ (J a.2).gives B.x o.shown = y.2 := by
  obtain ⟨-, ⟨Z, hZ, ex, -⟩, -, -, passed, -⟩ := (R.party j).record n B hB
  obtain ⟨Z', held, y, hZ', hv, first, -⟩ := passed o ho
  obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
  obtain ⟨table, parse, -⟩ := R.tidy.named _ _ hZ
  have hv : u.2.2.1.desk.state.2 B.rid = some (held, (J a.2).gives B.x o.shown) := by rw [hv, gives, ← ex, parse]; rfl
  have e₁ := congrArg (·.records B.rid) R.desks.same.2.2.2.2.2
  simp only [hollow, hZ', Option.map_some, Option.map_eq_some_iff] at e₁
  obtain ⟨Z', hZ'', e₁⟩ := e₁
  have e₂ := (R.desks.held B.rid).1
  simp only [hv, Option.map_some, Option.map_eq_some_iff] at e₂
  obtain ⟨y', hy, e₂⟩ := e₂
  refine ⟨ex ▸ table, Z', hZ'', y', hy, fun sp => (show Z.first ≠ none by simp [first]) ((R.tidy.first _ _ hZ).1 ?_).2, ?_, e₂.symm⟩
  · have := congrArg (·.spoiled) e₁
    split_ifs at this with c
    exacts [c, (this ▸ sp :)]
  · have lt : v.1.names.idxOf Z.x < v.2.1.2.batches.length :=
      R.desks.names.2.1 ▸ List.idxOf_lt_length_of_mem (R.desks.names.2.2.2 _ _ hZ)
    rw [(R.party j).number hB, ← ex]
    exact ⟨_, List.getElem?_eq_getElem lt, ((R.desks.stage _ _ (List.getElem?_eq_getElem lt)).2.2.2 _ _ hZ rfl).1.2 (by simp [hv])⟩

variable (H C s x) in
/-- A test of the outcome, on runs with no mark in which the batches have passed. -/
def scored (F : Completes.Outcome → ℝ≥0∞) (g : (J a.2).E.Dg) (g' : Option (J a.2).E.Dg) (o : Option Sig) (u : Left J h a) : ℝ≥0∞ :=
  if u.2.2.2.clash ∨ u.2.2.2.missed then 0 else if Fine x g g' u.1 then F (result H C a s o u.1) else 0
theorem scored_le {d o} : scored H C s x F g d o u ≤ F (result H C a s o u.1) := by unfold scored; split_ifs <;> simp
theorem scored_mark {d o} (m : Mark u) : scored H C s x F g d o u = 0 := if_pos m
theorem scored_off {d o} (m : ¬ Fine x g d u.1) : scored H C s x F g d o u = 0 := by unfold scored; split_ifs; exacts [rfl, rfl]

section Steps
variable (steps : Steps) (stays : Stays) (S : Set J C a k') (X : x.Fits C 1) (Z : z.Fits x l e) (carry : Γ.carry = true)
  (one : ∀ y, F y ≤ 1)
include stays S X Z carry one

/-- The second run. -/
theorem second_le (good : RunSecond) (t : Two x z rid g u.1) (c : Closed x u.1) (took : Bad C 2 u ∨ StartedAt x 1 u.1)
    (R : Bad C 2 u ∨ Rel H C s u v) (laid : Laid H C 2 s x w) (D : Redrawn H C 2 s x z w v) :
    mean (lawWith (left J h H C a s hid) (x.secondRun H (a, image a.2 s) z g g') u) (fun r => scored H C s x F g (some g') r.1 r.2) ≤
      worthAfter rid (fun w' => F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated w'))) (F (signedOnly x.msg none)) v +
        .ofReal G.nodeChance := by
  have books := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u)
    (runs_books (only_map Prod.fst (only_runAt (a, image a.2 s) 1 _ x.repeated)) : Leaves _
      ((x.secondRun H (a, image a.2 s) z g g').serve _ _))
  by_cases b : Bad C 2 u
  · exact (mean_le _ fun r hr => (scored_mark (mark_stays stays S _ (mark_of b (attempts_two X Z t)) r hr)).le).trans zero_le
  replace R := R.resolve_left b
  replace took := took.resolve_left b
  by_cases pass : PassedAt x 1 g' u.1
  swap
  · refine (mean_le _ fun r hr => (scored_off fun f => pass fun j hj => ?_).le).trans zero_le
    exact books r hr j ▸ f.2 g' rfl (fun i hi => (books r hr i).symm ▸ took i hi) j hj
  obtain ⟨j, hj⟩ : x.O.Nonempty := card_pos.1 (by have := S.runs.profile.online; have := X.sets.2.2.1; omega)
  replace hj := X.sets.2.1 hj
  obtain ⟨name, name', order, order', all⟩ := id t
  obtain ⟨B, hB, o, ho, -⟩ := pass j hj
  obtain ⟨table, B', hB', y, hy, sp, ⟨T, hT, going⟩, -⟩ := behind_book R hB ho
  have named i (hi : i ∈ (J a.2).preparers x.y) (B₁ : (J a.2).Book) (h₁ : (u.1.party i).books[1]? = some B₁) : B₁.x = name' := by
    obtain ⟨_, l', e', -, -, -, -, -, later⟩ := (all i).2 hi
    rw [e'] at h₁
    exact (later B₁ (List.mem_of_getElem? (by simpa using h₁))).1
  obtain ⟨B₀, l', e₀, -, ex, er, eq, ⟨o₀, ho₀, -⟩, -⟩ := (all j).2 hj
  have h₀ : (u.1.party j).books[0]? = some B₀ := by rw [e₀]; rfl
  have two : 1 < (u.1.party j).books.length := (List.getElem?_eq_some_iff.1 hB).1
  have apart : v.1.number j 0 ≠ v.1.number j 1 := fun d => absurd ((R.party j).minds.inj 0 (by omega) 1 two d) (by omega)
  have ne : B.rid ≠ rid := fun d => by
    obtain ⟨-, ⟨Z₁, h₁, e₁, -⟩, -⟩ := (R.party j).record 1 B hB
    obtain ⟨-, ⟨Z₀, h₀', e₀', -⟩, -⟩ := (R.party j).record 0 B₀ h₀
    rw [er, ← d, h₁] at h₀'
    cases h₀'
    exact apart (by rw [(R.party j).number hB, (R.party j).number h₀, ← e₁, ← e₀'])
  have first : v.1.number j 1 = 1 := by
    obtain ⟨T₀, l₀, eb, req, -, len, -⟩ := D.batches
    have lt := (List.getElem?_eq_some_iff.1 hT).1
    obtain ⟨-, -, ⟨T₁, h₁, r₁⟩, -⟩ := (R.party j).record 1 B hB
    obtain ⟨_, l', e', -, -, -, -, -, later⟩ := (all j).2 hj
    have rq : B.req = secondOf x z := (later B (List.mem_of_getElem? (by rw [e'] at hB; simpa using hB))).2.1
    rw [eb] at lt h₁
    by_contra c
    have zero : v.1.number j 1 = 0 := by simp at lt; omega
    rw [zero] at h₁
    cases h₁
    have := congrArg (·.attempts) (req.symm.trans r₁)
    simp [rq, onBatch, onName, batchOf, secondOf, X.attempts.1] at this
    exact apart (this.1.symm.trans this.2)
  have le := le_iSup₂_of_le (f := fun r (_ : r ≠ rid) => ⨆ (B ∈ v.1.inner.desk.state.1.records r) (y ∈ v.1.inner.desk.state.2 r)
      (_ : ¬ B.spoiled) (_ : ∃ T ∈ v.2.1.2.batches[1]?, T.going = true), if y.2 .low 0 then
      F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated v.2.1.2.values)) else F (signedOnly x.msg none)) B.rid ne
    (le_iSup₂_of_le B' hB' (le_iSup₂_of_le y hy (le_iSup₂_of_le sp ⟨T, first ▸ hT, going⟩ le_rfl)))
  have same i (B₁ : (J a.2).Book) (h₁ : B₁ ∈ (u.1.party i).books[1]?) (o₁ : (J a.2).E.Result) (ho₁ : o₁ ∈ B₁.out) : (J a.2).gives B₁.x o₁.shown .low 0 ↔ y.2 .low 0 := by
    have hi : i ∈ (J a.2).preparers x.y := by_contra fun n => by rw [(all i).1 n] at h₁; cases h₁
    obtain ⟨table', -, -, y', hy', -, -, gv⟩ := behind_book R h₁ ho₁
    rw [named i hi B₁ h₁, ← named j hj B hB, table] at table'
    rw [← Option.some.inj table', Option.mem_def.1 hy] at hy'
    rw [gv, ← Option.some.inj hy']
  refine (mean_le_add_bad _ (fun r => scored_le.trans (one _)) fun r hr no => ?_).trans (add_le_add ((mean_const _ _).le.trans
    (le_of_eq_of_le (apply_ite (fun o => F (signedOnly x.msg o)) ..) le))
    (good Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry rid g g' w u v R t c pass laid D _ same))
  by_cases b : Bad C 2 r.2
  · exact (scored_mark (mark_of b ((attempts_congr (books r hr)).trans_le (attempts_two X Z t)))).trans_le zero_le
  · exact scored_le.trans_eq (congrArg F (not_not.1 fun d => no ⟨b, d⟩))

variable (H C s x z) in
/-- The worth of the values after the first batch, where `V` bounds the worth of a second attempt. -/
def firstWorth (F : Completes.Outcome → ℝ≥0∞) (V : Held (rule J h) → ℝ≥0∞) (w : Held (rule J h)) : ℝ≥0∞ :=
  if Laid H C 2 s x w then mean (Batch.openings (J a.2).D.batch z.r) fun o =>
    if Early H C 2 s x w then (if o.Gives (J a.2).D.batch 0 z.r .low 0 then V w else F (signedOnly x.msg none))
    else F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.request w)) else 1
variable (H C s hid x z) in
/-- The test after the first run. -/
def later (F : Completes.Outcome → ℝ≥0∞) (rid g : (J a.2).E.Dg) (r : (Option Sig × List Reply) × Left J h a) : ℝ≥0∞ :=
  mean (lawWith (left J h H C a s hid) (if r.1.2.length = 3 then x.again z rid g >>= fun g' =>
    (fun o => (g, some g', o)) <$> x.secondRun H (a, image a.2 s) z g g' else pure (g, none, r.1.1)) r.2)
    fun y => scored H C s x F y.1.1 y.1.2.1 y.1.2.2 y.2
omit stays S X Z carry in
theorem later_le_one (r) : later H C s hid x z F rid g (h := h) r ≤ 1 := mean_le_one _ fun _ => scored_le.trans (one _)

include steps
/-- The second batch and the second run. -/
theorem again_le (good : RunSecond) (takes : Takes) (shapes : Shapes) (page : PageLater) (B : Between H C s x rid g w u v)
    (laid : Laid H C 2 s x w) {V₁ : ℝ≥0∞} (go : ∀ y (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
      mean (law ((scene J h H C 2 a s).vals.go 1 (secondOf x z) y named w))
        (fun w' => F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated w'))) ≤ V₁) {o view} (three : List.length view = 3) :
    later H C s hid x z F rid g ((o, view), u) ≤ mean (Batch.openings (J a.2).D.batch z.r) (fun o =>
      if o.Gives (J a.2).D.batch 0 z.r .low 0 then V₁ else F (signedOnly x.msg none)) + .ofReal G.nodeChance := by
  obtain ⟨drawn, bound⟩ := page Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry rid g w u v B
  let V (w' : Held (rule J h)) := F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated w'))
  refine le_trans ?_ (add_le_add (bound V (F (signedOnly x.msg none)) V₁ go) le_rfl)
  let inner (r : (J a.2).E.Dg × Left J h a) := mean (lawWith (left J h H C a s hid) (x.secondRun H (a, image a.2 s) z g r.1) r.2)
    fun y => scored H C s x F g (some r.1) y.1 y.2
  have c := coupled_until (fun c u v r b => (steps Γ G J h H (fun _ => a.2) C 2 a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (stays Γ G J h H (fun _ => a.2) C 2 a s hid k' S)
    (x.again z rid g) B.rel
    (fun r => if (Two x z rid g r.2.1 ∧ Closed x r.2.1) ∧ (Bad C 2 r.2 ∨ StartedAt x 1 r.2.1) then inner r else 0)
    (fun r => if Redrawn H C 2 s x z w r.2 then worthAfter rid V (F (signedOnly x.msg none)) r.2 + .ofReal G.nodeChance else 1)
    (fun r => by split; exacts [mean_le_one _ fun _ => scored_le.trans (one _), zero_le_one]) fun r r' rel => by
      split_ifs with p d
      · exact second_le stays S X Z carry one good p.1.1 p.1.2 p.2 (rel.imp id (·.2)) laid d
      · exact mean_le_one _ fun _ => scored_le.trans (one _)
      all_goals exact zero_le
  rw [one_mul, add_zero] at c
  rw [later, if_pos three, mean_lawWith_seq, ← mean_add_const]
  refine (mean_mono _ fun r hr => ?_).trans (c.trans (mean_mono _ fun r hr => (if_pos (drawn r hr)).le))
  have took : Bad C 2 r.2 ∨ StartedAt x 1 r.2.1 := (Classical.em (Bad C 2 u)).elim
    (fun b => .inl (lawWith_inv (stays Γ G J h H (fun _ => a.2) C 2 a s hid k' S) _ b r hr))
    fun b => takes Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry rid g w u v B b r hr
  rw [if_pos ⟨left_leaves (shapes Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry rid g u.1 B.one B.closed B.frees) r hr,
    took⟩, mean_lawWith_map]

/-- The first run and all that follows. -/
theorem first_le (first : RunFirst) (good : RunSecond) (takes : Takes) (shapes : Shapes) (page : PageLater)
    {V : Held (rule J h) → ℝ≥0∞} (go : ∀ w, Laid H C 2 s x w → ∀ y (named : ℕ → Vec 6 ℤ),
      (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) → mean (law ((scene J h H C 2 a s).vals.go 1 (secondOf x z) y named w))
        (fun w' => F (signedOnly x.msg (output (E := scene J h H C 2 a s) x.repeated w'))) ≤ V w)
    (P : Prepared x u.1) (tape : u.2.1 = fun _ => none) (named : ∀ j, ∀ B ∈ (u.1.party j).books, B.rid = rid)
    (holds : Passed x g u.1 → Holding x g u) (tied : Tied u.1) (D : Drawn J h H C 2 s x v.2.1.2) (R : Bad C 2 u ∨ Rel H C s u v) :
    mean (lawWith (left J h H C a s hid) (x.firstRun H (a, image a.2 s) g) u) (later H C s hid x z F rid g) ≤
      worth 1 (firstWorth H C s x z F V) (F (none, ∅, ∅)) v + .ofReal G.nodeChance := by
  have few : u.1.attempts C ≤ 2 := (attempts_le P.one).trans (by simp [X.attempts.1])
  have run := only_runAt (J := J a.2) (H := H) (a, image a.2 s) 0
    { Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some ((J a.2).digest g) } x.request
  have books := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u) (runs_books run)
  have marked (r : (Option Sig × List Reply) × Left J h a) (m : Mark r.2) : later H C s hid x z F rid g r = 0 :=
    le_antisymm (mean_le _ fun y hy => (scored_mark (mark_stays stays S _ m y hy)).le) zero_le
  by_cases b : Bad C 2 u
  · exact (mean_le _ fun r hr => (marked r (mark_stays stays S _ (mark_of b few) r hr)).le).trans zero_le
  replace R := R.resolve_left b
  by_cases pass : Passed x g u.1
  swap
  · obtain ⟨j, hj, m⟩ := missed_of (short_books R P.one) pass
    refine (mean_le _ fun r hr => mean_le _ fun y hy => ?_).trans zero_le
    have m' : Missed j g r.2.1 := fun B hB => m B (books r hr j ▸ hB)
    have key : y.1.1 = g ∧ Missed j g y.2.1 := by
      split_ifs at hy
      · obtain ⟨t, ht, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨t', ht', rfl⟩ := mem_lawWith_map.1 hy
        exact ⟨rfl, left_leaves (missed_leaves (only_map _ (only_mono (fun _ => .inl) (only_runAt ..)))
          (left_leaves (missed_leaves (only_again rid g) m') t ht)) t' ht'⟩
      · obtain rfl := mem_lawWith_pure.1 hy
        exact ⟨rfl, m'⟩
    refine (scored_off fun f => ?_).le
    obtain ⟨B, hB, o, ho, d⟩ := f.1 j hj
    exact key.2 B hB o ho (d.trans key.1)
  obtain ⟨j, hj⟩ : x.O.Nonempty := card_pos.1 (by have := S.runs.profile.online; have := X.sets.2.2.1; omega)
  obtain ⟨B, hB, o, ho, -⟩ := pass j (X.sets.2.1 hj)
  obtain ⟨r₀, Z₀, hZ, y, hy, sp, going, same⟩ := one_batch R P.one (j := j) (B := B) (by simp [hB]) ho
  have le : _ ≤ worth 1 (firstWorth H C s x z F V) (F (none, ∅, ∅)) v :=
    le_iSup_of_le r₀ (le_iSup₂_of_le Z₀ hZ (le_iSup₂_of_le y hy (le_iSup₂_of_le sp going le_rfl)))
  by_cases all : ∀ i < 1, y.2 .low i
  swap
  · rw [if_neg all] at le
    obtain ⟨n, hn, no⟩ : ∃ n < 1, ¬ y.2 .low n := by simpa using all
    have := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u)
      (first_refused X S.runs.profile hn (a, image a.2 s) g fun j hj => by
        obtain ⟨B, hB, -⟩ := pass j (X.sets.2.1 hj)
        refine ⟨⟨B, hB⟩, fun ready => ?_⟩
        obtain ⟨⟨B', hB', o, ho, gave⟩, -⟩ := ((R.party j).usable.items (0, n)).2.2.2 ready
        exact no (same j B' (List.mem_of_getElem? hB') o ho ▸ gave))
    refine (mean_le _ fun r hr => ?_).trans le_self_add
    rw [later, show r.1 = (none, []) from (this r hr).1, if_neg (by decide), mean_lawWith_pure]
    refine scored_le.trans ?_
    rw [show r.2.1 = u.1 from (this r hr).2, result_idle S.runs fun j => (P.idle j).1]
    exact le
  rw [if_pos all] at le
  refine le_trans ?_ (add_le_add le le_rfl)
  unfold firstWorth
  by_cases laid : Laid H C 2 s x v.2.1.2.values
  swap
  · rw [if_neg laid]
    exact (mean_le_one _ fun r => later_le_one one r).trans le_self_add
  rw [if_pos laid]
  have risk := first Γ G J h H (fun _ => a.2) C 2 a s hid k' S x z l e X Z carry rid g u v R P tape ⟨P.one, pass, named⟩ (holds pass)
    (fun j B hB o ho => same j B hB o ho ▸ all) tied D
  have bad r (hr : r ∈ (lawWith (left J h H C a s hid) (x.firstRun H (a, image a.2 s) g) u).support) (b : Bad C 2 r.2) :
      later H C s hid x z F rid g r = 0 := marked r (mark_of b ((attempts_congr (books r hr)).trans_le few))
  by_cases early : Early H C 2 s x v.2.1.2.values
  · simp only [if_pos early] at risk ⊢
    refine mean_le _ fun r hr => ?_
    by_cases b : Bad C 2 r.2
    · exact (bad r hr b).trans_le zero_le
    obtain ⟨three, v', B'⟩ := not_not.1 fun d => (mean_ind_eq_zero _ _).1 (le_antisymm risk zero_le) r hr ⟨b, d⟩
    exact again_le steps stays S X Z carry one good takes shapes page B' laid (go _ laid) three
  · simp only [if_neg early] at risk ⊢
    refine (mean_le_add_bad _ (fun r => later_le_one one r) fun r hr no => ?_).trans (add_le_add (mean_const _ _).le risk) |>.trans
      (add_le_add (mean_const _ _).ge le_rfl)
    by_cases b : Bad C 2 r.2
    · exact (bad r hr b).trans_le zero_le
    obtain ⟨three, res⟩ := not_not.1 fun d => no ⟨b, d⟩
    rw [later, if_neg three, mean_lawWith_pure]
    exact scored_le.trans_eq (congrArg F res)
end Steps
end ExactSeeds.Joined.Proof.Carry
