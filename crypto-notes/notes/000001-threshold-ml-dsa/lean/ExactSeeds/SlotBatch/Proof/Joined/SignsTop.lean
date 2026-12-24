import ExactSeeds.SlotBatch.Proof.Joined.SignsLeft
import ExactSeeds.Proof.Gated
import ExactSeeds.SlotBatch.Proof.Joined.TopReduces
import ExactSeeds.SlotBatch.Proof.Prep.All
import Common.Tools.CoupledDist
/-! # Honest parties sign, from the steps -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup Shape
open SlotRuns (Engine)
open SlotRuns.Proof (signedOnly)
open SeedEngine.Setting (real Few)
open ExactSeeds.Proof.Runs (output)
open LowerBounds.Exact (law)
open scoped ENNReal

section Map
variable {Q α β γ : Type} {R : Q → Type}
theorem calls_of_map {o : Q → Bool} {f : α → β} {p : Prog Q R α} {n : ℕ} (h : (f <$> p).Calls o n) : p.Calls o n := by
  induction p generalizing n with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem few_of_map {g : (c : Q) → R c → Option γ} {f : α → β} {p : Prog Q R α} {n : ℕ} {S : Finset γ} (h : Few g n (f <$> p) S) :
    Few g n p S := by
  induction p generalizing S with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)
end Map

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {k na ng k' : ℕ} {u : Left J h a} {v : Right J h a}

/-- All passes are on one batch, which went on and was not spoiled, and they read the same parts as giving output. -/
theorem one_batch (R : Rel H C s u v) (one : OneInput x u.1) {j B o} (hB : B ∈ (u.1.party j).books) (ho : o ∈ B.out) :
    ∃ rid, ∃ B' ∈ v.1.inner.desk.state.1.records rid, ∃ y ∈ v.1.inner.desk.state.2 rid, ¬ B'.spoiled ∧
      (∃ T ∈ v.2.1.2.batches, T.going = true) ∧
      ∀ j, ∀ B ∈ (u.1.party j).books, ∀ o ∈ B.out, (J a.2).gives B.x o.shown = y.2 := by
  obtain ⟨name, -, all⟩ := one
  have each j B (hB : B ∈ (u.1.party j).books) o (ho : o ∈ B.out) : u.2.2.1.desk.table (.name name) = some B.rid ∧
      ∃ Z held, u.2.2.1.desk.state.1.records B.rid = some Z ∧ Z.first ≠ none ∧
        u.2.2.1.desk.state.2 B.rid = some (held, (J a.2).gives B.x o.shown) := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
    obtain ⟨-, ⟨Z, hZ, ex, -⟩, -, -, passed, -⟩ := (R.party j).record n B hn
    obtain ⟨Z', held, y, hZ', hv, first, -⟩ := passed o ho
    obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
    obtain ⟨table, parse, -⟩ := R.tidy.named _ _ hZ
    refine ⟨by rw [← ((all j).2 B hB).1, ← ex]; exact table, Z, held, hZ, by simp [first], ?_⟩
    rw [hv, gives, ← ex, parse]; rfl
  obtain ⟨table, Z, held, hZ, first, hv⟩ := each j B hB o ho
  have e₁ := congrArg (·.records B.rid) R.desks.same.2.2.2.2.2
  simp only [hollow, hZ, Option.map_some, Option.map_eq_some_iff] at e₁
  obtain ⟨Z', hZ', e₁⟩ := e₁
  have e₂ := (R.desks.held B.rid).1
  simp only [hv, Option.map_some, Option.map_eq_some_iff] at e₂
  obtain ⟨y, hy, e₂⟩ := e₂
  refine ⟨B.rid, Z', hZ', y, hy, fun sp => first ((R.tidy.first _ _ hZ).1 ?_).2, ?_, fun j' B' hB' o' ho' => ?_⟩
  · have := congrArg (·.spoiled) e₁
    split_ifs at this with c
    exacts [c, (this ▸ sp :)]
  · have l : v.1.names.idxOf Z.x < v.2.1.2.batches.length :=
      R.desks.names.2.1 ▸ List.idxOf_lt_length_of_mem (R.desks.names.2.2.2 _ _ hZ)
    exact ⟨_, List.getElem_mem l, ((R.desks.stage _ _ (List.getElem?_eq_getElem l)).2.2.2 _ _ hZ rfl).1.2 (by simp [hv])⟩
  · obtain ⟨table', _, _, -, -, hv'⟩ := each j' B' hB' o' ho'
    rw [Option.some.inj (table'.symm.trans table), hv] at hv'
    exact (Prod.mk.inj (Option.some.inj hv')).2.symm.trans e₂.symm
/-- With no run, nothing is given or signed. -/
theorem result_idle (f : G.Fits C k') {st : (J a.2).State} (idle : ∀ j, (st.party j).mind.runs = []) :
    result H C a s none st = (none, ∅, ∅) := by
  refine congrArg _ (Prod.ext (Set.eq_empty_of_forall_notMem ?_) (Set.eq_empty_of_forall_notMem ?_))
  · rintro y ⟨i, -, w, hw, -⟩
    simp [idle] at hw
  · rintro m ⟨r, -, sub, card, ran, -⟩
    obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest (P := r.S) (SlotRuns.Proof.card_le f) (by have := f.profile.approvers; omega)
    obtain ⟨_, ⟨w, hw, -⟩, -⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    simp [idle] at hw

variable (H C s x) in
/-- A test of the outcome, on runs with no mark in which all preparers have passed. -/
def scored (F : Completes.Outcome → ℝ≥0∞) (g : (J a.2).E.Dg) (o : Option Sig) (u : Left J h a) : ℝ≥0∞ :=
  if u.2.2.2.clash ∨ u.2.2.2.missed then 0 else if Passed x g u.1 then F (result H C a s o u.1) else 0
theorem scored_le {F : Completes.Outcome → ℝ≥0∞} {g o} : scored H C s x F g o u ≤ F (result H C a s o u.1) := by
  unfold scored; split_ifs <;> simp

/-- The run, from two states side by side after the batch. -/
theorem run_le (stays : Stays) (good : RunGood) (S : Set J C a k') (X : x.Takes C k na ng) {F : Completes.Outcome → ℝ≥0∞}
    (one : ∀ y, F y ≤ 1) {g} (P : Prepared x u.1) (tape : u.2.1 = fun _ => none) (D : Drawn J h H C k s x v.2.1.2)
    (R : Bad C k u ∨ Rel H C s u v) :
    mean (lawWith (left J h H C a s hid) (x.runPart H (a, image a.2 s) na ng g) u) (fun r => scored H C s x F g r.1 r.2) ≤
      worth na (fun w => F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) w))) (F (none, ∅, ∅)) v +
        na * .ofReal G.nodeChance := by
  have books := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u) (run_books (x := x) (na := na) (ng := ng) (a, image a.2 s) g)
  have marked r (hr : r ∈ (lawWith (left J h H C a s hid) (x.runPart H (a, image a.2 s) na ng g) u).support) (b : Bad C k r.2) :
      scored H C s x F g r.1 r.2 = 0 := by
    refine if_pos ?_
    rcases b with b | b | b
    exacts [.inl b, .inr b, absurd ((attempts_le (x := x) (P.one.imp fun _ d => ⟨d.1, fun j => books r hr j ▸ d.2 j⟩)).trans_eq
      (by simp [X.attempts.1])) b.not_ge]
  by_cases b : Bad C k u
  · exact (mean_le _ fun r hr => (marked r hr (lawWith_inv (stays Γ G J h H (fun _ => a.2) C k a s hid k' S) _ b r hr)).le).trans zero_le
  replace R := R.resolve_left b
  by_cases pass : Passed x g u.1
  swap
  · refine (mean_le _ fun r hr => ?_).trans zero_le
    unfold scored
    split_ifs with _ c
    exacts [le_rfl, absurd (fun j hj => books r hr j ▸ c j hj) pass, le_rfl]
  obtain ⟨j, hj⟩ : x.O.Nonempty := card_pos.1 (by have := S.runs.profile.online; have := X.sets.2.2.1; omega)
  obtain ⟨B, hB, o, ho, -⟩ := pass j (X.sets.2.1 hj)
  obtain ⟨rid, Z, hZ, y, hy, sp, going, same⟩ := one_batch R P.one (j := j) (B := B) (by simp [hB]) ho
  have le := le_iSup_of_le (f := fun rid => ⨆ (B ∈ v.1.inner.desk.state.1.records rid) (y ∈ v.1.inner.desk.state.2 rid)
      (_ : ¬ B.spoiled) (_ : ∃ T ∈ v.2.1.2.batches, T.going = true), if ∀ i < na, y.2 .low i then
      F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) v.2.1.2.values)) else F (none, ∅, ∅)) rid
    (le_iSup₂_of_le Z hZ (le_iSup₂_of_le y hy (le_iSup₂_of_le sp going le_rfl)))
  by_cases all : ∀ i < na, y.2 .low i
  · rw [if_pos all] at le
    refine (mean_le_add_bad _ (fun r => scored_le.trans (one _)) fun r hr no => ?_).trans (add_le_add ((mean_const _ _).le.trans le)
      (good Γ G J h H (fun _ => a.2) C k a s hid k' S x k na ng g u v X R P tape pass (fun j B hB o ho => same j B hB o ho ▸ all) D))
    by_cases b : Bad C k r.2
    · exact (marked r hr b).trans_le zero_le
    · exact scored_le.trans_eq (congrArg F (not_not.1 fun d => no ⟨b, d⟩))
  · rw [if_neg all] at le
    obtain ⟨n, hn, no⟩ : ∃ n < na, ¬ y.2 .low n := by simpa using all
    have := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u) (run_refused X S.runs.profile hn (a, image a.2 s) g fun j hj => by
      obtain ⟨B, hB, -⟩ := pass j (X.sets.2.1 hj)
      refine ⟨⟨B, hB⟩, fun ready => ?_⟩
      obtain ⟨⟨B', hB', o, ho, gave⟩, -⟩ := ((R.party j).usable.items (0, n)).2.2.2 ready
      exact no (same j B' (List.mem_of_getElem? hB') o ho ▸ gave))
    refine (mean_le _ fun r hr => scored_le.trans ?_).trans le_self_add
    rw [(this r hr).1, show r.2.1 = u.1 from (this r hr).2, result_idle S.runs fun j => (P.idle j).1]
    exact le

/-- The batch and the run over the world with true values. -/
theorem both_le (M : Protocol.Marks) (runs : Runs) (stays : Stays) (page : PageLaw) (good : RunGood) (S : Set J C a k')
    (X : x.Takes C k na ng) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {F : Completes.Outcome → ℝ≥0∞} (one : ∀ y, F y ≤ 1) :
    mean (lawWith (left J h H C a s hid) (both x H (a, image a.2 s) na ng) (Left.start J h a))
      (fun r => scored H C s x F r.1.1 r.1.2 r.2) ≤
    mean (Batch.openings (J a.2).D.batch x.y.r) (fun o => if ∀ i < na, o.Gives (J a.2).D.batch 0 x.y.r .low i then
      mean (Completes.expected H a s x.msg fun mu => Completes.gated (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu na ng) F
      else F (none, ∅, ∅)) + na * .ofReal G.nodeChance := by
  obtain ⟨drawn, bound⟩ := page Γ G J h H (fun _ => a.2) C k a s hid k' S x k na X.toLays
  let V (w : Held (rule J h)) := F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) w))
  refine le_trans ?_ (add_le_add (bound V (F (none, ∅, ∅)) _ fun z named range => le_of_eq ?_) le_rfl)
  swap
  · rw [ExactSeeds.Proof.Loop.expected_eq, mean_map]
    exact ExactSeeds.Proof.Gated.mean_output_part (E := scene J h H C k a s) (r := x.part na ng) M h1 h2
      (ExactSeeds.Proof.Runs.small_of_valid S.runs.profile) range X.attempts.1 ⟨X.sizes.1.2.1, X.attempts.2⟩ ⟨rfl, rfl⟩ z
      fun o => F (signedOnly x.msg o)
  let inner (r : (J a.2).E.Dg × Left J h a) :=
    mean (lawWith (left J h H C a s hid) (x.runPart H (a, image a.2 s) na ng r.1) r.2) fun y => scored H C s x F r.1 y.1 y.2
  have c := runs Γ G J h H (fun _ => a.2) C k a s hid k' S _ x.prepare
    (fun r => if Prepared x r.2.1 ∧ r.2.2.1 = fun _ => none then inner r else 0)
    (fun r => if Drawn J h H C k s x r.2.2.1.2 then worth na V (F (none, ∅, ∅)) r.2 + na * .ofReal G.nodeChance else 1)
    (fun r => by split; exacts [mean_le_one _ fun _ => scored_le.trans (one _), zero_le_one]) fun r r' rel => by
      split_ifs with p d
      · exact run_le stays good S X one p.1 p.2 d (rel.imp id (·.2))
      · exact mean_le_one _ fun _ => scored_le.trans (one _)
      all_goals exact zero_le
  rw [one_mul, add_zero] at c
  rw [both, mean_lawWith_seq, ← mean_add_const]
  refine (mean_mono _ fun r hr => ?_).trans (c.trans (mean_mono _ fun r hr => (if_pos (drawn r hr)).le))
  rw [if_pos ⟨left_leaves (u := Left.start J h a) (prepared X.toLays) r hr, left_tape only_prepare r hr⟩, mean_lawWith_map]

section Key
variable (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
include h₁ h₂ h₃ h₄ h₅ h₆
/-- From the real engine to the world with true values and no mark. -/
theorem real_le {α : Type} {B : (J a.2).Caller α} {n : Counts} (S : Set J C a k') (keeps : Keeps B n)
    {F : α × (J a.2).State → ℝ≥0∞} (one : ∀ r, F r ≤ 1) {c : ℝ≥0∞} (hc : ∀ hid, mean (lawWith (left J h H C a s hid) B
      (Left.start J h a)) (fun r => if r.2.2.2.2.clash ∨ r.2.2.2.2.missed then 0 else F (r.1, r.2.1)) ≤ c) :
    mean ((real (J a.2).X).law (play H C a s B)) F ≤ c + .ofReal ((J a.2).term n k') := by
  have pc (t) := h₅ H Γ G (J a.2) C a s t α B n keeps
  have d := h₁ Γ G (J a.2) (h _) a.2 C k' S.batches _ (play H C a s B) n.batch
    ⟨fun b => (pc _).1, fun b => (pc _).2.1, fun b => (pc _).2.2.1, fun b => (pc _).2.2.2.1, fun b => (pc _).2.2.2.2⟩
  have b0 := (statDist_nonneg _ _).trans d
  refine ((mean_le_add_excess _ _ one).trans (add_le_add le_rfl (excess_le_ofReal d))).trans ?_
  have e₁ : mean ((watched (J a.2) (h _)).law (play H C a s B)) F =
      mean (unif G.Streams) fun hid => mean (ran (J a.2) (h _) (plays H C a s (moved C hid) B)) fun r => F r.1 := by
    rw [← h₆ H Γ G (J a.2) (h _) C a s α B fun r => F r.1]
    refine (congrArg (mean · F) (Env.law_sample_seq _ _ _)).trans ((mean_bind _ _ _).trans ?_)
    exact congrArg _ (funext fun hid => mean_watched _ _)
  rw [e₁, term, add_assoc, ENNReal.ofReal_add b0 (by positivity), add_comm (ENNReal.ofReal _), ← add_assoc,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (mean_le _ fun hid _ => ?_) le_rfl
  refine (mean_le_add_bad (ran (J a.2) (h _) (plays H C a s (moved C hid) B)) (B := fun r => r.2.2.clash ∨ r.2.2.missed)
    (g' := fun r => if r.2.2.clash ∨ r.2.2.missed then 0 else F r.1) (fun r => one r.1) fun r _ no => (if_neg no).ge).trans
    (add_le_add (by rw [ran_plays, mean_map]; exact hc hid) ?_)
  have miss := mean_ind_mono (E := fun r => r.2.2.clash ∨ r.2.2.missed) (ran (J a.2) (h _) (plays H C a s (moved C hid) B))
    fun r hr x => x.elim .inl (h₄ Γ G (J a.2) (h _) a.2 C k' S.batches (SlotRuns.Proof.card_le S.runs) _ _ r hr)
  exact miss.trans ((mean_ind_or_le _ _ _).trans (add_le_add (h₂ Γ G _ _ _ _ n (pc _)) (h₃ Γ G _ _ _ _ n.batch (pc _))))

theorem signs_of_steps (M : Protocol.Marks) (runs : Runs) (stays : Stays) (pass : RealPasses) (page : PageLaw) (good : RunGood) :
    SignsPart := by
  intro H Γ G J C a s x k na ng k' n f g X h1 h2 keeps
  have e : x.signPart H (a, image a.2 s) na ng = Prod.snd <$> both x H (a, image a.2 s) na ng := by
    simp [Session.signPart, both]
  rw [e] at keeps ⊢
  have keeps' : Keeps (both x H (a, image a.2 s) na ng) n := ⟨calls_of_map keeps.1, calls_of_map keeps.2, calls_of_map keeps.3,
    calls_of_map keeps.4, few_of_map keeps.5, calls_of_map keeps.6, calls_of_map keeps.7, calls_of_map keeps.8, calls_of_map keeps.9⟩
  have t0 := term_nonneg J n k'
  have n0 : 0 ≤ G.nodeChance := by unfold Engine.nodeChance; positivity
  have top : (Prep.Design.program x.y).nodeChance ≠ ⊤ := ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (by
      have := Finite.of_surjective _ (IsLocalRing.residue_surjective (R := (J.E.ring c).Λ))
      exact Nat.card_pos.ne')))
  unfold Session.loss Session.looped
  refine Coupled.statDist_le (by positivity) fun F F' one dom => ?_
  have S : Set (fun _ => J) C a k' := ⟨f, g⟩
  have play_map : play H C a s (Prod.snd <$> both x H (a, image a.2 s) na ng) =
      (fun r => (r.1.2, r.2)) <$> play H C a s (both x H (a, image a.2 s) na ng) := by
    simp only [play, map_bind, aside, serve_map, Functor.map_map]
  have r := real_le (J := fun _ => J) (h := fun _ => Prep.Proof.deals _ _ f.design) h₁ h₂ h₃ h₄ h₅ h₆ S keeps'
    (F := fun r => if Passed x r.1.1 r.2 then F (result H C a s r.1.2 r.2) else 0) (fun r => by split; exacts [one _, zero_le_one])
    fun hid => both_le (hid := hid) M runs stays page good S X h1 h2 one
  rw [outcome, play_map, Env.law_map, mean_map, mean_map, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add t0 (by positivity), ENNReal.ofReal_toReal top, ENNReal.ofReal_mul na.cast_nonneg, ENNReal.ofReal_natCast]
  refine (mean_le_add_bad _ (B := fun r => ¬ Passed x r.1.1 r.2) (fun _ => one _) fun r _ p => (if_pos (not_not.1 p)).ge).trans
    ((add_le_add r (pass H Γ G J C a s x k na ng k' f g X.toLays)).trans ?_)
  have sum {A B t n e : ℝ≥0∞} (le : A ≤ B) : A + e + t + n ≤ B + (t + n + e) := calc
    _ ≤ B + e + t + n := by gcongr
    _ = _ := by ring
  refine sum (le_of_le_of_eq (mean_mono _ fun o _ => ?_) (mean_bind _ _ _).symm)
  split_ifs
  exacts [mean_mono _ fun y _ => dom y y rfl, (dom _ _ rfl).trans_eq (mean_pure _ _).symm]
end Key
end ExactSeeds.SlotBatch.Joined.Proof
