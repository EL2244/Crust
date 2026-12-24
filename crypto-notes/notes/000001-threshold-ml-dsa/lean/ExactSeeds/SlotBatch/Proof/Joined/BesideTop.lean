import ExactSeeds.SlotBatch.Proof.Joined.BesideShape
import ExactSeeds.SlotBatch.Proof.Joined.SignsTop
/-! # Honest parties sign beside corrupt ones, from the steps -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup Shape
open SlotRuns (Engine)
open SlotRuns.Proof (signedOnly)
open ExactSeeds.Proof.Runs (output)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {k na ng k' : ℕ} {u : Left J h a} {v : Right J h a}
  {lead : G.H} {salt : (J a.2).E.H → (J a.2).E.Dg}

theorem some_online (f : G.Fits C k') (F : x.Takes ∅ k na ng) : (x.O \ C).Nonempty := by
  obtain ⟨j, hj, hc⟩ := ExactSeeds.Proof.exists_honest (P := x.O) (SlotRuns.Proof.card_le f)
    (by have := f.profile.online; have := F.sets.2.2.1; omega)
  exact ⟨j, mem_sdiff.2 ⟨hj, hc⟩⟩
variable (H C s x) in
/-- A test of the outcome, on runs with no mark in which all honest preparers have passed. -/
def scored (F : Completes.Outcome → ℝ≥0∞) (p : Option (G.H → (J a.2).Book)) (o : Option Sig) (u : Left J h a) : ℝ≥0∞ :=
  if u.2.2.2.clash ∨ u.2.2.2.missed then 0 else if ∃ book ∈ p, Passed C x book u.1 then F (result H C a s o u.1) else 0
theorem scored_le {F : Completes.Outcome → ℝ≥0∞} {p o} : scored H C s x F p o u ≤ F (result H C a s o u.1) := by
  unfold scored; split_ifs <;> simp
theorem passed_of_books {book} {st st' : (J a.2).State} (e : ∀ j, (st'.party j).books = (st.party j).books)
    (p : Passed C x book st') : Passed C x book st := by
  simpa only [Passed, held, e] using p

/-- The run, from two states side by side after the batch. -/
theorem run_le (stays : Stays) (good : RunGood) (S : Set J C a k') (X : x.Takes ∅ k na ng) {F : Completes.Outcome → ℝ≥0∞}
    (one : ∀ y, F y ≤ 1) {p} (P : Prepared C x u.1) (tape : u.2.1 = fun _ => none) (D : Drawn J h H C k s x v.2.1.2)
    (R : Bad C k u ∨ Rel H C s u v) :
    mean (lawWith (left J h H C a s hid) (after H C (a, image a.2 s) x na ng lead p) u) (fun r => scored H C s x F p r.1 r.2) ≤
      worth na (fun w => F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) w))) (F (none, ∅, ∅)) v +
        na * .ofReal G.nodeChance := by
  rcases p with _ | book
  · exact (mean_le _ fun r _ => by simp [scored]).trans zero_le
  rw [after]
  have books := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u)
    (books_kept (x := x) (na := na) (ng := ng) (a, image a.2 s) book (last lead book))
  have marked r (hr : r ∈ (lawWith (left J h H C a s hid) (x.runPartBeside H C (a, image a.2 s) na ng book (last lead book)) u).support)
      (b : Bad C k r.2) : scored H C s x F (some book) r.1 r.2 = 0 := by
    refine if_pos ?_
    rcases b with b | b | b
    exacts [.inl b, .inr b, absurd ((attempts_le (x := x) (P.one.imp fun _ d => ⟨d.1, fun j => books r hr j ▸ d.2 j⟩)).trans_eq
      (by simp [X.attempts.1])) b.not_ge]
  by_cases b : Bad C k u
  · exact (mean_le _ fun r hr => (marked r hr (lawWith_inv (stays Γ G J h H (fun _ => a.2) C k a s hid k' S) _ b r hr)).le).trans zero_le
  replace R := R.resolve_left b
  by_cases pass : Passed C x book u.1
  swap
  · refine (mean_le _ fun r hr => ?_).trans zero_le
    unfold scored
    split_ifs with _ c
    · exact le_rfl
    · obtain ⟨_, ⟨⟩, c⟩ := c
      exact absurd (passed_of_books (books r hr) c) pass
    · exact le_rfl
  have sub {j} (hj : j ∈ x.O \ C) : j ∈ (J a.2).preparers x.y \ C := sdiff_subset_sdiff X.sets.2.1 Subset.rfl hj
  obtain ⟨j, hj⟩ := some_online S.runs X
  obtain ⟨_, _, -, each, -⟩ := id pass
  obtain ⟨B, hB, -, o, ho, -⟩ := each j (sub hj)
  obtain ⟨rid, Z, hZ, y, hy, sp, going, same⟩ := one_batch R P.one (j := j) (B := B) (by simp [hB]) ho
  have le := le_iSup_of_le (f := fun rid => ⨆ (B ∈ v.1.inner.desk.state.1.records rid) (y ∈ v.1.inner.desk.state.2 rid)
      (_ : ¬ B.spoiled) (_ : ∃ T ∈ v.2.1.2.batches, T.going = true), if ∀ i < na, y.2 .low i then
      F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) v.2.1.2.values)) else F (none, ∅, ∅)) rid
    (le_iSup₂_of_le Z hZ (le_iSup₂_of_le y hy (le_iSup₂_of_le sp going le_rfl)))
  by_cases all : ∀ i < na, y.2 .low i
  · rw [if_pos all] at le
    refine (mean_le_add_bad _ (fun r => scored_le.trans (one _)) fun r hr no => ?_).trans (add_le_add ((mean_const _ _).le.trans le)
      (good Γ G J h H (fun _ => a.2) C k a s hid k' S x lead k na ng book u v X R P tape pass
        (fun j B hB o ho => same j B hB o ho ▸ all) D))
    by_cases b : Bad C k r.2
    · exact (marked r hr b).trans_le zero_le
    · exact scored_le.trans_eq (congrArg F (not_not.1 fun d => no ⟨b, d⟩))
  · rw [if_neg all] at le
    obtain ⟨n, hn, no⟩ : ∃ n < na, ¬ y.2 .low n := by simpa using all
    have := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u)
      (none_ready X (some_online S.runs X) hn (a, image a.2 s) book (last lead book) fun j hj => by
      obtain ⟨B, hB, -⟩ := each j (sub hj)
      refine ⟨⟨B, hB⟩, fun ready => ?_⟩
      obtain ⟨⟨B', hB', o, ho, gave⟩, -⟩ := ((R.party j).usable.items (0, n)).2.2.2 ready
      exact no (same j B' (List.mem_of_getElem? hB') o ho ▸ gave))
    refine (mean_le _ fun r hr => scored_le.trans ?_).trans le_self_add
    rw [(this r hr).1, show r.2.1 = u.1 from (this r hr).2, result_idle S.runs fun j => (P.idle j).1]
    exact le

/-- The batch and the run over the world with true values. -/
theorem both_le (M : Protocol.Marks) (runs : Runs) (stays : Stays) (page : PageLaw) (good : RunGood) (S : Set J C a k')
    (X : x.Takes ∅ k na ng) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {F : Completes.Outcome → ℝ≥0∞} (one : ∀ y, F y ≤ 1) :
    mean (lawWith (left J h H C a s hid) (both H C (a, image a.2 s) x na ng lead salt) (Left.start J h a))
      (fun r => scored H C s x F r.1.1 r.1.2 r.2) ≤
    mean (Batch.openings (J a.2).D.batch x.y.r) (fun o => if ∀ i < na, o.Gives (J a.2).D.batch 0 x.y.r .low i then
      mean (Completes.expected H a s x.msg fun mu => Completes.gated (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu na ng) F
      else F (none, ∅, ∅)) + na * .ofReal G.nodeChance := by
  obtain ⟨drawn, bound⟩ := page Γ G J h H (fun _ => a.2) C k a s hid k' S x lead salt k na X.toLays
  let V (w : Held (rule J h)) := F (signedOnly x.msg (output (E := scene J h H C k a s) (x.part na ng) w))
  refine le_trans ?_ (add_le_add (bound V (F (none, ∅, ∅)) _ fun z named range => le_of_eq ?_) le_rfl)
  swap
  · rw [ExactSeeds.Proof.Loop.expected_eq, mean_map]
    exact ExactSeeds.Proof.Gated.mean_output_part (E := scene J h H C k a s) (r := x.part na ng) M h1 h2
      (ExactSeeds.Proof.Runs.small_of_valid S.runs.profile) range X.attempts.1 ⟨X.sizes.1.2.1, X.attempts.2⟩ ⟨rfl, rfl⟩ z
      fun o => F (signedOnly x.msg o)
  let inner (r : Option (G.H → (J a.2).Book) × Left J h a) :=
    mean (lawWith (left J h H C a s hid) (after H C (a, image a.2 s) x na ng lead r.1) r.2) fun y => scored H C s x F r.1 y.1 y.2
  have c := runs Γ G J h H (fun _ => a.2) C k a s hid k' S _ (x.prepareBeside C lead salt)
    (fun r => if Prepared C x r.2.1 ∧ r.2.2.1 = fun _ => none then inner r else 0)
    (fun r => if Drawn J h H C k s x r.2.2.1.2 then worth na V (F (none, ∅, ∅)) r.2 + na * .ofReal G.nodeChance else 1)
    (fun r => by split; exacts [mean_le_one _ fun _ => scored_le.trans (one _), zero_le_one]) fun r r' rel => by
      split_ifs with p d
      · exact run_le stays good S X one p.1 p.2 d (rel.imp id (·.2))
      · exact mean_le_one _ fun _ => scored_le.trans (one _)
      all_goals exact zero_le
  rw [one_mul, add_zero] at c
  rw [both, mean_lawWith_seq, ← mean_add_const]
  refine (mean_mono _ fun r hr => ?_).trans (c.trans (mean_mono _ fun r hr => (if_pos (drawn r hr)).le))
  rw [if_pos ⟨left_leaves (u := Left.start J h a) (prepared X.toLays) r hr, left_tape early_prepare r hr⟩, mean_lawWith_map]

theorem signs_of_steps (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
    (M : Protocol.Marks) (runs : Runs) (stays : Stays) (pass : RealPasses) (page : PageLaw) (good : RunGood) : SignsPartBeside := by
  intro H Γ G J C a s x lead salt k na ng k' n f g X h1 h2 keeps
  have e : x.signPartBeside H C (a, image a.2 s) na ng lead salt = Prod.snd <$> both H C (a, image a.2 s) x na ng lead salt := by
    simp only [Session.signPartBeside, both, map_bind, Functor.map_map, id_map']
    refine congrArg _ (funext fun p => ?_)
    cases p <;> rfl
  rw [e] at keeps ⊢
  have keeps' : Keeps (both H C (a, image a.2 s) x na ng lead salt) n := ⟨calls_of_map keeps.1, calls_of_map keeps.2, calls_of_map keeps.3,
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
  have play_map : play H C a s (Prod.snd <$> both H C (a, image a.2 s) x na ng lead salt) =
      (fun r => (r.1.2, r.2)) <$> play H C a s (both H C (a, image a.2 s) x na ng lead salt) := by
    simp only [play, map_bind, aside, serve_map, Functor.map_map]
  have r := real_le (J := fun _ => J) (h := fun _ => Prep.Proof.deals _ _ f.design) h₁ h₂ h₃ h₄ h₅ h₆ S keeps'
    (F := fun r => if ∃ book ∈ r.1.1, Passed C x book r.2 then F (result H C a s r.1.2 r.2) else 0)
    (fun r => by split; exacts [one _, zero_le_one]) fun hid => both_le (hid := hid) M runs stays page good S X h1 h2 one
  rw [outcome, play_map, Env.law_map, mean_map, mean_map, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add t0 (by positivity), ENNReal.ofReal_toReal top, ENNReal.ofReal_mul na.cast_nonneg, ENNReal.ofReal_natCast]
  refine (mean_le_add_bad _ (B := fun r => ¬ ∃ book ∈ r.1.1, Passed C x book r.2) (fun _ => one _)
    fun r _ p => (if_pos (not_not.1 p)).ge).trans ((add_le_add r (pass H Γ G J C a s x lead salt k na ng k' f g X.toLays)).trans ?_)
  have sum {A B t n e : ℝ≥0∞} (le : A ≤ B) : A + e + t + n ≤ B + (t + n + e) := calc
    _ ≤ B + e + t + n := by gcongr
    _ = _ := by ring
  refine sum (le_of_le_of_eq (mean_mono _ fun o _ => ?_) (mean_bind _ _ _).symm)
  split_ifs
  exacts [mean_mono _ fun y _ => dom y y rfl, (dom _ _ rfl).trans_eq (mean_pure _ _).symm]
end ExactSeeds.SlotBatch.Joined.Proof.Aside
