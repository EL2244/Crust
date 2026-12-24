import ExactSeeds.SlotBatch.Proof.Joined.TurnsRun
import ExactSeeds.Joined.Proof.TurnsValues
import ExactSeeds.SlotBatch.Proof.Joined.PartBeside
/-! # Honest parties sign in turns on slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
namespace Turns
open Classical Finset Function Common Setup Shape Aside
open SlotRuns (Engine)
open SlotRuns.Proof (signedOnly)
open SeedEngine.Setting (real)
open ExactSeeds.Joined.Proof.Turns (outputs mean_outputs)
open scoped ENNReal

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session)
  (na ng t : ℕ) (pl : ℕ → G.Plan) (lead : G.H) (salt : J.E.H → J.E.Dg)
/-- The runs after the batch. -/
def later : Option (G.H → J.Book) → J.Caller (Option Sig)
  | some book => x.turns H C pk na ng pl book (last lead book) t 0
  | none => pure none
/-- The books of corrupt parties, with the output. -/
def inTurns : J.Caller (Option (G.H → J.Book) × Option Sig) :=
  x.prepareBeside C lead salt >>= fun p => (p, ·) <$> later H C pk x na ng t pl lead p
theorem running_steps (book n) : ∀ left (u : G.Sight) y, Only Running (x.stepsTurn H C pk book n left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold Session.stepsTurn
    split
    · trivial
    · trivial
    · exact only_bind (only_toAll _ fun _ => trivial) fun _ => only_bind
        (only_closed (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)) fun _ =>
          only_bind (only_call trivial) fun _ => running_steps book n left ..
theorem running_turns (book d) : ∀ left n, Only Running (x.turns H C pk na ng pl book d left n)
  | 0, _ => trivial
  | left + 1, n => by
    refine only_bind (only_bind (only_toAll _ fun _ => trivial) fun o => ?_) fun o => ?_
    · split_ifs
      · trivial
      · exact only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ => running_steps ..
      · exact only_bind (only_call trivial) fun _ => running_steps ..
    · cases o
      exacts [running_turns book d left _, trivial]
theorem books_kept {a s streams st} (book d left n) : Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books)
    ((x.turns H C pk na ng pl book d left n).serve (host H C a s streams) st) :=
  only_leaves (I := fun st' : J.State => ∀ j, (st'.party j).books = (st.party j).books)
    (fun _ _ r h => ExactSeeds.Proof.leaves_mono (books_stay r) fun _ e j => (e j).trans (h j)) (running_turns H C pk x na ng pl book d left n)
    fun _ => rfl
/-- On the real engine all honest preparers pass, but for the chance that a coin meets a node. -/
theorem real_passes {a : Rho × Mat} {s k k'} (f : J.Fits a.2 C k') (F : x.Lays ∅ k) :
    mean ((real J.X).law (play H C a s (inTurns H C pk x na ng t pl lead salt))) (fun r => ind (¬ ∃ book ∈ r.1.1, Aside.Passed C x book r.2)) ≤
      (Prep.Design.program x.y).nodeChance := by
  rw [play, Env.law_sample_seq, mean_bind]
  refine mean_le _ fun τ _ => ?_
  rw [Env.mean_law]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun hid _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))
  refine (mean_lawWith_map _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans ((mean_lawWith_serve _ _ _ _ _ _).le.trans ?_))
  refine (mean_lawWith_seq (OnEngine.top H C a s (reads C τ)) _ _ _ _).le.trans
    (beside_prepare_le f F hid _ (fun _ => mean_ind_le_one _ _) fun book u h => ?_)
  refine (mean_ind_eq_zero _ _).2 fun y hy => not_not.2 ?_
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  exact ⟨book, rfl, (running_turns H C pk x na ng pl book _ t 0).inv (Inv := fun u : OnEngine.Top J => Aside.Passed C x book u.1)
    (fun c u hc h r hr => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h.of_books (lawWith_leaves (books_stay hc) _ w hw)) h w hw⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {k na ng t k' : ℕ} {u : Left J h a}
  {v : Right J h a} {lead : G.H} {salt : (J a.2).E.H → (J a.2).E.Dg} {pl : ℕ → G.Plan}
/-- The runs, from two states side by side after the batch. -/
theorem runs_le (S : Set J C a k') (X : x.Turns k na ng t pl) {F : Completes.Outcome → ℝ≥0∞} (one : ∀ y, F y ≤ 1) {p}
    (P : Aside.Prepared C x u.1) (tape : u.2.1 = fun _ => none) (D : Drawn J h H C k s x v.2.1.2) (R : Bad C k u ∨ Rel H C s u v) :
    mean (lawWith (left J h H C a s hid) (later H C (a, image a.2 s) x na ng t pl lead p) u) (fun r => Aside.scored H C s x F p r.1 r.2) ≤
      worth (t * na) (fun w => F (signedOnly x.msg (outputs (scene J h H C k a s) (x.turn na ng) w t 0))) 1 v + tolls G t na := by
  rcases p with _ | book
  · exact (mean_le _ fun r _ => by simp [Aside.scored]).trans zero_le
  rw [later]
  have books := left_leaves (h := h) (H := H) (C := C) (s := s) (hid := hid) (u := u)
    (books_kept H C (a, image a.2 s) x na ng pl book (last lead book) t 0)
  have marked r (hr : r ∈ (lawWith (left J h H C a s hid) (x.turns H C (a, image a.2 s) na ng pl book (last lead book) t 0) u).support)
      (b : Bad C k r.2) : Aside.scored H C s x F (some book) r.1 r.2 = 0 := by
    refine if_pos ?_
    rcases b with b | b | b
    exacts [.inl b, .inr b, absurd ((attempts_le (x := x) (P.one.imp fun _ d => ⟨d.1, fun j => books r hr j ▸ d.2 j⟩)).trans_eq
      (by simp [X.attempts.1])) b.not_ge]
  by_cases b : Bad C k u
  · exact (mean_le _ fun r hr => (marked r hr (lawWith_inv (stays Γ G J h H (fun _ => a.2) C k a s hid k' S) _ b r hr)).le).trans zero_le
  replace R := R.resolve_left b
  by_cases pass : Aside.Passed C x book u.1
  swap
  · refine (mean_le _ fun r hr => ?_).trans zero_le
    unfold Aside.scored
    split_ifs with _ c
    · exact le_rfl
    · obtain ⟨_, ⟨⟩, c⟩ := c
      exact absurd (passed_of_books (books r hr) c) pass
    · exact le_rfl
  obtain ⟨j, hj⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (honest_online S.runs X.toLays))
  obtain ⟨_, _, -, each, -⟩ := id pass
  obtain ⟨B, hB, -, o, ho, -⟩ := each j (Aside.prepares X.toLays hj)
  obtain ⟨rid, Z, hZ, y, hy, sp, going, same⟩ := one_batch R P.one (j := j) (B := B) (by simp [hB]) ho
  have le := le_iSup_of_le (f := fun rid => ⨆ (B ∈ v.1.inner.desk.state.1.records rid) (y ∈ v.1.inner.desk.state.2 rid)
      (_ : ¬ B.spoiled) (_ : ∃ T ∈ v.2.1.2.batches, T.going = true), if ∀ i < t * na, y.2 .low i then
      F (signedOnly x.msg (outputs (scene J h H C k a s) (x.turn na ng) v.2.1.2.values t 0)) else 1) rid
    (le_iSup₂_of_le Z hZ (le_iSup₂_of_le y hy (le_iSup₂_of_le sp going le_rfl)))
  by_cases all : ∀ i < t * na, y.2 .low i
  · rw [if_pos all] at le
    refine (mean_le_add_bad _ (fun r => Aside.scored_le.trans (one _)) fun r hr no => ?_).trans (add_le_add ((mean_const _ _).le.trans le)
      (turns_good steps stays responseTrue pointsTrue S X R P tape pass (fun j B hB o ho => same j B hB o ho ▸ all) D))
    by_cases b : Bad C k r.2
    · exact (marked r hr b).trans_le zero_le
    · exact Aside.scored_le.trans_eq (congrArg F (not_not.1 fun d => no ⟨b, d⟩))
  · rw [if_neg all] at le
    exact ((mean_le_one _ fun _ => Aside.scored_le.trans (one _)).trans le).trans le_self_add
/-- The batch and the runs over the world with true values. -/
theorem inTurns_le (S : Set J C a k') (X : x.Turns k na ng t pl) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {F : Completes.Outcome → ℝ≥0∞}
    (one : ∀ y, F y ≤ 1) :
    mean (lawWith (left J h H C a s hid) (inTurns H C (a, image a.2 s) x na ng t pl lead salt) (Left.start J h a))
      (fun r => Aside.scored H C s x F r.1.1 r.1.2 r.2) ≤
    mean (Completes.expected H a s x.msg fun mu => firstSome (Completes.gated (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu na ng) t) F +
      .ofReal (short x.y (t * na)) + tolls G t na := by
  obtain ⟨drawn, bound⟩ := Aside.pageLaw Γ G J h H (fun _ => a.2) C k a s hid k' S x lead salt k (t * na) X.toLays
  let V (w : Held (rule J h)) := F (signedOnly x.msg (outputs (scene J h H C k a s) (x.turn na ng) w t 0))
  refine le_trans ?_ (add_le_add ((bound V 1 (mean (Completes.expected H a s x.msg fun mu =>
    firstSome (Completes.gated (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu na ng) t) F) fun z named range => le_of_eq ?_).trans ?_) le_rfl)
  rotate_left
  · rw [ExactSeeds.Proof.Loop.expected_eq, mean_map]
    exact mean_outputs (E := scene J h H C k a s) (r := x.turn na ng) (g := ng) marks h1 h2 (ExactSeeds.Proof.Runs.small_of_valid S.runs.profile) range X.attempts.1
      ⟨X.sizes.1.2.1, X.attempts.2⟩ (fun _ => ⟨rfl, rfl, rfl⟩) z fun o => F (signedOnly x.msg o)
  · rw [short, ENNReal.ofReal_toReal (event_ne_top _ _), ← mean_ind, add_comm, ← mean_add_const]
    refine mean_mono _ fun o _ => ?_
    split_ifs with all
    exacts [le_add_self, le_add_right (ind_pos all).ge]
  let inner (r : Option (G.H → (J a.2).Book) × Left J h a) :=
    mean (lawWith (left J h H C a s hid) (later H C (a, image a.2 s) x na ng t pl lead r.1) r.2) fun y => Aside.scored H C s x F r.1 y.1 y.2
  have c := runs_of steps stays starts Γ G J h H (fun _ => a.2) C k a s hid k' S _ (x.prepareBeside C lead salt)
    (fun r => if Aside.Prepared C x r.2.1 ∧ r.2.2.1 = fun _ => none then inner r else 0)
    (fun r => if Drawn J h H C k s x r.2.2.1.2 then worth (t * na) V 1 r.2 + tolls G t na else 1)
    (fun r => by split; exacts [mean_le_one _ fun _ => Aside.scored_le.trans (one _), zero_le_one]) fun r r' rel => by
      split_ifs with p d
      · exact runs_le S X one p.1 p.2 d (rel.imp id (·.2))
      · exact mean_le_one _ fun _ => Aside.scored_le.trans (one _)
      all_goals exact zero_le
  rw [one_mul, add_zero] at c
  rw [inTurns, mean_lawWith_seq, ← mean_add_const]
  refine (mean_mono _ fun r hr => ?_).trans (c.trans (mean_mono _ fun r hr => (if_pos (drawn r hr)).le))
  rw [if_pos ⟨left_leaves (u := Left.start J h a) (Aside.prepared X.toLays) r hr, left_tape early_prepare r hr⟩, mean_lawWith_map]
end Turns

open Classical Finset Common Setup Turns Aside in
open scoped ENNReal in
theorem signsInTurn : SignsInTurn := by
  intro H Γ G J C a s x lead salt k na ng t k' pl n f g X h1 h2 keeps
  have e : x.signInTurn H C (a, image a.2 s) na ng pl t lead salt =
      Prod.snd <$> inTurns H C (a, image a.2 s) x na ng t pl lead salt := by
    simp only [Session.signInTurn, inTurns, map_bind, Functor.map_map, id_map']
    refine congrArg _ (funext fun p => ?_)
    cases p <;> rfl
  rw [e] at keeps ⊢
  have keeps' : Keeps (inTurns H C (a, image a.2 s) x na ng t pl lead salt) n := ⟨calls_of_map keeps.1, calls_of_map keeps.2,
    calls_of_map keeps.3, calls_of_map keeps.4, few_of_map keeps.5, calls_of_map keeps.6, calls_of_map keeps.7, calls_of_map keeps.8,
    calls_of_map keeps.9⟩
  have t0 := term_nonneg J n k'
  have s0 : 0 ≤ short x.y (t * na) := ENNReal.toReal_nonneg
  have top : (Prep.Design.program x.y).nodeChance ≠ ⊤ := ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (by
      have := Finite.of_surjective _ (IsLocalRing.residue_surjective (R := (J.E.ring c).Λ))
      exact Nat.card_pos.ne')))
  have price (c) : ENNReal.ofReal (15 / Fintype.card (G.K c)) = 15 / (Fintype.card (G.K c) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  unfold Session.turnsLoss
  refine Coupled.statDist_le (by positivity) fun F F' one dom => ?_
  have play_map : play H C a s (Prod.snd <$> inTurns H C (a, image a.2 s) x na ng t pl lead salt) =
      (fun r => (r.1.2, r.2)) <$> play H C a s (inTurns H C (a, image a.2 s) x na ng t pl lead salt) := by
    simp only [play, map_bind, aside, serve_map, Functor.map_map]
  have r := real_le (J := fun _ => J) (h := fun _ => Prep.Proof.deals _ _ f.design) toWatched clashRare guessRare noMiss playCounts relabel
    ⟨f, g⟩ keeps' (F := fun r => if ∃ book ∈ r.1.1, Aside.Passed C x book r.2 then F (result H C a s r.1.2 r.2) else 0)
    (fun r => by split; exacts [one _, zero_le_one]) fun hid => inTurns_le (hid := hid) ⟨f, g⟩ X h1 h2 one
  rw [outcome, play_map, Env.law_map, mean_map, mean_map, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) s0, ENNReal.ofReal_add t0 (by positivity), ENNReal.ofReal_toReal top,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity), price, price,
    Nat.cast_mul, mul_assoc]
  refine (mean_le_add_bad _ (B := fun r => ¬ ∃ book ∈ r.1.1, Aside.Passed C x book r.2) (fun _ => one _)
    fun r _ p => (if_pos (not_not.1 p)).ge).trans ((add_le_add r (real_passes H C _ x na ng t pl lead salt f X.toLays)).trans ?_)
  have sum {A B b e c d : ℝ≥0∞} (le : A ≤ B) : A + b + e + c + d ≤ B + (c + d + b + e) := calc
    _ ≤ B + b + e + c + d := by gcongr
    _ = _ := by ring
  exact sum (mean_mono _ fun y _ => dom y y rfl)
end ExactSeeds.SlotBatch.Joined.Proof
