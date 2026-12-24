import Aggregate.Flat3.Proof.Frame
import Aggregate.High.Statement.Rounds
open Aggregate.Iop.Keccak Aggregate.Registered

/-! # The outer proof near category 3: the listing follows its steps, keeps its trees and is doomed -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.StreamProof
open Aggregate.Flat3 hiding Plan
open Aggregate.Registered (E3 e3 elemOf listOf)
open Aggregate.Iop.Fields (K E4 cm)

/-! ## Steps -/

theorem el3_uniform : el3.Uniform := elemOf_uniform e3
theorem el3_onto : Function.Surjective el3.run := Keeps.surjective el3_uniform
theorem pi3_onto (n : ℕ) : Function.Surjective (Decode.pi n el3).run := Keeps.surjective (pi_uniform n el3_uniform)
theorem follows_round3 {M T : Type} {d : Decode M} (hd : Function.Surjective d.run) {g : ℕ} {k : M → E3 → T} :
    Follows (send M fun m => ground g E3 fun r => ret (k m r)) (round3 d) :=
  follows_send hd fun _ => follows_ground (pair_uniform word_uniform el3_uniform) fun _ => follows_ret _

theorem follows_lowers3 (ly : Layout) {st} (h : ∀ i f, Follows (lower (E := E3) ly i f) st) :
    ∀ (is : List ℕ) (p : Prot (Keccak.Form E3)) (ss : List Step), Follows p ss →
      Follows (is.foldl (fun p i => p.bind (lower ly i)) p) (ss ++ is.flatMap fun _ => st)
  | [], _, _, h' => by simpa using h'
  | i :: is, p, ss, h' => by
      rw [List.flatMap_cons, ← List.append_assoc]
      exact follows_lowers3 ly h is _ _ (follows_bind (h i) h')

theorem follows_keccak (ly : Layout) : Follows (step3 (E := E3) ly) (keccakSteps ly) := by
  have close w c : Follows (Keccak.close (E := E3) w c) (round3 (Decode.pi 5 el3)) := follows_round3 (pi3_onto 5)
  refine follows_bind (fun f => follows_bind (fun _ => follows_send (listOf_onto e3 64) fun _ =>
    follows_check (follows_ret _)) (follows_keccak_rounds (fun _ _ => follows_round3 (pair_onto el3_onto el3_onto)) _ _))
    (follows_lowers3 ly (fun i f => follows_bind (fun _ => follows_bind_nil (close _ _) fun _ => follows_ret _)
      (follows_keccak_rounds (fun k claim => ?_) _ _)) _ _ _ (follows_ground
        (pair_uniform word_uniform (pair_uniform el3_uniform (pi_uniform _ el3_uniform))) fun _ =>
      follows_bind (fun _ => follows_bind_nil (close _ _) fun _ => follows_ret _)
        (follows_keccak_rounds (fun k claim => ?_) _ _)))
  swap
  · exact follows_round3 (pi3_onto _)
  split
  · exact follows_round3 (pair_onto el3_onto (pair_onto el3_onto el3_onto))
  · exact follows_round3 (pi3_onto 2)

theorem follows_rows4 (τ : ℕ → E4) : ∀ k st, Follows (More.rows τ k st) (rowSteps k)
  | 0, st => follows_ret st
  | k + 1, st => by
      rw [More.rows, rowSteps]
      split
      · exact follows_send two4_onto fun _ => follows_draw el_uniform fun _ => follows_rows4 τ k _
      · exact follows_send three4_onto fun _ => follows_draw el_uniform fun _ => follows_rows4 τ k _

theorem follows_front (X : More.System K E4) : Follows (front X) (frontSteps X.ly) :=
  follows_draw el_uniform fun _ => follows_send el_onto fun _ => follows_bind (fun _ =>
    follows_draw (pair_uniform (els_uniform 8) el_uniform) fun _ => follows_bind (fun _ =>
      follows_send three4_onto fun _ => follows_check (follows_draw
        (pair_uniform (els_uniform 2) (pair_uniform el_uniform (els_uniform 3))) fun _ => follows_ret _))
      (follows_rows4 _ _ _)) (follows_keccak _)

variable {y : More.Pinned}
theorem follows_upTo (h₀ : y.plan.c₀.n + y.plan.c₀.rate ≤ 32) (h₁ : y.plan.c₁.n + y.plan.c₁.rate ≤ 32) (c) :
    FollowsQ (upTo y c) (upSteps y) := by
  refine followsQ_after (fun _ => ?_) (follows_bind' _ _ _ _)
  refine ⟨rfl, fun _ => ⟨0, rfl⟩, le_rfl, fun _ => followsQ_after (ss := [_]) (fun _ => ?_)
    (follows_draw el_uniform fun _ => follows_ret _)⟩
  refine ⟨rfl, el_onto, fun _ => followsQ_after (ss := [_]) (fun _ => followsQ_read fun _ => ?_)
    (follows_ground (pair_uniform word_uniform (pair_uniform (rows_uniform _ h₀) el_uniform)) fun _ => follows_ret _)⟩
  refine followsQ_after (fun _ => ?_) (follows_bind' _ _ _ _)
  refine ⟨rfl, list4_onto _, fun _ => ?_⟩
  exact followsQ_after (ss := [_]) (rest := []) (fun _ => by rw [FollowsQ])
    (follows_ground (pair_uniform word_uniform (rows_uniform _ h₁)) fun _ => follows_ret _)
theorem follows_end (a : Last y) (p : Prop) [Decidable p] : Follows (check p <|
    (Flat3.bind 0 y.plan.c₁.n a.claim.1 0).bind fun o => send E4 fun _ =>
    check (a.claim.2 o.2 * Open.ext y.plan.c₁.n a.table o.2 = o.1) (ret ())) (endSteps y) :=
  follows_check (follows_bind (fun _ => follows_send el_onto fun _ => follows_check (follows_ret _)) (follows_bind' _ _ _ _))
theorem follows_finish (a) : FollowsQ (finish y a) (endSteps y) := followsQ_read fun _ => by
  rw [← List.append_nil (endSteps y)]
  exact followsQ_after (rest := []) (g := fun u => .done (some u)) (fun _ => rfl) (follows_end a _)

theorem fq_andThen {Row A B : Type} {k : A → Iop Row B} {rest : List Step} (hk : ∀ a, FollowsQ (k a) rest) :
    ∀ {q : Iop Row A} {ss : List Step}, FollowsQ q ss → FollowsQ (andThen q k) (ss ++ rest)
  | .done none, _, _ => by rw [andThen]; cases (_ ++ rest : List Step) <;> trivial
  | .done (some s), ss, h => by
    obtain rfl : ss = [] := by cases ss <;> exact h
    exact hk s
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := fq_send h
    exact ⟨rfl, h1, fun m => fq_andThen hk (h2 m)⟩
  | .commit _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2, h3⟩ := fq_commit h
    exact ⟨rfl, h1, h2, fun m => fq_andThen hk (h3 m)⟩
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := fq_chal h
    exact ⟨⟨rfl, h1⟩, fun m => fq_andThen hk (h2 m)⟩
  | .read _ _ _ _, _, h => followsQ_read fun rows => fq_andThen hk (fq_read h rows)

/-! ## Trees -/

theorem andThen_after' {Row A B T : Type} (g : T → Iop Row A) (k : A → Iop Row B) :
    ∀ p : Prot T, andThen (Iop.after p g) k = Iop.after p fun a => andThen (g a) k
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => andThen_after' g k (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => andThen_after' g k (c m))

theorem keeps_finish (a r) : (trees y).Keeps (finish y a) r 2 1 :=
  ⟨rfl, one_lt_two, le_rfl, fun i => (a.rows i).2, fun _ => keeps_after (follows_rounds (follows_end a _)) fun _ => trivial⟩
theorem keeps_upTo {A : Type} {k : Last y → Iop (ℕ → E4) A} (hk : ∀ a r, (trees y).Keeps (k a) r 2 1) (c) :
    (trees y).Keeps (andThen (upTo y c) k) (WordReading.rounds (frontSteps y.ly)) 1 0 := by
  simp only [upTo, andThen_after', andThen]
  refine keeps_after (rounds_bind _ _ _ _) fun _ => ⟨rfl, one_lt_two, rfl, fun _ => ?_⟩
  refine keeps_after rounds_draw fun _ _ => keeps_after rounds_ground fun d =>
    ⟨rfl, by norm_num, le_rfl, fun h => (d.1 h).2, fun _ => ?_⟩
  exact keeps_after (rounds_bind _ _ _ _) fun _ _ => keeps_after rounds_ground fun xs => hk _ _

/-! ## Doom -/

theorem doomed_mono {S T T' : Type} {κ : ENNReal} {R : T → Prop} {R' : T' → Prop} {k : S → Prot T} {k' : S → Prot T'}
    (h : ∀ a, Doomed κ R (k a) → Doomed κ R' (k' a)) : ∀ {p : Prot S}, Doomed κ R (p.bind k) → Doomed κ R' (p.bind k')
  | .done none, _ => trivial
  | .done (some a), d => h a d
  | .send _ _, d => fun m => doomed_mono h (d m)
  | .chal _ μ _, d => le_trans (Pr_mono μ fun _ hc d' => hc (doomed_mono h d')) d

theorem doomed_chal' {T T' C : Type} {κ : ENNReal} {R : T → Prop} {R' : T' → Prop} {μ : PMF C} {k : C → Prot T}
    {k' : C → Prot T'} (h : ∀ a, Doomed κ R (k a) → Doomed κ R' (k' a)) (d : Doomed κ R (.chal C μ k)) :
    Doomed κ R' (.chal C μ k') := le_trans (Pr_mono μ fun _ hc d' => hc (h _ d')) d
theorem doomed_check' {T S T' : Type} {κ : ENNReal} {R : T → Prop} {R' : T' → Prop} {b b' : Prop} [Decidable b] [Decidable b']
    {p : Prot T} {p' : Prot S} {k : S → Prot T'} (e : b' → b) (h : Doomed κ R p → Doomed κ R' (p'.bind k))
    (d : Doomed κ R (check b p)) : Doomed κ R' ((check b' p').bind k) := by
  unfold check at d ⊢
  split_ifs at d ⊢ with h1 h2
  · exact h d
  · exact (h2 (e h1)).elim
  all_goals trivial

theorem doomed_whole (hd : y.plan.direct = true) {X : More.System K E4} {κ : ENNReal} {f : Tab K} {ws : ℕ → ℕ → ℕ → E4}
    (hw : ∀ x j, ws 0 x j = algebraMap K E4 (f x j))
    (h : Doomed κ (fun _ => True) (More.high cm X y.plan y.cols f limbBasis)) :
    Doomed κ (fun _ => True) ((andThen (.after (front X) (upTo y)) (finish y)).tree ws) := by
  have e : More.high cm X y.plan y.cols f limbBasis = (front X).bind
      (More.opening cm y.plan (More.uniform _) (More.uniform _) (wordE E4 (range y.cols) f)) := by
    simp only [More.high, front, draw, Prot.bind]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
    rw [Flat3.bind_assoc']
    rfl
  rw [e] at h
  rw [andThen_after', tree_after]
  refine doomed_mono (fun c h => ?_) h
  simp only [upTo, andThen_after', andThen, tree_after, Iop.tree, finish]
  refine doomed_mono (fun o h m => ?_) h
  have h := h m.1
  simp only [draw, ground, Prot.bind, hd, if_true, More.uniform] at h ⊢
  refine doomed_chal' ?_ h
  intro z h v
  refine doomed_chal' ?_ (h v)
  intro d h
  refine doomed_check' id ?_ h
  intro h
  have e0 (i : Fin y.plan.c₀.queries) : (fun j => if j < y.cols then Function.update ws 1 m.1 0 (d.2.1 i) j else 0) =
      wordE E4 (range y.cols) f (d.2.1 i) := funext fun j => by simp [wordE, hw]
  simp only [ret, Prot.bind, e0]
  refine doomed_mono ?_ h
  intro o' h fin
  refine doomed_chal' ?_ (h fin)
  intro d' h
  refine doomed_check' id ?_ h
  intro h
  refine doomed_check' (fun e => e) ?_ h
  intro h
  rw [Flat3.bind_assoc']
  refine doomed_mono ?_ h
  intro _ h _
  exact doomed_check' id id h

end Aggregate.High
