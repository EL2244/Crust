import Aggregate.Outer.Proof.WordReading.Top
open Aggregate.Iop.Keccak Aggregate.Iop.Levels

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.StreamProof
open scoped Classical

namespace Aggregate.Iop.WordReading

theorem follows_map {T T' : Type} {p : Prot T} {ss : List Step} (h : Follows p ss) (f : T → T') :
    Follows (p.map f) ss := follows_bind_nil h fun s => follows_ret (f s)

section Front
variable {E : Type} [Field E] [Fintype E] (e : Word × Word ≃ E)

omit [Fintype E] in
theorem follows_keccak_rounds {rnd : ℕ → E → Prot (E × E)} {st : ℕ → List Step}
    (h : ∀ k claim, Follows (rnd k claim) (st k)) (claim : E) :
    ∀ n, Follows (Keccak.rounds rnd claim n) ((List.range n).flatMap st)
  | 0 => follows_ret _
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact follows_bind (fun o => follows_bind_nil (h n o.1) fun d => follows_ret _)
        (follows_keccak_rounds h claim n)

theorem follows_cubic (claim : E) : Follows (cubic claim) (round e (three e)) :=
  follows_send (three_onto e) fun _ => follows_ground (one_uniform e) fun _ => follows_ret _

theorem follows_eqRound (n : ℕ) (o claim : E) :
    Follows (eqRound n o claim) (round e (reads e n)) :=
  follows_send (reads_onto e n) fun _ => follows_ground (one_uniform e) fun _ => follows_ret _

theorem follows_close (w : Fin 5 → E) (claim : E) :
    Follows (close w claim) (round e (reads e 5)) :=
  follows_send (reads_onto e 5) fun _ => follows_ground (one_uniform e) fun _ => follows_ret _

theorem follows_column (claim : E) : Follows (column claim) (round e (two e)) :=
  follows_send (two_onto e) fun _ => follows_ground (one_uniform e) fun _ => follows_ret _

theorem follows_top (ly : Layout) : Follows (top (E := E) ly) (topSteps e ly) := by
  refine follows_ground
    (pair_uniform word_uniform (pair_uniform (elem_uniform e) (reads_uniform e _))) fun _ =>
    follows_bind (fun _ => follows_bind_nil (follows_close e _ _) fun _ => follows_ret _)
      (follows_keccak_rounds (fun k claim => ?_) _ _)
  exact follows_eqRound e _ _ claim

theorem follows_lower (ly : Layout) (i : ℕ) (f : Form E) :
    Follows (lower ly i f) (lowerSteps e ly) := by
  refine follows_bind (fun _ => follows_bind_nil (follows_close e _ _) fun _ => follows_ret _)
    (follows_keccak_rounds (fun k claim => ?_) _ _)
  split
  · exact follows_cubic e claim
  · exact follows_eqRound e 2 _ claim

theorem follows_lowers (ly : Layout) : ∀ (is : List ℕ) (p : Prot (Form E)) (ss : List Step),
    Follows p ss → Follows (is.foldl (fun p i => p.bind (lower ly i)) p)
      (ss ++ is.flatMap fun _ => lowerSteps e ly)
  | [], _, _, h => by simpa using h
  | i :: is, p, ss, h => by
      rw [List.flatMap_cons, ← List.append_assoc]
      exact follows_lowers ly is _ _ (follows_bind (follows_lower e ly i) h)

theorem follows_lincheck (ly : Layout) (f : Form E) : Follows (lincheck ly f)
    (((List.range (6 + ly.lf)).flatMap fun _ => round e (two e)) ++ [.msg (list e 64)]) :=
  follows_bind (fun _ => follows_send (list_onto e 64) fun _ => follows_check (follows_ret _))
    (follows_keccak_rounds (fun _ _ => follows_column e _) _ _)

theorem follows_rows (τ : ℕ → E) :
    ∀ (k : ℕ) (st : E × (ℕ → E)), Follows (rowRounds τ k st) (rowSteps e k)
  | 0, st => follows_ret st
  | k + 1, st => by
      rw [rowRounds, rowSteps]
      split
      · exact follows_send (two_onto e) fun _ => follows_ground (one_uniform e) fun _ =>
          follows_rows τ k _
      · exact follows_send (three_onto e) fun _ => follows_ground (one_uniform e) fun _ =>
          follows_rows τ k _

variable {K E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E4] [Algebra E E4] [Algebra K E]
  (e4 : (Fin 4 → Word) ≃ E4)

theorem follows_step3 (ly : Layout) : Follows (step3 (E := E) ly)
    ((topSteps e ly ++ (List.range 5).flatMap fun _ => lowerSteps e ly) ++
      (((List.range (6 + ly.lf)).flatMap fun _ => round e (two e)) ++ [.msg (list e 64)])) := by
  have hl : ((List.range 5).flatMap fun _ => lowerSteps e ly) =
      ([4, 3, 2, 1, 0] : List ℕ).flatMap fun _ => lowerSteps e ly := by
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_assoc, List.append_nil, List.nil_append]
  rw [hl, step3]
  exact follows_bind (follows_lincheck e ly) (follows_lowers e ly _ _ _ (follows_top e ly))

theorem follows_batch (S : Sys K E E4) (rp : ℕ → E) (s : Fin 64 → E) :
    Follows (S.steps456 rp s) (.draw (Decode.word.pair (reads e (S.ly.m + 7))) ::
      (rowSteps e S.ly.m ++ [.msg ((map quad e4).pair ((map quad e4).pair (map quad e4))),
        .draw (Decode.word.pair (reads e (S.ly.sl + 5)))])) := by
  have h4 : Function.Surjective (map quad e4).run := e4.surjective.comp quad_onto
  rw [Sys.steps456]
  refine follows_ground (pair_uniform word_uniform (reads_uniform e _)) fun d => ?_
  refine follows_bind (fun st => ?_) (follows_rows e _ _ _)
  refine follows_send (pair_onto h4 (pair_onto h4 h4)) fun v => follows_check ?_
  exact follows_ground (pair_uniform word_uniform (reads_uniform e _)) fun _ => follows_ret _

theorem follows_front (S : Sys K E E4) :
    Follows (S.front (step3 S.ly)) (frontSteps e e4 S.ly) := by
  have h : ∀ o : (ℕ → E) × (Fin 64 → E), Follows
      (Prot.map (fun c => (c.1, fun y : ℕ => c.2 (bitsOf y))) (S.steps456 o.1 o.2)) _ :=
    fun o => by with_reducible exact follows_map (follows_batch e e4 S o.1 o.2) _
  have h' := follows_bind h (follows_step3 e S.ly)
  rw [Sys.front]
  simpa only [frontSteps, List.append_assoc, List.cons_append, List.nil_append] using h'

end Front

section Counts
variable {E E4 : Type} (e : Word × Word ≃ E) (e4 : (Fin 4 → Word) ≃ E4)

theorem rounds_round {M : Type} (d : Decode M) : rounds (round e d) = 1 := rfl

theorem rounds_rows : ∀ k, rounds (rowSteps e k) = k
  | 0 => rfl
  | k + 1 => by
      rw [rowSteps, rounds_append, rounds_rows k]
      split <;> rw [rounds_round, Nat.add_comm]

theorem rounds_lower (ly : Layout) : rounds (lowerSteps e ly) = 10 + ly.fv := by
  rw [lowerSteps, rounds_append, rounds_flatMap (c := 1) fun k => by split <;> rfl, rounds_round]
  omega

theorem rounds_top (ly : Layout) : rounds (topSteps e ly) = 11 + ly.fv := by
  rw [topSteps, List.cons_append, rounds, rounds_append, rounds_flatMap (c := 1) fun k => rfl,
    rounds_round]
  omega

theorem rounds_front (ly : Layout) :
    rounds (frontSteps e e4 ly) = 69 + 6 * ly.fv + ly.lf + ly.m := by
  simp only [frontSteps, rounds_append, rounds_top, rounds_rows, rounds,
    rounds_flatMap fun _ => rounds_lower e ly, rounds_flatMap fun _ => rounds_round e (two e)]
  omega

def Whole (a : List Step) : Prop := ∀ b, Single b → Single (a ++ b)

theorem whole_nil : Whole [] := fun _ h => h

theorem Whole.append {a b : List Step} (ha : Whole a) (hb : Whole b) : Whole (a ++ b) :=
  fun c hc => by
    rw [List.append_assoc]
    exact ha _ (hb c hc)

theorem Whole.pair {M C : Type} {d : Decode M} {d' : Decode C} {a : List Step} (ha : Whole a) :
    Whole (.msg d :: .draw d' :: a) := fun b hb => ha b hb

theorem whole_round {M : Type} (d : Decode M) : Whole (round e d) := whole_nil.pair

theorem whole_flatMap {st : ℕ → List Step} (h : ∀ k, Whole (st k)) :
    ∀ l : List ℕ, Whole (l.flatMap st)
  | [] => whole_nil
  | k :: l => (h k).append (whole_flatMap h l)

theorem whole_rows : ∀ k, Whole (rowSteps e k)
  | 0 => whole_nil
  | k + 1 => by
      refine Whole.append ?_ (whole_rows k)
      split <;> exact whole_round e _

theorem whole_folds (nz : ℕ) : ∀ c, Whole (foldSteps e nz c)
  | 0 => whole_nil.pair
  | c + 1 => (whole_folds nz c).pair.pair

theorem whole_lower (ly : Layout) : Whole (lowerSteps e ly) :=
  (whole_flatMap (fun k => by split <;> exact whole_round e _) _).append (whole_round e _)

theorem whole_levels [Field E] (nz : ℕ) : ∀ (ls : List Lv) (before : ℕ),
    Whole (levelSteps e nz before ls)
  | [], _ => whole_nil
  | [_], _ => ((whole_folds e nz _).append whole_nil.pair).append
      (whole_flatMap (fun _ => whole_round e _) _)
  | _ :: lv' :: rest, _ => ((whole_folds e nz _).append whole_nil.pair.pair).append
      (whole_levels nz (lv' :: rest) _)

theorem single_draw {C : Type} {d : Decode C} {a : List Step} (h : Single a) :
    Single (.draw d :: a) := h

theorem single_pair {M C : Type} {d : Decode M} {d' : Decode C} {a : List Step} (h : Single a) :
    Single (.msg d :: .draw d' :: a) := h

theorem single_check [Field E] (ly : Layout) (nz : ℕ) (kd : Kind) :
    Single (checkSteps e nz kd (frontSteps e e4 ly)) := by
  have h := whole_levels e nz kd.levels kd.mu [] trivial
  rw [List.append_nil] at h
  simp only [checkSteps, frontSteps, topSteps, List.append_assoc, List.cons_append,
    List.nil_append]
  refine single_draw (single_pair (whole_flatMap (fun _ => whole_round e _) _ _ ?_))
  refine whole_round e _ _ (whole_flatMap (fun _ => whole_lower e ly) _ _ ?_)
  refine whole_flatMap (fun _ => whole_round e _) _ _ (single_pair ?_)
  exact whole_rows e _ _ (single_pair h)

end Counts

theorem front_read : FrontReadStmt := fun _ _ _ _ _ _ _ _ _ _ e e4 S =>
  ⟨follows_front e e4 S, rounds_front e e4 S.ly, follows_rounds (follows_front e e4 S),
    single_check e e4 S.ly⟩

def levelsFit : ℕ → List Lv → Bool
  | _, [] => true
  | before, [lv] => before - lv.k + lv.rate ≤ 32 &&
      2 ^ (before - lv.k) + 2 ^ (before - lv.k) + lv.k * 2 ≤ 1280 && 11 + (lv.t + 1) / 2 ≤ 102
  | before, lv :: lv' :: rest => before - lv.k + lv.rate ≤ 32 && 4 + lv.k * 2 ≤ 1280 &&
      11 + (lv.t + 1) / 2 + lv.t * 2 ≤ 102 && levelsFit (before - lv.k) (lv' :: rest)

def levelRounds : ℕ → List Lv → ℕ
  | _, [] => 0
  | before, [lv] => 2 * (lv.k - 1) + 2 + (before - lv.k)
  | before, lv :: lv' :: rest => 2 * (lv.k - 1) + 3 + levelRounds (before - lv.k) (lv' :: rest)

section Pins
variable {E E4 : Type} (e : Word × Word ≃ E) (e4 : (Fin 4 → Word) ≃ E4)

theorem allFit_flatMap {L W : ℕ} {st : ℕ → List Step} (h : ∀ k, AllFit L W (st k)) (l : List ℕ) :
    AllFit L W (l.flatMap st) := fun s hs => by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hs
  exact h k s hk

theorem fit_round {M : Type} (d : Decode M) (h : d.w ≤ 1280) : AllFit 1280 102 (round e d) :=
  allFit_cons.2 ⟨h, allFit_one (show 1 + 2 ≤ 102 by omega)⟩

theorem fit_pair {M C : Type} {d : Decode M} {d' : Decode C} {a : List Step} (h : d.w ≤ 1280)
    (h' : d'.w ≤ 102) (ha : AllFit 1280 102 a) : AllFit 1280 102 (.msg d :: .draw d' :: a) :=
  allFit_cons.2 ⟨h, allFit_cons.2 ⟨h', ha⟩⟩

theorem fit_folds : ∀ c, AllFit 1280 102 (foldSteps e 5 c)
  | 0 => fit_pair (show 8 ≤ 1280 by omega) (show 5 ≤ 102 by omega) allFit_nil
  | c + 1 => fit_pair (show 8 ≤ 1280 by omega) (show 25 ≤ 102 by omega)
      (fit_pair (show 20 ≤ 1280 by omega) (show 11 ≤ 102 by omega) (fit_folds c))

theorem fit_rows : ∀ k, AllFit 1280 102 (rowSteps e k)
  | 0 => allFit_nil
  | k + 1 => by
      refine allFit_append.2 ⟨?_, fit_rows k⟩
      split
      · exact fit_round e _ (show 4 ≤ 1280 by omega)
      · exact fit_round e _ (show 6 ≤ 1280 by omega)

theorem fit_front (ly : Layout) (h1 : ly.fv ≤ 32) (h2 : ly.m ≤ 35) (h3 : ly.sl ≤ 37) :
    AllFit 1280 102 (frontSteps e e4 ly) := by
  have h5 : AllFit 1280 102 (round e (reads e 5)) := fit_round e _ (show 10 ≤ 1280 by omega)
  simp only [frontSteps, topSteps, allFit_append]
  refine ⟨⟨⟨⟨⟨⟨allFit_cons.2 ⟨(show 1 + (2 + (9 + ly.fv) * 2) ≤ 102 by omega),
    allFit_flatMap (fun k => fit_round e _ ?_) _⟩, h5⟩,
    allFit_flatMap (fun _ => allFit_append.2 ⟨allFit_flatMap (fun k => ?_) _, h5⟩) _⟩,
    allFit_flatMap (fun _ => fit_round e _ (show 4 ≤ 1280 by omega)) _⟩,
    fit_pair (show 128 ≤ 1280 by omega) (show 1 + (ly.m + 7) * 2 ≤ 102 by omega) allFit_nil⟩,
    fit_rows e _⟩,
    fit_pair (show 12 ≤ 1280 by omega) (show 1 + (ly.sl + 5) * 2 ≤ 102 by omega) allFit_nil⟩
  · show _ * 2 ≤ 1280
    split <;> omega
  · split
    · exact fit_round e _ (show 6 ≤ 1280 by omega)
    · exact fit_round e _ (show 4 ≤ 1280 by omega)

variable [Field E]

theorem fit_levels : ∀ (ls : List Lv) (before : ℕ), levelsFit before ls = true →
    Shallow before ls ∧ AllFit 1280 102 (levelSteps e 5 before ls)
  | [], _, _ => ⟨trivial, allFit_nil⟩
  | [lv], before, h => by
      simp only [levelsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨⟨h.1.1, trivial⟩, allFit_append.2 ⟨allFit_append.2 ⟨fit_folds e _, fit_pair h.1.2
        (show 1 + ((lv.t + 1) / 2 + 5 * 2) ≤ 102 by omega) allFit_nil⟩,
        allFit_flatMap (fun _ => fit_round e _ (show 4 ≤ 1280 by omega)) _⟩⟩
  | lv :: lv' :: rest, before, h => by
      simp only [levelsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := fit_levels (lv' :: rest) _ h.2
      exact ⟨⟨h.1.1.1, h1⟩, allFit_append.2 ⟨allFit_append.2 ⟨fit_folds e _, fit_pair h.1.1.2
        (show 20 ≤ 102 by omega) (fit_pair (show 20 ≤ 1280 by omega)
          (show 1 + ((lv.t + 1) / 2 + (5 * 2 + lv.t * 2)) ≤ 102 by omega) allFit_nil)⟩, h2⟩⟩

theorem rounds_levels (nz : ℕ) : ∀ (ls : List Lv) (before : ℕ),
    rounds (levelSteps e nz before ls) = levelRounds before ls
  | [], _ => rfl
  | [lv], before => by
      simp only [levelSteps, levelRounds, rounds_append, rounds_folds, rounds,
        rounds_flatMap fun _ => rounds_round e (two e)]
      omega
  | lv :: lv' :: rest, before => by
      rw [levelSteps, levelRounds, ← rounds_levels nz (lv' :: rest)]
      simp only [rounds_append, rounds_folds, rounds]

theorem rounds_check (nz : ℕ) (kd : Kind) (ly : Layout) :
    rounds (checkSteps e nz kd (frontSteps e e4 ly)) =
      1 + (69 + 6 * ly.fv + ly.lf + ly.m) + levelRounds kd.mu kd.levels := by
  rw [checkSteps, rounds_append, rounds_append, rounds_front, rounds_levels]
  rfl

end Pins

theorem pins_fit : ∀ pc ∈ pins.zip classes, levelsFit pc.2.2.mu pc.2.2.levels = true ∧
    pc.1.ly.fv ≤ 32 ∧ pc.1.ly.m ≤ 35 ∧ pc.1.ly.sl ≤ 37 ∧
    1 + (69 + 6 * pc.1.ly.fv + pc.1.ly.lf + pc.1.ly.m) + levelRounds pc.2.2.mu pc.2.2.levels ≤ 241 := by
  decide +kernel

theorem pins_most : ∃ pc ∈ pins.zip classes,
    1 + (69 + 6 * pc.1.ly.fv + pc.1.ly.lf + pc.1.ly.m) + levelRounds pc.2.2.mu pc.2.2.levels = 241 := by
  decide +kernel

theorem code_pins : CodeStmt := by
  intro K E E4 _ _ _ _ _ _ _ e e4 cm
  refine ⟨fun pc hpc S hS => ?_, pins_most.imp fun pc h => ⟨h.1, by rw [rounds_check, h.2]⟩⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := pins_fit pc hpc
  rw [← hS] at h2 h3 h4 h5
  obtain ⟨hs, hl⟩ := fit_levels e _ _ h1
  have hf : AllFit 1280 102 (checkSteps e 5 pc.2.2 (frontSteps e e4 S.ly)) :=
    allFit_append.2 ⟨allFit_append.2 ⟨allFit_cons.2 ⟨(show 20 ≤ 102 by omega),
      allFit_one (show 20 ≤ 1280 by omega)⟩, fit_front e e4 _ h2 h3 h4⟩, hl⟩
  obtain ⟨g1, g2, g3⟩ := open_read E e 5 1280 102 cm pc.2.2 _ _ (follows_front e e4 S) hs hf
  exact ⟨hf, g1, g2, g3, by rw [rounds_check]; exact h5⟩

end Aggregate.Iop.WordReading
