import LastingTransfers.Main
import LastingTransfers.Witness.Figures
/-! # Witnesses and controls for the joins: names that tell, one early value and one guess in the game -/
noncomputable section
namespace LastingTransfers.Witness
open Classical Common LastingTransfers.Proof Figures
open scoped ENNReal

section
variable {m : ℕ} {D : Fin m → Type}
theorem tells_name (d : Key D) (E : Set (Key D)) (s : Log D) :
    tells d (.name E) s = PMF.pure (decide (d ∈ E), note s E) := by
  show (PMF.pure _).map _ = _
  rw [PMF.pure_map]; rfl
theorem law_tells (d : Key D) (E : Set (Key D)) (k : Bool → Adversary D) (s : Log D) :
    lawWith (tells d) (.ask (.name E) k) s = lawWith (tells d) (k (decide (d ∈ E))) (note s E) := by
  show (tells d (.name E) s).bind _ = _
  rw [tells_name, PMF.pure_bind]
theorem law_hit {d : Key D} {E : Set (Key D)} (h : d ∈ E) (k : Bool → Adversary D) (s : Log D) :
    lawWith (tells d) (.ask (.name E) k) s = lawWith (tells d) (k true) (note s E) := by
  rw [law_tells]; congr 2; exact decide_eq_true h
theorem law_miss {d : Key D} {E : Set (Key D)} (h : d ∉ E) (k : Bool → Adversary D) (s : Log D) :
    lawWith (tells d) (.ask (.name E) k) s = lawWith (tells d) (k false) (note s E) := by
  rw [law_tells]; congr 2; exact decide_eq_false h
/-- Names one key, and all keys after a hit. -/
def greedy (d : Key D) : Adversary D := .ask (.name {d}) fun b => cond b (.ask (.name Set.univ) fun _ => .ret ()) (.ret ())
/-- Names one set. -/
def once (E : Set (Key D)) : Adversary D := .ask (.name E) fun _ => .ret ()
theorem once_run (E : Set (Key D)) (d : Key D) : run (once E) d = PMF.pure (note {} E) := by
  rw [run, once, law_name]; exact PMF.pure_map _ _
theorem once_game [∀ t, Fintype (D t)] [∀ t, Nonempty (D t)] (E : Set (Key D)) :
    chance (game (once E)) (fun r => r.1 ∈ r.2.early) = share E ∧ chance (game (once E)) (fun r => r.1 ∈ r.2.named) = share E := by
  constructor <;> simp only [chance_eq, game, share_eq, mean_bind, mean_map, once_run, mean_pure] <;> simp [note]
end
/-- Names three keys in turn, until a hit. -/
def three : Adversary fun _ : Fin 1 => Fin 3 :=
  .ask (.name {fun _ => 0}) fun b => cond b (.ret ()) (.ask (.name {fun _ => 1}) fun b => cond b (.ret ()) (.ask (.name {fun _ => 2}) fun _ => .ret ()))

/-- The two hosts of `Told` differ: one program names all keys under the host that tells a hit, and one key under the other. -/
theorem toldDiffers : ∀ (m : ℕ) (D : Fin m → Type) (d : Key D),
    (∀ r ∈ (lawWith (tells d) (greedy d) {}).support, r.2.named = Set.univ) ∧ ∀ s ∈ (run (greedy d) d).support, s.named = {d} := by
  intro m D d
  constructor
  · intro r hr
    rw [greedy, law_hit (Set.mem_singleton d), cond_true, law_tells] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; simp [note]
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
    rw [greedy, law_name, cond_false] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; simp [note]

/-- Control: the count of `Paths` needs names that are answered as a miss. Under the host that tells a hit, one digit of three
values and no test give three logs, where `n + m + 1` is 2. -/
theorem toldPaths : three.Calls Move.isDigit 0 ∧ NoDraw three ∧ ∀ i : Fin 3,
    ∀ r ∈ (lawWith (tells fun _ => i) three {}).support, r.2.named = {d | d 0 ≤ i} := by
  have ne : ∀ i j : Fin 3, i ≠ j → (fun _ : Fin 1 => i) ∉ ({fun _ => j} : Set (Key fun _ : Fin 1 => Fin 3)) :=
    fun i j h e => h (congrFun e 0)
  have fn : ∀ (d : Key fun _ : Fin 1 => Fin 3) (j : Fin 3), (d = fun _ => j) ↔ d 0 = j := fun d j =>
    ⟨fun h => congrFun h 0, fun h => funext fun t => by rw [Subsingleton.elim t 0]; exact h⟩
  refine ⟨⟨le_rfl, fun b => ?_⟩, fun b => ?_, fun i r hr => ?_⟩
  · cases b
    · refine ⟨le_rfl, fun b => ?_⟩
      cases b
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · trivial
  · cases b
    · intro b; cases b
      · exact fun _ => trivial
      · trivial
    · trivial
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by clear hr; revert i; decide
    · rw [three, law_hit (Set.mem_singleton _), cond_true] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; ext d; simp only [note, Set.empty_union, Set.mem_singleton_iff, fn, Set.mem_ofPred_eq]
      generalize d 0 = a; revert a; decide
    · rw [three, law_miss (ne _ _ (by decide)), cond_false, law_hit (Set.mem_singleton _), cond_true] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; ext d
      simp only [note, Set.empty_union, Set.mem_union, Set.mem_singleton_iff, fn, Set.mem_ofPred_eq]
      generalize d 0 = a; revert a; decide
    · rw [three, law_miss (ne _ _ (by decide)), cond_false, law_miss (ne _ _ (by decide)), cond_false, law_tells] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; ext d
      simp only [note, Set.empty_union, Set.mem_union, Set.mem_singleton_iff, fn, Set.mem_ofPred_eq]
      generalize d 0 = a; revert a; decide

/-- At `F_q`, seven rows and the 18 digits of six coordinates, a program meets the premise of `HeaviestOnce` and its bound. -/
theorem heaviestOnce_met : ∃ (S : Fin (6 * 3) → Finset Fq) (_ : ∀ t, Nonempty (S t)) (A : Adversary fun t => S t),
    (∀ t, (S t).card = if t.modNat = 2 then 127 else 256) ∧
    (∀ d, ∀ l ∈ (run A d).support, l.early = ∅ ∨ ∃ (T : Fin (6 * 3) → Tree Fq Fq Fq Unit 7) (v₀ v : Unit ⊕ Fin 7 → Fq) (ω : Fin 7 → Unit → Fq)
      (τ : Fin (6 * 3) → Fin 7 → Fq), (∀ t, (T t).e = .id) ∧ (∀ z, weight S T z ≤ weight S T v₀) ∧ v ≠ v₀ ∧ Binds T ω v ∧
        l.early ⊆ {k | ∀ t, (T t).Passes ω (comb ω v) (τ t) (k t)}) ∧
    chance (game A) (fun r => r.1 ∈ r.2.early) ^ 2 = 1 / ∏ t, ((S t).card : ℝ≥0∞) := by
  obtain ⟨T, S, i, v₀, v, ω, τ, hS, he, hw, hv, hb, h⟩ := heaviest_met
  refine ⟨S, i, once {d : Key fun t => S t | ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)}, hS, fun d l hl => .inr ⟨T, v₀, v, ω, τ, he, hw, hv, hb, ?_⟩, ?_⟩
  · rw [once_run, PMF.mem_support_pure_iff] at hl
    rw [hl]; simp [note]
  · rw [(once_game _).1]; exact h

/-- A play: name the keys that pass, then run the check as a move. The verdict is the verifier's, it is a pass
exactly on a hit, and the bound of `HeaviestOnce` applies. -/
theorem checkPlayed : ∀ (F K B : Type) [Field F] [AddCommGroup K] [Module F K] [Fintype B] (m s : ℕ) (S : Fin m → Finset K)
    [∀ t, Nonempty (S t)] (T : Fin m → Tree F K F B s) (v₀ v : B ⊕ Fin s → F) (ω : Fin s → B → F) (τ : Fin m → Fin s → K),
    (∀ t, (T t).e = .id) → (∀ z, weight S T z ≤ weight S T v₀) → v ≠ v₀ → Binds T ω v →
    ∃ A : Adversary fun t => S t, A.Calls Move.isDigit 0 ∧
      (∀ d, ∀ l ∈ (run A d).support, (l.verdicts = [true] ↔ ∀ t, (T t).Passes ω (comb ω v) (τ t) (d t)) ∧ (l.verdicts = [true] ↔ d ∈ l.early)) ∧
      chance (game A) (fun r => r.1 ∈ r.2.early) ^ 2 ≤ 1 / ∏ t, ((S t).card : ℝ≥0∞) := by
  intro F K B _ _ _ _ m s S _ T v₀ v ω τ he hw hv hb
  obtain ⟨nar, hn⟩ := Main.isMove F K F B m s T ω (comb ω v) τ fun t => (S t : Set K)
  let P : Set (Key fun t => S t) := {k | ∀ t, (T t).Passes ω (comb ω v) (τ t) (k t)}
  let x : Move fun t => S t := .check (fun t => {a | (T t).Passes ω (comb ω v) (τ t) a}) nar
  have hx : Tests x P := fun d l => hn d l
  let A : Adversary fun t => S t := .ask (.name P) fun _ => .ask x fun _ => .ret ()
  have hr : ∀ d, ∀ l ∈ (run A d).support, l.early = P ∧ l.verdicts = [decide (d ∈ P)] := fun d l hl => by
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hl
    have h0 : false ∉ (note ({} : Log fun t => S t) P).verdicts := by simp [note]
    by_cases h : d ∈ P
    · rw [law_name, law_pass _ hx h0 h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; simp [note, push, h]
    · rw [law_name, law_fail _ hx h0 h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]; simp [note, push, h]
  refine ⟨A, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun d l hl => ?_,
    Main.heaviestOnce F K B m s S A fun d l hl => .inr ⟨T, v₀, v, ω, τ, he, hw, hv, hb, (hr d l hl).1.le⟩⟩
  rw [(hr d l hl).1, (hr d l hl).2]; simp [P]

/-- On the unit vectors one guess meets the first bound of `GuessAfterTests`. -/
theorem guessAfterTests_met : ∀ c : ℕ, ∃ A : Adversary (Digit c), A.Calls Move.isDigit 0 ∧
    (∀ d, ∀ s ∈ (run A d).support, ∃ v, s.early ⊆ {k | joined (units c) k = v}) ∧
    chance (game A) (fun r => r.1 ∈ r.2.early) = blind c := by
  intro c
  let d₀ : Key (Digit c) := fun _ => 0
  refine ⟨once {k | joined (units c) k = joined (units c) d₀}, ⟨le_rfl, fun _ => trivial⟩, fun d s hs => ⟨joined (units c) d₀, ?_⟩, ?_⟩
  · rw [once_run, PMF.mem_support_pure_iff] at hs
    rw [hs]; simp [note]
  · rw [(once_game _).1]; exact ((guess_met c).2 d₀).1

/-- Control: on vectors that are all zero, one guess of `Δ` holds with certainty. -/
theorem dependentVectors : ∃ A : Adversary (Digit 6), A.Calls Move.isDigit 0 ∧
    (∀ d, ∀ s ∈ (run A d).support, ∃ v, s.named ⊆ {k | joined (fun _ : Fin 6 => (0 : Fq)) k = v} ∧
      s.early ⊆ {k | joined (fun _ : Fin 6 => (0 : Fq)) k = v}) ∧
    chance (game A) (fun r => r.1 ∈ r.2.early) = 1 := by
  refine ⟨once Set.univ, ⟨le_rfl, fun _ => trivial⟩, fun d s hs => ⟨0, fun k _ => ?_, fun k _ => ?_⟩, ?_⟩
  · simp [joined]
  · simp [joined]
  · rw [(once_game _).1]; exact chance_true _ fun _ => trivial

end LastingTransfers.Witness
