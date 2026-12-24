import MoulinHelped.Proof.BytePack
import MoulinHelped.Proof.Game.Field.Small
open Common Shared.Gauss MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Shared.Games Moulin.Proof
variable {G : Setup}

theorem blocks_length {B : ℕ} {L : List ℕ} {b : ℕ → List ℕ} (h : ∀ τ ∈ L, (b τ).length = B) : (L.flatMap b).length = B * L.length := by
  induction L with
  | nil => rfl
  | cons τ L ih => rw [List.flatMap_cons, List.length_append, h τ List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]; simp [Nat.mul_succ, Nat.add_comm]
theorem blocks_heads {B : ℕ} (hB : 0 < B) {L : List ℕ} {b : ℕ → List ℕ} (h : ∀ τ ∈ L, (b τ).length = B ∧ (b τ).getD 0 0 = τ) (T : List ℕ) :
    (List.range L.length).map (fun i => (L.flatMap b ++ T).getD (B * i) 0) = L := by
  induction L with
  | nil => rfl
  | cons τ L ih =>
    obtain ⟨e, e'⟩ := h τ List.mem_cons_self
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons, List.append_assoc]
    congr 1
    · rw [Nat.mul_zero, List.getD_append _ _ _ _ (by omega), e']
    · refine Eq.trans (List.map_congr_left fun i _ => ?_) (ih fun x m => h x (List.mem_cons_of_mem _ m))
      show (b τ ++ _).getD (B * (i + 1)) 0 = _
      rw [List.getD_append_right _ _ _ _ (by rw [e]; nlinarith), e, Nat.mul_succ, Nat.add_sub_cancel]
theorem flat_elim {β : Type} (c : ℕ → Option β) (f : ℕ → β → List ℕ) (L : List ℕ) :
    L.flatMap (fun τ => (c τ).elim [] (f τ)) = (L.filter (c · ≠ none)).flatMap fun τ => (c τ).elim [] (f τ) := by
  induction L with
  | nil => rfl
  | cons τ L ih => rcases h : c τ with _ | x <;> simp [h, ih]
theorem triesIn_facts (d w : Vals) (ts : Bytes) (c : ℕ → Option Chal) (r : Broadcast G) (h : ∀ n ∈ r.aux, n ≠ 256) :
    triesIn (marked (some (factsOf d ts w (.testValue c))) r).aux = (List.range 32).filter (c · ≠ none) := by
  have drop (p : List ℕ) : ((r.aux ++ 256 :: p).dropWhile (· ≠ 256)).tail = p := by
    rw [List.dropWhile_append_of_pos (by simpa using h)]; simp
  let f (τ : ℕ) (x : Chal) : List ℕ := (le 1 τ ++ (List.ofFn fun e => (.ofNat 256 (x e % 3).toNat : Fin 256)) ++
    pack [(false, 128)] (ofP fun n => (Moulin.Engine.nth (times x (conj x)) n : ℤ)) ++
    pack [(true, 1536)] (skip (0, 1536 * (ts.map (·.val)).idxOf τ) w)).map (·.val)
  let T := (pack [(false, 2816)] (ofP fun n => slot (fun k => (d k).1) (n / 256) (n % 256))).map (·.val)
  have e : (factsOf d ts w (.testValue c)).map (·.val) = ((List.range 32).filter (c · ≠ none)).flatMap (fun τ => (c τ).elim [] (f τ)) ++ T := by
    rw [← flat_elim, factsOf, List.map_append, List.map_flatMap]
    refine congrArg₂ (· ++ ·) (congrArg (List.flatMap · _) (funext fun τ => ?_)) rfl
    cases c τ
    exacts [List.map_nil, by simp only [Option.elim, f]]
  have one : ∀ τ ∈ (List.range 32).filter (c · ≠ none), ((c τ).elim [] (f τ)).length = 5377 ∧ ((c τ).elim [] (f τ)).getD 0 0 = τ := fun τ m => by
    obtain ⟨m₁, m₂⟩ := List.mem_filter.1 m
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (of_decide_eq_true m₂)
    rw [hx]
    refine ⟨by simp only [Option.elim, f, List.length_map, List.length_append, List.length_ofFn, Byte.pack_length _ _, Byte.le_length]; decide, ?_⟩
    have := List.mem_range.1 m₁
    have e1 : le 1 τ = [.ofNat 256 τ] := by simp [le]
    simp only [Option.elim, f, e1, List.cons_append, List.map_cons, List.getD_cons_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have lt : T.length = 15488 := by simp only [T, List.length_map, Byte.pack_length _ _]; decide
  show triesIn (r.aux ++ 256 :: _) = _
  unfold triesIn; dsimp only
  rw [drop, e, List.length_append, blocks_length fun τ m => (one τ m).1, lt, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  exact blocks_heads (by norm_num) one T
theorem owes_congr (l : Link G) {c c' : ℕ → Option Chal} (u : ∀ τ < 32, c τ ≠ none ↔ c' τ ≠ none) : l.owes (.testValue c) = l.owes (.testValue c') := by
  have key {F F' : ℕ → Bool} (a : ∀ τ, F τ = true ↔ c τ ≠ none) (b : ∀ τ, F' τ = true ↔ c' τ ≠ none) :
      (List.range 32).filter F = (List.range 32).filter F' :=
    List.filter_congr fun τ m => Bool.eq_iff_iff.2 ((a τ).trans ((u τ (List.mem_range.1 m)).trans (b τ).symm))
  simp only [Link.owes]
  refine congrArg (fun v : List ℕ => (fun k => (byAttempt v 1 (fun τ g => (ofQ (fun k => (depositOf l.task τ (Pi.single Output.part l.owed) k).2) g).1) k,
    byAttempt v 8 (fun τ g => (ofQ (fun k => (depositOf l.task τ (Pi.single Output.part l.owed) k).2) g).2) k) : Vals)) (key ?_ ?_) <;> exact fun _ => by simp
theorem owes_first (l : Link G) (d w : Vals) (ts : Bytes) (c : ℕ → Option Chal) (r : Broadcast G) (h : ∀ n ∈ r.aux, n ≠ 256) :
    l.owes (.testValue fun τ => if τ ∈ triesIn (marked (some (factsOf d ts w (.testValue c))) r).aux then some 0 else none) = l.owes (.testValue c) := by
  rw [triesIn_facts d w ts c r h]
  exact owes_congr l fun τ m => by by_cases u : c τ = none <;> simp [u, m]
end MoulinHelped
