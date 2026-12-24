import ExactSeeds.Robust.Statement.Progress
import ExactSeeds.Robust.Proof.TopCallsFront
/-! Progress: the counts of the coordinator's calls of the oracle, asks and turns of the faulty parties. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Checks)
open SlotRuns.Proof (quiet_then)

namespace Tally
theorem fold_calls {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : β → α → Prog Q R β} {a : ℕ} (h : ∀ s x, (f s x).Calls o a)
    (l : List α) (s : β) : (l.foldlM f s).Calls o (l.length * a) := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih => exact (h s x).bind_le ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem elim_calls {Q α β : Type} {R : Q → Type} {o : Q → Bool} {f : α → Prog Q R β} {b : β} {a : ℕ} (s : Option α)
    (h : ∀ x, (f x).Calls o a) : (s.elim (pure b) f).Calls o a := by
  cases s
  exacts [trivial, h _]

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {E : Rho → Mat} {pk : Online.Key}
  {o : (((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ → Bool} {x y z : ℕ}
theorem challenges_calls (r : Request Γ) (v) : (challenges (fun x => pure (H x)) pk r v : G.Chair ρ H E _).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_then (.digest (fun _ => .pure _ 0) _ _) fun _ =>
      (SlotRuns.Proof.quiet_each fun _ => .challengeOf (fun _ => .pure _ 0) _ _).map
  · trivial
variable (o) in
/-- A call of the oracle costs `x` marked calls, an ask `y` and a turn of the faulty parties `z`. -/
structure Prices (x y z : ℕ) : Prop where
  hash : ∀ q, (hashes (ρ := ρ) H E q).Calls o x
  ask : ∀ q, (Engine.ask H E q).Calls o y
  cue : ∀ q, (Engine.cue H E q).Calls o z
variable (p : Prices o x y z)
include p
theorem tell_calls (q) : (Engine.tell H E q).Calls o (y + z) := (p.ask q).bind fun _ => (p.cue _).bind (b := 0) fun _ => trivial
theorem toAll_calls (S q) : (toAll H E S q).Calls o (Γ.N * y + z) :=
  (Prog.Calls.each fun _ => .ite (p.ask _) (.pure _ _)).bind fun _ => (p.cue _).bind (b := 0) fun _ => trivial
variable (cuts : ∀ n, (G.cuts n).length ≤ G.depth)
include cuts
omit p in
theorem depth_le (A t) (m : G.Mem ρ) (j l) : Checks.depth (m.claim A t j l) ≤ G.depth := Finset.sup_le fun c _ => by
  have e : (m.claim A t j l c).blocks = if (m.claim A t j l c).Plain then [] else G.cuts (m.claim A t j l c).products.length := rfl
  rw [e]
  split_ifs
  exacts [Nat.zero_le _, cuts _]
theorem account_calls (m j l) : (account H E pk m j l).Calls o (x * (G.depth + 3) + 2 * (Γ.N * y + z)) := by
  unfold account
  refine (p.hash _).bind_le (b := (Γ.N * y + z) + (x * (G.depth + 2) + (Γ.N * y + z))) (fun st => (toAll_calls p ..).bind fun a => ?_)
    (le_of_eq (by ring))
  split
  · refine ((talk_calls _ (fun _ _ _ => p.hash _) (fun _ => .pure _ 0) _ _ _).mono
      (Nat.mul_le_mul_left x (Nat.add_le_add_right (depth_le cuts ..) 2))).bind fun t => ?_
    split
    · exact (toAll_calls p ..).bind (b := 0) fun _ => trivial
    · trivial
  · trivial
theorem accountsOf_calls (m S l) : (accountsOf H E pk m S l).Calls o (Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z))) :=
  (fold_calls (fun _ _ => (account_calls p cuts ..).map) _ _).mono
    (Nat.mul_le_mul_right _ (by rw [length_toList]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)))
theorem release_calls (panel m u msg k) : (release H E pk panel m u msg k).Calls o (Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z))) :=
  .ite trivial ((accountsOf_calls p cuts ..).bind (b := 0) fun _ => trivial)
theorem rounds_calls (panel msg) (left : ℕ) : ∀ m u a h, (rounds H E pk panel msg left m u a h).Calls o
    (left * (x * (Γ.N + 2) + (Γ.N * y + z)) + Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z))) := by
  induction left with
  | zero => exact fun _ _ _ _ => trivial
  | succ left ih =>
    intro m u a h
    generalize hA : Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z)) = A at ih ⊢
    generalize hB : left * (x * (Γ.N + 2) + (Γ.N * y + z)) = B at ih
    have total : (left + 1) * (x * (Γ.N + 2) + (Γ.N * y + z)) + A = Γ.N * x + x + (Γ.N * y + z + (x + (B + A))) := by rw [← hB]; ring
    have onward (m : G.Mem ρ) (e root list h) : Prog.Calls o (do
        let o ← toAll H E u.O fun j => .reply j u.au ((m.tasks u.au j).length - 1) e root list
        let ch : ℕ → Bytes × Chal ← match u.task with
          | .run r _ => challenges (fun x => pure (H x)) pk r (u.view ++ [u.said pk.2 e])
          | .audit _ => pure fun _ => ([], 0)
        let v := u.next pk.2 e ch (← hashes H E (.chain (u.round + 1) u.g e))
        if v.step pk.2 = .stop then pure (none, m, v) else rounds H E pk panel msg left m v o h : G.Chair ρ H E _)
        (Γ.N * y + z + (x + (B + A))) := by
      refine (toAll_calls p ..).bind fun _ => ?_
      split
      · exact quiet_then (challenges_calls ..) fun _ => (p.hash _).bind fun _ => .ite trivial (ih ..)
      · exact quiet_then (.pure _ 0) fun _ => (p.hash _).bind fun _ => .ite trivial (ih ..)
    rw [total]
    unfold rounds
    refine .ite ?_ ?_
    · refine (Prog.Calls.each (a := x) fun j => ?_).bind_le (b := Γ.N * y + z + (x + (B + A)))
        (fun _ => .ite trivial (.ite (onward ..) ?_)) (by omega)
      · exact elim_calls _ fun _ => (p.hash _).map
      · exact (toAll_calls p ..).bind_le (fun _ => (hA ▸ accountsOf_calls p cuts .. : Prog.Calls o _ A).bind (b := 0) fun _ => trivial) (by omega)
    · dsimp only
      split
      · exact (hA ▸ release_calls p cuts .. : Prog.Calls o _ A).map.mono (by omega)
      · refine .ite trivial ?_
        split_ifs
        · exact (quiet_then (.pure _ 0) fun _ => onward ..).mono (by omega)
        · exact (p.hash _).map.bind_le (fun _ => onward ..) (by omega)
omit cuts in
theorem batch_calls (m j q c n) : (batch H E m j q c n).Calls o (3 * (y + z) + 2 * (Γ.N * y + z)) := by
  unfold batch
  refine (tell_calls p _).bind_le (b := Γ.N * y + z + (y + z + (y + z + (Γ.N * y + z))))
    (fun _ => (toAll_calls p ..).bind fun _ => (tell_calls p _).bind fun _ => ?_) (by omega)
  split
  · exact (tell_calls p _).bind fun _ => (toAll_calls p ..).bind (b := 0) fun _ => trivial
  · trivial
variable (G) in
/-- The price of one attempt. -/
def price (x y z : ℕ) : ℕ := x * (2 * Γ.N * G.depth + 38 * Γ.N + 66) + y * (Γ.N * (4 * Γ.N + 42) + 6) + z * (4 * Γ.N + 48)
theorem serve_calls (levels : ∀ T mode, G.levels T mode ≤ 5) (m j) : (serve H E pk m j).Calls o (price G x y z) := by
  have run (panel msg) (k n : ℕ) (l : k ≤ n) (m u a h) : (rounds H E pk panel msg k m u a h).Calls o
      (n * (x * (Γ.N + 2) + (Γ.N * y + z)) + Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z))) :=
    (rounds_calls p cuts panel msg k m u a h).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _)
  unfold serve
  refine Prog.Calls.mono ((toAll_calls p ..).bind fun _ => (batch_calls p ..).bind fun _ => (batch_calls p ..).bind fun _ =>
    (toAll_calls p ..).bind fun _ => (p.hash _).bind fun _ => (run _ _ _ 23 (Nat.add_le_add_right (levels ..) 18) ..).bind
      (b := Γ.N * y + z + (Γ.N * y + z + (x + (9 * (x * (Γ.N + 2) + (Γ.N * y + z)) + Γ.N * (x * (G.depth + 3) + 2 * (Γ.N * y + z))))))
      fun ⟨r, _, _⟩ => (toAll_calls p ..).bind fun _ => ?_) ?_
  · cases r
    · exact (toAll_calls p ..).bind fun _ => (p.hash _).bind fun _ =>
        (run _ _ _ 9 (Nat.add_le_add_right (levels ..) 4) ..).bind (b := 0) fun _ => trivial
    · trivial
  · refine le_trans (Nat.le_add_right _ (2 * (Γ.N * y) + 2 * z)) (le_of_eq ?_)
    unfold price
    ring
theorem chair_calls (levels : ∀ T mode, G.levels T mode ≤ 5) (known key next r) :
    (chair H E pk known key next r).Calls o (y + z + r * price G x y z) :=
  (tell_calls p _).bind fun _ => ((fold_calls (fun _ _ => (serve_calls p cuts levels ..).map) _ _).mono (by rw [List.length_range])).map
end Tally
open Tally

theorem chairCounts : ChairCounts := by
  intro H E Γ G ρ pk known key next r A c _ levels cuts cheat h k
  let isHash : (((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ → Bool := fun | .inl (.inl (.inr _)) => true | _ => false
  let isAsk : (((World.plain H E).Q ⊕ G.Hash) ⊕ G.Ask ρ) ⊕ G.Cue ρ → Bool := fun | .inl (.inr _) => true | _ => false
  have c₁ := chair_calls (o := isHash) (pk := pk)
    ⟨fun _ => .call_one _, fun _ => .call_zero rfl 0, fun _ => .call_zero rfl 0⟩ cuts levels known key next r
  have c₂ := chair_calls (o := isAsk) (pk := pk)
    ⟨fun _ => .call_zero rfl 0, fun _ => .call_one _, fun _ => .call_zero rfl 0⟩ cuts levels known key next r
  have c₃ := chair_calls (H := H) (E := E) (o := Sum.isRight) (pk := pk)
    ⟨fun _ => .call_zero rfl 0, fun _ => .call_zero rfl 0, fun _ => .call_one _⟩ cuts levels known key next r
  have hashing : (beside H E A (chair H E pk known key next r)).Calls (fun | .inl (.inr _) => true | _ => false) h := by
    refine ((Prog.Calls.serve_sum (univ : Finset Bool) (fun b => if b then isHash else Sum.isRight) (fun b => if b then 1 else c)
      (fun q s => ?_) (m := fun b => if b then _ else _) (fun b _ => by cases b; exacts [c₃, c₁]) _).mono (le_of_eq ?_)).map
    · rw [Fintype.sum_bool]
      rcases q with ((q | q) | q) | q
      · exact q.elim
      · exact ((Prog.Calls.call_one _).mono (by simp [isHash])).map
      · exact (Prog.Calls.call_zero rfl _).map
      · exact (Prog.Calls.via (k := 1) (fun _ => .call_one _) (cheat q s)).mono (by simp [isHash])
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Tally.price, h]
      ring
  have asking : (beside H E A (chair H E pk known key next r)).Calls Sum.isRight k := by
    refine ((Prog.Calls.serve (k := 1) (fun q s => ?_) c₂ _).mono (le_of_eq ?_)).map
    · rcases q with ((q | q) | q) | q
      · exact q.elim
      · exact (Prog.Calls.call_zero rfl _).map
      · exact (Prog.Calls.call_one _).map
      · exact via_quiet (fun _ => .call_zero rfl 0) _
    · simp only [Tally.price, k]
      ring
  have left {o} (e : ∀ q, o (.inl (.inl q)) = false) (e' : ∀ q, o (.inr q) = false) :
      (beside H E A (chair H E pk known key next r)).Calls o h :=
    hashing.of_le fun q m => by
      rcases q with (q | q) | q
      exacts [absurd ((e q).symm.trans m) nofun, rfl, absurd ((e' q).symm.trans m) nofun]
  have right {o} (e : ∀ q, o (.inl q) = false) : (beside H E A (chair H E pk known key next r)).Calls o k :=
    asking.of_le fun q m => by
      rcases q with q | q
      exacts [absurd ((e q).symm.trans m) nofun, rfl]
  exact ⟨⟨left (fun _ => rfl) fun _ => rfl, left (fun _ => rfl) fun _ => rfl, left (fun _ => rfl) fun _ => rfl, left (fun _ => rfl) fun _ => rfl,
    right fun _ => rfl, right fun _ => rfl, right fun _ => rfl, right fun _ => rfl, right fun _ => rfl, right fun _ => rfl⟩,
    left (fun _ => rfl) fun _ => rfl, asking⟩
end ExactSeeds.Robust.Proof
