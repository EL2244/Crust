import Sponge.Games
import Sponge.ShortBad
import Sponge.Depth
/-! The transfer of a game from the permutation to the oracles. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y)
variable {C R W F : Type} {step : W → C → Orc (R × W)} {won : F → W → Orc Bool} {fit : XQ → Prop}

theorem game_paid {π : St → St} {I : W → Prop} {κ off : C → Nat} {ok : F → Prop} {m : Nat}
    (hs : ∀ w c, I w → off c = 0 → Spends fit (sponge π) (fun r => I r.2) (step w c) [] (κ c))
    (hw : ∀ w f, I w → ok f → Spends fit (sponge π) (fun _ => True) (won f w) [] m)
    (A : Prog (C ⊕ PQ) (R ⊕ St) F) {q n e N : Nat} (hq : A.Budget isPerm q) (hn : A.Budget (onCmd κ) n)
    (h0 : A.Budget (onCmd off) 0) (he : Ends ok A) {w : W} (hI : I w) {l : List XQ} (hl : Covered l e) (hN : q + n + m + e ≤ N) :
    Paid fit π (game step won A w) l N := by
  induction A generalizing q n e w l N with
  | ret f => exact paid_up ((hw w f hI he).grow hl) fun _ _ _ c => c.le (by omega)
  | ask x k ih =>
    cases x with
    | inl c =>
      have a : κ c ≤ n := hn.1
      refine paid_up ((hs w c hI (Nat.le_zero.1 h0.1)).grow hl) fun r u p cu => ?_
      refine ih (.inl r.1) (hq.2 _) (hn.2 _) ((h0.2 _).mono (Nat.sub_le ..)) (he _) p cu ?_
      simp only [isPerm, onCmd]; omega
    | inr p =>
      have a : 1 ≤ q := hq.1
      rw [game]
      refine ⟨by omega, ih (.inr (answer π p)) (hq.2 _) (hn.2 _) (h0.2 _) (he _) hI hl ?_⟩
      simp only [isPerm, onCmd]; omega
  | coin d k ih => exact fun b hb => ih b (hq b hb) (hn b hb) (h0 b hb) (he b hb) hI hl hN

theorem in_depth {a m : Nat} (h : a ≤ 2 ^ 9 := by decide) : a + m / 136 ≤ depth m := Nat.add_le_add_right h _
theorem Covered.each {l n p} (h : Covered l n) (m : p ∈ l) : calls p ≤ n := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨j, c, e⟩ := a p m
  obtain ⟨u, v, rfl⟩ := List.append_of_mem e
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at b
  exact Nat.le_trans (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 64 c) 63)) _)
    (show calls (p.1, p.2.1, j) ≤ n by omega)
variable {L : Nat}
theorem Spends.within {α : Type} {O P l n} {T : Orc α} (h : Spends Short O P T l n) (g : ∃ a, Gives O T a) (k : n ≤ L) : Spends (Within L) O P T l n := by
  suffices z : Spends (Within L) O P T l n ∧ Covered l n from z.1
  induction T generalizing l with
  | ret a => exact ⟨h, h.1⟩
  | ask p f ih =>
    have := ih _ h.2 g
    exact ⟨⟨⟨h.1, Nat.le_trans (this.2.each List.mem_cons_self) k⟩, this.1⟩, this.2.sub fun _ => List.mem_cons_of_mem _⟩
  | coin => exact g.elim fun _ x => x.elim
theorem joined_budget {xof : XQ → C} {get : R → Option Y} {A : Prog (C ⊕ PQ) (R ⊕ St) F} {c : C → Nat} {q k b : Nat} (hc : ∀ p, c (xof p) ≤ b)
    (hq : A.Budget isPerm q) (hk : A.Budget (onCmd c) k) : (joined xof get L A).Budget c (k + 4 * b * q) := by
  refine Orc.budget_map (via_budget (c := c) (c' := c) (b := 4 * b) (fun _ _ => ?_) (fun s p => ?_) A hk hq _) _
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · exact Orc.budget_map (lift_budget hc (step_budget _ s p)) _

variable (step won L) (w : W) (xof : XQ → C) (ans : Y → R) (get : R → Option Y) (I : W → Prop)
/-- From the permutation to the oracles: a command costs κ calls, and the test costs m. -/
theorem transfers (κ off : C → Nat) (ok : F → Prop) (m : Nat)
    (hx : ∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) (hg : ∀ y, get (ans y) = some y) (hI : I w)
    (hs : ∀ π w c, I w → off c = 0 → Spends (Within L) (sponge π) (fun r => I r.2) (step w c) [] (κ c))
    (hw : ∀ π w f, I w → ok f → Spends (Within L) (sponge π) (fun _ => True) (won f w) [] m)
    (A : Prog (C ⊕ PQ) (R ⊕ St) F) (q n : Nat) (hq : A.Budget isPerm q) (hn : A.Budget (onCmd κ) n)
    (h0 : A.Budget (onCmd off) 0) (he : Ends ok A) :
    wins (fun _ => step) w won A ≤ Processor.wins step w won (joined xof get L A) + term (q + n + m) ∧
      ∀ (c : C → Nat) (k b : Nat), (∀ p, c (xof p) ≤ b) → A.Budget (onCmd c) k → (joined xof get L A).Budget c (k + 4 * b * q) := by
  refine ⟨?_, fun c k b hc hk => joined_budget hc hq hk⟩
  have k := (indifferentiable L).1 (game step won A w) (q + n + m) fun π => game_paid (hs π) (hw π) A hq hn h0 he hI (.nil 0) (by omega)
  have a : wins (fun _ => step) w won A = real (game step won A w) := E_congr _ fun π =>
    ((Orc.E_under _ _ ind).symm.trans (game_real π (fun _ _ => rfl) (fun _ _ => rfl) A w)).trans (Orc.E_under _ _ ind)
  have b : ideal (capped L) (game step won A w) = Processor.wins step w won (joined xof get L A) := by
    unfold ideal Processor.wins joined Dist.Pr
    rw [Prog.map, via_bind, Orc.bind_bind]
    exact (E_run_map _ _ (Prod.fst : Bool × Sim → Bool) _ fun r => ind r.1).symm.trans
      (congrArg (fun P : Orc Bool => (P.run (lazy (FinSum.univ Y)) []).E fun r => ind r.1) (game_ideal hx hg (fun _ _ => rfl) (fun _ _ => rfl) A w _))
  rw [a, ← b]; exact k
end MlDsa.Sponge
