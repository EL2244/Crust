import Sponge.Games
import Sponge.FiveCore
import Sponge.FiveSpend
/-! From the model of the permutation to the model of the oracles, for any game. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)
variable {C R W F α β : Type} {next : Rule} {fit : XQ → Prop}

theorem under_up (π : St → St) (T : Orc α) (g : α → Rat) : (under (world π) (up T)).E g = (under (sponge π) T).E g := by
  induction T with
  | ret a => rfl
  | ask p k ih => rw [up, Orc.under_ask, Orc.under_ask]; exact ih _
  | coin d k ih => simp only [up, Orc.under_coin, ih]
variable {step : W → C → Orc (R × W)} {won : F → W → Orc Bool}
theorem game_real (π : St → St) {b : W → C ⊕ PQ → Orc ((R ⊕ St) × W)} (h1 : ∀ w c, b w (.inl c) = (step w c).map fun r => (.inl r.1, r.2))
    (h2 : ∀ w p, b w (.inr p) = .ret (.inr (answer π p), w)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) (w : W) :
    (under (sponge π) ((A.via b w).bind fun r => won r.1 r.2)).E ind = (under (world π) (game step won A w)).E ind := by
  induction A generalizing w with
  | ret f => rw [game, bind_ret, under_up]; rfl
  | ask q k ih =>
    cases q with
    | inl c =>
      rw [game, via, h1, Orc.bind_bind, Orc.map_bind', Orc.under_bind, Orc.under_bind, under_up]
      exact E_congr _ fun r => ih _ _
    | inr p => rw [game, via, h2, Orc.under_ask]; exact ih _ _
  | coin d k ih => simp only [game, via, Prog.bind, Orc.under_coin, ih]

theorem up_via (T : Orc α) (s : Sim) : (up T).via (both next) s = T.map (·, s) := by
  induction T with
  | ret a => rfl
  | ask p k ih => rw [up]; exact congrArg (Prog.ask p) (funext ih)
  | coin d k ih => rw [up]; exact congrArg (Prog.coin d) (funext ih)
variable {xof : XQ → C} {ans : Y → R} {get : R → Option Y}
theorem game_ideal (hx : ∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) (hg : ∀ y, get (ans y) = some y)
    {b : Sim → C ⊕ PQ → Prog C R ((R ⊕ St) × Sim)} (h1 : ∀ s c, b s (.inl c) = .ask c fun a => .ret (.inl a, s))
    (h2 : ∀ s p, b s (.inr p) = (lift xof get (s.step5 next p)).map fun r => (.inr r.1, r.2)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) (w : W) (s : Sim) :
    ((game step won A w).via (both next) s).map (·.1) = ((A.via b s).via step w).bind fun r => won r.1.1 r.2 := by
  induction A generalizing w s with
  | ret f => rw [game, bind_ret, up_via, Orc.map_map']; exact bind_ret _
  | ask q k ih =>
    cases q with
    | inl c =>
      rw [game, via_bind, up_via, Orc.map_bind', Orc.bind_map', via, h1]
      simp only [Prog.bind, via, Orc.bind_bind, ih]
    | inr p =>
      rw [game, via, via, h2, Orc.map_bind', via_bind, lift_via hx hg, both, Orc.map_bind', Orc.map_bind', Orc.bind_map', Orc.bind_bind]
      simp only [ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b w s)

theorem paid_up {π : St → St} {P : α → Prop} {T : Orc α} {f : α → Dis} {l : List XQ} {n N : Nat} (h : Spends fit (sponge π) P T l n)
    (hf : ∀ a u, P a → Covered u n → Paid fit π (f a) u N) : Paid fit π ((up T).bind f) l N := by
  induction T generalizing l with
  | ret a => exact hf a l h.2 h.1
  | ask p g ih => rw [up]; exact ⟨h.1, ih _ h.2⟩
  | coin d g ih => rw [up]; exact fun b hb => ih b (h b hb)
theorem game_paid {π : St → St} {I : W → Prop} {κ off : C → Nat} {ok : F → Prop} {m : Nat}
    (hs : ∀ w c, I w → off c = 0 → Spends fit (sponge π) (fun r => I r.2) (step w c) [] (κ c))
    (hw : ∀ w f, I w → ok f → Spends fit (sponge π) (fun _ => True) (won f w) [] m)
    (A : Prog (C ⊕ PQ) (R ⊕ St) F) {q n e : Nat} (hq : A.Budget isPerm q) (hn : A.Budget (onCmd κ) n) (h0 : A.Budget (onCmd off) 0)
    (he : Ends ok A) {w : W} (hI : I w) {l : List XQ} (hl : Covered l e) : Paid fit π (game step won A w) l (q + n + m + e) := by
  induction A generalizing q n e w l with
  | ret f => exact paid_up ((hw w f hI he).grow hl) fun _ _ _ c => c.le (by omega)
  | ask x k ih =>
    cases x with
    | inl c =>
      have a : κ c ≤ n := hn.1
      refine paid_up ((hs w c hI (Nat.le_zero.1 h0.1)).grow hl) fun r u p cu => ?_
      have := ih (.inl r.1) (hq.2 _) (hn.2 _) ((h0.2 _).mono (Nat.sub_le ..)) (he _) p cu
      rwa [show q - isPerm (Sum.inl c : C ⊕ PQ) + (n - onCmd κ (.inl c)) + m + (κ c + e) = q + n + m + e by
        simp only [isPerm, onCmd]; omega] at this
    | inr p =>
      have a : 1 ≤ q := hq.1
      rw [game]
      refine ⟨by omega, ?_⟩
      have := ih (.inr (answer π p)) (hq.2 _) (hn.2 _) (h0.2 _) (he _) hI hl
      rwa [show q - isPerm (Sum.inr p : C ⊕ PQ) + (n - onCmd κ (.inr p)) + m + e = q + n + m + e - 1 by
        simp only [isPerm, onCmd]; omega] at this
  | coin d k ih => exact fun b hb => ih b (hq b hb) (hn b hb) (h0 b hb) (he b hb) hI hl

theorem transfers_of {term : Nat → Nat → Rat} (h : Indifferentiable next fit term) : TransfersBy next fit term := by
  intro C R W F T step w won xof ans get I κ off ok m hT hx hg hI hs hw A q n hq hn h0 he
  refine ⟨?_, fun c k b hc hk => Orc.budget_map (via_budget (c := c) (c' := c) (b := 4 * b) (fun _ _ => ?_) (fun s p => ?_) A hk hq _) _⟩
  rotate_left
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · exact Orc.budget_map (lift_budget hc (h.2 s p)) _
  have k := h.1 T (game step won A w) (q + n + m) hT fun π _ => game_paid (hs π) (hw π) A hq hn h0 he (hI π) (.nil 0)
  have a : winsBy sponge T (fun _ => step) w won A = real T (game step won A w) := E_congr _ fun π =>
    ((Orc.E_under _ _ ind).symm.trans (game_real π (fun _ _ => rfl) (fun _ _ => rfl) A w)).trans (Orc.E_under _ _ ind)
  have b : ideal next T (game step won A w) = Processor.wins step w won (joinedBy next xof get T A) := by
    unfold ideal Processor.wins joinedBy Dist.Pr
    rw [Prog.map, via_bind, Orc.bind_bind]
    exact (E_run_map _ _ (Prod.fst : Bool × Sim → Bool) _ fun r => ind r.1).symm.trans
      (congrArg (fun P : Orc Bool => (P.run (lazy (MM.univ Y)) []).E fun r => ind r.1) (game_ideal hx hg (fun _ _ => rfl) (fun _ _ => rfl) A w _))
  rw [a, ← b]; exact k
end Threshold.Sponge.Five
