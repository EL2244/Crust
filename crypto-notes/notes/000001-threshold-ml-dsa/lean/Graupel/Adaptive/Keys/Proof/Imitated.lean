import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.HopCount
/-! # After influenced keys: the calls below the layer imitate -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Proof.Whole (sided)
variable {Q Q' Z D C α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {E : Evaluator} {d s g : ℕ}

/-- A route whose routines cost what the calls cost keeps each count. -/
theorem spent_via {w : Q → ℕ} {w' : Q' → ℕ} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ y n, w y ≤ n → Spent w' (r y) n fun _ m => m = n - w y)
    {p : Prog Q R α} {n P} (u : Spent w p n P) : Spent w' (p.via r) n P := by
  induction p generalizing n with
  | ret a => exact u
  | draw q f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih => exact Spent.bind (p := r x) (h x n u.1) fun a m e => e ▸ ih a (u.2 a)
theorem spent_widen {w : Q → ℕ} {k : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} {n P} (u : Spent (sided w 0) p n P) :
    Spent (sided (rate (D := D) (C := C) w k) 0) (p.via widen) n P :=
  spent_via (fun | .inl _, _, l => ⟨l, fun _ => rfl⟩ | .inr _, _, l => ⟨l, fun _ => rfl⟩) u
variable (K : Picked)
theorem spent_route {p : Wide.Below α} {n P} (u : Spent (weights d s g) p n P) : Spent (weights d s g) (p.via (route K)) n P := by
  refine spent_via ?_ u
  rintro (x | (_ | _ | ⟨⟨k, x⟩, i, j⟩ | _ | _)) n l
  case inr.pad => simp only [route]; cases K (i, j) <;> exact ⟨l, fun _ => rfl⟩
  all_goals exact ⟨l, fun _ => rfl⟩
theorem spent_loading (t : Store E) (e n) : Spent (weights d s g) (load K t e) n fun a m => m = n ∧ a.tossed = t.tossed := by
  unfold load; split
  exacts [⟨Nat.zero_le _, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩]
theorem spent_loads : ∀ (l : List Falls.Gate.Edge) (t : Store E) n,
    Spent (weights d s g) (l.foldlM (load K) t) n fun a m => m = n ∧ a.tossed = t.tossed
  | [], _, _ => ⟨rfl, rfl⟩
  | e :: l, t, n => by
    rw [List.foldlM_cons]
    exact (spent_loading K t e n).bind fun a m u => u.1 ▸ (spent_loads l a m).mono fun _ _ v => ⟨v.1, v.2.trans u.2⟩
attribute [local irreducible] each Falls.Gate.State.send in
theorem picking_follows (P : Setting E) : Follows (countJudge (weights d s g)) (picking K P) (picking K P) (Left g)
    ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩ :=
  have h := imitating_follows (d := d) (s := s) (g := g) P
  have same {k v} {t a t' : Store E} {n} (r : Left g k v t t' n) (e : a.tossed = t.tossed) : Left g k v a t' n := by
    simpa only [Left, waiting', e] using r
  ⟨h.less, h.low, h.low', h.up, h.commit, h.coin, h.gate, h.other, h.edge,
    fun v e k t t' n r => (spent_loading K t e n).bind fun a m u => h.value v e k a t' m (u.1 ▸ same r u.2),
    h.look, h.lot, h.fix, h.bare, h.unseal, h.test, h.settle, h.free,
    fun v i x W k t t' n r => (spent_loads K _ t n).bind fun a m u => h.emit v i x W k a t' m (u.1 ▸ same r u.2),
    h.tell, h.close, h.mark, h.sync, h.finish, h.grow, rfl⟩
theorem imitated : Imitated := fun S E F n N B q m d s g h h' i => by
  let ρ : Rates := ⟨d, max d s, 0, 0, 5 * d + 256 * s + 2 * g, 0, g⟩
  refine (costs_run (imitate S F n N) (w := rate ρ.of g) (fun k y l => match y with
      | .inl t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l | .inr t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l) (b := 0)
    (K := max d s * q + (37 * d + 256 * s + 3 * g) * m) (N := max d s * q + (37 * d + 256 * s + 3 * g) * m + 3 * d)
    ?_ ?_ ?_ (fun i => (costs_of_two (h i) (h' i)).weaken ?_ le_rfl) i ?_).mono (by nlinarith)
  · rintro _ _ (_ | _) _ <;> exact pay_less _ _ _
  · rintro ((x | c) | c) k (⟨b, T, μ, t⟩ | ⟨b, ⟨P, K⟩, μ, t⟩) l r
    · refine spent_map (spent_widen (spent_map (P := fun a l => g * waiting' a.2.1.listed a.2.2 + k ≤ l)
        (P' := fun (a : _ × Table × Memory E × Store E) l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l) ?_ fun _ _ u => u)) fun _ _ u => u
      have u := (imitating_follows (d := d) (s := s) (g := g) ⟨F, n, N, T⟩).serve (P := ⟨F, n, N, T⟩) x μ k t t l r
      cases x
      case ora => exact u.mono fun _ _ e => e.choose_spec.2.2
      case mark => exact spent_map u fun _ _ e => e.choose_spec.2.2
      all_goals exact pay_less _ _ _ (Nat.le_add_right ..) r
    · exact spent_map (spent_widen (spent_map (spent_route K ((picking_follows K P).serve (P := P) x μ k t t l r))
        (P' := fun (a : _ × (Setting E × Picked) × Memory E × Store E) l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l)
        fun _ _ e => e.choose_spec.2.2)) fun _ _ u => u
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
  · rintro _ (_ | ⟨_ | _, _⟩) _ _ <;> trivial
  · rintro ((x | _) | _)
    · show ρ.of x ≤ if x.isOra then _ else _
      unfold Rates.of; split_ifs <;> dsimp only [ρ] <;> omega
    all_goals show g ≤ 37 * d + 256 * s + 3 * g; omega
  · generalize max d s * q + (37 * d + 256 * s + 3 * g) * m = K
    refine ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ => ?_⟩⟩⟩
    show g * 0 + (0 + K) ≤ K + 3 * d - d - d - d
    omega
end Graupel.Adaptive.After
