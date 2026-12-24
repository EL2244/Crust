import Glaze.Game.Proof.Sessions.StepsPays
import Common.Hops.Main
/-! # Sessions against quantum calls: what a layer pays for its own calls, by weights on the moves -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Paid
open Common hiding Vec
open Common.Hop Function Classical
open Sess (Costs Pays)
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}

theorem pays_add {c : Q → ℕ} {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Pays c p n P) (e : ℕ) :
    Pays c p (n + e) fun a m => ∃ m', P a m' ∧ m = m' + e := by
  induction p generalizing n with
  | ret a => exact ⟨n, h, rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right ..), fun r => ?_⟩
    rw [show n + e - c x = n - c x + e by have := h.1; omega]; exact ih r (h.2 r)
theorem spends_of_pays {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Pays (fun x => (c x).toNat) p n P) :
    Law.Spends c p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pays_of_spends {c : Q → Bool} {p : Prog Q R α} {n : ℕ} {P : α → ℕ → Prop} (h : Law.Spends c p n P) :
    Pays (fun x => (c x).toNat) p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs_bind_of_pays {c : Q → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h : Pays c p n fun a m => Costs c (f a) m) :
    Costs c (p >>= f) n := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- Calls below weigh `c`, and a private call weighs `p`. -/
abbrev price (c : Q' → ℕ) (p : ℕ) : Q' ⊕ Z → ℕ := Sum.elim c fun _ => p
theorem pays_right {c : Q' → ℕ} {p n : ℕ} {u : Prog (Q' ⊕ Z) (Two R' V) β} {P : β → ℕ → Prop} (h : Pays (price c p) u n P) :
    Pays (price c p) (right (V₀ := V₀) u) n P := by
  induction u generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem pays_via {c : Q' → ℕ} {p n : ℕ} {u : Prog Q' R' β} {P : β → ℕ → Prop} (h : Pays c u n P) :
    Pays (price c p) (u.via fun y => call (R := Two R' V) (.inl y)) n P := by
  induction u generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs_via {c : Q' → ℕ} {p n : ℕ} {u : Prog Q' R' β} (h : Costs c u n) :
    Costs (price c p) (u.via fun y => call (R := Two R' V) (.inl y)) n :=
  (pays_via (Pays.of_costs (b := 0) h le_rfl)).costs
theorem costs_right {c : Q' → ℕ} {p n : ℕ} {u : Prog (Q' ⊕ Z) (Two R' V) β} (h : Costs (price c p) u n) :
    Costs (price c p) (right (V₀ := V₀) u) n := (pays_right (Pays.of_costs (b := 0) h le_rfl)).costs

/-- The host pays for a call from its weight `w` and from a budget, which `J` ties to its state. -/
structure Solvent (c : Q' → ℕ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (w : Q → ℕ) (J : σ → ℕ → Prop) : Prop where
  up : ∀ s m m', J s m → m ≤ m' → J s m'
  pays : ∀ x s m, J s m → Pays c (h x s) (w x + m) fun r => J r.2
theorem Solvent.serve {c : Q' → ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {w J} (u : Solvent c h w J) {p : Prog Q R α} {n m s}
    (hp : Costs w p n) (hs : J s m) : Pays c (p.serve h s) (n + m) fun r => J r.2 := by
  induction p generalizing n m s with
  | ret a => exact u.up _ _ _ hs (Nat.le_add_left ..)
  | draw l k ih => exact fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    rw [show n + m = w x + m + (n - w x) by have := hp.1; omega]
    refine (pays_add (u.pays x s m hs) _).bind ?_
    rintro r _ ⟨m', j, rfl⟩
    rw [Nat.add_comm]; exact ih r.1 (hp.2 r.1) j
/-- The layer starts with the budget `a`, pays for each call from its weight and the budget, and ends within the budget. -/
structure Fund (L : Layer I R α I' R' α') (c : Q' → ℕ) (p : ℕ) (w : Q → ℕ) (J : L.σ → ℕ → Prop) (a : ℕ) : Prop where
  first : ∀ i, Pays (price c p) (L.first i) a fun y => J y.2
  host : Solvent (price c p) L.host w J
  last : ∀ r s m, J s m → Costs (price c p) (L.last r s) m
/-- The same with no budget beside the weights. -/
structure Flat (L : Layer I R α I' R' α') (c : Q' → ℕ) (p : ℕ) (w : Q → ℕ) (a : ℕ) : Prop where
  first : ∀ i, Costs (price c p) (L.first i) a
  host : ∀ x s, Costs (price c p) (L.host x s) (w x)
  last : ∀ r s, Costs (price c p) (L.last r s) 0
variable {L : Layer I R α I' R' α'} {c : Q' → ℕ} {p a n : ℕ} {w : Q → ℕ} {J : L.σ → ℕ → Prop} {A : I → Prog Q R α}
theorem Flat.fund (u : Flat L c p w a) : Fund L c p w (fun _ _ => True) a :=
  ⟨fun i => (Pays.of_costs (b := 0) (u.first i) le_rfl).imp fun _ _ _ => trivial, ⟨fun _ _ _ _ _ => trivial, fun x s _ _ =>
    (Pays.of_costs (u.host x s) le_rfl).imp fun _ _ _ => trivial⟩, fun r s _ _ => (u.last r s).mono (Nat.zero_le _)⟩
theorem Flat.comp (u : Flat L c p w a) {L' : Layer I' R' α' I'' R'' α''} {c' : Q'' → ℕ} {J' a'} (v : Fund L' c' p c J' a') :
    Fund (L.comp L') c' p w (fun s => J' s.2) (a + a') := by
  have inner : Solvent (price c' p) (L'.inner L.V) (price c p) J' := ⟨v.host.up, fun y s m j => by
    rcases y with x | z
    · exact pays_right (v.host.pays x s m j)
    · exact ⟨Nat.le_add_right .., fun _ => by simpa [Pays] using j⟩⟩
  refine ⟨fun i => ?_, ⟨fun s => v.host.up s.2, fun x s m j => Pays.map (inner.serve (u.host x s.1) j)⟩, fun r s m j => ?_⟩
  · rw [Nat.add_comm]
    refine (pays_add (pays_right (v.first i)) a).bind ?_
    rintro y _ ⟨m, j, rfl⟩
    rw [Nat.add_comm]; exact Pays.map (inner.serve (u.first y.1) j)
  · have := inner.serve (u.last r s.1) j
    rw [Nat.zero_add] at this
    exact costs_bind_of_pays (this.imp fun y m j => costs_right (v.last y.1 y.2 m j))
/-- The calls of the layer's own, where the messages of the adversary weigh at most `n`. -/
theorem Fund.own (u : Fund L c p w J a) {o : Q → Bool} {mark : Q' ⊕ L.Z → Bool} (e : ∀ y, (mark y).toNat = price c p y)
    (hA : ∀ i, Costs (fun x => if o x then 0 else w x) (A i) n) : L.Own o mark A (a + n) := by
  have e' : price c p = fun y => (mark y).toNat := funext fun y => (e y).symm
  have all (q : Prog Q R α) : ∀ s n m, Costs (fun x => if o x then 0 else w x) q n → J s m → L.Mine o mark q s (m + n) := by
    induction q with
    | ret r => exact fun s n m _ j => Costs.calls (e' ▸ (u.last r s m j).mono (Nat.le_add_right ..))
    | draw l k ih => exact fun s n m h j b hb => ih b s n m (h b hb) j
    | ask x k ih =>
      intro s n m ⟨h1, h2⟩ j
      unfold Layer.Mine
      split_ifs with hx
      · exact fun r => ih r s n m (by simpa [hx] using h2 r) j
      · simp only [hx, Bool.false_eq_true, if_false] at h1 h2
        rw [show m + n = w x + m + (n - w x) by omega]
        refine spends_of_pays (e' ▸ (pays_add (u.host.pays x s m j) _).imp ?_)
        rintro r _ ⟨m', j, rfl⟩
        exact ih r.1 r.2 _ m' (h2 r.1) j
  refine fun i => spends_of_pays (e' ▸ (pays_add (u.first i) n).imp ?_)
  rintro y _ ⟨m, j, rfl⟩
  exact all _ _ _ _ (hA y.1) j
theorem own_mono {o : Q → Bool} {mark : Q' ⊕ L.Z → Bool} (u : L.Own o mark A a) (l : a ≤ n) : L.Own o mark A n :=
  fun i => Pass.spends_up (u i) l fun _ _ _ e _ => Pass.mine_mono e (by omega)
/-- The calls that the layer makes below, where all calls of the adversary weigh at most `n`. -/
theorem Flat.run (u : Flat L c 0 w a) (hA : ∀ i, Costs w (A i) n) (i : I') : Costs c (L.run A i) (a + n) := by
  refine Costs.map (Costs.serve (c := price c 0) (fun y T => ?_) ((u.first i).bind fun y => ((hA y.1).serve u.host _).bind_free fun r => u.last ..) _)
  rcases y with x | z
  · exact Costs.map (Costs.call le_rfl)
  · simp only [keeps]; split
    exacts [Costs.pure, Costs.sample.map]
end Glaze.Game.Quantum.Sessions.Paid
