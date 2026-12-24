import Gyre.Engine.Proof.Trace
import Gyre.Engine.Proof.Lift
/-! # A bijection on the circuit's tape extends to the masks of the check -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {α : Type}

theorem gatesOf_value (r : Round Fq) : (gatesOf r).map (fun g => g.1 * g.2.1 - g.2.2) = r.value := by
  simp [gatesOf, Round.value, Function.comp_def]
/-- The claims of a run in the clear. -/
def trueClaims : Circ Fq α → List (Claim Fq)
  | .ret _ => []
  | .ask r k => ((gatesOf r).mapIdx fun i g => (g.1, g.2.1, held (r.value.getD i 0) g.2.2)) ++ trueClaims (k r.value)
theorem trueClaims_true (c : Circ Fq α) : ∀ x ∈ trueClaims c, x.1 * x.2.1 = x.2.2 := by
  induction c with
  | ret => simp [trueClaims]
  | ask r k ih =>
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
      rw [← gatesOf_value, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp [held]
    · exact ih _ x hx
theorem trueClaims_length (c : Circ Fq α) : (trueClaims c).length = (c.run.1.map List.length).sum := by
  induction c with
  | ret => rfl
  | ask r k ih => simp [trueClaims, Circ.run, ih, ← gatesOf_value]
theorem bySums_open (K : α → List (Claim Fq) → Plan Fq) (hK : ∀ a cs, (K a cs).Open) (c : Circ Fq α) (cs) :
    (bySums K c cs).Open := by cases c; exacts [hK _ _, rfl]
theorem pass_bySums (K : α → List (Claim Fq) → Plan Fq) (hK : ∀ a cs, (K a cs).Open) (c : Circ Fq α) (cs) (V : View p) :
    (bySums K c cs).Pass V ↔ ∃ V', V = c.run.1.map .sums ++ V' ∧ (K c.run.2 (cs ++ trueClaims c)).Pass V' := by
  induction c generalizing cs V with
  | ret => simp [bySums, Circ.run, trueClaims]
  | ask r k ih =>
    rw [bySums, pass_sum _ _ (fun o => bySums_open K hK _ _), gatesOf_value]
    simp only [ih, Circ.run, trueClaims, List.map_cons, List.cons_append, List.append_assoc]
    constructor
    · rintro ⟨_, rfl, V', rfl, h⟩; exact ⟨V', rfl, h⟩
    · rintro ⟨V', rfl, h⟩; exact ⟨_, rfl, V', rfl, h⟩
theorem check_open (τ : ℕ → Fq) (cs) (k : Plan Fq) : (check τ cs k).Open := by unfold check; split <;> rfl
theorem pass_batch (τ : ℕ → Fq) (c : Circ Fq α) (k : α → Plan Fq) (V : View p) :
    (batch τ c k).Pass V ↔ ∃ V', V = c.run.1.map .sums ++ V' ∧ (check τ (trueClaims c) (k c.run.2)).Pass V' := by
  rw [batch, pass_bySums _ (fun _ _ => check_open _ _ _), List.nil_append]

def firstX (γ : Ext Fq) (cs : List (Claim Fq)) (s : ℕ) : Ext Fq := (γ.pow (16 * (s / 16))).act (.of (cs.getD s 0).1)
def firstY (cs : List (Claim Fq)) (s : ℕ) : Ext Fq := .of (cs.getD s 0).2.1
def checkTrace (B : ℕ → Ext Fq) (cs : List (Claim Fq)) : View p → ℕ → Ext Fq
  | .coin γ :: V => trace B 6 cs.length (firstX γ cs) (firstY cs) V
  | _ => B
theorem checkTrace_inj (B B' : ℕ → Ext Fq) (cs) (V : View p) (h : ∀ b < 184, checkTrace B cs V b = checkTrace B' cs V b) :
    ∀ b < 184, B b = B' b := by
  unfold checkTrace at h
  split at h
  · exact fun b hb => trace_inj B B' 6 le_rfl _ _ _ _ (fun b _ hb => h b hb) b (by omega) hb
  · exact h
theorem check_pass {τ τ' : ℕ → Fq} {k k' : Plan Fq} {cs cs' : List (Claim Fq)} {V : View p} (hl : cs.length = cs'.length)
    (hc : ∀ x ∈ cs, x.1 * x.2.1 = x.2.2) (h : ∀ b < 184, checkTrace (blocks τ) cs V b = checkTrace (blocks τ') cs' V b)
    (hp : (check τ' cs' k').Pass V) : (check τ cs k).Pass V := by
  unfold check at hp ⊢
  by_cases hb : 16 ^ 6 < cs'.length
  · rw [if_pos hb] at hp; exact (Plan.not_pass_stop _ hp).elim
  rw [if_neg hb, pass_coin _ (fun _ => folds_open _ _ _ _ _ _ _ _)] at hp
  rw [if_neg (hl ▸ hb), pass_coin _ (fun _ => folds_open _ _ _ _ _ _ _ _)]
  obtain ⟨γ, V', rfl, hp⟩ := hp
  refine ⟨γ, V', rfl, folds_pass (X := firstX γ cs) (Y := firstY cs) (X' := firstX γ cs') (Y' := firstY cs') 6 le_rfl _
    (by omega) ⟨rfl, fun s hs => ?_, ?_⟩ (fun b _ hb => ?_) (hl ▸ hp)⟩
  · apply Ext.ev_injective
    rw [firstX, List.getD_eq_default _ _ hs]; simp
  · rw [Ext.ev_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    have := hc _ (List.getElem_mem hs)
    simp only [firstX, firstY, Ext.ev_act, Ext.ev_pow, Ext.ev_of, List.getD_eq_getElem _ _ hs, ← this, map_mul]
    rw [show γ.ev ^ s = γ.ev ^ (s % 16) * γ.ev ^ (16 * (s / 16)) by rw [← pow_add, Nat.mod_add_div]]
    ring
  · have := h b hb
    simp only [checkTrace] at this
    rw [this, hl]

theorem redraw_core {Δ : Type} {n : ℕ} (hn : 2944 ≤ n) (c : (ℕ → Fq) → Circ Fq α)
    (hc : ∀ τ τ', (∀ x, 2944 ≤ x → τ x = τ' x) → c τ = c τ') (Φ : (Fin n → Fq) × Δ ≃ (Fin n → Fq) × Δ)
    (hlow : ∀ τ δ (x : Fin n), x.val < 2944 → (Φ (τ, δ)).1 x = τ x) (V : View p) :
    ∃ Θ : (Fin n → Fq) × Δ ≃ (Fin n → Fq) × Δ, ∀ τ δ, ∃ τ₀ : Fin n → Fq, (∀ x : Fin n, 2944 ≤ x.val → τ₀ x = τ x) ∧
      (Θ (τ, δ)).2 = (Φ (τ₀, δ)).2 ∧ (∀ x : Fin n, 2944 ≤ x.val → (Θ (τ, δ)).1 x = (Φ (τ₀, δ)).1 x) ∧
      c (nth (Θ (τ, δ)).1) = c (nth (Φ (τ₀, δ)).1) ∧
      ((c (nth (Φ (τ₀, δ)).1)).run.1 = (c (nth τ₀)).run.1 → ∀ k k',
        (batch (nth (Θ (τ, δ)).1) (c (nth (Θ (τ, δ)).1)) k).Pass V → (batch (nth τ) (c (nth τ)) k').Pass V) := by
  let W (τ : Fin n → Fq) : Fin n → Fq := fun x => if x.val < 2944 then
    nth (checkTrace (blocks (nth τ)) (trueClaims (c (nth τ))) (V.drop (c (nth τ)).run.1.length) (x / 16)) (x % 16) else τ x
  have Wup (τ) (x : Fin n) (hx : 2944 ≤ x.val) : W τ x = τ x := if_neg (by omega)
  have hnth {τ τ' : Fin n → Fq} (h : ∀ x : Fin n, 2944 ≤ x.val → τ x = τ' x) : c (nth τ) = c (nth τ') :=
    hc _ _ fun x hx => by unfold nth; split; exacts [h _ hx, rfl]
  have Wlow {τ τ'} (h : ∀ x : Fin n, x.val < 2944 → W τ x = W τ' x) (b) (hb : b < 184) :
      checkTrace (blocks (nth τ)) (trueClaims (c (nth τ))) (V.drop (c (nth τ)).run.1.length) b =
      checkTrace (blocks (nth τ')) (trueClaims (c (nth τ'))) (V.drop (c (nth τ')).run.1.length) b := by
    funext e
    have he := e.isLt
    have := h ⟨16 * b + e, by omega⟩ (by show 16 * b + e.val < 2944; omega)
    simp only [W, show 16 * b + e.val < 2944 by omega, if_true, show (16 * b + e.val) / 16 = b by omega,
      show (16 * b + e.val) % 16 = e by omega, nth_lt _ _ he] at this
    exact this
  have Winj : Function.Injective W := by
    intro τ τ' h
    have hu : ∀ x : Fin n, 2944 ≤ x.val → τ x = τ' x := fun x hx => by rw [← Wup τ x hx, h, Wup τ' x hx]
    have hB := checkTrace_inj _ _ _ _ (fun b hb => (Wlow (fun x _ => congrFun h x) b hb).trans (by rw [← hnth hu]))
    funext x
    by_cases hx : x.val < 2944
    · have := congrFun (hB (x / 16) (by omega)) ⟨x % 16, by omega⟩
      simp only [blocks, Ext.read, Nat.div_add_mod, nth_lt _ _ x.isLt] at this
      exact this
    · exact hu x (by omega)
  let w : (Fin n → Fq) ≃ (Fin n → Fq) := Equiv.ofBijective W (Finite.injective_iff_bijective.1 Winj)
  refine ⟨(w.prodCongr (Equiv.refl Δ)).trans (Φ.trans (w.symm.prodCongr (Equiv.refl Δ))), fun τ δ => ?_⟩
  set τ' := w.symm (Φ (W τ, δ)).1 with hτ'
  have hW : W τ' = (Φ (W τ, δ)).1 := w.apply_symm_apply _
  have hu : ∀ x : Fin n, 2944 ≤ x.val → τ' x = (Φ (W τ, δ)).1 x := fun x hx => by rw [← Wup τ' x hx, hW]
  refine ⟨W τ, Wup τ, rfl, hu, hnth hu, fun hrun k k' hl => ?_⟩
  change (batch (nth τ') (c (nth τ')) k).Pass V at hl
  rw [← hnth hu, hnth (Wup τ)] at hrun
  obtain ⟨V', hV, hp⟩ := (pass_batch _ _ _ _).1 hl
  refine (pass_batch _ _ _ _).2 ⟨V', by rw [← hrun]; exact hV, check_pass (by rw [trueClaims_length, trueClaims_length, hrun])
    (trueClaims_true _) (fun b hb => ?_) hp⟩
  have := Wlow (τ := τ) (τ' := τ') (fun x hx => by rw [hW, hlow _ _ _ hx]) b hb
  have hd : V.drop (c (nth τ')).run.1.length = V' := by rw [hV, List.drop_left' (by simp)]
  rwa [← hrun, hd] at this

theorem redrawCheck : RedrawCheck := by
  intro p α Δ n hn c hc Φ hlow hup V
  obtain ⟨Θ, hΘ⟩ := redraw_core hn c hc Φ hlow V
  refine ⟨Θ, fun τ δ => ?_⟩
  obtain ⟨τ₀, h0, h1, h2, h3, h4⟩ := hΘ τ δ
  obtain ⟨g1, g2⟩ := hup τ₀ τ δ h0
  have hnth {τ τ' : Fin n → Fq} (h : ∀ x : Fin n, 2944 ≤ x.val → τ x = τ' x) : c (nth τ) = c (nth τ') :=
    hc _ _ fun x hx => by unfold nth; split; exacts [h _ hx, rfl]
  exact ⟨⟨h1.trans g1, fun x hx => (h2 x hx).trans (g2 x hx)⟩, fun hrun k k' hl ht =>
    h4 (by rw [hnth g2, hnth h0, hrun]) k k' ⟨hl, ht⟩⟩
end Gyre.Engine
