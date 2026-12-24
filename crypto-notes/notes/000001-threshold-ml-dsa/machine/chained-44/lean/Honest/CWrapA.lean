import Model.PE.LawMain
import Model.LK.BitsA
/-! Uniform functions read along an injection. -/
namespace E2E.Hon
open MM Skel Skel.Dist Classical E2E.PE
attribute [local irreducible] unifT unifNat draws

theorem unif_inj {I J α : Type} [FinT I] [FinT J] [FinT α] [Nonempty α] (ι : J → I) (hι : ∀ a b, ι a = ι b → a = b) (G : (J → α) → Rat) :
    (unifT (I → α)).E (fun b => G fun j => b (ι j)) = (unifT (J → α)).E G := by
  let sw : (I → α) × (J → α) → (I → α) × (J → α) := fun x => (fun i => if h : ∃ j, ι j = i then x.2 (choose h) else x.1 i, fun j => x.1 (ι j))
  have k : ∀ x j, (sw x).1 (ι j) = x.2 j := fun x j => by
    have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
    show (if h : ∃ j', ι j' = ι j then x.2 (choose h) else x.1 (ι j)) = _
    rw [dif_pos h, hι _ _ (choose_spec h)]
  have inv : ∀ x, sw (sw x) = x := fun x => Prod.ext (funext fun i => by
    show (if h : ∃ j, ι j = i then x.1 (ι (choose h)) else (if h : ∃ j, ι j = i then x.2 (choose h) else x.1 i)) = x.1 i
    by_cases h : ∃ j, ι j = i
    · rw [dif_pos h, choose_spec h]
    · rw [dif_neg h, dif_neg h]) (funext (k x))
  have e := unifT_bij sw sw inv inv fun x => G x.2
  rw [unifT_prod, unifT_prod] at e
  have l : ∀ b : I → α, (unifT (J → α)).E (fun d => G (sw (b, d)).2) = G fun j => b (ι j) := fun b => by
    show (unifT (J → α)).E (fun _ => G fun j => b (ι j)) = _
    rw [E_const, unifT_mass, Rat.one_mul]
  rw [E_congr _ l] at e
  rw [e]
  show (unifT (I → α)).E (fun _ => (unifT (J → α)).E G) = _
  rw [E_const, unifT_mass, Rat.one_mul]
theorem point_le {α : Type} [FinT α] (p : α → Prop) (h : ∀ a b, p a → p b → a = b) :
    (unifT α).Pr (fun a => decide (p a)) ≤ 1 / ((card α : Nat) : Rat) := by
  have n : (0 : Rat) ≤ ((card α : Nat) : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  by_cases c : ∃ x, p x
  · obtain ⟨x, hx⟩ := c
    refine Rat.le_trans (pr_le_of_inj (q := fun a => a = x) id (fun a ha => h a x ha hx) fun _ _ _ _ e => e) ?_
    have := unifT_Pr (α := α) (fun a => a = x)
    rw [cnt_eq_one] at this
    exact le_of_eq' (Eq.trans (by congr) (this.trans (by simp)))
  · have : (unifT α).Pr (fun a => decide (p a)) = 0 := by
      unfold Pr; rw [E_congr (g := fun _ => 0) _ fun a => by simp [ind, show ¬ p a from fun e => c ⟨a, e⟩], E_zero]
    rw [this, Rat.div_def, Rat.one_mul]; exact n
theorem pr_union {α : Type} (d : Dist α) (M : Nat) (p : α → Bool) (q : Nat → α → Bool) {c : Rat}
    (hp : ∀ a, p a = true → ∃ n, n < M ∧ q n a = true) (hq : ∀ n, n < M → d.Pr (q n) ≤ c) : d.Pr p ≤ M * c := by
  have h1 : d.Pr p ≤ d.E fun a => Skel.lsum (List.range M) fun n => ind (q n a) := E_mono _ fun a => by
    cases e : p a
    · exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
    · obtain ⟨n, hn, hq⟩ := hp a e
      have := le_lsum_of_mem (u := List.range M) (f := fun n => ind (q n a)) (fun _ _ => ind_nonneg _) (List.mem_range.2 hn)
      rwa [hq] at this
  rw [E_lsum] at h1
  have h2 := Skel.lsum_le (u := List.range M) (f := fun n => d.E fun a => ind (q n a)) (g := fun _ => c) fun n hn => hq n (List.mem_range.1 hn)
  rw [Skel.lsum_const, List.length_range] at h2
  exact Rat.le_trans h1 h2
theorem sumTo_shift (f : Nat → Int) : ∀ n, Sig.sumTo (n + 1) f = f 0 + Sig.sumTo n fun i => f (i + 1)
  | 0 => by simp [Sig.sumTo]
  | n + 1 => by
    have := sumTo_shift f n
    simp only [Sig.sumTo] at this ⊢; omega
theorem sum_map_eq {α : Type} (z : α) (f : α → Int) : ∀ l : List α, (l.map f).sum = Sig.sumTo l.length fun i => f (l.getD i z)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_eq z f l, List.length_cons, sumTo_shift]; rfl
theorem sum_abs (f : Nat → Int) (c : Nat) : ∀ n, (∀ i, i < n → (f i).natAbs ≤ c) → (Sig.sumTo n f).natAbs ≤ n * c
  | 0, _ => by simp [Sig.sumTo]
  | n + 1, h => by
    have a := sum_abs f c n fun i hi => h i (by omega)
    have b := h n (by omega)
    have : Sig.sumTo (n + 1) f = Sig.sumTo n f + f n := rfl
    rw [this, Nat.succ_mul]; omega

/-- The wide integers of distinct parties at one place are independent. -/
theorem law_wides (G : List Id) (hG : G.Nodup) {n : Nat} (hn : n < 4096) (F : Int → Rat) :
    (unifT (Bx → Fin (2 ^ 128))).E (fun b => F (G.map fun i => Par.wide (view (fun _ => false) ((fun _ => 0), (fun _ => 0), b) i
      ⟨fun _ => true, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩) n).sum) = (draws wideL 0 G.length).E fun w => F (Sig.sumTo G.length w) := by
  have h1 : n % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have h2 : ∀ k : Fin 10, k.val + 10 * (n / 2048) < 21 := fun k => by omega
  let ι : Fin G.length × Fin 10 → Bx := fun x => (G[x.1], ⟨0, by omega⟩, ⟨n % 2048, h1⟩, ⟨x.2 + 10 * (n / 2048), h2 x.2⟩)
  have hι : ∀ a b, ι a = ι b → a = b := fun a b e => by
    have e1 : G[a.1] = G[b.1] := congrArg (·.1) e
    have e2 : a.2.val + 10 * (n / 2048) = b.2.val + 10 * (n / 2048) := congrArg (·.2.2.2.val) e
    exact Prod.ext (Fin.ext ((List.getElem_inj hG).1 e1)) (Fin.ext (by omega))
  let W : (Fin G.length → Fin 10 → Fin (2 ^ 128)) → Nat → Int := fun g i =>
    if h : i < G.length then wideOf fun k => Sig.gauss gaussM (ofFin (g ⟨i, h⟩) 0 k).val else 0
  have a := unifT_fun G.length (fun _ (w : Fin 10 → Fin (2 ^ 128)) => wideOf fun k => Sig.gauss gaussM (ofFin w 0 k).val) (fun _ => wideL)
    (fun _ => 0) (fun _ _ => law_wide) fun w => F (Sig.sumTo G.length w)
  have c := unifT_bij (α := Fin G.length × Fin 10 → Fin (2 ^ 128)) (β := Fin G.length → Fin 10 → Fin (2 ^ 128))
    (fun w i k => w (i, k)) (fun g x => g x.1 x.2) (fun _ => rfl) (fun _ => rfl) fun g => F (Sig.sumTo G.length (W g))
  have d := unif_inj ι hι fun w => F (Sig.sumTo G.length (W fun i k => w (i, k)))
  unfold draws
  rw [← a, ← c, ← d]
  refine E_congr _ fun b => congrArg F ?_
  rw [sum_map_eq 0]
  refine Sig.sumTo_congr fun i hi => ?_
  show _ = if h : i < G.length then _ else _
  rw [dif_pos hi]
  refine dep_chain 9 9437184 _ _ fun k hk => congrArg (Sig.gauss gaussM) ?_
  have hk' : k + 10 * (n / 2048) < 21 := by omega
  show (if h : 0 < 64 ∧ n % 2048 < 2048 ∧ k + 10 * (n / 2048) < 21 then _ else 0) = _
  rw [dif_pos ⟨by omega, h1, hk'⟩, ofFin, dif_pos hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem zeros_le (p N n m : Nat) [NeZero p] (hn : n + m ≤ N) :
    (draws (unifNat p) 0 N).Pr (fun x => decide (∀ e, e < m → x (n + e) % p = 0)) ≤ 1 / ((p ^ m : Nat) : Rat) := by
  have d := unif_inj (I := Fin N) (J := Fin m) (α := Fin p) (fun e => ⟨n + e, by omega⟩)
    (fun a b e => Fin.ext (by have := congrArg Fin.val e; simp only at this; omega)) fun w => ind (decide (w = fun _ => 0))
  have q := point_le (α := Fin m → Fin p) (fun w => w = fun _ => 0) fun a b x y => x.trans y.symm
  rw [card_fun, card_fin, card_fin] at q
  unfold Pr at q ⊢
  rw [← law_nats]
  refine Rat.le_trans (E_mono _ fun w => ?_) (Rat.le_trans (le_of_eq' d) (Rat.le_trans (le_of_eq' (by congr)) q))
  by_cases c : ∀ e, e < m → (ofFin w 0 (n + e)).val % p = 0
  · have : (fun j : Fin m => w ⟨n + j, by omega⟩) = fun _ => 0 := funext fun j => by
      have x := c j j.isLt
      rw [ofFin, dif_pos (by omega), Nat.mod_eq_of_lt (Fin.isLt _)] at x
      exact Fin.ext x
    simp only [this, decide_true]; exact ind_le_one _
  · simp only [c, decide_false]; exact ind_nonneg _
end E2E.Hon
