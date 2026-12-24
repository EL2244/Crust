import MoulinMajority.Lines.Model.Functions
open Common
noncomputable section
namespace Moulin.Proof.Lines.Chain.Cell
open Classical Finset Shared.Games

def ph (x : Fq) : ZMod (2 ^ 14) := ((2 ^ 15 * x.val + q) / (2 * q) : ℕ)
theorem enc_apply (w : Vec 6 Fq) (i : Fin (6 * 256)) : enc' 14 w i = ph (w i) := rfl
def spot (x : Fq) : ℕ := (2 ^ 15 * x.val + q) % (2 * q) / 2 ^ 15
theorem spot_lt (x : Fq) : spot x < 512 := by
  have := Nat.mod_lt (2 ^ 15 * x.val + q) (by norm_num : 2 * q > 0)
  unfold spot; generalize (2 ^ 15 * x.val + q) % (2 * q) = r at *
  norm_num at *; omega
theorem spot_arith (t t' : ℕ) (ht : t < 8380417) (ht' : t' < 8380417)
    (h : (32768 * t + 8380417) / 16760834 % 16384 = (32768 * t' + 8380417) / 16760834 % 16384)
    (h2 : (32768 * t + 8380417) % 16760834 / 32768 = (32768 * t' + 8380417) % 16760834 / 32768) : t = t' := by
  have k := Nat.div_add_mod (32768 * t + 8380417) 16760834
  have k' := Nat.div_add_mod (32768 * t' + 8380417) 16760834
  have l := Nat.mod_lt (32768 * t + 8380417) (by norm_num : 16760834 > 0)
  have l' := Nat.mod_lt (32768 * t' + 8380417) (by norm_num : 16760834 > 0)
  generalize (32768 * t + 8380417) / 16760834 = n at *
  generalize (32768 * t' + 8380417) / 16760834 = n' at *
  generalize (32768 * t + 8380417) % 16760834 = r at *
  generalize (32768 * t' + 8380417) % 16760834 = r' at *
  have j := Nat.div_add_mod r 32768
  have j' := Nat.div_add_mod r' 32768
  have m := Nat.mod_lt r (by norm_num : 32768 > 0)
  have m' := Nat.mod_lt r' (by norm_num : 32768 > 0)
  generalize r / 32768 = a at *
  generalize r' / 32768 = a' at *
  generalize r % 32768 = b at *
  generalize r' % 32768 = b' at *
  subst h2
  have hn : n ≤ 16384 := by omega
  have hn' : n' ≤ 16384 := by omega
  have : n = n' ∨ (n = 0 ∧ n' = 16384) ∨ (n = 16384 ∧ n' = 0) := by omega
  rcases this with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
theorem eq_of_ph {x x' : Fq} (h : ph x = ph x') (h2 : spot x = spot x') : x = x' :=
  ZMod.val_injective _ (spot_arith _ _ (ZMod.val_lt x) (ZMod.val_lt x') ((ZMod.natCast_eq_natCast_iff' ..).1 h) h2)

def pairOf (a : Fp) (x y : ZMod (2 ^ 14)) : ZMod (2 ^ 14) × ZMod (2 ^ 14) :=
  let W : Fp := (x.val + 2 ^ 21 * y.val : ℕ) + a
  ((W.val : ℕ), (W.val / 2 ^ 21 : ℕ))
def wraps (a : Fp) (x y : ZMod (2 ^ 14)) : Bool := decide (x.val + 2 ^ 21 * y.val + a.val < P)
theorem pair_arith (x y x' y' a : ℕ) (hx : x < 16384) (hy : y < 16384) (hx' : x' < 16384) (hy' : y' < 16384)
    (ha : a < 16476570255361)
    (hc : x + 2097152 * y + a < 16476570255361 ↔ x' + 2097152 * y' + a < 16476570255361)
    (h1 : (x + 2097152 * y + a) % 16476570255361 % 16384 = (x' + 2097152 * y' + a) % 16476570255361 % 16384)
    (h2 : (x + 2097152 * y + a) % 16476570255361 / 2097152 % 16384 =
      (x' + 2097152 * y' + a) % 16476570255361 / 2097152 % 16384) : x = x' ∧ y = y' := by
  have e : ∃ c, (x + 2097152 * y + a) % 16476570255361 + c = x + 2097152 * y + a ∧
      (x' + 2097152 * y' + a) % 16476570255361 + c = x' + 2097152 * y' + a := by
    by_cases u : x + 2097152 * y + a < 16476570255361
    · exact ⟨0, by rw [Nat.mod_eq_of_lt u]; rfl, by rw [Nat.mod_eq_of_lt (hc.1 u)]; rfl⟩
    · have u' : ¬ x' + 2097152 * y' + a < 16476570255361 := fun v => u (hc.2 v)
      refine ⟨16476570255361, ?_, ?_⟩
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨c, e1, e2⟩ := e
  generalize (x + 2097152 * y + a) % 16476570255361 = W at *
  generalize (x' + 2097152 * y' + a) % 16476570255361 = W' at *
  have hxx : x = x' := by omega
  subst hxx
  refine ⟨rfl, ?_⟩
  have j := Nat.div_add_mod W 2097152
  have j' := Nat.div_add_mod W' 2097152
  have m := Nat.mod_lt W (by norm_num : 2097152 > 0)
  have m' := Nat.mod_lt W' (by norm_num : 2097152 > 0)
  generalize W / 2097152 = z at *
  generalize W' / 2097152 = z' at *
  generalize W % 2097152 = b at *
  generalize W' % 2097152 = b' at *
  have : b = b' := by omega
  subst this
  omega
theorem val_sum (a : Fp) (n : ℕ) : ((n : Fp) + a).val = (n + a.val) % P := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
theorem eq_of_pair {a : Fp} {x y x' y' : ZMod (2 ^ 14)} (h : pairOf a x y = pairOf a x' y')
    (hc : wraps a x y = wraps a x' y') : x = x' ∧ y = y' := by
  have h1 := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.fst h)
  have h2 := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.snd h)
  simp only [val_sum] at h1 h2
  have := pair_arith _ _ _ _ _ (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt x') (ZMod.val_lt y') (ZMod.val_lt a)
    (decide_eq_decide.1 hc) h1 h2
  exact ⟨ZMod.val_injective _ this.1, ZMod.val_injective _ this.2⟩
def pre {α β : Type} [Fintype α] (F : α → β) (G : Finset β) : Finset α := {u | F u ∈ G}
theorem mem_pre {α β : Type} [Fintype α] {F : α → β} {G : Finset β} {u : α} : u ∈ pre F G ↔ F u ∈ G := by simp [pre]
theorem card_pre {α β γ : Type} [Fintype α] (F : α → β) (t : Finset γ) (c : α → γ) (hc : ∀ u, c u ∈ t)
    (inj : ∀ u v, F u = F v → c u = c v → u = v) (G : Finset β) : #(pre F G) ≤ #G * #t := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun u => (F u, c u)) (fun u hu => ?_) fun u _ v _ e => ?_
  · have := mem_pre.1 (mem_coe.1 hu)
    exact mem_coe.2 (mem_product.2 ⟨this, hc u⟩)
  · exact inj u v (congrArg Prod.fst e) (congrArg Prod.snd e)
def pairAt (a : Fp) (u : Fq × Fq) : ZMod (2 ^ 14) × ZMod (2 ^ 14) := pairOf a (ph u.1) (ph u.2)
theorem card_pairs (a : Fp) (G : Finset (ZMod (2 ^ 14) × ZMod (2 ^ 14))) : #(pre (pairAt a) G) ≤ #G * (2 * (512 * 512)) := by
  have marks (n : ℕ) (hn : ∀ x, spot x < n) : #(pre (pairAt a) G) ≤ #G * (2 * (n * n)) := by
    refine (card_pre (pairAt a) ((univ : Finset Bool) ×ˢ range n ×ˢ range n)
      (fun u => (wraps a (ph u.1) (ph u.2), spot u.1, spot u.2)) (fun u => ?_) (fun u v h e => ?_) G).trans_eq ?_
    · exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_range.2 (hn _), mem_range.2 (hn _)⟩⟩
    · obtain ⟨i, j⟩ := eq_of_pair h (congrArg Prod.fst e)
      exact Prod.ext (eq_of_ph i (congrArg (·.2.1) e)) (eq_of_ph j (congrArg (·.2.2) e))
    · rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]
  exact marks 512 spot_lt

def window (c : ZMod (2 ^ 14)) (b : ZMod 16) : Finset (ZMod (2 ^ 14)) := pre (fun z => (z + c + 512).val / 1024) {b.val}
theorem card_window (c : ZMod (2 ^ 14)) (b : ZMod 16) : #(window c b) ≤ 1024 := by
  refine (card_pre _ (range 1024) (fun z => (z + c + 512).val % 1024) (fun z => mem_range.2 (Nat.mod_lt _ (by norm_num)))
    (fun z z' e e' => ?_) _).trans_eq (by rw [card_singleton, card_range])
  have : z + c + 512 = z' + c + 512 := ZMod.val_injective _ (by
    rw [← Nat.div_add_mod (z + c + 512).val 1024, ← Nat.div_add_mod (z' + c + 512).val 1024, e, e'])
  exact add_right_cancel (add_right_cancel this)
theorem mem_window {z c : ZMod (2 ^ 14)} {b : ZMod 16} (h : (((z + c + 512).val / 1024 : ℕ) : ZMod 16) = b) :
    z ∈ window c b := by
  have l : (z + c + 512).val < 2 ^ 14 := ZMod.val_lt _
  refine mem_pre.2 (mem_singleton.2 ?_)
  rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

end Moulin.Proof.Lines.Chain.Cell
