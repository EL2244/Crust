import Problems.Plant
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems.PF
open FinSum Modular Classical Skel Skel.Dist

theorem lsum_perm {ι : Type} {u v : List ι} (h : u.Perm v) (f : ι → Rat) : Skel.lsum u f = Skel.lsum v f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [Skel.lsum_cons, ih]
  | swap x y l => simp only [Skel.lsum_cons]; grind
  | trans _ _ a b => exact a.trans b
theorem unif_perm {ι : Type} {u v : List ι} (h : u.Perm v) : Eqv (unif u) (unif v) := fun f => by
  rw [E_unif, E_unif, h.length_eq, lsum_perm h]
theorem unif_map {α β : Type} (u : List α) (f : α → β) (g : β → Rat) : (unif (u.map f)).E g = (unif u).E fun a => g (f a) := by
  rw [E_unif, E_unif, List.length_map, Skel.lsum_map]

section Fin
variable {α β : Type} [FinT α] [FinT β]
theorem univ_ne [h : Nonempty α] : univ α ≠ [] := fun e => by
  have := mem_univ (Classical.choice h); rw [e] at this; cases this
theorem unifT_mass [Nonempty α] : (unifT α).mass = 1 := mass_unif univ_ne
theorem unifT_bij (σ : α → β) (hi : ∀ a b, σ a = σ b → a = b) (hs : ∀ b, ∃ a, σ a = b) (g : β → Rat) :
    (unifT α).E (fun a => g (σ a)) = (unifT β).E g := by
  unfold unifT
  rw [← unif_map]
  refine unif_perm ((List.perm_ext_iff_of_nodup (nodup_map_of_injOn σ nodup_univ fun a _ b _ => hi a b) nodup_univ).2
    fun b => ⟨fun _ => mem_univ b, fun _ => ?_⟩) g
  obtain ⟨a, rfl⟩ := hs b
  exact List.mem_map.2 ⟨a, mem_univ a, rfl⟩
theorem unifT_inj (σ : α → α) (hi : ∀ a b, σ a = σ b → a = b) (g : α → Rat) : (unifT α).E (fun a => g (σ a)) = (unifT α).E g :=
  unifT_bij σ hi (surj_of_injective σ hi (Nat.le_refl _)) g
theorem lsum_ind (u : List α) (p : α → Bool) : Skel.lsum u (fun a => ind (p a)) = (u.countP p : Nat) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [Skel.lsum_cons, ih, List.countP_cons]
    cases p a <;> simp [Rat.natCast_add] <;> grind
theorem Pr_unifT (p : α → Prop) : (unifT α).Pr (fun a => decide (p a)) = (cnt p : Rat) / (card α : Rat) := by
  unfold Pr unifT cnt card
  rw [E_unif, lsum_ind, Rat.div_def, Rat.mul_comm]
end Fin

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp
theorem unifNat_fin (n : Nat) (g : Nat → Rat) : (unifNat n).E g = (unifT (Fin n)).E fun a => g a.val := by
  unfold unifNat; rw [range_eq, unif_map]; rfl
theorem unifNat_mass {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 :=
  mass_unif fun e => by have := congrArg List.length e; simp at this; omega
theorem unifNat_supp {n x : Nat} (h : (unifNat n).Supp x) : x < n := by
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
  cases e; exact List.mem_range.1 hy
theorem unifNat_Zp (p : Nat) [FermatPrime p] (g : Zp p → Rat) : (unifNat p).E (fun n => g (nat n)) = (unifT (Zp p)).E g := by
  rw [unifNat_fin]
  exact unifT_bij (α := Fin p) (β := Zp p) (fun a => nat a.val) (fun a b e => Fin.ext (nat_inj a.isLt b.isLt e))
    (fun b => ⟨⟨b.val, b.val_lt⟩, Sig.ZP.ofNat_val b⟩) g
theorem lsum_range_mul (m n : Nat) (G : Nat → Nat → Rat) :
    Skel.lsum (List.range (n * m)) (fun x => G (x % n) (x / n))
      = Skel.lsum (List.range m) fun b => Skel.lsum (List.range n) fun a => G a b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, Skel.lsum_append, ih, List.range_succ, Skel.lsum_append, Skel.lsum_map]
    simp only [Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero]
    congr 1
    refine Skel.lsum_congr fun a ha => ?_
    have := List.mem_range.1 ha
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.add_zero]
theorem unifNat_mul (m n : Nat) (G : Nat → Nat → Rat) :
    (unifNat (n * m)).E (fun x => G (x % n) (x / n)) = (unifNat m).E fun b => (unifNat n).E fun a => G a b := by
  unfold unifNat
  simp only [E_unif, lsum_range_mul, List.length_range, Skel.lsum_mul_left, Rat.natCast_mul, Rat.inv_mul_rev]
  grind
section prod
variable {J J' Ev Cv : Type} [DecidableEq J] [DecidableEq J']
theorem prodF_reindex (k : J' → Dist Ev) (e₀ : J' → Ev) (g : J → J') (hg : ∀ a b, g a = g b → a = b) (u : List J)
    (G : (J → Ev) → Rat) :
    (prodF k e₀ (u.map g)).E (fun e => G fun j => e (g j)) = (prodF (fun j => k (g j)) (fun j => e₀ (g j)) u).E G := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [List.map_cons, prodF, E_bind, E_map]
    refine E_congr _ fun x => Eq.trans (E_congr _ fun e => ?_) (ih fun e => G (setAt e i x))
    congr 1; funext j; unfold setAt
    by_cases a : j = i
    · simp [a]
    · have : g j ≠ g i := fun e => a (hg _ _ e)
      simp [a, this]
theorem draws_fin {α : Type} (d : Dist α) (a : α) (n : Nat) (G : (Fin n → α) → Rat) :
    (draws d a n).E (fun e => G fun j => e j.val) = (prodF (fun _ => d) (fun _ => a) (List.finRange n)).E G := by
  unfold draws; rw [range_eq]; exact prodF_reindex (fun _ => d) (fun _ => a) Fin.val (fun _ _ => Fin.ext) _ G
theorem prodF_pure (e e₀ : J → Ev) (u : List J) (G : (J → Ev) → Rat) :
    (prodF (fun j => Dist.pure (e j)) e₀ u).E G = G fun j => if j ∈ u then e j else e₀ j := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map, E_pure]
    rw [ih]; congr 1; funext j; unfold setAt
    by_cases a : j = i <;> simp [a]
end prod

theorem mass_map {α β : Type} (d : Dist α) (f : α → β) : (d.map f).mass = d.mass := by simp [mass]
theorem mass_bind {α β : Type} {d : Dist α} {k : α → Dist β} (hd : d.mass = 1) (hk : ∀ x, (k x).mass = 1) : (d.bind k).mass = 1 := by
  unfold mass at *; rw [E_bind, E_congr _ hk]; exact hd
theorem E_one {α : Type} {d : Dist α} (hd : d.mass = 1) (c : Rat) : d.E (fun _ => c) = c := by rw [E_const, hd, Rat.one_mul]
theorem draws_mass {α : Type} {d : Dist α} (hd : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 :=
  prodF_mass _ (fun _ => hd) _
theorem matLaw_mass : matLaw.mass = 1 := (mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)
theorem xaLaw_mass : xaLaw.mass = 1 := prodF_mass _ (fun _ => matLaw_mass) _
theorem keyLaw_short {s : Nat → Int} (h : keyLaw.Supp s) : Short s := fun n hn => by
  obtain ⟨x, hx, e⟩ := supp_map (prodF_supp h n (List.mem_range.2 hn))
  have := unifNat_supp hx
  omega

end Problems.PF
