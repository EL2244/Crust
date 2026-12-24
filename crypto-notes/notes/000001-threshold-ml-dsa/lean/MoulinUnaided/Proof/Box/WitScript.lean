import MoulinUnaided.Proof.Box.FrameRedraw
import MoulinUnaided.Proof.Box.GadgetNum
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games
variable {G : Setup} {α α' β ι κ : Type}

def Can (Q : α → Prop) : Program Fp α → Prop
  | .ret a => Q a
  | .fresh _ _ k => ∃ v, Can Q (k v)
  | .mul _ _ x y k => Can Q (k (x * y))
  | .tell _ _ x k => Can Q (k x)
  | .need p k => p ∧ Can Q k
theorem Can.bind {Q : α → Prop} {Q' : β → Prop} {c : Program Fp α} {f : α → Program Fp β} (h : Can Q c)
    (hf : ∀ a, Q a → Can Q' (f a)) : Can Q' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | fresh ι i k ih => obtain ⟨v, h⟩ := h; exact ⟨v, ih v h⟩
  | mul ι i x y k ih => exact ih _ h
  | tell ι i x k ih => exact ih _ h
  | need p k ih => exact ⟨h.1, ih h.2⟩
theorem Can.mono {Q Q' : α → Prop} {c : Program Fp α} (h : Can Q c) (e : ∀ a, Q a → Q' a) : Can Q' c := by
  induction c with
  | ret a => exact e a h
  | fresh ι i k ih => obtain ⟨v, h⟩ := h; exact ⟨v, ih v h⟩
  | mul ι i x y k ih => exact ih _ h
  | tell ι i x k ih => exact ih _ h
  | need p k ih => exact ⟨h.1, ih h.2⟩
theorem can_of_total {view : ℕ → Fp} {c : Program Fp α} {F : α → ℕ → ENNReal} :
    ∀ {w}, c.total view w F ≠ 0 → Can (fun a => ∃ w, F a w ≠ 0) c := by
  induction c with
  | ret a => exact fun h => ⟨_, h⟩
  | fresh ι i k ih => intro w h; obtain ⟨v, -, h⟩ := exists_ne_zero_of_sum_ne_zero h; exact ⟨v, ih v h⟩
  | mul ι i x y k ih => exact fun h => ih _ h
  | tell ι i x k ih => exact fun h => ih _ (ite_ne_right_iff.1 h).2
  | need p k ih => exact fun h => ⟨(ite_ne_right_iff.1 h).1, ih fun e => (ite_ne_right_iff.1 h).2 e⟩

def laid [Fintype ι] (x : ℕ → Fp) (u : ℕ) (v : ι → Fp) (z : ℕ) : Fp :=
  if h : u ≤ z ∧ z < u + Fintype.card ι then v ((Fintype.equivFin ι).symm ⟨z - u, by omega⟩) else x z
theorem since_laid [Fintype ι] {x y : ℕ → Fp} {u : ℕ} {v : ι → Fp} (h : ∀ z < u + Fintype.card ι, y z = laid x u v z) :
    since ι y u = v ∧ ∀ z < u, y z = x z := by
  refine ⟨funext fun i => ?_, fun z hz => (h z (by omega)).trans (dif_neg (by omega))⟩
  have := (Fintype.equivFin ι i).2
  rw [since, h _ (by omega), laid, dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
theorem Can.run {Q : α → Prop} {c : Program Fp α} (h : Can Q c) : ∀ u w (x y : ℕ → Fp), ∃ sup view,
    (∀ z < u, sup z = x z) ∧ (∀ z < w, view z = y z) ∧ c.Exact .id sup view u w ∧ ∃ a ∈ c.out sup view u w, Q a := by
  induction c with
  | ret a => exact fun _ _ x y => ⟨x, y, fun _ _ => rfl, fun _ _ => rfl, trivial, a, rfl, h⟩
  | fresh ι i k ih =>
    intro u w x y
    obtain ⟨v, h⟩ := h
    obtain ⟨sup, view, h1, h2, h3⟩ := ih v h _ w (laid x u v) y
    obtain ⟨rfl, h4⟩ := since_laid h1
    exact ⟨sup, view, h4, h2, h3⟩
  | mul ι i a b k ih =>
    intro u w x y
    obtain ⟨sup, view, h1, h2, h3⟩ := ih _ h _ w (laid x u (a * b)) y
    obtain ⟨e, h4⟩ := since_laid h1
    exact ⟨sup, view, h4, h2, ⟨congrFun e, e ▸ h3.1⟩, by rw [Program.out, e]; exact h3.2⟩
  | tell ι i a k ih =>
    intro u w x y
    obtain ⟨sup, view, h1, h2, h3⟩ := ih _ h u _ x (laid y w a)
    obtain ⟨e, h4⟩ := since_laid h2
    exact ⟨sup, view, h1, h4, ⟨congrFun e, e ▸ h3.1⟩, by rw [Program.out, e]; exact h3.2⟩
  | need p k ih =>
    intro u w x y
    obtain ⟨sup, view, h1, h2, h3, h4⟩ := ih h.2 u w x y
    exact ⟨sup, view, h1, h2, h3, by rw [Program.out, if_pos h.1]; exact h4⟩
theorem early {sup sup' view : ℕ → Fp} {N : ℕ} (e : ∀ z < N, sup z = sup' z) (c : Program Fp α) : ∀ u w, u ≤ N →
    c.Takes (N - u) → c.out sup view u w = c.out sup' view u w ∧ (c.Exact .id sup view u w → c.Exact .id sup' view u w) := by
  have same (ι : Type) [Fintype ι] {u} (h : u ≤ N) (h' : Fintype.card ι ≤ N - u) : since ι sup u = since ι sup' u :=
    funext fun i => e _ (by have := (Fintype.equivFin ι i).2; omega)
  induction c with
  | ret a => exact fun _ _ _ _ => ⟨rfl, id⟩
  | fresh ι i k ih =>
    intro u w hu ht
    have := ht.1
    simp only [Program.out, Program.Exact, same ι hu ht.1]
    exact ih _ _ _ (by omega) (by rw [← Nat.sub_sub]; exact ht.2 _)
  | mul ι i x y k ih =>
    intro u w hu ht
    have := ht.1
    simp only [Program.out, Program.Exact, same ι hu ht.1]
    exact (ih _ _ _ (by omega) (by rw [← Nat.sub_sub]; exact ht.2 _)).imp id (And.imp_right ·)
  | tell ι i x k ih => exact fun u w hu ht => (ih _ _ _ hu (ht _)).imp id (And.imp_right ·)
  | need p k ih => intro u w hu ht; simp only [Program.out, Program.Exact, (ih u w hu ht).1]; exact ⟨trivial, (ih u w hu ht).2⟩

def bare : Sh G →ₗ[Fp] Sh G := LinearMap.prod 0 constant
theorem stand_bare {P : Finset (Party G)} {h : Party G} (hl : Least P h) (v : Sh G) : stand P h (bare v) = 0 := by
  have (o : Option (Party G)) : holding o (bare v) = 0 := rfl
  simp only [stand, share, value, if_pos hl, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, this,
    sum_const_zero, zero_add, sub_self]
theorem share_bare {P : Finset (Party G)} {j : Party G} (hl : ¬ Least P j) (v : Sh G) : share P j (bare v) = 0 := by
  have : holding (some j) (bare v) = 0 := rfl
  simp only [share, if_neg hl, add_zero, this]
theorem Can.script {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {c : Program (Sh G) α} {c' : Program Fp α'} {ψ : α → α'}
    {b b' : α → α} {Q : α' → Prop} (hc : Can Q c') (ht : c'.Takes (2 ^ 24)) (hv : Program.Image (value P) ψ c c')
    (hb : Program.Image (blind h) b c c) (hb' : Program.Image bare b' c c) :
    ∃ x : Script G, ∃ o, x.out c = some o ∧ x.True P c ∧ Q (ψ o) ∧ b o = b' o := by
  obtain ⟨sup, view, -, -, h1, a, h2, h3⟩ := hc.run 0 0 0 0
  let τ : Tape := fun z => sup z
  have e := early (view := view) (sup := sup) (sup' := nth τ) (N := 2 ^ 24) (fun z hz => by unfold nth; rw [dif_pos hz]) c' 0 0
    (Nat.zero_le _) ht
  let x : Script G := ⟨fun o => if o = some h then τ else 0, view⟩
  have zero (z : ℕ) : nth (0 : Tape) z = 0 := by unfold nth; split <;> rfl
  have none (z : ℕ) : blind h (x.supply z) = 0 := Prod.ext (funext fun o => (holding_blind h o _).trans (by
    split_ifs with ho
    · rfl
    · exact (congrArg (nth · z) (if_neg ho)).trans (zero z))) rfl
  have val : value P ∘ x.supply = nth τ := funext fun z => by
    rw [comp_apply, value_blind hP, none, map_zero, add_zero]
    exact congrArg (nth · z) (if_pos rfl)
  have out := hv.out x.supply view 0 0
  rw [val, ← e.1, Option.mem_def.1 h2, eq_comm, Option.map_eq_some_iff] at out
  obtain ⟨o, ho, rfl⟩ := out
  refine ⟨x, o, ho, (hv.exact _ _ _ _).2 (val ▸ e.2 h1), h3, ?_⟩
  have e1 := hb.out x.supply view 0 0
  have e2 := hb'.out x.supply view 0 0
  rw [show bare ∘ x.supply = blind h ∘ x.supply from funext fun z => (none z).symm, e1, ho] at e2
  exact Option.some.inj e2

variable [Fintype ι] [Fintype κ]
abbrev Ends (c : Program Fp α) : Prop := Can (fun _ => True) c
theorem Can.ends {Q : α → Prop} {c : Program Fp α} (h : Can Q c) : Ends c := h.mono fun _ _ => trivial
theorem Ends.bind {Q : β → Prop} {c : Program Fp α} {f : α → Program Fp β} (h : Ends c) (hf : ∀ a, Can Q (f a)) :
    Can Q (c >>= f) := Can.bind h fun a _ => hf a
theorem can_fresh (v : ι → Fp) : Can (· = v) (fresh ι) := ⟨v, rfl⟩
theorem ends_fresh (ι : Type) [Fintype ι] : Ends (fresh ι) := ⟨0, trivial⟩
theorem ends_mul (x y : ι → Fp) : Ends (mul x y) := trivial
theorem ends_tell (x : ι → Fp) : Ends (open' x) := trivial
theorem can_each : ∀ {n} {Q : Fin n → α → Prop} {c : Fin n → Program Fp α}, (∀ i, Can (Q i) (c i)) →
    Can (fun v => ∀ i, Q i (v i)) (each n c)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ ha => (can_each fun i => h i.succ).bind fun _ hv => Fin.cases ha hv
theorem can_signs (e : ι → Bool) : Can (· = fun i => (sign (e i) : Fp)) (signs ι) := by
  have r := (root_spec 1).2
  have r0 : root (1 * 1) ≠ 0 := fun e => by rw [e, mul_zero, mul_one] at r; exact zero_ne_one r
  have sq : (fun i => (sign (e i) : Fp) * root (1 * 1)) * (fun i => (sign (e i) : Fp) * root (1 * 1)) = fun _ => 1 * 1 :=
    funext fun i => by rw [Pi.mul_apply, mul_mul_mul_comm, sign_mul_sign, one_mul, r]
  refine ⟨fun i => sign (e i) * root (1 * 1), ?_⟩
  show (∀ i, _ ≠ 0) ∧ _ = _
  rw [sq]
  exact ⟨fun _ => by simp, funext fun i => by rw [smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ r0, mul_one]⟩
theorem can_bits (ι : Type) [Fintype ι] : Can (· = 0) (bits ι) :=
  (can_signs fun _ => false).bind fun _ e => funext fun _ => by rw [e]; exact (half_sign false).trans Nat.cast_zero
theorem can_num (g : ℕ) : Can (· = .of g 0) (num g) := (can_bits _).bind fun _ e => by
  subst e
  exact congrArg₂ Num.mk (funext fun _ => by simp [bitAt]) (funext fun _ => by simp [bitAt])
theorem ends_joined : ∀ l : List (Fp × Fp), Ends (joined l)
  | [] => trivial
  | [_] => trivial
  | x :: y :: l => by
    rw [joined]
    refine Ends.bind trivial fun _ => ?_
    split_ifs <;> exact Ends.bind trivial fun _ => Ends.bind (ends_joined _) fun _ => trivial
theorem ends_rounds : ∀ (n : ℕ) (l : List (Fp × Fp)), Ends (rounds n l)
  | 0, _ => trivial
  | n + 1, l => (ends_joined l).bind (ends_rounds n)
theorem ends_less {g : ℕ} (x : Num g Fp) (k : ℕ) : Ends (x.less k) := ends_rounds _ _
theorem can_candidate : Can (·.isSome) (candidate : Program Fp _) := (can_num 22).bind fun _ e => by
  have t := total_less (view := 0) (w := 0) (g := 22) (n := 0) (by norm_num) (by norm_num) P_lt fun a _ => if a = 1 then 1 else 0
  rw [if_pos (by norm_num)] at t
  refine e ▸ (can_of_total (t.trans_ne one_ne_zero)).bind fun a ⟨_, h⟩ => ?_
  obtain rfl := (ite_ne_right_iff.1 h).1
  exact (congrArg Option.isSome (if_pos rfl)).trans rfl
end MoulinUnaided.Box.Wit
