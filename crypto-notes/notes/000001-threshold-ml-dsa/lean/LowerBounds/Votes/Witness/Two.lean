import LowerBounds.Votes.Witness.OneBound
/-! Two parties with one secret each are sound against one corrupt party. -/

namespace LowerBounds.Votes.Cert.Two
open Finset LowerBounds.Votes.Cert LowerBounds.Votes.Cert.One
open scoped BigOperators Classical

noncomputable section

def cnt {α : Type} [Fintype α] (P : α → Prop) : ℝ := ∑ x, if P x then 1 else 0

theorem card_eq_cnt {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = cnt P := by
  rw [card_filter]; push_cast; unfold cnt; exact sum_congr rfl fun x _ => by congr

theorem cnt_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) : cnt P ≤ cnt Q := by
  unfold cnt; apply sum_le_sum; intro x _
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

theorem cnt_or {α : Type} [Fintype α] (P Q : α → Prop) : cnt (fun x => P x ∨ Q x) ≤ cnt P + cnt Q := by
  unfold cnt; rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem cnt_prod {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) :
    cnt P = ∑ a, cnt fun b => P (a, b) := by
  unfold cnt; exact Fintype.sum_prod_type _

theorem cnt_swap {α β : Type} [Fintype α] [Fintype β] (R : α → β → Prop) :
    ∑ a, cnt (fun b => R a b) = ∑ b, cnt (fun a => R a b) := by
  unfold cnt; exact sum_comm

theorem cnt_update {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y] (v : P) (Q : (P → Y) → Prop) :
    cnt (fun u : Y × (P → Y) => Q (Function.update u.2 v u.1)) = Fintype.card Y * cnt Q := by
  let e : Y × (P → Y) ≃ Y × (P → Y) :=
    { toFun := fun u => (u.2 v, Function.update u.2 v u.1)
      invFun := fun u => (u.2 v, Function.update u.2 v u.1)
      left_inv := fun u => by simp
      right_inv := fun u => by simp }
  have h1 : cnt (fun u : Y × (P → Y) => Q (Function.update u.2 v u.1)) = cnt (fun u : Y × (P → Y) => Q u.2) := by
    unfold cnt
    exact Fintype.sum_equiv e _ _ (fun u => rfl)
  rw [h1, cnt_prod]; simp

def reads {Party S P Y C : Type} (st : Party → S) (G : P → Y) : Adv Party S P Y C → List Party
  | .out _ => []
  | .rd i k => i :: reads st G (k (st i))
  | .call p k => reads st G (k (G p))

theorem reads_length {Party S P Y C : Type} (st : Party → S) (G : P → Y) : ∀ (T : Adv Party S P Y C) (q r : ℕ),
    T.Bnd q r → (reads st G T).length ≤ r := by
  intro T
  induction T with
  | out c => intros; simp [reads]
  | rd i k ih =>
    intro q r h
    have := ih (st i) q (r - 1) (h.2 _)
    have hq : 0 < r := h.1
    simp only [reads, List.length_cons]; omega
  | call p k ih => intro q r h; exact ih _ (q - 1) r (h.2 _)

theorem run_st {Party S P Y C : Type} (st st' : Party → S) (G : P → Y) (a : Party) (hst : ∀ c, c ≠ a → st c = st' c) :
    ∀ T : Adv Party S P Y C, a ∉ reads st G T → T.run st G = T.run st' G := by
  intro T
  induction T with
  | out c => intro _; rfl
  | rd i k ih =>
    intro h
    simp only [reads, List.mem_cons, not_or] at h
    have hi : st i = st' i := hst i (Ne.symm h.1)
    simp only [Adv.run, ← hi]; exact ih _ h.2
  | call p k ih => intro h; exact ih _ h

variable (t : ℕ)

def W2 : World (Fin 2 → Bs t) (Fin 2) (Bs t) (Bs t) Unit 2 where
  w := fun _ => 1 / (2 ^ t * 2 ^ t)
  w_nonneg := fun _ => by positivity
  w_sum := by simp [Fintype.card_bool, Fintype.card_fin]; field_simp
  st := fun i ω => ω i
  own := id
  x := fun a ω => ω a
  own_det := fun _ _ _ h => h
  pub := fun _ => ()

def dec (ξ : Cert (t + t)) : Fin 2 → Bs t := ![fun i => ξ (Fin.castAdd t i), fun i => ξ (Fin.natAdd t i)]

theorem dec_app (xs : Fin 2 → Bs t) : dec t (Fin.append (xs 0) (xs 1)) = xs := by
  funext a; fin_cases a
  · funext i; exact Fin.append_left _ _ i
  · funext i; exact Fin.append_right _ _ i

def Sc2 : Scheme (W2 t) Empty (Bs t) (t + t) 2 0 where
  V := fun _ π ξ => .ask (.inl (0, dec t ξ 0)) fun y0 => .ask (.inl (1, dec t ξ 1)) fun y1 =>
    .ret (decide (y0 = π 0 ∧ y1 = π 1))
  enc := fun _ xs => .ret (Fin.append (xs 0) (xs 1))
  V_bnd := fun _ _ _ => Alg.bound_ask_succ fun _ => Alg.bound_ask_succ fun _ => Alg.bound_ret _ _
  enc_bnd := fun _ _ => Alg.bound_ret _ _
  honest := by
    intro ω G
    have hd : dec t (Fin.append (ω 0) (ω 1)) = ω := dec_app t ω
    refine ⟨by simp [pinsOf, W2, hd], ?_, ?_⟩
    · intro a; fin_cases a <;> simp [W2, hd]
    · intro b a hba
      fin_cases b <;> fin_cases a <;> simp_all [W2, FirstBefore]

abbrev P2 (t : ℕ) := Pt 2 (Bs t) Empty
abbrev A2 (t : ℕ) := Unit × (Fin 2 → Bs t) → Adv (Fin 2) (Bs t) (P2 t) (Bs t) (Cert (t + t))

variable {t}

def Ev (A : A2 t) (a : Fin 2) (ω : Fin 2 → Bs t) (G : P2 t → Bs t) : Prop :=
  a ∉ reads (fun i => ω i) G (A ((), pinsOf (W2 t) G ω)) ∧
    G (.inl (a, dec t ((A ((), pinsOf (W2 t) G ω)).run (fun i => ω i) G) a)) = G (.inl (a, ω a))

def stI (a : Fin 2) (u : Bs t) : Fin 2 → Bs t := fun c => if c = a then (fun _ => false) else u
def piI (a : Fin 2) (y z : Bs t) : Fin 2 → Bs t := fun c => if c = a then y else z
def TI (A : A2 t) (a b : Fin 2) (u y : Bs t) : Adv (Fin 2) (Bs t) (P2 t) (Bs t) (Cert (t + t)) :=
  .call (.inl (b, u)) fun z => A ((), piI a y z)

theorem ev_cases (A : A2 t) (a b : Fin 2) (hab : b ≠ a) (hc : ∀ c, c ≠ a → c = b) (ω : Fin 2 → Bs t)
    (y : Bs t) (F : P2 t → Bs t) (h : Ev A a ω (Function.update F (.inl (a, ω a)) y)) :
    ((.inl (a, ω a) : P2 t) ∈ (TI A a b (ω b) y).asked (stI a (ω b)) F ∨
      dec t ((TI A a b (ω b) y).run (stI a (ω b)) F) a = ω a) ∨
      Adv.hit (stI a (ω b)) (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y F (TI A a b (ω b) y) := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hno
  set G := Function.update F (.inl (a, ω a)) y with hG
  have hpin : pinsOf (W2 t) G ω = piI a y (F (.inl (b, ω b))) := by
    funext c
    by_cases hca : c = a
    · subst hca; simp [pinsOf, piI, W2, hG]
    · have := hc c hca
      subst this
      simp [pinsOf, piI, W2, hG, hca]
  obtain ⟨h1, h2⟩ := h
  rw [hpin] at h1 h2
  set T := A ((), piI a y (F (.inl (b, ω b)))) with hT
  have hrun : (TI A a b (ω b) y).run (stI a (ω b)) F = T.run (stI a (ω b)) F := rfl
  have hask : (.inl (a, ω a) : P2 t) ∉ T.asked (stI a (ω b)) F := fun hm => hn1 (List.mem_cons_of_mem _ hm)
  have e1 : T.run (fun i => ω i) G = T.run (stI a (ω b)) G :=
    run_st _ _ G a (fun c hca => by rw [hc c hca]; simp [stI, hab]) T h1
  have e2 : T.run (stI a (ω b)) F = T.run (stI a (ω b)) G :=
    (Adv.run_congr _ F G T fun v hv => by
      have : v ≠ .inl (a, ω a) := fun e => hask (e ▸ hv)
      simp [hG, this]).1
  rw [e1, ← e2, ← hrun] at h2
  apply hn3
  apply Adv.hit_of_run
  have hne : (.inl (a, dec t ((TI A a b (ω b) y).run (stI a (ω b)) F) a) : P2 t) ≠ .inl (a, ω a) := by
    intro e; apply hn2; simpa using e
  rw [hG, Function.update_of_ne hne, Function.update_self] at h2
  exact h2

theorem list_cnt (a : Fin 2) (L : List (P2 t)) (v0 : Bs t) :
    (univ.filter fun v : Bs t => (.inl (a, v) : P2 t) ∈ L ∨ v0 = v).card ≤ L.length + 1 := by
  have hsub : (univ.filter fun v : Bs t => (.inl (a, v) : P2 t) ∈ L ∨ v0 = v) ⊆
      (univ.filter fun v : Bs t => (.inl (a, v) : P2 t) ∈ L) ∪ {v0} := by
    intro ω hω; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hω ⊢
    rcases hω with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have h1 : (univ.filter fun v : Bs t => (.inl (a, v) : P2 t) ∈ L).card ≤ L.length := by
    have hinj : Function.Injective fun v : Bs t => (.inl (a, v) : P2 t) := by
      intro x y h; simpa using h
    have himg : ((univ.filter fun v : Bs t => (.inl (a, v) : P2 t) ∈ L).image
        fun v : Bs t => (.inl (a, v) : P2 t)) ⊆ L.toFinset := by
      intro v hv
      simp only [mem_image, mem_filter] at hv
      obtain ⟨ω, ⟨-, h⟩, rfl⟩ := hv
      simpa using h
    have := card_le_card himg
    rw [card_image_of_injective _ hinj] at this
    exact this.trans (List.toFinset_card_le L)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp; omega))

theorem fibre_cnt (a b : Fin 2) (hc : ∀ c, c ≠ a → c = b) (R : Bs t → Bs t → Prop) (n : ℕ)
    (hR : ∀ u, cnt (fun v => R u v) ≤ n) :
    cnt (fun ω : Fin 2 → Bs t => R (ω b) (ω a)) ≤ n * 2 ^ t := by
  have hinj : Function.Injective fun ω : Fin 2 → Bs t => (ω b, ω a) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    funext c
    by_cases hca : c = a
    · rw [hca]; exact h.2
    · rw [hc c hca]; exact h.1
  have h1 : cnt (fun ω : Fin 2 → Bs t => R (ω b) (ω a)) ≤ cnt (fun p : Bs t × Bs t => R p.1 p.2) := by
    rw [← card_eq_cnt, ← card_eq_cnt]
    have := card_le_card_of_injOn (s := univ.filter fun ω : Fin 2 → Bs t => R (ω b) (ω a))
      (t := univ.filter fun p : Bs t × Bs t => R p.1 p.2) (fun ω => (ω b, ω a))
      (by intro x hx; simpa using hx) (hinj.injOn)
    exact_mod_cast this
  refine h1.trans ?_
  rw [cnt_prod]
  calc _ ≤ ∑ _u : Bs t, (n : ℝ) := sum_le_sum fun u _ => hR u
    _ = _ := by simp [Fintype.card_bool, Fintype.card_fin]; ring

theorem ev_sum (A : A2 t) (q : ℕ) (hA : ∀ i, (A i).Bnd q 1) (a b : Fin 2) (hab : b ≠ a) (hc : ∀ c, c ≠ a → c = b) :
    ∑ ω : Fin 2 → Bs t, cnt (Ev A a ω) ≤ (2 * q + 4) * 2 ^ t * Fintype.card (P2 t → Bs t) := by
  set N : ℝ := ((Fintype.card (P2 t → Bs t) : ℕ) : ℝ) with hNdef
  have hY : (Fintype.card (Bs t) : ℝ) = 2 ^ t := by simp [Fintype.card_bool, Fintype.card_fin]
  have h2 : (0:ℝ) < 2 ^ t := by positivity
  have hTI : ∀ u y, (TI A a b u y).Bnd (q + 1) 1 := fun u y => ⟨Nat.succ_pos _, fun z => by simpa using hA _⟩
  have hper : ∀ ω : Fin 2 → Bs t, (2:ℝ) ^ t * cnt (Ev A a ω) ≤
      cnt (fun u : Bs t × (P2 t → Bs t) => (.inl (a, ω a) : P2 t) ∈ (TI A a b (ω b) u.1).asked (stI a (ω b)) u.2 ∨
        dec t ((TI A a b (ω b) u.1).run (stI a (ω b)) u.2) a = ω a) + (q + 2) * N := by
    intro ω
    rw [← hY, ← cnt_update (.inl (a, ω a) : P2 t) (Ev A a ω)]
    refine (cnt_mono fun u hu => ev_cases A a b hab hc ω u.1 u.2 hu).trans ((cnt_or _ _).trans ?_)
    gcongr
    rw [cnt_prod]
    have hs : ∀ y : Bs t, cnt (fun F : P2 t → Bs t => Adv.hit (stI a (ω b)) (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y F
        (TI A a b (ω b) y)) * 2 ^ t ≤ (q + 2) * N := by
      intro y
      have := search (stI a (ω b)) (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y (TI A a b (ω b) y) (q + 1) 1 (hTI _ _)
        ∅ (fun _ => y) (by simp)
      rw [card_eq_cnt, card_eq_cnt, hY] at this
      have e1 : cnt (fun F : P2 t → Bs t => Cert.ext ∅ (fun _ => y) F ∧ Adv.hit (stI a (ω b))
          (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y F (TI A a b (ω b) y)) = cnt (fun F : P2 t → Bs t =>
            Adv.hit (stI a (ω b)) (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y F (TI A a b (ω b) y)) := by
        congr 1; funext F; simp [Cert.ext]
      have e2 : cnt (fun F : P2 t → Bs t => Cert.ext ∅ (fun _ => y) F) = N := by
        unfold cnt
        rw [sum_congr rfl fun F _ => if_pos (show Cert.ext ∅ (fun _ => y) F from fun v hv => absurd hv (by simp))]
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [e1, e2] at this
      push_cast at this
      linarith
    have : (∑ y : Bs t, cnt (fun F : P2 t → Bs t => Adv.hit (stI a (ω b)) (fun ξ => (.inl (a, dec t ξ a) : P2 t)) y F
        (TI A a b (ω b) y))) * 2 ^ t ≤ ((q + 2) * N) * 2 ^ t := by
      rw [sum_mul]
      calc _ ≤ ∑ _y : Bs t, ((q:ℝ) + 2) * N := sum_le_sum fun y _ => hs y
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hY]; ring
    exact le_of_mul_le_mul_right this h2
  have hb1 : ∑ ω : Fin 2 → Bs t, cnt (fun u : Bs t × (P2 t → Bs t) =>
      (.inl (a, ω a) : P2 t) ∈ (TI A a b (ω b) u.1).asked (stI a (ω b)) u.2 ∨
        dec t ((TI A a b (ω b) u.1).run (stI a (ω b)) u.2) a = ω a) ≤ (2 ^ t * N) * (((q + 2 : ℕ) : ℝ) * 2 ^ t) := by
    rw [cnt_swap]
    calc _ ≤ ∑ _u : Bs t × (P2 t → Bs t), (((q + 2 : ℕ) : ℝ) * 2 ^ t) := by
          apply sum_le_sum; intro u _
          apply fibre_cnt a b hc (fun w v => (.inl (a, v) : P2 t) ∈ (TI A a b w u.1).asked (stI a w) u.2 ∨
            dec t ((TI A a b w u.1).run (stI a w) u.2) a = v)
          intro w
          rw [← card_eq_cnt]
          have h1 := list_cnt a ((TI A a b w u.1).asked (stI a w) u.2) (dec t ((TI A a b w u.1).run (stI a w) u.2) a)
          have h3 := Adv.asked_length (stI a w) u.2 (TI A a b w u.1) (q + 1) 1 (hTI _ _)
          have h4 := h1.trans (Nat.add_le_add_right h3 1)
          exact_mod_cast h4
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; rw [hY]
  have htot : (2:ℝ) ^ t * ∑ ω : Fin 2 → Bs t, cnt (Ev A a ω) ≤
      (2 ^ t * N) * (((q + 2 : ℕ) : ℝ) * 2 ^ t) + (2 ^ t * 2 ^ t) * ((q + 2) * N) := by
    rw [mul_sum]
    refine (sum_le_sum fun ω _ => hper ω).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin 2 → Bs t) : ℝ) = 2 ^ t * 2 ^ t := by
      simp [Fintype.card_bool, Fintype.card_fin]; ring
    rw [this]; linarith [hb1]
  have : (2:ℝ) ^ t * ∑ ω : Fin 2 → Bs t, cnt (Ev A a ω) ≤ 2 ^ t * ((2 * q + 4) * 2 ^ t * N) := by
    push_cast at htot; linarith
  exact le_of_mul_le_mul_left this h2

theorem sound2 (ht : 3 ≤ t) : Sound (Sc2 t) (t - 3) 1 := by
  intro q _ A hA
  set N : ℝ := ((Fintype.card (P2 t → Bs t) : ℕ) : ℝ) with hNdef
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have h0 := ev_sum A q hA 0 1 (by decide) (by decide)
  have h1 := ev_sum A q hA 1 0 (by decide) (by decide)
  have hacc : ∀ ω : Fin 2 → Bs t, cnt (fun G : P2 t → Bs t => ((Sc2 t).V ((W2 t).pub ω) (pinsOf (W2 t) G ω)
      ((A ((W2 t).pub ω, pinsOf (W2 t) G ω)).run (fun i => (W2 t).st i ω) G)).run G = true) ≤
      cnt (Ev A 0 ω) + cnt (Ev A 1 ω) := by
    intro ω
    refine le_trans (cnt_mono fun G hG => ?_) (cnt_or _ _)
    have hG' : G (.inl (0, dec t ((A ((), pinsOf (W2 t) G ω)).run (fun i => ω i) G) 0)) = G (.inl (0, ω 0)) ∧
        G (.inl (1, dec t ((A ((), pinsOf (W2 t) G ω)).run (fun i => ω i) G) 1)) = G (.inl (1, ω 1)) :=
      of_decide_eq_true hG
    have hl := reads_length (fun i => ω i) G (A ((), pinsOf (W2 t) G ω)) q 1 (hA _)
    by_cases h0 : (0 : Fin 2) ∈ reads (fun i => ω i) G (A ((), pinsOf (W2 t) G ω))
    · right
      refine ⟨fun h1 => ?_, hG'.2⟩
      revert hl h0 h1
      generalize reads (fun i => ω i) G (A ((), pinsOf (W2 t) G ω)) = L
      intro hl h0 h1
      match L, hl, h0, h1 with
      | [c], _, h0, h1 => simp only [List.mem_singleton] at h0 h1; exact absurd (h0.trans h1.symm) (by decide)
    · left; exact ⟨h0, hG'.1⟩
  unfold prAdv
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  have hw : ∀ ω, (W2 (k + 3)).w ω = (1:ℝ) / (2 ^ (k + 3) * 2 ^ (k + 3)) := fun _ => rfl
  simp only [hw, card_eq_cnt]
  rw [← mul_sum, ← sum_div]
  have hsum := ((sum_le_sum fun ω (_ : ω ∈ univ) => hacc ω).trans (le_of_eq sum_add_distrib)).trans (add_le_add h0 h1)
  rw [Nat.add_sub_cancel]
  calc (1:ℝ) / (2 ^ (k + 3) * 2 ^ (k + 3)) * (_ / N)
      ≤ (1:ℝ) / (2 ^ (k + 3) * 2 ^ (k + 3)) * (((2 * q + 4) * 2 ^ (k + 3) * N + (2 * q + 4) * 2 ^ (k + 3) * N) / N) := by
        gcongr
    _ = (4 * q + 8) / (2 ^ k * 8) := by rw [pow_add]; field_simp; ring
    _ ≤ (1 + q) / 2 ^ k := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0:ℝ) ≤ q := Nat.cast_nonneg _
        have : (0:ℝ) < 2 ^ k := by positivity
        nlinarith

theorem inst2 : 370 ≤ certBits 192 1 2 2 ∧ certBits 192 1 2 2 ≤ 390 := by
  constructor
  · exact bits_ge (n := 5) _ (192 - 0.02 - (370 + 3) / (1 + 1) - 5) (by norm_num) (by norm_num)
      (by push_cast; ring) (by norm_num) (by norm_num)
  · have h := cert_bound (Sc2 195) 192 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Fintype.card_bool, Fintype.card_fin]) (sound2 (t := 195) (by norm_num))
    unfold certBits; exact_mod_cast h

end
end LowerBounds.Votes.Cert.Two

