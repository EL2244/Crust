import Cost.Proof.BytesFn
import Cost.Proof.Circuit.More
import Cost.Proof.Circuit.Paid
import Rime.Counted.Kept.Proof.Controls.Carry
import Rime.Counted.Kept.Proof.Library.ControlMore
import Rime.Counted.Quantum
open Cost Cost.Kept Rime.Counted.Kept.Library Rime.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept.Control
open Classical Common Cost.Val Cost.Circuit Cost.Circuit.Shape Rime.Counted.Kept.Library.Sound Rime.Counted
open Common (Bytes Out)
open Cost.Kept (Table value tip fixed)
open Cost.Data (code)
variable {x : Caps} {i j a g q m r u b : ℕ} {C : Chain} {E : Library} {T : Table → Prop} {w w' : Table} {ans : Code} {φ t : Shape} {s v : Val}
  {n : ℕ → ℕ} {n' : ℕ → ℕ → ℕ → ℕ} {z z' : Bytes} {o : Laid} {d : Need}

theorem ends_any {β Q' : Type} {R' : Q' → Type} [Data Q'] [∀ z, Data (R' z)] {ρ : ℕ} {P : β → ℕ → Prop} :
    ∀ {p : Cost.Run β} {m m' : ℕ}, Ends R' E ρ P p m → Ends R' E ρ (fun _ _ => True) p m'
  | .ret _, _, _, _ => trivial
  | .draw _ _, _, _, h => fun b hb => ends_any (h b hb)
  | .ask (.inl _) _, _, _, h => ⟨h.1, fun y e r l => ends_any (h.2 y e r l)⟩
  | .ask (.inr _) _, _, _, h => fun r hr => ends_any (h r hr)
theorem link_live {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ z, Data (R' z)] {ρ k : ℕ} {f τ p} {M : Reduction} (F : (lends x i).Fits R' E ρ)
    (t : Circuit.Truly R' E ρ f) (hj : j < 2) (h : M.Quick (Shake.Replies x.ρ x.W Bytes x.L) R' E Sum.isLeft ρ k τ s)
    (W : Wired (lends x i) a g M φ (site j (8 * z.length + 1)) p s) :
    ∃ r, Kept.value E (Control.coded Q' f) M.ans (pair (pair (num 0) (pair (num j) (code z))) s) = some r := by
  obtain ⟨hs, o, ho, -⟩ := W
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact Control.true_value F (full x i) t ho ⟨sites x z _ le_rfl (.inl (.inl z)) (by simp), hs⟩
      (ends_any (h (.inl (.inl z)) rfl))
  · exact Control.true_value F (full x i) t ho ⟨sites x z _ le_rfl (.inl (.inr z)) (by simp), hs⟩
      (ends_any (h (.inl (.inr z)) rfl))

theorem step_mute (l : ℕ) : lay mute a g .ask t = none ∧ lay mute a g (.keep l) t = none := ⟨rfl, rfl⟩
theorem fixed_empty {β : Type} {y : β} : ∀ {p : Cost.Run β}, Kept.fixed (fun _ => none) p = some y → Kept.fixed w p = some y
  | .ret _, h => h | .draw .., h => h | .ask .., h => nomatch h
theorem step_alone {c : Code} {k : Val} (h : Kept.value E (fun _ => none) c v = some k) : Kept.value E w c v = some k := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Kept.value, fixed_empty e]; rfl
theorem lane_named : (lay (laned x i j C) a g (.keep 16) t = some o → C.below ∧
      (i = 4 ∧ j = 1 ∧ o.out = answer x 2 ∨ i = 0 ∧ j < 2 ∧ t.left.value = some (num 0) ∧ t.right.left.value = some (num j) ∧ o.out = answer x j)) ∧
    (lay (laned x i j C) a g (.keep 17) t = some o → (C.own ∧ t = Shape.bits t.width) ∧ j < 2 ∧ o.out = answer x j) := by
  constructor <;> intro h <;> obtain ⟨c, e, h⟩ := lay_call h <;> rw [(laid_eq h).1] <;>
    obtain ⟨p, k, e⟩ | ⟨p, k, e⟩ | ⟨p, p', -⟩ := laned_cases e
  · refine ⟨k, ?_⟩
    obtain ⟨f, e⟩ := e
    obtain ⟨l, e', rfl⟩ := Option.map_eq_some_iff.1 e
    dsimp only at e'
    split at e'
    · exact .inl ⟨rfl, (if_pos rfl).mp f, by rw [← Option.some.inj e']⟩
    · next h₀ h₁ _ _ =>
      obtain ⟨lt, e₂⟩ := Option.ite_none_right_eq_some.1 e'
      have f : t.right.left.value = some (num j) := f
      obtain rfl := num.inj (Option.some.inj (f.symm.trans h₁))
      exact .inr ⟨rfl, lt, h₀, h₁, by rw [← Option.some.inj e₂]⟩
    · cases e'
  · cases p
  · exact (p rfl).elim
  · cases p
  · match j, e with
    | 0, e | 1, e => exact ⟨k, by decide, (Option.some.inj e).symm⟩
    | j + 2, e => rw [show 2 + (j + 2) = j + 4 by omega] at e; cases e
  · exact (p' rfl).elim
theorem lane_unkept : (C.below = false → lay (laned x i j C) a g (.keep 16) t = none) ∧
    (C.own = false → lay (laned x i j C) a g (.keep 17) t = none) :=
  ⟨fun h => Option.eq_none_iff_forall_ne_some.2 fun _ l => by simpa [h] using (lane_named.1 l).1,
    fun h => Option.eq_none_iff_forall_ne_some.2 fun _ l => by simpa [h] using (lane_named.2 l).1.1⟩
theorem lane_other_kind (h : i = 4 ∧ j ≠ 1 ∨ i ≠ 4 ∧ t.right.left.value ≠ some (num j) ∨ i ≠ 0 ∧ i ≠ 4) :
    lay (laned x i j C) a g (.keep 16) t = none := Option.eq_none_iff_forall_ne_some.2 fun _ l => by
  obtain ⟨p, p', -⟩ | ⟨p, -, -, p', -⟩ := (lane_named.1 l).2 <;> obtain ⟨c, c'⟩ | ⟨c, c'⟩ | ⟨c, c'⟩ := h
  exacts [c' p', c p, c' p, by omega, c' p', c p]
theorem lane_number : (∀ p p', lay (laned x i j C) a g (.keep 17) (node p p') = none) ∧
    (∀ y y', lay (laned x i j C) a g (.keep 17) (known (pair y y')) = none) ∧
    (lay (laned x i j C) a g (.keep 17) t = some o → t.Holds v → (∃ k, v = num k) ∨
      v = pair (num 0) (num 0) ∧ through j u b w (.inr (17, v)) = w (.inr (2 + j, v))) := by
  refine ⟨fun _ _ => Option.eq_none_iff_forall_ne_some.2 fun _ l => (by cases (lane_named.2 l).1.2),
    fun _ _ => Option.eq_none_iff_forall_ne_some.2 fun _ l => (by cases (lane_named.2 l).1.2), fun l s => ?_⟩
  rw [(lane_named.2 l).1.2] at s
  rcases v with k | ⟨y, y'⟩
  · exact .inl ⟨k, rfl⟩
  generalize t.width = k at s
  cases k with
  | zero => cases s
  | succ => obtain ⟨rfl, rfl⟩ := s; exact .inr ⟨rfl, rfl⟩

theorem block_pays (h : Chained x i j C E T ans φ a g q n n' s) (m : ℕ) : (C.below.toNat + C.own.toNat) * (g + 1600) ≤ n m :=
  let ⟨_, _, h⟩ := h; let ⟨_, _, _, p⟩ := (h m).2.1; le_of_add_le_right p
theorem lane_pays (hu : o.out.value = none) (hd : d ≠ .none) :
    (o ∈ called (laned x i j C) g (some 16) t →
      t.whole + o.out.reads d + 1600 + g * ((t.size - 1) / 1088 + max 1 ((lends x i).squeeze none t o.out d)) ≤ (o.back d).1) ∧
    (o ∈ called (laned x i j C) g (some 17) t →
      t.whole + o.out.reads d + 1600 + g * ((t.size - 1) / 1088 + max 1 (perms x j d)) ≤ (o.back d).1) := by
  refine ⟨fun h => (Nat.add_le_add_right (Nat.add_assoc ..).le _).trans (call_pays h hu hd), fun h => ?_⟩
  have p := call_pays h hu hd
  match j, (lane_named (a := 0)).2 h, p with
  | 0, _, p | 1, _, p => exact (Nat.add_le_add_right (Nat.add_assoc ..).le _).trans p
  | _ + 2, l, _ => exact absurd l.2.1 (by omega)
theorem laned_grows : (laned x i j C).Grows := fun _ _ c _ _ h =>
  ⟨Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h.cut _) _), Nat.add_le_add_right (reads_le c h) _⟩
theorem ends_flat (c : ℕ → ℕ) (p : ℕ) {m' : ℕ} (e : m.size = m'.size) : takes j c g m = takes j c g m' ∧
    ((∀ t ∈ Finset.Ico 1 6, c (220 + 70 * j + (8 + 9 * t + 1)) < block j * min m m' + r) → ends j c a g m r p = ends j c a g m' r p) := by
  refine ⟨by simp only [takes, e], fun h => ?_⟩
  simp only [ends, e]
  refine congrArg _ (Finset.sum_congr rfl fun t ht => if_congr (or_congr_right' fun z => ?_) rfl rfl)
  have := h t (Finset.mem_Ico.2 ⟨by omega, Finset.mem_range.1 ht⟩)
  have := Nat.mul_le_mul_left (block j) (min_le_left m m'); have := Nat.mul_le_mul_left (block j) (min_le_right m m')
  exact iff_of_false (by omega) (by omega)

variable (j C w) in
def Flat : Prop := (C.below → ∀ v v', w (.inl v) = w (.inl v')) ∧ (C.own → ∀ v v', w (.inr (2 + j, v)) = w (.inr (2 + j, v')))
theorem same_end (h : Chained x i j C E T ans φ a g q n n' s) (S : (φ.fill s).Holds s) (hr : r < block j) (t : T w) (F : Fit (lends x i) w)
    (B : Flat j C w) (l : z.length = block j * m + r) (l' : z'.length = block j * m + r)
    (last : (code z).nat / 2 ^ (8 * block j * m) = (code z').nat / 2 ^ (8 * block j * m))
    (carry : C.kept j E (code z).nat m = C.kept j E (code z').nat m) : Kept.value E w ans (whole j z s) = Kept.value E w ans (whole j z' s) := by
  obtain ⟨κ, -, h⟩ := carry_holds h S
  obtain ⟨⟨o, p, -⟩, link⟩ := (h m).2.2.2 r hr
  obtain ⟨k, e, -, -, y⟩ := link z l
  obtain ⟨k', e', -, c, y'⟩ := link z' l'
  obtain rfl : k = k' := Option.some.inj (e.symm.trans (carry.trans e'))
  rw [← y w t, ← y' w t, endValue, last]
  refine value_agree (fit_through F _ _) laned_full (fun l t o v h _ => ?_) p c
  obtain ⟨rfl, k, -⟩ | ⟨rfl, k, -⟩ | ⟨p, p', -⟩ := laned_cases h
  exacts [B.1 k _ _, B.2 k.1 _ _, (through_other p p').trans (through_other p p').symm]
def Blind (E : Library) (C : Chain) (i : ℕ) : Prop :=
  ∀ y y' v, Kept.value E (fun _ => none) C.step (pair (pair (num i) y) v) = Kept.value E (fun _ => none) C.step (pair (pair (num i) y') v)
theorem kept_blind {u' : ℕ} : ∀ {m : ℕ}, (∀ i < m, u / 2 ^ (8 * block j * i) % 2 ^ (8 * block j) = u' / 2 ^ (8 * block j * i) % 2 ^ (8 * block j) ∨
    Blind E C i) → C.kept j E u m = C.kept j E u' m
  | 0, _ => rfl
  | m + 1, h => by
    rw [Chain.kept, Chain.kept, kept_blind fun i l => h i (by omega)]
    obtain c | c := h m (by omega)
    · simp only [c]
    · exact Option.bind_congr fun _ _ => c ..
theorem forgets_fails (S : (φ.fill s).Holds s) (hr : r < block j) (t : T w) (F : Fit (lends x i) w) (B : Flat j C w)
    (l : z.length = block j * m + r) (l' : z'.length = block j * m + r) : let u := (code z).nat; let u' := (code z').nat; let b := 8 * block j
    u / 2 ^ (b * m) = u' / 2 ^ (b * m) → (∀ i < m, u / 2 ^ (b * i) % 2 ^ b = u' / 2 ^ (b * i) % 2 ^ b ∨ Blind E C i) →
    Kept.value E w ans (whole j z s) ≠ Kept.value E w ans (whole j z' s) → ¬ Chained x i j C E T ans φ a g q n n' s :=
  fun last c ne h => ne (same_end h S hr t F B l l' last (kept_blind c))
theorem parted_fails (S : (φ.fill s).Holds s) (P : ∀ z z' : Bytes, z ≠ z' → ∃ w, T w ∧ Fit (lends x i) w ∧ Flat j C w ∧
    Kept.value E w ans (whole j z s) ≠ Kept.value E w ans (whole j z' s)) : ¬ Chained x i j C E T ans φ a g q n n' s := fun h => by
  obtain ⟨K, c, p⟩ := carry_few h S (q + 1)
  choose k e mem using p
  have pos : 0 < block j := by unfold block; split <;> decide
  have big : K.card < (Finset.univ : Finset (Fin (block j * (q + 1)) → Fin 256)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow8]
    exact c.trans_lt (Nat.pow_lt_pow_right one_lt_two (by nlinarith))
  obtain ⟨f, -, f', -, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to big (f := fun f => k (code (List.ofFn f : Bytes)).nat) fun _ _ => mem _
  obtain ⟨w, t, F, B, ne⟩ := P _ _ fun e => ne (List.ofFn_injective e)
  have one (y : Bytes) (l : y.length = block j * (q + 1) + 0) : (code y).nat / 2 ^ (8 * block j * (q + 1)) = pack [] := by
    have := pack_div y []
    rwa [List.append_nil, l, Nat.add_zero, ← Nat.mul_assoc] at this
  exact ne (same_end h S pos t F B List.length_ofFn List.length_ofFn ((one _ List.length_ofFn).trans (one _ List.length_ofFn).symm)
    ((e _).trans ((congrArg some same).trans (e _).symm)))
def string : Code := .comp .snd (.comp .snd .fst)
theorem below_needed {D y} (S : (φ.fill s).Holds s) (hj : j < 2) (h : C.below = false) : let E := library x D y 4
    ¬ Chained x 4 j C E (Kept.Truly E (fun _ : Bytes => Out) (2 ^ 23)) (.comp .ask string) φ a g q n n' s := by
  intro E
  refine parted_fails S fun z z' ne => ?_
  let w : Table := Sum.elim (fun v => if v = code z then some (code (0 : Out)) else none) fun p => some (E.law p.1 p.2).support_nonempty.some
  have t : Kept.Truly E (fun _ : Bytes => Out) (2 ^ 23) w := ⟨fun l v => ⟨_, rfl, (E.law l v).support_nonempty.some_mem⟩, fun v c e => by
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e
    obtain rfl := Option.some.inj e'
    exact ⟨z, 0, rfl, rfl, (Cost.Met.out_size _).le.trans (by norm_num)⟩⟩
  refine ⟨w, t, lent_fit (hash_fits D y) t, ⟨by simp [h], fun _ _ _ => by interval_cases j <;> rfl⟩, ?_⟩
  simp only [string, value_comp, value_fst, value_snd, value_ask, Option.bind_some, fst_pair, snd_pair, w, Sum.elim_inl, if_true,
    if_neg fun e : code z' = code z => ne (Inj.out e).symm]
  nofun
theorem own_needed {D y} {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ z, Data (R' z)] (S : (φ.fill s).Holds s) (hj : j < 2) (h : C.own = false) :
    let E := library x D y i; ¬ Chained x i j C E (Kept.Truly E R' (2 ^ 23)) (.comp (.keep (2 + j)) string) φ a g q n n' s := by
  intro E
  refine parted_fails S fun z z' ne => ?_
  have two {N} (hN : 0 < N) : code (0 : Fin N → Fin 256) ≠ code (1 : Fin N → Fin 256) := fun e => absurd (congrFun (Inj.out e) ⟨0, hN⟩) (by simp)
  obtain ⟨A, A', d, mem⟩ : ∃ A A', A ≠ A' ∧ ∀ v, A ∈ (E.law (2 + j) v).support ∧ A' ∈ (E.law (2 + j) v).support := by
    interval_cases j
    exacts [⟨_, _, two (N := 1344) (by decide), fun _ => by
        constructor <;> exact (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩⟩,
      ⟨_, _, two (long_pos x), fun _ => by
        constructor <;> exact (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩⟩]
  let w : Table := Sum.elim (fun _ => none) fun p =>
    some (if p.1 = 2 + j then if p.2 = code z then A else A' else (E.law p.1 p.2).support_nonempty.some)
  have t (l v) : ∃ r ∈ w (.inr (l, v)), r ∈ (E.law l v).support := ⟨_, rfl, by
    split_ifs with c
    exacts [(show l = 2 + j from c) ▸ (mem v).1, (show l = 2 + j from c) ▸ (mem v).2, (E.law l v).support_nonempty.some_mem]⟩
  refine ⟨w, ⟨t, fun _ _ e => nomatch e⟩, ?_, ⟨fun _ _ _ => rfl, by simp [h]⟩, ?_⟩
  · rintro (_ | l) p c v e s r hr
    · cases hr
    · obtain ⟨r', e', k⟩ := t l v
      obtain rfl : r = r' := Option.some.inj (hr.symm.trans e')
      exact Witness.laws x D y i l p c e v s r k
  · simp only [string, value_comp, value_fst, value_snd, value_keep, Option.bind_some, fst_pair, snd_pair, w, Sum.elim_inr, if_true,
      if_neg fun e : code z' = code z => ne (Inj.out e).symm]
    exact fun e => d (Option.some.inj e)
def hoard : Code := .pair (.comp .snd .fst) .snd
theorem hoard_fails (h : C.step = hoard) : ¬ Chained x i j C E T ans φ a g q n n' s := fun ⟨κ, _, c⟩ => by
  have grow : ∀ m, m ≤ (κ m).reads .all := fun m => by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨o, l, e, -⟩ := (c m).2.1
      obtain ⟨k, hk⟩ : ∃ k, 8 * block j = k + 1 := ⟨8 * block j - 1, by unfold block; split <;> rfl⟩
      rw [h, hk] at l
      obtain rfl := Option.some.inj l
      rw [← e]
      change m + 1 ≤ _ + (κ m).reads .all + 1
      omega
  have : (κ (q + 1)).reads .all ≤ q := le_of_add_le_left (c _).1
  exact absurd ((grow _).trans this) (Nat.not_succ_le_self q)
end Rime.Counted.Kept.Control
