import Faest.Proof.AvgEnum
/-! Measure-preserving ("regular") maps between finite types. -/
namespace Faest
variable {α β γ δ ι : Type}

/-- `f` sends the uniform distribution to the uniform distribution. -/
def Reg [Enum α] [Enum β] (f : α → β) : Prop := ∀ g : β → Rat, avg (fun a => g (f a)) = avg g

section
variable [Enum α] [Enum β] [Enum γ] [Enum δ] [Enum ι]
theorem Reg.id : Reg (fun a : α => a) := fun _ => rfl
theorem Reg.comp {f : α → β} {g : β → γ} (hg : Reg g) (hf : Reg f) : Reg (fun a => g (f a)) := fun h => by
  rw [hf fun b => h (g b), hg h]
theorem Reg.congr {f g : α → β} (hf : Reg f) (h : ∀ a, f a = g a) : Reg g := by
  rw [← funext h]; exact hf
theorem Reg.of_bij {e : α → β} (hi : ∀ a b, e a = e b → a = b) (hs : ∀ b, ∃ a, e a = b) : Reg e := avg_bij e hi hs
theorem Reg.of_inj_card {e : α → β} (hc : card α = card β) (hi : ∀ a b, e a = e b → a = b) : Reg e := avg_inj_card e hc hi
theorem Reg.of_inj {e : α → α} (hi : ∀ a b, e a = e b → a = b) : Reg e := avg_inj e hi
theorem Reg.fst [Nonempty β] : Reg (Prod.fst : α × β → α) := fun g => by
  rw [avg_prod]; simp
theorem Reg.snd [Nonempty α] : Reg (Prod.snd : α × β → β) := fun g => by
  rw [avg_prod]; exact avg_const (avg g)
theorem Reg.prod {f : α → β} {g : γ → δ} (hf : Reg f) (hg : Reg g) :
    Reg (fun p : α × γ => (f p.1, g p.2)) := fun h => by
  rw [avg_prod, avg_prod h, ← hf fun b => avg fun d => h (b, d)]
  exact avg_congr fun a => hg fun d => h (f a, d)
theorem Reg.ind_eq {f : α → β} (hf : Reg f) (v : β) : avg (fun a => ind (f a = v)) = 1 / card β := by
  rw [hf fun b => ind (b = v), avg_ind_eq]
/-- Componentwise regular maps on vectors (the map may depend on the index). -/
theorem Reg.vecMap {m : Nat} {f : Fin m → α → β} (hf : ∀ i, Reg (f i)) :
    Reg (fun v : Vector α m => (Vector.ofFn fun i => f i v[i] : Vector β m)) := by
  induction m with
  | zero => intro g; rw [avg_vec_zero, avg_vec_zero]; rfl
  | succ m ih =>
    intro g
    rw [avg_vec_succ, avg_vec_succ g,
      ← ih (f := fun i => f i.castSucc) (fun i => hf _) fun w => avg fun b => g (w.push b)]
    refine avg_congr fun v => ?_
    rw [← hf (Fin.last m) fun b => g (Vector.push _ b)]
    refine avg_congr fun a => congrArg g ?_
    ext i hi
    by_cases h : i < m
    · simp [Vector.getElem_push_lt h]
    · have : i = m := by omega
      subst this; simp; rfl
theorem Reg.funMap {f : ι → α → β} (hf : ∀ i, Reg (f i)) : Reg (fun (v : ι → α) (i : ι) => f i (v i)) := by
  intro g
  let ix : ι → Fin (card ι) := fun a => Classical.choose (exists_index a)
  have hix : ∀ a, (Enum.elems : List ι)[(ix a).val]'(ix a).isLt = a :=
    fun a => Classical.choose_spec (exists_index a)
  have hr : ∀ (τ : Type) [Enum τ], Reg (fun (v : Vector τ (card ι)) (a : ι) => v[(ix a).val]) := by
    intro τ _
    refine Reg.of_inj_card (by rw [card_vector, card_fun]) fun v w h => ?_
    ext i hi
    have h1 := congrFun h ((Enum.elems : List ι)[i]'hi)
    have h3 := (List.Nodup.getElem_inj (Enum.nodup (α := ι))).1 (hix ((Enum.elems : List ι)[i]'hi))
    simpa [h3] using h1
  rw [← hr α fun v => g fun i => f i (v i), ← hr β g,
    ← Reg.vecMap (f := fun i : Fin (card ι) => f ((Enum.elems : List ι)[i.val]'i.isLt)) (fun _ => hf _)
      fun w => g fun a => w[(ix a).val]]
  refine avg_congr fun v => congrArg g (funext fun a => ?_)
  simp [hix]
theorem Reg.vecToFun {m : Nat} : Reg (fun (v : Vector α m) (i : Fin m) => v[i]) := Reg.of_bij (fun v w h => by ext i hi; exact congrFun h ⟨i, hi⟩)
    fun f => ⟨Vector.ofFn f, by funext i; simp⟩
theorem Reg.ofFn {m : Nat} : Reg (fun f : Fin m → α => Vector.ofFn f) := Reg.of_bij (fun f g h => by
      funext i; simpa using congrArg (fun v : Vector α m => v[i.val]) h)
    fun v => ⟨fun i => v[i], by ext i hi; simp⟩

/-- Overwrite `H` at the points `pt i`. -/
noncomputable def updOn (H : δ → β) (pt : ι → δ) (v : ι → β) : δ → β :=
  open Classical in fun y => if h : ∃ i, pt i = y then v (Classical.choose h) else H y
omit [Enum β] [Enum δ] [Enum ι] in
theorem updOn_pt (H : δ → β) {pt : ι → δ} (hi : ∀ i j, pt i = pt j → i = j) (v : ι → β) (i : ι) :
    updOn H pt v (pt i) = v i := by
  have h : ∃ j, pt j = pt i := ⟨i, rfl⟩
  simp only [updOn, dite_eq_left h, hi _ _ (Classical.choose_spec h)]
omit [Enum β] [Enum δ] [Enum ι] in
theorem updOn_ne (H : δ → β) {pt : ι → δ} (v : ι → β) {y : δ} (h : ∀ i, pt i ≠ y) :
    updOn H pt v y = H y := by
  have : ¬∃ i, pt i = y := fun ⟨i, e⟩ => h i e
  simp only [updOn, dite_eq_right this]
theorem avg_updOn [Nonempty β] {pt : ι → δ} (hi : ∀ i j, pt i = pt j → i = j) (f : (δ → β) → Rat) :
    avg f = avg fun H => avg fun v : ι → β => f (updOn H pt v) := by
  rw [← avg_prod (fun p : (δ → β) × (ι → β) => f (updOn p.1 pt p.2))]
  have := avg_inj (fun p : (δ → β) × (ι → β) => (updOn p.1 pt p.2, fun i => p.1 (pt i))) (fun p q h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun y => ?_) (funext fun i => ?_)
    · by_cases hy : ∃ i, pt i = y
      · obtain ⟨i, rfl⟩ := hy; exact congrFun h2 i
      · have := congrFun h1 y
        simp only at this
        rwa [updOn_ne _ _ (fun i e => hy ⟨i, e⟩), updOn_ne _ _ (fun i e => hy ⟨i, e⟩)] at this
    · have := congrFun h1 (pt i)
      simp only at this
      rwa [updOn_pt _ hi, updOn_pt _ hi] at this) (fun p => f p.1)
  simp only at this
  rw [this, avg_prod]; simp
/-- The values of a uniform function at distinct points are uniform and independent. -/
theorem Reg.restrict [Nonempty β] {pt : ι → δ} (hi : ∀ i j, pt i = pt j → i = j) :
    Reg (fun (H : δ → β) (i : ι) => H (pt i)) := fun g => by
  rw [avg_updOn hi]
  simp only [updOn_pt _ hi]
  exact avg_const _
/-- Independence: the average of a product over coordinates. -/
theorem avg_ind_forall_le [Nonempty α] {p : ι → α → Prop} {ρ : Rat} (h0 : 0 ≤ ρ) (l : List ι) (hl : l.Nodup)
    (h : ∀ i ∈ l, avg (fun a => ind (p i a)) ≤ ρ) :
    avg (fun v : ι → α => ind (∀ i ∈ l, p i (v i))) ≤ ρ ^ l.length := by
  induction l with
  | nil => exact avg_le fun _ => by simpa using ind_le_one _
  | cons i l ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have ih := ih h2 fun j hj => h j (by simp [hj])
    rw [avg_upd i]
    have e : ∀ (H : ι → α) b, ind (∀ j ∈ i :: l, p j (upd H i b j)) =
        ind (p i b) * ind (∀ j ∈ l, p j (H j)) := by
      intro H b
      rw [← ind_and]; apply ind_congr
      simp only [List.mem_cons, forall_eq_or_imp, upd_same]
      refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
      rw [upd_ne _ _ (by rintro rfl; exact h1 hj)]
    simp only [e, avg_mul_right, avg_mul_left]
    have hi := h i (by simp)
    have hn : 0 ≤ avg fun H : ι → α => ind (∀ j ∈ l, p j (H j)) := avg_nonneg fun _ => ind_nonneg _
    rw [List.length_cons, Rat.pow_succ, Rat.mul_comm _ ρ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi hn) (Rat.mul_le_mul_of_nonneg_left ih h0)

theorem avg_le_one' {f : α → Rat} (h : ∀ a, f a ≤ 1) : avg f ≤ 1 := by
  by_cases hn : Nonempty α
  · exact avg_le h
  · rw [avg_congr (g := fun _ => 0) fun a => (hn ⟨a⟩).elim, avg_zero]; grind

/-- Cancel an injective regular map. -/
theorem Reg.of_comp {f : α → β} {e : β → γ} (he : Reg e) (hi : ∀ a b, e a = e b → a = b)
    (h : Reg fun a => e (f a)) : Reg f := fun g => by
  classical
  let G : γ → Rat := fun c => if h : ∃ b, e b = c then g (Classical.choose h) else 0
  have hG : ∀ b, G (e b) = g b := fun b => by
    have h : ∃ b', e b' = e b := ⟨b, rfl⟩
    simp only [G, dite_eq_left h, hi _ _ (Classical.choose_spec h)]
  have h1 := h G; have h2 := he G
  simp only [hG] at h1 h2
  rw [h1, h2]

omit [Enum γ] in
/-- If each solution of `p` can be shifted injectively to a solution of `q y`, for each `y` in a
list, and the `q y` are mutually exclusive, then `p` has probability at most `1/|l|`. -/
theorem avg_ind_le_of_shifts {p : α → Prop} {q : γ → α → Prop} (l : List γ) (hl : l.Nodup) (hne : l ≠ [])
    (sh : γ → α → α) (hi : ∀ y ∈ l, ∀ a b, sh y a = sh y b → a = b)
    (hp : ∀ y ∈ l, ∀ a, p a → q y (sh y a)) (hq : ∀ y ∈ l, ∀ y' ∈ l, ∀ a, q y a → q y' a → y = y') :
    avg (fun a => ind (p a)) ≤ 1 / l.length := by
  have h1 : (lsum l fun _ => avg fun a => ind (p a)) ≤ lsum l fun y => avg fun a => ind (q y a) :=
    lsum_mono fun y hy => by
      rw [← avg_inj (sh y) (hi y hy) fun a => ind (q y a)]
      exact avg_mono fun a => ind_mono (hp y hy a)
  rw [lsum_const, ← avg_lsum l fun a y => ind (q y a)] at h1
  have h2 : (avg fun a => lsum l fun y => ind (q y a)) ≤ 1 := avg_le_one' fun a => by
    by_cases he : ∃ y ∈ l, q y a
    · obtain ⟨y, hy, hq'⟩ := he
      simpa using lsum_ind_le_length (s := [y]) hl fun y' hy' h => by simp [hq y' hy' y hy a h hq']
    · have := lsum_ind_le_length (s := []) (p := fun y => q y a) hl fun y hy h => (he ⟨y, hy, h⟩).elim
      simp at this; grind
  have h3 : (0 : Rat) < l.length := Rat.natCast_pos.2 (List.length_pos_iff.2 hne)
  have h4 := div_le_div_right' (Rat.le_of_lt h3) (Rat.le_trans h1 h2)
  have : (l.length : Rat) * (avg fun a => ind (p a)) / l.length = avg fun a => ind (p a) := by grind
  rwa [this] at h4
end

theorem Reg.xor_left {n : Nat} (c : BitVec n) : Reg (fun x : BitVec n => c ^^^ x) := Reg.of_inj fun _ _ h => (BitVec.xor_right_inj c).1 h
theorem Reg.xor_right {n : Nat} (c : BitVec n) : Reg (fun x : BitVec n => x ^^^ c) := Reg.of_inj fun _ _ h => (BitVec.xor_left_inj c).1 h
theorem Reg.gf_mk {n : Nat} : Reg (GF.mk : BitVec n → GF n) := Reg.of_bij (fun _ _ h => by cases h; rfl) fun b => ⟨b.val, rfl⟩
theorem Reg.gf_val {n : Nat} : Reg (GF.val : GF n → BitVec n) := Reg.of_bij (fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl) fun b => ⟨⟨b⟩, rfl⟩
theorem Reg.gf_add_left {n : Nat} (c : GF n) : Reg (fun x : GF n => c + x) := Reg.gf_mk.comp ((Reg.xor_left c.val).comp Reg.gf_val)
theorem Reg.gf_add_right {n : Nat} (c : GF n) : Reg (fun x : GF n => x + c) := Reg.gf_mk.comp ((Reg.xor_right c.val).comp Reg.gf_val)
theorem bvToFun_inj {n : Nat} (a b : BitVec n)
    (h : (fun i : Fin n => a.getLsbD i) = fun i : Fin n => b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i, hi⟩
theorem Reg.bvToFun {n : Nat} : Reg (fun (x : BitVec n) (i : Fin n) => x.getLsbD i) := Reg.of_inj_card (by simp [card_fun]) bvToFun_inj
/-- Any map that selects distinct bits of `x` is regular. -/
theorem Reg.selectBits {m : Nat} [Enum ι] (σ : ι → Nat) (hσ : ∀ i, σ i < m) (hi : ∀ i j, σ i = σ j → i = j) :
    Reg (fun (x : BitVec m) (i : ι) => x.getLsbD (σ i)) := (Reg.restrict (β := Bool) (pt := fun i => (⟨σ i, hσ i⟩ : Fin m))
    fun i j h => hi i j (congrArg Fin.val h)).comp Reg.bvToFun
/-- `f x` has bit `i` equal to bit `σ i` of `x`. -/
theorem Reg.of_select {m n : Nat} {f : BitVec m → BitVec n} (σ : Nat → Nat) (hσ : ∀ i < n, σ i < m)
    (hi : ∀ i < n, ∀ j < n, σ i = σ j → i = j) (hf : ∀ x, ∀ i < n, (f x).getLsbD i = x.getLsbD (σ i)) :
    Reg f := Reg.of_comp Reg.bvToFun bvToFun_inj
    ((Reg.selectBits (fun i : Fin n => σ i) (fun i => hσ i i.isLt)
      fun i j h => Fin.ext (hi i i.isLt j j.isLt h)).congr fun x => funext fun i => (hf x i i.isLt).symm)
theorem Reg.setWidth {m n : Nat} (h : n ≤ m) : Reg (fun x : BitVec m => x.setWidth n) := Reg.of_select (fun i => i) (fun _ _ => by omega) (fun _ _ _ _ h => h) fun x i hi => by simp [hi]
theorem Reg.extract {m : Nat} (s n : Nat) (h : s + n ≤ m) : Reg (fun x : BitVec m => x.extractLsb' s n) := Reg.of_select (fun i => s + i) (fun _ _ => by omega) (fun _ _ _ _ h => by omega) fun x i hi => by
    simp [hi]
/-- Two disjoint slices are independent. -/
theorem Reg.extract2 {m : Nat} (s n s' n' : Nat) (h : s + n ≤ s') (h' : s' + n' ≤ m) :
    Reg (fun x : BitVec m => (x.extractLsb' s n, x.extractLsb' s' n')) := by
  have hi : ∀ a b : BitVec n × BitVec n',
      (Sum.elim (fun i : Fin n => a.1.getLsbD i) fun i : Fin n' => a.2.getLsbD i) =
      (Sum.elim (fun i : Fin n => b.1.getLsbD i) fun i : Fin n' => b.2.getLsbD i) → a = b := fun a b h =>
    Prod.ext (bvToFun_inj _ _ (funext fun i => congrFun h (.inl i)))
      (bvToFun_inj _ _ (funext fun i => congrFun h (.inr i)))
  refine Reg.of_comp (Reg.of_inj_card (by simp [card_fun, Nat.pow_add]) hi) hi ?_
  refine (Reg.selectBits (Sum.elim (fun i : Fin n => s + i) fun i : Fin n' => s' + i) ?_ ?_).congr ?_
  · rintro (i | i) <;> have := i.isLt <;> simp <;> omega
  · rintro (i | i) (j | j) <;> have := i.isLt <;> have := j.isLt <;> simp [Fin.ext_iff] <;> omega
  · intro x; funext i; rcases i with i | i <;> simp
/-- `k` consecutive `n`-bit chunks, and one more slice after them. -/
theorem Reg.chunks {m : Nat} (k n t : Nat) (h : k * n + t ≤ m) :
    Reg (fun x : BitVec m => ((fun i : Fin k => x.extractLsb' (i * n) n), x.extractLsb' (k * n) t)) := by
  have hi : ∀ a b : (Fin k → BitVec n) × BitVec t,
      (Sum.elim (fun i : Fin k × Fin n => (a.1 i.1).getLsbD i.2) fun i : Fin t => a.2.getLsbD i) =
      (Sum.elim (fun i : Fin k × Fin n => (b.1 i.1).getLsbD i.2) fun i : Fin t => b.2.getLsbD i) → a = b :=
    fun a b h => Prod.ext (funext fun j => bvToFun_inj _ _ (funext fun i => congrFun h (.inl (j, i))))
      (bvToFun_inj _ _ (funext fun i => congrFun h (.inr i)))
  refine Reg.of_comp (Reg.of_inj_card
    (by simp [card_fun, Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm]) hi) hi ?_
  have hb : ∀ (i : Fin k) (j : Fin n), i.val * n + j.val < k * n := fun i j => by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt); have := j.isLt
    rw [Nat.succ_mul] at *; omega
  refine (Reg.selectBits (Sum.elim (fun i : Fin k × Fin n => i.1 * n + i.2) fun i : Fin t => k * n + i)
    ?_ ?_).congr ?_
  · rintro (⟨i, j⟩ | i)
    · have := hb i j; simp; omega
    · have := i.isLt; simp; omega
  · rintro (⟨i, j⟩ | i) (⟨i', j'⟩ | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have hj := j.isLt; have hj' := j'.isLt
      have e : i.val = i'.val := by
        have h1 := congrArg (· / n) h
        have hn : 0 < n := by omega
        simp only [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at h1
        omega
      rw [e] at h
      rw [Fin.ext e, Fin.ext (show j.val = j'.val by omega)]
    · have := hb i j; omega
    · have := hb i' j'; omega
    · rw [Fin.ext (show i.val = i'.val by omega)]
  · intro x; funext i; rcases i with i | i <;> simp
theorem avg_ind_setWidth_eq {m n : Nat} (h : n ≤ m) (v : BitVec n) :
    avg (fun a : BitVec m => ind (a.setWidth n = v)) = 1 / 2 ^ n := by
  rw [(Reg.setWidth h).ind_eq v]; simp
theorem avg_ind_setWidth_mem {m n : Nat} (h : n ≤ m) (s : List (BitVec n)) :
    avg (fun a : BitVec m => ind (a.setWidth n ∈ s)) ≤ s.length / 2 ^ n := by
  rw [Reg.setWidth h fun b => ind (b ∈ s)]
  simpa using avg_ind_le_length (p := fun b : BitVec n => b ∈ s) s fun _ h => h
/-- An additive map is uniform on its image. -/
theorem avg_ind_hom_le {n m : Nat} (φ : BitVec n → BitVec m) (hφ : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b)
    (l : List (BitVec m)) (hl : l.Nodup) (hne : l ≠ []) (him : ∀ y ∈ l, ∃ a, φ a = y) (v : BitVec m) :
    avg (fun a => ind (φ a = v)) ≤ 1 / l.length := by
  classical
  let pre : BitVec m → BitVec n := fun y => if h : ∃ a, φ a = y then Classical.choose h else 0
  have hpre : ∀ y ∈ l, φ (pre y) = y := fun y hy => by
    simp only [pre, dite_eq_left (him y hy)]; exact Classical.choose_spec (him y hy)
  refine avg_ind_le_of_shifts (q := fun y a => φ a = v ^^^ y) l hl hne (fun y a => a ^^^ pre y)
    (fun y _ a b h => (BitVec.xor_left_inj _).1 h) (fun y hy a h => ?_)
    fun y _ y' _ a h h' => (BitVec.xor_right_inj v).1 (h.symm.trans h')
  rw [hφ, h, hpre y hy]

end Faest
