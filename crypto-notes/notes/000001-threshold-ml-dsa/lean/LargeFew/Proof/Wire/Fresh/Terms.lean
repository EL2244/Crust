import LargeFew.Proof.Wire.Fresh.Views

/-! # Terms are additive, and their values on the true shares -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Short product gram)
open LargeTables (Long statistic index gain)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {v : View p}

theorem only_add {A : Type} [AddCommGroup A] (m m' : Parts R A) : only v (m + m') = only v m + only v m' := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun l => funext fun b => ?_))) <;>
    simp only [only, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
def onlyH (v : View p) (A : Type) [AddCommGroup A] : Parts R A →+ Parts R A := .mk' (only v) only_add
theorem only_eq {A : Type} [AddCommGroup A] (m : Parts R A) : only v m = onlyH v A m := rfl
theorem only_only {A : Type} [Zero A] (m : Parts R A) : only v (only v m) = only v m := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun l => funext fun b => ?_))) <;>
    simp only [only] <;> split_ifs <;> rfl
theorem along_add {A : Type} [AddCommGroup A] [Module R.P A] (c : Chal) (y y' : Fin 256 → A) :
    along (R := R) c (fun k => y k + y' k) = along (R := R) c y + along (R := R) c y' := by simp only [along, smul_add, sum_add_distrib]
theorem along_smul {A : Type} [AddCommGroup A] [Module R.P A] (c : Chal) (a : R.P) (y : Fin 256 → A) :
    along (R := R) c (fun k => a • y k) = a • along (R := R) c y := by simp only [along, smul_sum, smul_comm a]
theorem masked_add (c : Chal) (u u' : Fin 256 → R.V) (Γ Γ' : Fin 256 → R.P) (ρ ρ' : R.P) :
    masked c (fun k => u k + u' k) (fun k => Γ k + Γ' k) (ρ + ρ') = masked c u Γ ρ + masked c u' Γ' ρ' := by
  simp only [masked, along_add, map_add]; ring
theorem atPlace_add {A : Type} [AddCommGroup A] (σ σ' : Slot R → Rows R) (l : Listing p) (i : ℕ) {f : Rows R → Fin p.most → Fin p.most → Slot R → A}
    (h : ∀ r r' g o s, f (r + r') g o s = f r g o s + f r' g o s) : atPlace (σ + σ') l i f = atPlace σ l i f + atPlace σ' l i f := by
  simp only [atPlace, Pi.add_apply, h]; split_ifs <;> simp
/-- The four kinds of terms, on the shares in one slot. -/
def t₁ (v : View p) (i : ℕ) (r : Rows R) (g o : Fin p.most) (_ : Slot R) : R.P := masked (chal v i) (r <| .u g ·) (r <| .gram ·) (r (.rho o))
def t₂ (v : View p) (i : Fin 16) (r : Rows R) (g o : Fin p.most) (_ : Slot R) : R.P × R.K :=
  (masked (chal v i) (r <| .keyU g o ·) (r <| .keyGram o ·) (r (.keyRho o)) - (said R v).1 i * r (.key o) - r (.screen o),
    r (.keyBit o (.ofNat 128 (index (R.wide.number ((said R v).1 i)) % 128).toNat)) + r (.screen₂ o))
def t₃ (v : View p) (i : Fin 16) (l : p.Signer) (r : Rows R) (_ o : Fin p.most) (_ : Slot R) : R.P := r (.factor o l) * ((said R v).2 i).1 + r (.factorScreen o l)
def t₄ (v : View p) (i : Fin 16) (l : p.Signer) (b : Bool) (r : Rows R) (_ o : Fin p.most) (_ : Slot R) : R.K :=
  r (.factor₂ o l b) * ((said R v).2 i).2 + r (.factorScreen₂ o l b)
def raw (σ : Slot R → Rows R) (v : View p) : Parts R R.P := (fun i => atPlace σ v.list i (t₁ v i), fun i => atPlace σ v.list i (t₂ v i),
  fun l => ∑ i : Fin 16, if Answers v i then atPlace σ v.list i (t₃ v i l) else 0, fun i l b => atPlace σ v.list i (t₄ v i l b))
theorem terms_raw (σ : Slot R → Rows R) : terms σ v = only v (raw σ v) := rfl
theorem terms_add (σ σ' : Slot R → Rows R) : terms (σ + σ') v = terms σ v + terms σ' v := by
  simp only [terms_raw, ← only_add]
  congr 1
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext fun i => funext fun l => funext fun b => ?_)))
  · exact atPlace_add σ σ' v.list i (f := t₁ v i) fun r r' g o s => masked_add ..
  · refine atPlace_add σ σ' v.list i (f := t₂ v i) fun r r' g o s => Prod.ext ?_ ?_
    · simp only [t₂, Pi.add_apply, masked_add, Prod.fst_add]; ring
    · simp only [t₂, Pi.add_apply, Prod.snd_add]; ring
  · simp only [raw, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs; swap; simp
    exact atPlace_add _ _ _ _ fun r r' g o s => by simp only [t₃, Pi.add_apply]; ring
  · exact atPlace_add σ σ' v.list i (f := t₄ v i l b) fun r r' g o s => by simp only [t₄, Pi.add_apply]; ring
def termsH (v : View p) : (Slot R → Rows R) →+ Parts R R.P := .mk' (terms · v) terms_add
theorem terms_eq (σ : Slot R → Rows R) : terms σ v = termsH v σ := rfl
def t₅ (v : View p) (i : ℕ) (r : Rows R) (g _o : Fin p.most) (s : Slot R) : Vec 5 Fq := scale (S := Fq) (chal v i) (fun k => r (.s₁ k)) + r (.noise g s)
theorem response_raw (σ : Slot R → Rows R) (i) : response σ v i = atPlace σ v.list i (t₅ v i) := rfl
theorem response_add (σ σ' : Slot R → Rows R) (i) : response (σ + σ') v i = response σ v i + response σ' v i :=
  atPlace_add σ σ' v.list i (f := t₅ v i) fun r r' g o s =>
    (congrArg (· + (r (.noise g s) + r' (.noise g s))) (scale_add (S := Fq) (chal v i) (fun k => r (.s₁ k)) fun k => r' (.s₁ k))).trans (add_add_add_comm ..)
def responseH (v : View p) (i : ℕ) : (Slot R → Rows R) →+ Vec 5 Fq := .mk' (response · v i) (response_add · · i)
theorem response_eq (σ : Slot R → Rows R) (i) : response σ v i = responseH v i σ := rfl
theorem only_congr {A : Type} [Zero A] {m m' : Parts R A} (a : ∀ i : Fin 16, Masks v i → m.1 i = m'.1 i) (b : ∀ i : Fin 16, Opens v i → m.2.1 i = m'.2.1 i)
    (c : ∀ l ∈ v.list.signers, (∃ i, Answers v i) → m.2.2.1 l = m'.2.2.1 l)
    (d : ∀ i : Fin 16, Answers v i → ∀ l ∈ v.list.signers, ∀ b : Bool, b ∨ p.chain → m.2.2.2 i l b = m'.2.2.2 i l b) : only v m = only v m' := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun l => funext fun b => ?_))) <;>
    simp only [only] <;> split_ifs with h <;> first | rfl | exact a i h | exact b i h | exact c i h.1 h.2 | exact d i h.1 l h.2.1 _ h.2.2
theorem terms_congr (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) {σ σ' : Slot R → Rows R}
    (e : ∀ s : Slot R, s.val < v.list.coin.1.slots → σ s = σ' s) : terms σ v = terms σ' v := by
  have a {A : Type} [Zero A] (i : ℕ) (c : Masks v i ∨ Opens v i ∨ Answers v i) (f : Rows R → Fin p.most → Fin p.most → Slot R → A) :
      atPlace σ v.list i f = atPlace σ' v.list i f := by
    obtain ⟨g, o, s, -, -, -, hs, -, -, q⟩ := place ok h fit (lt_positions h c)
    rw [q, q, e s hs]
  rw [terms_raw, terms_raw]
  refine only_congr (fun i c => a i (.inl c) (t₁ v i)) (fun i c => a i (.inr (.inl c)) (t₂ v i)) (fun l _ _ => ?_) fun i c l _ b _ => a i (.inr (.inr c)) (t₄ v i l b)
  simp only [raw]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with c; exacts [a i (.inr (.inr c)) _, rfl]

/-! ## Numbers -/
theorem number_eq (y : R.P) : R.wide.number y = ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 R.s)) Long (R.wide.tr y) := by
  rw [Wide.number, ZMod.castHom_apply, ZMod.natCast_val]
def numberH : R.P →+ Long := (ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 R.s)) Long).toAddMonoidHom.comp R.wide.tr.toAddMonoidHom
theorem number_hom (y : R.P) : R.wide.number y = numberH y := number_eq y
theorem number_dual (ok : R.Ok) (b b' : Fin R.w) : R.wide.number (R.θ b * R.dual b') = if b = b' then 1 else 0 := by
  rw [number_eq, ok.dual.2]; split_ifs; exacts [map_one _, map_zero _]
theorem number_one (ok : R.Ok) : R.wide.number (R.dual 0) = 1 := by simpa [ok.dual.1] using number_dual ok 0 0
theorem wire_sum {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (i : Fin 256) {k : Fin 256} (hk : k.val = i.val / R.w)
    (put : Fin 256 → Fin R.w → A) (h : ∀ i' b, b ≠ .ofNat R.w i → φ (put i' b) = 0) : φ (inWire k put) = φ (put i (.ofNat R.w i)) := by
  rw [inWire, map_sum, sum_eq_single_of_mem i (by simp [hk]) fun i' hi' ne => h _ _ fun e => ne (Fin.ext ?_)]
  have a := (mem_filter.1 hi').2
  have b : i'.val % R.w = i.val % R.w := congrArg Fin.val e
  rw [← Nat.div_add_mod i'.val R.w, ← Nat.div_add_mod i.val R.w, a, hk, b]
theorem cast_short (a : ℤ) : (2 : Long) ^ 47 * ((a : Short).val : Long) = 2 ^ 47 * a := by
  have : ((2 ^ 47 * ((a : ZMod (2 ^ 17)).val : ℤ) : ℤ) : ZMod (2 ^ 64)) = (2 ^ 47 * a : ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.val_intCast, ← mul_sub]
    exact mul_dvd_mul_left (2 ^ 47 : ℤ) (Int.dvd_self_sub_emod (x := a) (m := 2 ^ 17))
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using this
theorem number_masked (ok : R.Ok) (x : p.Req) (ν : Named R) (key : Pair) (X Y G) (s : Slot R) (g : Fin p.most) (c : Chal) :
    R.wide.number (masked c ((truth x ν key X Y G s).u g) (truth x ν key X Y G s).gram 0) = statistic key (X (nameOf x.attempts g s)) c := by
  have one (i : Fin 256) (k : Fin 256) (hk : k.val = i.val / R.w) : numberH (R.θ (.ofNat R.w i) * R.up ((truth x ν key X Y G s).u g k)) =
      2 ^ 47 * (product (X (nameOf x.attempts g s)) key i : Long) := by
    rw [← number_hom, ok.up.2, ← cast_short]
    congr 3
    have := wire_sum ((Pi.evalAddMonoidHom (fun _ => Short) (Fin.ofNat R.w i)).comp R.out) i hk
      (fun i b => ((product (X (nameOf x.attempts g s)) key i : Short) - R.out ((ν.above s).u g k) b).val • R.inn b) fun i' b ne => by
        rw [map_nsmul, AddMonoidHom.comp_apply, ok.up.1, Pi.evalAddMonoidHom_apply, Pi.single_eq_of_ne ne.symm, smul_zero]
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply] at this
    simp only [truth, map_add, Pi.add_apply, this, map_nsmul, ok.up.1]
    simp
  have two (i : Fin 256) (k : Fin 256) (hk : k.val = i.val / R.w) : numberH (R.θ (.ofNat R.w i) * (truth x ν key X Y G s).gram k) = (gram key i : Long) := by
    have := wire_sum (numberH.comp (AddMonoidHom.mulLeft (R.θ (.ofNat R.w i)))) i hk
      (fun i b => ((gram key i : Long) - R.wide.number (R.θ b * (ν.above s).gram k)).val • R.dual b) fun i' b ne => by
        rw [map_nsmul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, ← number_hom, number_dual ok, if_neg ne.symm, smul_zero]
    rw [map_nsmul, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, ← number_hom (_ * R.dual _), number_dual ok, if_pos rfl] at this
    simp only [truth, mul_add, map_add, this]
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, number_hom, add_sub_cancel]
  have e₁ : numberH (R.up (along (R := R) c ((truth x ν key X Y G s).u g))) = ∑ i, (c i : Long) * (2 ^ 47 * (product (X (nameOf x.attempts g s)) key i : Long)) := by
    rw [along, map_sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_assoc, ← zsmul_eq_mul, map_zsmul, one i _ rfl, zsmul_eq_mul]
  have e₂ : numberH (along (R := R) (mul c (conj c)) (truth x ν key X Y G s).gram) = ∑ i, ((mul c (conj c) i : ℤ) : Long) * (gram key i : Long) := by
    rw [along, map_sum]
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_assoc, ← zsmul_eq_mul, map_zsmul, two i _ rfl, zsmul_eq_mul]
  rw [number_hom, masked, add_zero, map_add, ← nsmul_eq_mul, map_nsmul, statistic, e₁, e₂, nsmul_eq_mul]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, mul_sum, mul_left_comm (2 ^ 47 : Long)]

/-! ## The true sums -/
/-- The guards of the kits of a request. -/
def guardsOf (x : p.Req) (gd : Name → Guards R) (o : Fin p.most) (s : Slot R) : Guards R := if o ∈ x.wires ∧ s.val < x.slots then gd (nameOf x.kits o s) else 0
/-- W less ρ̂. -/
def base (J : Job R) (v : View p) (i : ℕ) : R.P := atPlace (held v.list.coin.1 J 0) v.list i fun r g _ _ => masked (chal v i) (r <| .u g ·) (r <| .gram ·) 0
/-- W, for the element y that fills ρ̂. -/
def whole (J : Job R) (v : View p) (i : ℕ) (y : R.P) : R.P := base J v i + withNumber y (J.vault.kits (v.list.at i).kit).mask
/-- The sums of all terms, from the guards Γ of the kit at each position. -/
def totals (J : Job R) (v : View p) (Γ : Fin 16 → Guards R) : Parts R R.P := let y := said R v
  (fun i => whole J v i (Γ i).1.1,
    fun i => ((Γ i).1.2.1 * (whole J v i (Γ i).1.1 - y.1 i) - (Γ i).1.2.2.1, (if J.Passes v i then (Γ i).2.1 else 0) + (Γ i).2.2.1),
    fun l => ∑ i : Fin 16, if Answers v i then (Γ i).1.2.2.2 l * ((y.2 i).1 + (Γ i).1.2.2.1) else 0,
    fun i l b => (Γ i).2.2.2 l b * ((y.2 i).2 + (Γ i).2.2.1 + if b then (Γ i).2.1 else 0))
theorem passes_cell (κ : LargeTables.Kit) (D : Long) : κ.Passes (Fin.ofNat 128 (index D % 128).toNat).val ↔ κ.Passes (index D) := by
  have : (((Fin.ofNat 128 (index D % 128).toNat).val : ℕ) : ℤ) = index D % 128 := by simp only [Fin.val_ofNat]; omega
  simp only [LargeTables.Kit.Passes, this]
  rw [show (κ.cell - index D % 128 - 5) % 128 = (κ.cell - index D - 5) % 128 by omega]
section Held
variable {x : p.Req} (J : Job R) (G : Fin p.most → Slot R → Guards R) (s : Slot R) {g o : Fin p.most}
/-- The values in the slot s. -/
abbrev wires (x : p.Req) (J : Job R) (G : Fin p.most → Slot R → Guards R) (s : Slot R) : Wires R := truth x J.named J.key.2 J.vault.nonces J.vault.kits G s
theorem held_u (h : g ∈ x.groups) : (fun k => held x J G s (.u g k)) = (wires x J 0 s).u g := funext fun k => if_pos (c := (Line.u g k : Row R).Used x) h
theorem held_gram : (fun k => held x J G s (.gram k)) = (wires x J 0 s).gram := funext fun k => if_pos (c := (Line.gram k : Row R).Used x) trivial
theorem held_keyU (h : (g, o) ∈ x.pairs) : (fun k => held x J G s (.keyU g o k)) = fun k => (G o s).1.2.1 • (wires x J 0 s).u g k :=
  funext fun k => if_pos (c := (Line.keyU g o k : Row R).Used x) h
theorem held_keyGram (h : o ∈ x.wires) : (fun k => held x J G s (.keyGram o k)) = fun k => (G o s).1.2.1 • (wires x J 0 s).gram k :=
  funext fun k => if_pos (c := (Line.keyGram o k : Row R).Used x) h
theorem held_s₁ : (fun k => held x J G s (.s₁ k) : Vec 5 Fq) = modq J.key.2.1 := funext fun k => if_pos (c := (Line.s₁ k : Row R).Used x) trivial
theorem held_used {z : Row R} (h : z.Used x) :
    held x J G s z = (wires x J G s).rows (fun g s => modq (∑ t, J.vault.noise x (nameOf x.attempts g s) t).1) z := if_pos h
end Held
theorem terms_held (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (J : Job R) (gd : Name → Guards R) :
    terms (held v.list.coin.1 J (guardsOf v.list.coin.1 gd)) v = only v (totals J v fun i => gd (v.list.at i).kit) := by
  rw [terms_raw]
  refine only_congr (fun i c => ?_) (fun i c => ?_) (fun l hl _ => ?_) fun i c l hl b _ => ?_
  · obtain ⟨g, o, s, hz, hg, ho, hs, -, hk, q⟩ := place ok h fit (lt_positions h (.inl c))
    simp only [raw, totals, whole, base, q, t₁, held_u _ _ _ hg, held_gram, hk]
    rw [held_used (z := .rho o) _ _ _ ho]
    simp only [Wires.rows, truth, guardsOf, ho, hs, and_self, if_true, masked, add_zero]
  · obtain ⟨g, o, s, hz, hg, ho, hs, -, hk, q⟩ := place ok h fit (lt_positions h (.inr (.inl c)))
    simp only [raw, totals, whole, base, q, t₂, held_u _ _ _ hg, held_gram, held_keyU _ _ _ hz, held_keyGram _ _ _ ho, hk, masked, along_smul, map_smul,
      Job.Passes, told_number h c]
    rw [held_used (z := .keyRho o) _ _ _ ho, held_used (z := .key o) _ _ _ ho, held_used (z := .screen o) _ _ _ ho, held_used (z := .keyBit o _) _ _ _ ho,
      held_used (z := .screen₂ o) _ _ _ ho]
    generalize (wires v.list.coin.1 J 0 s).u g = U
    generalize (wires v.list.coin.1 J 0 s).gram = Γ
    simp only [Wires.rows, truth, guardsOf, ho, hs, and_self, if_true, passes_cell, smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine Prod.ext ?_ rfl
    ring
  · simp only [raw, totals]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with c; swap; rfl
    obtain ⟨g, o, s, hz, hg, ho, hs, -, hk, q⟩ := place ok h fit (lt_positions h (.inr (.inr c)))
    rw [q, t₃, held_used (z := .factor o l) _ _ _ ⟨ho, hl⟩, held_used (z := .factorScreen o l) _ _ _ ⟨ho, hl⟩]
    simp only [Wires.rows, truth, guardsOf, ho, hs, and_self, if_true, hk, mul_add]
  · obtain ⟨g, o, s, hz, hg, ho, hs, -, hk, q⟩ := place ok h fit (lt_positions h (.inr (.inr c)))
    simp only [raw, totals, q, t₄]
    rw [held_used (z := .factor₂ o l b) _ _ _ ⟨ho, hl⟩, held_used (z := .factorScreen₂ o l b) _ _ _ ⟨ho, hl⟩]
    simp only [Wires.rows, truth, guardsOf, ho, hs, and_self, if_true, hk, mul_add, add_assoc]
/-- W is the element with the true number that y + base gives. -/
theorem whole_eq (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (J : Job R) {i : ℕ} (hi : i < v.list.positions.length) (y : R.P) :
    whole J v i y = withNumber (base J v i + y) (J.number v i) := by
  obtain ⟨g, o, s, hz, hg, ho, hs, ha, hk, q⟩ := place ok h fit hi
  have : R.wide.number (base J v i) = statistic J.key.2 (J.vault.nonces (v.list.at i).attempt) (chal v i) := by
    rw [ha, ← number_masked ok.rings _ J.named J.key.2 J.vault.nonces J.vault.kits 0 s g]
    simp only [base, q, held_u _ _ _ hg, held_gram]
  simp only [whole, withNumber, Job.number, number_hom, map_add, add_assoc]
  rw [← number_hom (base J v i), this, add_sub_add_left_eq_sub]
theorem response_held (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) (J : Job R) (G) {i : ℕ} (hi : i < v.list.positions.length) :
    response (held v.list.coin.1 J G) v i = modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1) := by
  obtain ⟨g, o, s, hz, hg, ho, hs, ha, hk, q⟩ := place ok h fit hi
  rw [response_raw, q, t₅, held_s₁, held_used (z := .noise g s) _ _ _ ⟨hg, hs⟩, ha, modq_scale, add_comm]
  rfl
theorem response_congr (ok : Fine R C Cs C') (h : Sound R v) (fit : Fits v.list.coin.1) {σ σ' : Slot R → Rows R} {i : ℕ} (hi : i < v.list.positions.length)
    (e : ∀ s : Slot R, s.val < v.list.coin.1.slots → ∀ z, (∀ o l, z ≠ .factorScreen o l) → σ s z = σ' s z) : response σ v i = response σ' v i := by
  obtain ⟨g, o, s, -, -, -, hs, -, -, q⟩ := place ok h fit hi
  simp only [response_raw, t₅, q, fun k => e s hs (.s₁ k) nofun, e s hs (.noise g s) nofun]

end LargeFew.Wire.Fresh
