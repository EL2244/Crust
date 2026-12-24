import MoulinCores.Proof.Engine.Spec
import MoulinCores.Proof.Circuits.Nonce

/-! # A uniform hidden stream gives the nonces of the vault -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Circuits Frame Over
open scoped ENNReal
namespace Laws

/-- An exchange of secrets between a uniform value and fresh uniform ones keeps the value uniform. -/
theorem coupled_swap {A W B : Type} [Fintype A] [Nonempty A] [Fintype W] [Nonempty W] (Ψ : A × W → A × W) (inv : Involutive Ψ) {μ : PMF B}
    (G : A × W → B) (hG : ∀ g, mean μ g = mean (unif A) fun a => mean (unif W) fun w => g (G (a, w))) {Rel : A → B → Prop}
    (h : ∀ z, Rel (Ψ z).1 (G z)) : Coupled Rel 1 0 (unif A) μ := fun f g _ hf => by
  rw [one_mul, add_zero, hG, ← mean_unif_prod fun z => g (G z)]
  calc mean (unif A) f = mean (unif (A × W)) fun z => f z.1 := by rw [mean_unif_prod]; simp only [mean_const]
    _ = mean (unif (A × W)) fun z => f (Ψ z).1 := (mean_unif_equiv inv.toPerm fun z => f z.1).symm
    _ ≤ _ := mean_mono _ fun z _ => hf _ _ (h z)
theorem sum_padded {S β : Type} [Fintype S] [AddCommMonoid β] {n : ℕ} (h : Fintype.card S ≤ n) (g : S → β) :
    ∑ i : Fin n, (if h : i.val < Fintype.card S then g ((Fintype.equivFin S).symm ⟨i, h⟩) else 0) = ∑ s, g s := by
  refine (Fintype.sum_of_injective (fun s => Fin.castLE h (Fintype.equivFin S s))
    ((Fin.castLE_injective h).comp (Fintype.equivFin S).injective) _ _ (fun i hi => dif_neg fun lt => hi ⟨(Fintype.equivFin S).symm ⟨i, lt⟩, ?_⟩)
    fun s => ?_).symm
  · simp
  · rw [dif_pos (by simp)]; simp

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {β : Type} (k : F.Streams)
/-- The streams with the hidden one put in. -/
def put' (C' : Sets p.Party p.f) (a : F.Sources × F.Values) : F.Streams := fun U => if U = C' then a else k U
theorem pick_eq (a) : pick (G := F.setting C C') a k = put' k C' a := funext fun U => by unfold pick put'; congr
/-- The sum of the known pieces. -/
def rest [AddCommMonoid β] (C' : Sets p.Party p.f) (g : F.Sources → β) : β := ∑ U with U ≠ C', g (k U).1
theorem sum_put [AddCommMonoid β] (a) (g : F.Sources → β) : ∑ U, g (put' k C' a U).1 = g a.1 + rest k C' g := by
  rw [← add_sum_erase _ _ (mem_univ C'), rest, ← filter_ne']
  exact congrArg₂ _ (by rw [put', if_pos rfl]) (sum_congr rfl fun U hU => by rw [put', if_neg (mem_filter.1 hU).2])
theorem rest_put [AddCommMonoid β] (a) (g : F.Sources → β) : ∑ U with U ≠ C', g (put' k C' a U).1 = rest k C' g :=
  sum_congr rfl fun U hU => by rw [put', if_neg (mem_filter.1 hU).2]
theorem spread_put [Zero β] (a) (g : F.Sources → β) :
    spread (C' := C') (fun U => g (put' k C' a U).1) = spread (C' := C') fun U => g (k U).1 := by
  funext i; unfold spread; split_ifs
  · dsimp only; split_ifs with e
    · rfl
    · rw [put', if_neg e]
  · rfl
theorem sum_spread [AddCommMonoid β] (ok : F.Ok) (g : F.Sources → β) : ∑ i, spread (C' := C') (fun U => g (k U).1) i = rest k C' g := by
  have c : Fintype.card (Sets p.Party p.f) ≤ 2 ^ 23 := by rw [Fintype.card_finset_len, Fintype.card_fin]; exact ok.sizes.1
  refine (sum_padded c fun U => if U = C' then 0 else g (k U).1).trans ?_
  rw [rest, sum_filter]; exact sum_congr rfl fun U _ => by simp only [ne_eq, ite_not]
theorem put_self (a) : put' k C' a C' = a := if_pos rfl
theorem put_known (a a') (U) (h : U ≠ C') : put' k C' a U = put' k C' a' U := by simp only [put', if_neg h]

variable (o : F.Order)
theorem tot_bits (a i e b) : (tot o (put' k C' a)).bits i e b = a.1.bits i e b + rest k C' (·.bits i e b) := sum_put k a (·.bits i e b)
theorem tot_sign (a i e) : (tot o (put' k C' a)).sign i e = a.1.sign i e + rest k C' (·.sign i e) := sum_put k a (·.sign i e)
theorem tot_roots (a i e b) : (tot o (put' k C' a)).roots i e b = a.1.roots i e b + rest k C' (·.roots i e b) := sum_put k a (·.roots i e b)
theorem tot_r (a i c) : (tot o (put' k C' a)).r i c = a.1.r i c + rest k C' (·.r i c) := sum_put k a (·.r i c)

variable (F) in
/-- The fresh secrets of a batch of nonces. -/
abbrev Fresh := F.Index → (Entry → Option (Fin F.nonce.drawn) → Bit) × (Fin 256 → Short)
/-- An output bit of the circuit. -/
def outBit (b : Fin 5) (x : Option (Fin F.nonce.drawn) → Bit) : Bit := (F.nonce.out b).value () (F.nonce.gates.wires () x)
variable (C') in
/-- The stream takes the fresh bits and pieces, and keeps its squares and its replies at the lifted bits. -/
def swap (z : (F.Sources × F.Values) × Fresh F) : (F.Sources × F.Values) × Fresh F :=
  let t := put' k C' z.1
  (({ z.1.1 with
      bits := fun i e b => (z.2 i).1 e (some b) - rest k C' (·.bits i e b)
      sign := fun i e => turn (n := 16) (nonceBits o t i e none + (z.2 i).1 e none) ((tot o t).sign i e) - rest k C' (·.sign i e)
      roots := fun i e b => turn (outBit b (nonceBits o t i e) + outBit b ((z.2 i).1 e)) ((tot o t).roots i e b) - rest k C' (·.roots i e b)
      r := fun i => (z.2 i).2 }, z.1.2), fun i => (nonceBits o t i, z.1.1.r i))
theorem swap_sign (z i e) : (tot o (put' k C' (swap C' k o z).1)).sign i e =
    turn (n := 16) (nonceBits o (put' k C' z.1) i e none + (z.2 i).1 e none) ((tot o (put' k C' z.1)).sign i e) := by
  rw [tot_sign]; exact sub_add_cancel ..
theorem swap_roots (z i e b) : (tot o (put' k C' (swap C' k o z).1)).roots i e b =
    turn (outBit b (nonceBits o (put' k C' z.1) i e) + outBit b ((z.2 i).1 e)) ((tot o (put' k C' z.1)).roots i e b) := by
  rw [tot_roots]; exact sub_add_cancel ..
theorem swap_bits (z i) : nonceBits o (put' k C' (swap C' k o z).1) i = (z.2 i).1 := by
  funext e b
  cases b with
  | none =>
    have two : ∀ x y : Bit, x + (x + y) = y := by decide
    exact (congrArg (parity (n := 16)) (swap_sign k o z i e)).trans ((parity_turn ..).trans (two ..))
  | some b => exact (tot_bits k o _ i e b).trans (sub_add_cancel ..)
theorem swap_swap : Involutive (swap C' k o) := by
  rintro ⟨⟨a, m⟩, w⟩
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => Prod.ext (swap_bits k o _ i) rfl)
  have e₁ : (swap C' k o (swap C' k o ((a, m), w))).1.1.bits = a.bits := by
    funext i e b; exact sub_eq_of_eq_add (tot_bits k o (a, m) i e b)
  have e₂ : (swap C' k o (swap C' k o ((a, m), w))).1.1.sign = a.sign := by
    funext i e
    refine sub_eq_of_eq_add (Eq.trans ?_ (tot_sign k o (a, m) i e))
    rw [swap_bits, swap_sign, add_comm ((w i).1 e none)]
    exact turn_turn ..
  have e₃ : (swap C' k o (swap C' k o ((a, m), w))).1.1.roots = a.roots := by
    funext i e b
    refine sub_eq_of_eq_add (Eq.trans ?_ (tot_roots k o (a, m) i e b))
    rw [swap_bits, swap_roots, add_comm (outBit b ((w i).1 e))]
    exact turn_turn ..
  show Sources.mk _ _ (swap C' k o (swap C' k o ((a, m), w))).1.1.bits (swap C' k o (swap C' k o ((a, m), w))).1.1.roots
    (swap C' k o (swap C' k o ((a, m), w))).1.1.sign _ _ _ _ _ = a
  rw [e₁, e₂, e₃]; rfl

/-- The nonce that fresh secrets give. -/
def nonceFrom (s₁ : Vec 5 ℤ) (known : Pieces (Fin 256 → Short)) (w : (Entry → Option (Fin F.nonce.drawn) → Bit) × (Fin 256 → Short)) : Nonce :=
  let x : Vec 5 ℤ := fun e => F.nonce.value (w.1 e)
  ⟨⟨known, (fun i => (cross x s₁ i : Short)) - ∑ U, known U - w.2⟩, x, w.2⟩
theorem mean_nonceFrom (h : F.nonce.Ok) (s₁ known) (g : Nonce → ℝ≥0∞) :
    mean (unif _) (fun w => g (nonceFrom (F := F) s₁ known w)) = mean (nonceDraw s₁ known) g := by
  simp only [nonceDraw, mean_bind', mean_pure', table]
  rw [mean_unif_prod, unif_pi]
  exact mean_each_map _ _ _ (fun _ => F.nonce.value) (fun _ g => by rw [← h.2, mean_map]) fun x => mean (unif (Fin 256 → Short)) fun r =>
    g ⟨⟨known, (fun i => (cross x s₁ i : Short)) - ∑ U, known U - r⟩, x, r⟩
theorem cross_zero (x : Vec 5 ℤ) (c) : cross x 0 c = 0 := by
  simp only [cross, Finset.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  have : conj (elt (0 : Vec 5 ℤ) l) = 0 := by funext i; simp [conj, elt]
  rw [this]; simp [mul]
end Laws
open Laws

theorem lawNonces : LawNonces := by
  intro p F C C' o s₁ k _ ok ho t
  have ht (a) : t a = put' k C' a := pick_eq k a
  simp only [ht]
  let known (i : F.Index) := spread (C' := C') fun U => (k U).1.r i
  let n (w : Fresh F) (i : F.Index) : Nonce := if i.val < o.size then nonceFrom s₁ (known i) (w i) else ⟨⟨0, 0⟩, 0, 0⟩
  refine coupled_swap (swap C' k o) (swap_swap k o)
    (fun z => (patch C' (put' k C' z.1) fun i => if i.val < o.size then (n z.2 i).reply else 0, n z.2)) (fun g => ?_) fun z => ?_
  · simp only [mean_bind', mean_pure']
    refine mean_congr _ fun a _ => ?_
    rw [unif_pi]
    refine (mean_each_map _ _ _ (fun (i : F.Index) w => if i.val < o.size then nonceFrom s₁ (known i) w else ⟨⟨0, 0⟩, 0, 0⟩) (fun i g => ?_)
      fun v => g (patch C' (put' k C' a) fun i => if i.val < o.size then (v i).reply else 0, v)).symm
    split_ifs
    · exact mean_nonceFrom ok.circuits.2.1 ..
    · rw [mean_const, mean_pure']
  have X (i) : nonceX o (put' k C' (swap C' k o z).1) i = fun e => F.nonce.value ((z.2 i).1 e) := by
    funext e; rw [nonceX, swap_bits]
  have K (i c) : (∑ U, known i U) c = rest k C' (·.r i c) := by
    rw [show ∑ U, known i U = _ from sum_spread k ok (·.r i), rest, rest, Finset.sum_apply]
  have E (i : F.Index) (h : o.Has .nonces i) (c) : Over.shown o (put' k C' (swap C' k o z).1) s₁ (.cover i c) = (n z.2 i).reply c := by
    simp only [Over.shown, if_pos h, n, if_pos h.2, nonceFrom, X, tot_r, Pi.sub_apply, K]
    exact (congrArg _ (add_comm ..)).trans (sub_add_eq_sub_sub ..)
  have no (g) (hg : g ≠ Program.nonces) (i) : ¬ o.Has g i := fun h => hg (h.1.symm.trans ho)
  refine ⟨⟨put_known k _ _, funext fun y => ?_, fun a _ _ h => (no _ (by simp) a h).elim⟩, fun i h => ?_⟩
  · set a' := patch C' (put' k C' z.1) fun i => if i.val < o.size then (n z.2 i).reply else 0
    have sg (i e) : (tot o (put' k C' a')).sign i e = (tot o (put' k C' z.1)).sign i e := by rw [tot_sign, tot_sign, ← put_self k (C' := C') z.1]; rfl
    have rt (i e b) : (tot o (put' k C' a')).roots i e b = (tot o (put' k C' z.1)).roots i e b := by
      rw [tot_roots, tot_roots, ← put_self k (C' := C') z.1]; rfl
    have nb (i e) : nonceBits o (put' k C' a') i e = nonceBits o (put' k C' z.1) i e := by
      funext b; cases b with
      | none => exact congrArg (parity (n := 16)) (sg i e)
      | some b => rw [nonceBits, nonceBits, tot_bits, tot_bits, ← put_self k (C' := C') z.1]; rfl
    cases y with
    | square i e b => simp only [Over.shown, swap_roots, square_turn, rt]
    | sign i e => exact if_congr Iff.rfl ((congrArg Circuits.square (swap_sign k o z i e)).trans ((square_turn ..).trans (congrArg Circuits.square (sg i e).symm))) rfl
    | lifted i e b =>
      have two : ∀ x y z : Bit, y + (z + (x + y)) = x + z := by decide
      simp only [Over.shown, swap_roots, parity_turn, rt, nb, swap_bits]
      exact if_congr Iff.rfl (two ..) rfl
    | cover i c =>
      by_cases h : o.Has .nonces i
      · rw [E i h]
        simp only [Over.shown, if_pos h, cross_zero, tot_r, a', Over.patch, if_pos h.2, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
        rw [rest_put k z.1 (·.r i c)]; push_cast; ring
      · simp only [Over.shown, if_neg h]
    | root i b => simp only [Over.shown, if_neg (no .kits (by simp) i)]
    | difference i => simp only [Over.shown, if_neg (no .kits (by simp) i)]
    | _ => rfl
  · have e : (fun c => Over.shown o (put' k C' (swap C' k o z).1) s₁ (.cover i c)) = (n z.2 i).reply := funext (E i h)
    rw [nonceOf, e, X, put_self, spread_put k _ (·.r i)]
    simp only [n, if_pos h.2]; rfl

end MoulinCores.Run
