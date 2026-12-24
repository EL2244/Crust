import Aggregate.Circuit.Statement.Fidelity.Walk

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

theorem spots_length (l : List ℕ) (j sq : ℕ) : (spots j sq l).length = l.sum := by
  induction l generalizing j sq with
  | nil => rfl
  | cons n l ih =>
    simp only [spots]
    split_ifs <;> simp [ih]

theorem spots_ge (l : List ℕ) (j sq : ℕ) (hsq : sq ≤ 7) (hl : ∀ n ∈ l, n ≤ 7) :
    ∀ p ∈ spots j sq l, 7 * j + sq ≤ p := by
  induction l generalizing j sq with
  | nil => intro p hp; cases hp
  | cons n l ih =>
    intro p hp
    have hn := hl n (by simp)
    have hl' : ∀ x ∈ l, x ≤ 7 := fun x hx => hl x (by simp [hx])
    simp only [spots] at hp
    split_ifs at hp with h
    · rcases List.mem_append.1 hp with h1 | h1
      · have := List.mem_range'_1.1 h1; omega
      · have := ih (j + 1) n hn hl' p h1; omega
    · rcases List.mem_append.1 hp with h1 | h1
      · have := List.mem_range'_1.1 h1; omega
      · have := ih j (sq + n) (by omega) hl' p h1; omega

theorem spots_sorted (l : List ℕ) (j sq : ℕ) (hsq : sq ≤ 7) (hl : ∀ n ∈ l, n ≤ 7) :
    (spots j sq l).Pairwise (· < ·) := by
  induction l generalizing j sq with
  | nil => exact List.Pairwise.nil
  | cons n l ih =>
    have hn := hl n (by simp)
    have hl' : ∀ x ∈ l, x ≤ 7 := fun x hx => hl x (by simp [hx])
    simp only [spots]
    split_ifs with h
    · refine List.pairwise_append.2 ⟨List.pairwise_lt_range', ih _ _ hn hl', fun a ha b hb => ?_⟩
      have := List.mem_range'_1.1 ha
      have := spots_ge l (j + 1) n hn hl' b hb
      omega
    · refine List.pairwise_append.2
        ⟨List.pairwise_lt_range', ih _ _ (by omega) hl', fun a ha b hb => ?_⟩
      have := List.mem_range'_1.1 ha
      have := spots_ge l j (sq + n) (by omega) hl' b hb
      omega

theorem spots_nodup (l : List ℕ) (j sq : ℕ) (hsq : sq ≤ 7) (hl : ∀ n ∈ l, n ≤ 7) :
    (spots j sq l).Nodup := (spots_sorted l j sq hsq hl).imp Nat.ne_of_lt

section Read
variable {K Row S : Type} [Zero K]

theorem readQ_skip (p : Iop Row S) (ops : List Op) (ss : List (Step K)) (off : ℕ) :
    readQ p (.skip ops :: ss) off = readQ p ss (off + lens ops) := by
  induction p with
  | done o => rfl
  | read i t xs k ih => simp only [readQ, ih]
  | send M k _ =>
    simp only [readQ, lead]
    rcases lead ss with ⟨n, _ | ⟨a, rest⟩⟩
    · rfl
    · cases a <;> simp only [Nat.add_assoc]
  | commit i M k _ =>
    simp only [readQ, lead]
    rcases lead ss with ⟨n, _ | ⟨a, rest⟩⟩
    · rfl
    · cases a <;> simp only [Nat.add_assoc]
  | chal C μ k _ =>
    simp only [readQ, lead]
    rcases lead ss with ⟨n, _ | ⟨a, rest⟩⟩
    · rfl
    · cases a <;> rfl

theorem readQ_more (p : Iop Row S) (n : ℕ) (ss : List (Step K)) (off : ℕ) :
    readQ p (.more n :: ss) off = readQ p ss off := by
  induction p with
  | done o => rfl
  | read i t xs k ih => simp only [readQ, ih]
  | send M k _ => simp only [readQ, lead]
  | commit i M k _ => simp only [readQ, lead]
  | chal C μ k _ => simp only [readQ, lead]

theorem readQ_read (i t : ℕ) (xs : Fin t → ℕ) (k : (Fin t → Row) → Iop Row S) (ss : List (Step K))
    (off : ℕ) : readQ (.read i t xs k) ss off = .read i t xs fun rows => readQ (k rows) ss off := rfl

theorem readQ_msg {M : Type} (k : M → Iop Row S) (ops : List Op) (dec : List K → M)
    (ss : List (Step K)) (off : ℕ) : readQ (.send M k) (.msg ops dec :: ss) off =
      .send M (fun u => dec ((u.drop off).take (lens ops))) fun m =>
        readQ (k m) ss (off + lens ops) := by
  simp [readQ, lead]

theorem readQ_cap (i j n : ℕ) (k : Unit → Iop Row S) (ss : List (Step K)) (off : ℕ) :
    readQ (.commit i Unit k) (.cap j n :: ss) off =
      .commit i Unit (fun _ => ()) fun m => readQ (k m) ss (off + 7 * n) := by
  simp [readQ, lead]

theorem readQ_draw {C : Type} (μ : PMF C) (k : C → Iop Row S) (now later : List ℕ)
    (dec : List K → C) (ss : List (Step K)) (off : ℕ) :
    readQ (.chal C μ k) (.draw now later dec :: ss) off =
      .chal C μ (fun y => dec ((spots 0 0 (now ++ later)).map fun p =>
        if hp : p < 224 then y ⟨p, hp⟩ else 0)) fun c => readQ (k c) ss 0 := by
  simp [readQ, lead]

end Read

theorem uniform_of_card {A C : Type} [Fintype A] [Fintype C] [Nonempty A] [Nonempty C] (f : A → C)
    (k : ℕ) (h' : ∀ c, Nat.card {x // f x = c} = k) :
    (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype C := by
  have h : ∀ c, Fintype.card {x // f x = c} = k := fun c => by rw [← h' c, Nat.card_eq_fintype_card]
  have hX : Fintype.card A = Fintype.card C * k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [h, Finset.sum_const, Finset.card_univ]
  ext c
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun x => c = f x).card = k := by
    rw [← h c, Fintype.card_subtype]; congr 1; ext x; simp [eq_comm]
  rw [hc, hX]
  have hk : k ≠ 0 := by
    intro hk0
    have := Fintype.card_pos (α := A)
    rw [hX, hk0, mul_zero] at this
    exact lt_irrefl 0 this
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp [hk])),
    mul_comm ((Fintype.card C : ENNReal))⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [hk]) (by simp), one_mul]

theorem uniform_restrict {K : Type} [Fintype K] [Nonempty K] {w n : ℕ} (f : Fin w → Fin n)
    (hf : Function.Injective f) :
    (PMF.uniformOfFintype (Fin n → K)).map (fun y i => y (f i)) =
      PMF.uniformOfFintype (Fin w → K) := by
  refine uniform_of_card _ (Nat.card ({i // ¬ ∃ j, f j = i} → K)) fun v => Nat.card_congr
    ⟨fun y i => y.1 i.1, fun u => ⟨fun i => if h : ∃ j, f j = i then v h.choose else u ⟨i, h⟩, ?_⟩,
      fun y => Subtype.ext (funext fun i => ?_), fun u => funext fun i => dif_neg i.2⟩
  · funext j
    have h : ∃ j', f j' = f j := ⟨j, rfl⟩
    simp only [dif_pos h, hf h.choose_spec]
  · dsimp only
    split_ifs with h
    · have := congrFun y.2 h.choose
      simp only [h.choose_spec] at this
      exact this.symm
    · rfl

theorem law_spots {K C : Type} [Zero K] [Fintype K] [Nonempty K] (l : List ℕ) (dec : List K → C)
    (μ : PMF C) (h7 : ∀ n ∈ l, n ≤ 7) (hlt : ∀ p ∈ spots 0 0 l, p < 224) (hL : Law l.sum dec μ) :
    (PMF.uniformOfFintype (Fin 224 → K)).map (fun y => dec ((spots 0 0 l).map fun p =>
      if hp : p < 224 then y ⟨p, hp⟩ else 0)) = μ := by
  have hlen := spots_length l 0 0
  let f : Fin l.sum → Fin 224 := fun i =>
    ⟨(spots 0 0 l)[i.1]'(by rw [hlen]; exact i.2), hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := fun a b hab =>
    Fin.ext ((spots_nodup l 0 0 (by omega) h7).getElem_inj_iff.1 (congrArg Fin.val hab))
  rw [← hL, ← uniform_restrict f hf, PMF.map_comp]
  congr 1
  funext y
  refine congrArg dec (List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_)
  rw [List.getElem_map, List.getElem_ofFn, dif_pos (hlt _ (List.getElem_mem _))]

theorem walk_fair : FairStmt := by
  intro K Row S _ _ _ p ss off h
  induction h generalizing off with
  | refuse ss => exact fun _ => ⟨trivial, rfl⟩
  | ret s => exact fun _ => ⟨trivial, rfl⟩
  | skip ops _ ih => intro hs; rw [readQ_skip]; exact ih _ hs
  | more n _ ih => intro hs; rw [readQ_more, hs.1]; exact ih _ hs.2
  | msg ops dec _ ih =>
    intro hs; rw [readQ_msg]
    exact ⟨fun a => (ih a _ hs).1, congrArg _ (funext fun a => (ih a _ hs).2)⟩
  | cap n _ ih =>
    intro hs; rw [readQ_cap]
    exact ⟨fun _ => (ih _ hs).1, congrArg _ (funext fun _ => (ih _ hs).2)⟩
  | draw now later dec hL _ ih =>
    intro hs; rw [readQ_draw]
    obtain ⟨-, -, h7, hlt, hs⟩ := hs
    exact ⟨⟨law_spots _ dec _ (fun n hn => (h7 n hn).2) hlt hL, fun c => (ih c _ hs).1⟩,
      congrArg _ (funext fun c => (ih c _ hs).2)⟩
  | read _ ih =>
    intro hs; rw [readQ_read]
    exact ⟨fun r => (ih r _ hs).1, congrArg _ (funext fun r => (ih r _ hs).2)⟩

end Aggregate.Iop.Fidelity.Walk
