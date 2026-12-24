import Seed.OwnKeys.Proof.CcaReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

theorem judge_congr {H H' : Hashes N V W L Lb Sd C} {tb : Table N W EK} {l : Lb} {b : Sealed N V W L C}
    {κ κ' : Fin N → Option W} {d : Bool} {test test' : V → W → Prop}
    (h1 : ∀ i, (κ i).bind (shareFrom H l b i) = (κ' i).bind (shareFrom H' l b i))
    (h2 : ∀ i, (κ i).isSome = (κ' i).isSome) (h3 : H.mask = H'.mask)
    (h4 : test (found x H' tb l b κ') (b.2.1 - (H'.mask (l, found x H' tb l b κ')).1) ↔
      test' (found x H' tb l b κ') (b.2.1 - (H'.mask (l, found x H' tb l b κ')).1)) :
    judge x H tb l b κ d test = judge x H' tb l b κ' d test' := by
  unfold found at h4
  unfold judge
  simp only [h1, h2, h3, h4]

section Alt
variable (y : Fresh N V W L Lb Sd C) (j : Fin N) (ek : EK) (c : C) (D : C → W) (T : Lb × W × L → V × W)
  (s : State N W Lb EK)
/-- The planted hashes with nothing planted at j. -/
def base : Hashes N V W L Lb Sd C := {simH x k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s with
  wrap := fun p => if p.2.1 = j then y.H.wrap p else (simH x k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s).wrap p}
/-- What a reader finds under the challenge's key. -/
def special (hd : Lb × W × L) : V × W :=
  if simHead y s = some hd ∧ simSlot k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s j = some (c, 0) then
    ((y.eh j).1 - poly ((s.table.map (·.2)).getD 0) 0 y.a.1 (x j), (y.eh j).2) else T hd
def altH (S : Finset (Fin N)) : Hashes N V W L Lb Sd C := {base x k y j ek c s with
  wrap := fun p => if p.2.1 = j ∧ j ∈ S ∧ s.Owns j ∧ p.2.2.1 = c then special x k y j ek c T s p.1
    else (base x k y j ek c s).wrap p}
def altKeys (tb : Table N W EK) (b : Sealed N V W L C) (S : Finset (Fin N)) (g : Fin N → Option W) (i : Fin N) : Option W :=
  if i ∈ S ∧ s.Owns i then (b.1 i).map fun z => decAt k y j D i z.1 else keyFrom k (base x k y j ek c s) tb b g i
/-- A game that does not hold the challenge's key. -/
def alt : (u : Call N V W L Lb EK C) → u.Reply Sd
  | .verdict l b S g d => if simSealed k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s = some (l, b) then none else
      (simView y (keyAt k y j ek) s).map fun tb =>
        judge x (altH x k y j ek c T s S) tb l b (altKeys x k y j ek c D s tb b S g) d
          fun σ M => simHead y s ≠ some (l, b.2) ∧ sealWith x k (base x k y j ek c s) tb l σ M = b
  | .wrap p => (base x k y j ek c s).wrap p
  | u => simulate x k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) (decAt k y j D) s u
/-- The keys at which a call reads wrap for j. -/
def meets : Call N V W L Lb EK C → Finset W
  | .wrap p => {p.2.2.2}
  | .verdict l b S g _ => ((simView y (keyAt k y j ek) s).map fun tb =>
      let σ := found x (altH x k y j ek c T s S) tb l b (altKeys x k y j ek c D s tb b S g)
      (keyFrom k (base x k y j ek c s) tb b g j).toFinset ∪ ((tb.entry j).map fun e =>
        (k.encaps e.1 ((y.H.expand σ).2 j)).2).toFinset).getD ∅
  | _ => ∅
theorem card_meets (u : Call N V W L Lb EK C) : #(meets x k y j ek c D T s u) ≤ (counted u).toNat * 2 := by
  cases u <;> simp only [meets, card_empty, card_singleton, Nat.zero_le] 
  · cases simView y (keyAt k y j ek) s with
    | none => simp
    | some tb =>
      refine (card_union_le _ _).trans (add_le_add (b := 1) (d := 1) ?_ ?_)
      · cases keyFrom k (base x k y j ek c s) tb _ _ j <;> simp
      · cases tb.entry j <;> simp
  · simp

variable (κ : W)
def swap : Fresh N V W L Lb Sd C :=
  {y with H := {y.H with wrap := fun p => if p.2 = (j, c, κ) then T p.1 else y.H.wrap p}}
theorem slot_ne {i : Fin N} (e : i ≠ j) : simSlot k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s i =
    simSlot k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s i := by
  simp only [simSlot, ctAt, Function.update_of_ne e]; rfl
variable {s j} (hs : Inv s) (hj : j ∉ s.opened)
include hs hj
theorem wrap_other (p : (Lb × W × L) × Fin N × C × W) (hp : p.2 ≠ (j, c, κ)) :
    (simH x k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s).wrap p = (base x k y j ek c s).wrap p := by
  by_cases e : p.2.1 = j
  · have : simSlot k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s p.2.1 ≠ some p.2.2 := by
      rw [e, slot_unopened k _ _ _ hs hj]
      intro h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
      simp only [ctAt, Function.update_self] at h
      exact hp (Prod.ext e h.symm)
    simp only [simH, base, this, and_false, if_false, if_pos e]
    exact if_neg hp
  · simp only [simH, base, if_neg e, slot_ne k y j ek c T s κ e]
    exact if_congr Iff.rfl rfl (if_neg hp)
theorem wrap_key (hd : Lb × W × L) :
    (simH x k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s).wrap (hd, j, c, κ) =
      special x k y j ek c T s hd := by
  simp only [simH, special]
  refine if_congr (and_congr_right fun _ => ?_) rfl (if_pos rfl)
  rw [slot_unopened k _ _ _ hs hj, slot_unopened k _ _ _ hs hj]
  show Option.map _ (Option.bind (simView y _ s) _) = _ ↔ _
  cases (simView y (keyAt k y j ek) s).bind fun tb => tb.entry j <;> simp [ctAt]
theorem sealed_swap : simSealed k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s =
    simSealed k y (keyAt k y j ek) (ctAt k y j ek (c, 0)) s := by
  unfold simSealed
  refine congrArg (Option.map · s.held) (funext fun h => ?_)
  refine congrArg (fun f => (h.1, f, y.wv)) (funext fun i => ?_)
  by_cases e : i = j
  · subst e
    rw [slot_unopened k _ _ _ hs hj, slot_unopened k _ _ _ hs hj]
    show Option.map _ (Option.map _ (Option.bind (simView y _ s) _)) = _
    cases (simView y (keyAt k y i ek) s).bind fun tb => tb.entry i <;> simp [ctAt, swap]
  · rw [slot_ne k y j ek c T s κ e]; rfl

theorem swap_alt (u : Call N V W L Lb EK C) (hu : κ ∉ meets x k y j ek c D T s u) :
    simulate x k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ))
      (decAt k y j fun z => if z = c then κ else D z) s u = alt x k y j ek c D T s u := by
  cases u with
  | wrap p => exact wrap_other x k y ek c T κ hs hj p fun e => hu (by simp [meets, e])
  | challenge l M₀ M₁ => exact congrArg (Option.map (·.2)) (sealed_swap k y ek c T κ hs hj)
  | verdict l b S g d =>
    rw [simulate_verdict, sealed_swap k y ek c T κ hs hj]
    refine if_congr Iff.rfl rfl ?_
    show Option.map _ (simView y _ s) = Option.map _ (simView y _ s)
    cases hv : simView y (keyAt k y j ek) s with
    | none => rfl
    | some tb =>
      simp only [meets, hv, Option.map_some, Option.getD_some, mem_union, not_or] at hu
      refine congrArg some (judge_congr x (fun i => ?_) (fun i => ?_) rfl (and_congr_right fun _ => ?_))
      · unfold simKeys altKeys
        show (if _ then _ else keyFrom k (base x k y j ek c s) tb b g i).bind _ = _
        by_cases e : i = j
        · subst e
          split_ifs with h
          · cases hb : b.1 i with
            | none => rfl
            | some z =>
              simp only [Option.map_some, Option.bind_some, shareFrom, hb, decAt, Function.update_self, altH]
              by_cases hz : z.1 = c
              · simp only [hz, h.1, h.2, if_true, and_self, wrap_key x k y ek c T κ hs hj]
              · simp only [hz, if_false, and_false]
                rw [wrap_other x k y ek c T κ hs hj _ (by simp [hz])]
          · cases hk : keyFrom k (base x k y i ek c s) tb b g i with
            | none => rfl
            | some z =>
              have hz : z ≠ κ := fun e => hu.1 (by simp [hk, e])
              simp only [Option.bind_some, shareFrom, altH]
              refine congrArg _ (funext fun w => ?_)
              rw [if_neg fun h' : True ∧ _ ∧ _ ∧ _ => h ⟨h'.2.1, h'.2.2.1⟩, wrap_other x k y ek c T κ hs hj _ (by simp [hz])]
        · have : shareFrom (simH x k (swap y j c T κ) (keyAt k y j ek) (ctAt k y j ek (c, κ)) s) l b i =
              shareFrom (altH x k y j ek c T s S) l b i := by
            funext z
            simp only [shareFrom, altH, e, false_and, if_false]
            refine congrArg _ (funext fun w => ?_)
            rw [wrap_other x k y ek c T κ hs hj _ (by simp [e])]
          rw [this]
          simp only [decAt, Function.update_of_ne e]
      · unfold simKeys altKeys
        show (if _ then _ else keyFrom k (base x k y j ek c s) tb b g i).isSome = _
        split_ifs <;> simp
      · refine Eq.congr_left ?_
        unfold sealWith
        refine Prod.ext (funext fun i => ?_) rfl
        cases he : tb.entry i with
        | none => simp only [he, Option.map_none]
        | some e =>
          simp only [he, Option.map_some]
          rw [wrap_other x k y ek c T κ hs hj _ fun h => ?_]
          · rfl
          · obtain ⟨rfl, h⟩ := Prod.mk.inj h
            refine hu.2 ?_
            simp only [he, Option.map_some, Option.toFinset_some, mem_singleton]
            exact (congrArg Prod.snd h).symm
  | _ => rfl
end Alt

abbrev Wide (N : ℕ) (V W L Lb Sd C : Type) := Run N V W L Lb Sd C × (Lb × W × L → V × W)
def turn (j : Fin N) (ω : Wide N V W L Lb Sd C) : Wide N V W L Lb Sd C :=
  ((ω.1.1, swap ω.1.2 j (pairOf k false ω.1.1).1 ω.2 ω.1.1.2.2), fun hd => ω.1.2.H.wrap (hd, j, pairOf k false ω.1.1))
theorem turn_turn (j : Fin N) : Function.Involutive (turn (V := V) (L := L) (Lb := Lb) k j) := by
  rintro ⟨⟨d, r, ⟨h1, h2, h3, h4, h5⟩, a, b, c, e, f⟩, T⟩
  simp only [turn, swap, pairOf, Bool.false_eq_true, if_false, if_true]
  congr
  funext p
  split_ifs with h
  · rw [← h]
  · rfl
def altRep (j : Fin N) : Rep (Wide N V W L Lb Sd C) (Call N V W L Lb EK C) (Call.Reply Sd) := fun ω xs u =>
  alt x k ω.1.2 j (k.keygen ω.1.1.1).1 (pairOf k false ω.1.1).1 (k.decaps (k.keygen ω.1.1.1).2) ω.2 (st (u :: xs)) u
def meetsAt (j : Fin N) (ω : Wide N V W L Lb Sd C) (xs : List (Call N V W L Lb EK C)) (u : Call N V W L Lb EK C) : Finset W :=
  meets x k ω.1.2 j (k.keygen ω.1.1.1).1 (pairOf k false ω.1.1).1 (k.decaps (k.keygen ω.1.1.1).2) ω.2 (st (u :: xs)) u

theorem cca_false_le' (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) (q : ℕ) (hq : 𝒜.Calls counted q) :
    k.cca (toCca x k 𝒜 j) false ≤ 2 * q / Fintype.card W := by
  rw [cca_eq, ← prob_comp (turn_turn k j).toPerm]
  have h1 : prob (fun z => runAt x k j false ((turn_turn k j).toPerm _ z).1) 𝒜
      (fun _ z xs => Any (hitAt j (pairOf k false ((turn_turn k j).toPerm _ z).1.1)) xs) ≤
      prob (altRep x k j) 𝒜 fun _ ω xs => Any (fun ys u => ω.1.1.2.2 ∈ meetsAt x k j ω ys u) xs := by
    refine ENNReal.div_le_div_right (sum_le_sum fun ω _ => ?_) _
    refine val_until _ _ _ _ (fun xs => j ∈ (st xs).opened) (fun ys u h => ?_) (fun ys u h => opened_mono u _ h)
      (fun ys u h => ?_) (fun ys u hs hb => ?_) _ _
    · cases u <;> first | exact h.2 | exact h.elim
    · cases u with
      | wrap p => exact mem_singleton.2 (congrArg (·.2.2) h.1).symm
      | _ => exact h.elim
    · exact swap_alt x k _ _ _ _ _ _ (inv_st _) hs u hb
  have h2 := hits_le (altRep x k j) (fun ω ys u => ω.1.1.2.2 ∈ meetsAt x k j ω ys u) (fun _ _ => False) (fun _ => 0)
    counted (2 / Fintype.card W) (fun xs u A hA => ?_) (fun xs A _ => by simp) 𝒜 q hq
  · simp only [false_or, zero_add] at h2
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))) (h1.trans h2)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_div]
    simp; ring
  · have h := card_meets_le (fun ω : Wide N V W L Lb Sd C => ω.1.1.2.2) (fun ω w => (((ω.1.1.1, ω.1.1.2.1, w), ω.1.2), ω.2))
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) A (fun ω hω w => hA ω hω _ fun _ _ _ => rfl)
      (fun ω => meetsAt x k j ω xs u) (fun _ _ _ => rfl) _ fun ω _ => card_meets x k _ _ _ _ _ _ _ u
    simp only [zero_mul, add_zero, zero_add]
    have h' := card_le_of_mul (by simp) (by simp) h
    rw [Nat.cast_mul, mul_div_assoc] at h'
    convert h' using 3 <;> first | simp | congr!
end Seed.OwnKeys
