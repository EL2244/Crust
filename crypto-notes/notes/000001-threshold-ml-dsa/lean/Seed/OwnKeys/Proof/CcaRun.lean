import Seed.OwnKeys.Proof.Bad
import Common.Laws
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

section General
variable {Q α σ : Type} {R : Q → Type}
/-- Some call along xs meets hit. -/
def Any (hit : List Q → Q → Prop) (xs : List Q) : Prop := ∃ u ys, u :: ys <:+ xs ∧ hit ys u
theorem any_cons {hit : List Q → Q → Prop} {u : Q} {xs : List Q} : Any hit (u :: xs) ↔ hit xs u ∨ Any hit xs := by
  constructor
  · rintro ⟨v, ys, h, hv⟩
    rcases List.suffix_cons_iff.1 h with e | h
    · cases e; exact .inl hv
    · exact .inr ⟨v, ys, h, hv⟩
  · rintro (h | ⟨v, ys, h, hv⟩)
    · exact ⟨u, xs, List.suffix_refl _, h⟩
    · exact ⟨v, ys, h.trans (List.suffix_cons _ _), hv⟩
theorem val_le_one (rep : List Q → (x : Q) → R x) (P : List Q → Prop) (p : Prog Q R α) (xs : List Q) :
    val rep (fun _ ys => if P ys then 1 else 0) p xs ≤ 1 :=
  (val_mono _ (g' := fun _ _ => 1) (fun a ys => by split_ifs <;> simp) _ _).trans_eq (val_const _ _ _ _)
theorem val_any (rep : List Q → (x : Q) → R x) (bad : List Q → Q → Prop) (p : Prog Q R α) (xs : List Q) (h : Any bad xs) :
    val rep (fun _ ys => if Any bad ys then 1 else 0) p xs = 1 := by
  induction p generalizing xs with
  | ret a => simp [Tree.val, h]
  | draw q k ih => simp only [Tree.val, ih _ xs h, mul_one, PMF.tsum_coe]
  | ask x k ih => exact ih _ _ (any_cons.2 (.inr h))
theorem val_stop (rep : List Q → (x : Q) → R x) (hit : List Q → Q → Prop) (stop : List Q → Prop)
    (h1 : ∀ ys u, hit ys u → ¬ stop ys) (h2 : ∀ ys u, stop ys → stop (u :: ys)) (p : Prog Q R α) (xs : List Q)
    (hs : stop xs) (h : ¬ Any hit xs) : val rep (fun _ ys => if Any hit ys then 1 else 0) p xs = 0 := by
  induction p generalizing xs with
  | ret a => simp [Tree.val, h]
  | draw q k ih => simp only [Tree.val, ih _ xs hs h, mul_zero, tsum_zero]
  | ask x k ih => exact ih _ _ (h2 _ _ hs) fun e => (any_cons.1 e).elim (fun e => h1 _ _ e hs) h
/-- Two games that answer alike until a stop or a bad call, for an event that comes before the stop and is bad. -/
theorem val_until (rep rep' : List Q → (x : Q) → R x) (hit bad : List Q → Q → Prop) (stop : List Q → Prop)
    (h1 : ∀ ys u, hit ys u → ¬ stop ys) (h2 : ∀ ys u, stop ys → stop (u :: ys)) (h3 : ∀ ys u, hit ys u → bad ys u)
    (h4 : ∀ ys u, ¬ stop (u :: ys) → ¬ bad ys u → rep ys u = rep' ys u) (p : Prog Q R α) (xs : List Q) :
    val rep (fun _ ys => if Any hit ys then 1 else 0) p xs ≤ val rep' (fun _ ys => if Any bad ys then 1 else 0) p xs := by
  have imp : ∀ ys, Any hit ys → Any bad ys := fun ys ⟨u, zs, h, e⟩ => ⟨u, zs, h, h3 _ _ e⟩
  induction p generalizing xs with
  | ret a =>
    simp only [Tree.val]
    split_ifs with a b
    · rfl
    · exact absurd (imp _ a) b
    · simp
    · rfl
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs
  | ask x k ih =>
    simp only [Tree.val]
    by_cases hb : Any bad (x :: xs)
    · rw [val_any rep' bad _ _ hb]; exact val_le_one _ _ _ _
    by_cases hs : stop (x :: xs)
    · rw [val_stop rep hit stop h1 h2 _ _ hs fun e => hb (imp _ e)]; simp
    rw [h4 xs x hs fun e => hb (any_cons.2 (.inl e))]
    exact ih _ _

theorem serve_val {C W : Type} (O : C → W) (h : (x : Q) → σ → Prog C (fun _ => W) (R x × σ)) (step : Q → σ → σ)
    (reply : σ → (x : Q) → R x) (init : σ) (f : σ → Bool)
    (hh : ∀ u s, lawWith (fun c (_ : Unit) => PMF.pure (O c, ())) (h u s) () = .pure ((reply s u, step u s), ()))
    (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun c (_ : Unit) => PMF.pure (O c, ())) ((p.serve h (xs.foldr step init)).bind fun out => .ret (f out.2)) ()).map
      fun r => (r.1 : Prop)) True =
      val (fun xs x => reply (xs.foldr step init) x) (fun _ ys => if f (ys.foldr step init) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [Prog.serve, Prog.bind, lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : f (xs.foldr step init) <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, Prog.bind, lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [Prog.serve, Tree.val]
    rw [Law.bind_assoc, lawWith_bind, hh, PMF.pure_bind]
    exact ih _ (x :: xs)
end General

/-- The keys, slots and decapsulation of the reduction for j. -/
def keyAt (y : Fresh N V W L Lb Sd C) (j : Fin N) (ek : EK) : Fin N → EK := Function.update (fun i => (k.keygen (y.seed i)).1) j ek
def ctAt (y : Fresh N V W L Lb Sd C) (j : Fin N) (ek : EK) (c : C × W) : Fin N → C × W :=
  Function.update (fun i => k.encaps (keyAt k y j ek i) (y.a.2 i)) j c
def decAt (y : Fresh N V W L Lb Sd C) (j : Fin N) (D : C → W) : Fin N → C → W :=
  Function.update (fun i => k.decaps (k.keygen (y.seed i)).2) j D
def simAt (y : Fresh N V W L Lb Sd C) (j : Fin N) (ek : EK) (c : C × W) (D : C → W) (xs : List (Call N V W L Lb EK C))
    (u : Call N V W L Lb EK C) : u.Reply Sd :=
  simulate x k y (keyAt k y j ek) (ctAt k y j ek c) (decAt k y j D) (st (u :: xs)) u
def hitAt (j : Fin N) (c : C × W) (xs : List (Call N V W L Lb EK C)) : Call N V W L Lb EK C → Prop
  | .wrap p => p.2 = (j, c) ∧ j ∉ (st xs).opened
  | _ => False

theorem simulate_dec (y : Fresh N V W L Lb Sd C) (ek ct) (dec dec' : Fin N → C → W) (s : State N W Lb EK) (l b S g d)
    (h : ∀ i z, b.1 i = some z → dec i z.1 = dec' i z.1) :
    simulate x k y ek ct dec s (.verdict l b S g d) = simulate x k y ek ct dec' s (.verdict l b S g d) := by
  have : ∀ tb, simKeys x k y ek ct dec s tb b S g = simKeys x k y ek ct dec' s tb b S g := fun tb => by
    funext i
    unfold simKeys
    refine if_congr Iff.rfl ?_ rfl
    cases e : b.1 i with
    | none => rfl
    | some z => exact congrArg some (h i z e)
  simp only [simulate_verdict, this]

def flagStep (j : Fin N) (c : C × W) : Call N V W L Lb EK C → State N W Lb EK × Bool → State N W Lb EK × Bool
  | .wrap p, s => (s.1, s.2 || decide (p.2 = (j, c) ∧ j ∉ s.1.opened))
  | u, s => (u.step s.1, s.2)
theorem flag_fst (j : Fin N) (c : C × W) (xs : List (Call N V W L Lb EK C)) :
    (xs.foldr (flagStep j c) ({}, false)).1 = st xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [st_cons, ← ih]; cases u <;> rfl
theorem flag_snd (j : Fin N) (c : C × W) (xs : List (Call N V W L Lb EK C)) :
    (xs.foldr (flagStep j c) ({}, false)).2 ↔ Any (hitAt j c) xs := by
  induction xs with
  | nil => simp [Any]
  | cons u xs ih =>
    rw [any_cons, ← ih, List.foldr_cons]
    cases u <;> simp only [flagStep, hitAt, false_or]
    rw [flag_fst]; simp [or_comm]

theorem toCca_val (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) (ek : EK) (c : C × W) (O : C → W) :
    ((lawWith (fun z (_ : Unit) => PMF.pure (O z, ())) (toCca x k 𝒜 j ek c) ()).map fun r => (r.1 : Prop)) True =
      (∑ y : Fresh N V W L Lb Sd C, val (simAt x k y j ek c fun z => if z = c.1 then c.2 else O z)
        (fun _ ys => if Any (hitAt j c) ys then 1 else 0) 𝒜 []) / Fintype.card (Fresh N V W L Lb Sd C) := by
  unfold toCca
  show ((PMF.bind _ _).map _) True = _
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  refine (serve_val O _ (flagStep j c) (fun s u => simulate x k y (keyAt k y j ek) (ctAt k y j ek c)
    (decAt k y j fun z => if z = c.1 then c.2 else O z) (u.step s.1) u) ({}, false) (·.2) (fun u s => ?_) 𝒜 []).trans ?_
  · cases u with
    | verdict l b S g d =>
      have key : ∀ κ, (∀ z, b.1 j = some z → κ = if z.1 = c.1 then c.2 else O z.1) →
          simulate x k y (keyAt k y j ek) (ctAt k y j ek c) (decAt k y j fun _ => κ) s.1 (.verdict l b S g d) =
          simulate x k y (keyAt k y j ek) (ctAt k y j ek c) (decAt k y j fun z => if z = c.1 then c.2 else O z) s.1
            (.verdict l b S g d) := fun κ hκ => simulate_dec x k _ _ _ _ _ _ _ _ _ _ _ fun i z hz => by
        by_cases e : i = j
        · subst e; simp only [decAt, Function.update_self]; exact hκ z hz
        · simp only [decAt, Function.update_of_ne e]
      simp only [lawWith_map]
      cases e : b.1 j with
      | none =>
        show (PMF.pure _).map _ = _
        rw [PMF.pure_map]
        exact congrArg (fun r => PMF.pure ((r, s), ())) (key 0 (by simp [e]))
      | some z =>
        by_cases e' : z.1 = c.1
        · simp only [e', if_true]
          show (PMF.pure _).map _ = _
          rw [PMF.pure_map]
          exact congrArg (fun r => PMF.pure ((r, s), ())) (key _ (by simp [e, e']))
        · simp only [e', if_false]
          show ((PMF.pure _).bind _).map _ = _
          rw [PMF.pure_bind]
          show (PMF.pure _).map _ = _
          rw [PMF.pure_map]
          exact congrArg (fun r => PMF.pure ((r, s), ())) (key _ (by simp [e, e']))
    | _ => rfl
  · simp only [flag_fst, flag_snd]
    rfl

abbrev Run (N : ℕ) (V W L Lb Sd C : Type) := (Sd × W × W) × Fresh N V W L Lb Sd C
/-- The challenge's pair, real or random. -/
def pairOf (real : Bool) (d : Sd × W × W) : C × W :=
  ((k.encaps (k.keygen d.1).1 d.2.1).1, if real then (k.encaps (k.keygen d.1).1 d.2.1).2 else d.2.2)
def runAt (j : Fin N) (real : Bool) : Rep (Run N V W L Lb Sd C) (Call N V W L Lb EK C) (Call.Reply Sd) := fun ω =>
  simAt x k ω.2 j (k.keygen ω.1.1).1 (pairOf k real ω.1) fun z =>
    if z = (pairOf k real ω.1).1 then (pairOf k real ω.1).2 else k.decaps (k.keygen ω.1.1).2 z
theorem cca_eq (𝒜 : Adversary N V W L Lb Sd EK C) (j : Fin N) (real : Bool) : k.cca (toCca x k 𝒜 j) real =
    (prob (runAt x k j real) 𝒜 fun _ ω xs => Any (hitAt j (pairOf k real ω.1)) xs).toReal := by
  unfold Kem.cca odds prob
  congr 1
  have hp : ∀ g : Run N V W L Lb Sd C → ℝ≥0∞, (∑ ω, g ω) / Fintype.card (Run N V W L Lb Sd C) =
      ∑ d : Sd × W × W, (Fintype.card (Sd × W × W) : ℝ≥0∞)⁻¹ *
        ((∑ y, g (d, y)) / Fintype.card (Fresh N V W L Lb Sd C)) := fun g => by
    rw [Fintype.sum_prod_type, Fintype.card_prod (Sd × W × W), Nat.cast_mul, div_eq_mul_inv,
      ENNReal.mul_inv (by simp) (by simp), Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv, mul_left_comm]
  rw [hp, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  refine (toCca_val x k 𝒜 j _ (pairOf k real d) _).trans ?_
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
  unfold runAt
  refine congrArg (fun D => Tree.val (simAt x k y j _ _ D) _ 𝒜 []) ?_
  funext z
  by_cases e : z = (pairOf k real d).1
  · simp only [if_pos e]
  · simp only [if_neg e]; exact if_neg e
end Seed.OwnKeys
