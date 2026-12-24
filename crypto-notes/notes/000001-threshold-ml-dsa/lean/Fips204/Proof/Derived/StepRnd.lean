import Fips204.Proof.Derived.StepKey
/-! # Second step: each rho'' is new unless rnd repeats -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function Classical
open scoped ENNReal
variable {N : ℕ}

abbrev Opens : Bytes ⊕ Name → Type := Two (fun _ => Long) fun _ => Name
variable (N) in
def opsU (o : Long) : Ops (Bytes ⊕ Name) Opens N Name where
  ask y := call (R := Opens) (.inl y)
  look y := call (R := Opens) (.inl y)
  start := pure (bytesAt 0 32 o, bytesAt 32 64 o)
  opn _ mu := call (R := Opens) (.inr mu)
  cell n i := call (R := Opens) (.inl (cellPoint n i))
def openKeyed : (x : Bytes ⊕ Name) → Both (Opens x)
  | .inl y => call (Sum.inl y)
  | .inr mu => sample (unif Seed32) >>= fun rnd => bytesAt 0 64 <$> call (Sum.inr (List.ofFn rnd ++ List.ofFn mu))
def openNew : (x : Bytes ⊕ Name) → Prog Bytes (fun _ => Long) (Opens x)
  | .inl y => call y
  | .inr _ => sample (unif Name)
variable (N) in
/-- The routines when each rho'' is a new draw. -/
def opsNew (o : Long) : Ops Bytes (fun _ => Long) N Name where
  ask := call
  look := call
  start := pure (bytesAt 0 32 o, bytesAt 32 64 o)
  opn _ _ := sample (unif Name)
  cell n i := call (cellPoint n i)

theorem odd_via {Q Z : Type} {A : Q → Type} {V : Z → Type} (φ : Bool → Bool) (ν : (z : Z) → PMF (V z))
    (h : (x : Q) → Prog Z V (A x)) (p : Prog Q A Bool) : odd φ ν (p.via h) =
      mean (lawWith (fun x T => lawWith (ro ν) (h x) T) p fun _ => none) fun r => ind (φ r.1 = true) := by
  rw [odd, lazy_eq_lawWith, mean_map]
  exact congrArg (mean · _) (lawWith_via (g := ro ν) h p _)
theorem put_self {Z Y : Type} {i : DecidableEq Z} (T : Z → Y) (z : Z) (v : Y) : @update Z (fun _ => Y) i T z v z = v :=
  update_self ..
theorem put_ne {Z Y : Type} {i : DecidableEq Z} (T : Z → Y) {y z : Z} (h : y ≠ z) (v : Y) :
    @update Z (fun _ => Y) i T z v y = T y := update_of_ne h ..
theorem mean_name (F : Name → ℝ≥0∞) : mean (unif Long) (fun o => F (bytesAt 0 64 o)) = mean (unif Name) F := by
  rw [mean_putAt (a := 0) (n := 64) (by decide)]
  simp only [bytesAt_putAt (a := 0) (n := 64) (by decide), mean_const]
/-- The public parts agree, and the private table has room for n more points. -/
def Room (N n : ℕ) (T : Tab fun _ : Bytes ⊕ Bytes => Long) (T' : Tab fun _ : Bytes => Long) : Prop :=
  (∀ y, T (.inl y) = T' y) ∧ Tab.size (V := fun _ : Bytes => Long) (fun x => T (.inr x)) + n ≤ N
theorem open_coupled (x : Bytes ⊕ Name) (T T') (n : ℕ) (hn : x.isRight.toNat ≤ n) (h : Room N n T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Room N (n - x.isRight.toNat) r.2 r'.2) (1 ^ x.isRight.toNat)
      (x.isRight.toNat * (N / 2 ^ 256)) (lawWith (ro fun _ => unif Long) (openKeyed x) T)
      (lawWith (ro fun _ => unif Long) (openNew x) T') := by
  cases x with
  | inl y =>
    refine Coupled.mono (k := 1) (ε := 0) ?_ (fun _ _ r => r) (by simp) (by simp)
    rw [openKeyed, openNew, lawWith_call, lawWith_call]
    cases e : T' y with
    | some v => rw [ro_some _ e, ro_some _ ((h.1 y).trans e)]; exact .pure ⟨rfl, h⟩
    | none =>
      rw [ro_none _ e, ro_none _ ((h.1 y).trans e)]
      refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro v _ rfl
      refine ⟨rfl, fun z => ?_, (congrArg (fun U => Tab.size U + (n : ℕ∞)) (funext fun z => ?_)).trans_le h.2⟩ <;>
        dsimp only
      · by_cases hz : z = y
        · subst hz; exact (put_self T _ _).trans (put_self T' _ _).symm
        · exact (put_ne T (fun e => hz (Sum.inl.inj e)) _).trans ((h.1 z).trans (put_ne T' hz _).symm)
      · exact put_ne T Sum.inr_ne_inl _
  | inr mu =>
    intro F F' h1 hF
    have hn : 1 ≤ n := hn
    simp only [openKeyed, openNew, mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample, lawWith_call]
    refine (mean_le_add_bad (g' := fun _ => mean (unif Name) fun k => F' (k, T'))
      (B := fun rnd : Seed32 => T (.inr (List.ofFn rnd ++ List.ofFn mu)) ≠ none) _ (fun _ => mean_le_one _ fun _ => h1 _)
      fun rnd _ e => ?_).trans (add_le_add (by simp) ?_)
    · rw [ro_none _ (not_not.1 e), mean_map, ← mean_name]
      refine mean_mono _ fun v _ => hF _ _ ⟨rfl, fun y => by dsimp only; exact (put_ne T Sum.inl_ne_inr _).trans (h.1 y), ?_⟩
      have e1 : (fun x => update T (Sum.inr (List.ofFn rnd ++ List.ofFn mu)) (some v) (Sum.inr x)) =
          update (fun x => T (.inr x)) (List.ofFn rnd ++ List.ofFn mu) (some v) := funext fun x => by
        by_cases hx : x = List.ofFn rnd ++ List.ofFn mu
        · rw [hx, update_self, update_self]
        · rw [update_of_ne hx, update_of_ne fun e => hx (Sum.inr.inj e)]
      have e2 := Tab.size_update_le (V := fun _ : Bytes => Long) (fun x => T (.inr x)) (List.ofFn rnd ++ List.ofFn mu) v
      refine le_trans ?_ h.2
      calc _ ≤ Tab.size (V := fun _ : Bytes => Long) (fun x => T (.inr x)) + 1 + ((n - 1 : ℕ) : ℕ∞) := by
            refine add_le_add_left (le_trans (le_of_eq (congrArg _ ?_)) e2) _
            convert e1
        _ = _ := by rw [add_assoc, show (1 : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) = n by exact_mod_cast (by omega : 1 + (n - 1) = n)]
    · refine (mean_unif_set {rnd : Seed32 | T (.inr (List.ofFn rnd ++ List.ofFn mu)) ≠ none} N ?_).trans (le_of_eq ?_)
      · refine le_trans (Set.encard_le_encard_of_injOn (f := fun rnd : Seed32 => List.ofFn rnd ++ List.ofFn mu)
          (fun _ h => h) fun _ _ _ _ e => List.ofFn_injective (List.append_cancel_right e)) (le_self_add.trans h.2)
      · simp; norm_num

variable (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) (φ : Bool → Bool)
variable (N) in
/-- The game after the second step. -/
def oddNew : ℝ≥0∞ := mean (unif Long) fun o => odd φ (fun _ => unif Long) (playN strong full G b (opsNew N o) B)
theorem stepRnd : oddM N strong full G b B φ ≤ oddNew N strong full G b B φ + N * (N / 2 ^ 256) := by
  rw [oddM, oddNew, ← mean_add_const]
  refine mean_mono _ fun o _ => ?_
  have e1 : Stands openKeyed id (opsU N o) (opsM N (fun p => call (Sum.inl p)) o) :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .of_eq ((id_map _).trans (via_call ..)), fun _ _ => .refl _⟩
  have e2 : Stands openNew id (opsU N o) (opsNew N o) :=
    ⟨fun _ => .refl _, fun _ => .refl _, .refl _, fun _ _ => .refl _, fun _ _ => .refl _⟩
  have c : Costs Sum.isRight 0 1 (opsU N o) :=
    ⟨fun _ => .call_zero rfl _, fun _ _ => .call_zero rfl _, trivial, fun _ _ => .call_one _, fun _ _ => .call_zero rfl _⟩
  have hp := (c.play strong full G b (fun _ => .call_zero rfl _) B).mono (b := N) (by omega)
  rw [odd, odd, ← (e1.play strong full G b B).lazy_eq, ← (e2.play strong full G b B).lazy_eq, ← odd, ← odd, odd_via, odd_via]
  simpa using Coupled.run_mean (Inv := Room N) le_rfl open_coupled (Prog.Spent.of_calls hp)
    (s := fun _ => none) (t := fun _ => none) ⟨fun _ => rfl, by simp [Tab.size, Tab.dom]⟩
    (F := fun a => ind (φ a = true)) fun _ => ind_le_one _

end Fips204.Derived.Hops
