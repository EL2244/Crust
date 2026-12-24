import RerandomisableKeys.GaussianSigner
/-! The composed theorem: Rand as a capped loop on coins (shift_law), trials by the sweep, an adaptive viewer. True coins. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset Function
open scoped ENNReal
/-- the first try that passes, with its number -/
def first {Rr X : Type} (g : Rr → ℕ → Option X) : (m : ℕ) → ℕ → (Fin m → Rr) → Option X
  | 0, _, _ => none
  | m + 1, j, ω => (g (ω 0) j).or (first g m (j + 1) (Fin.tail ω))
theorem first_loop {Rr X Cl : Type} [Fintype Rr] [Nonempty Rr] [Fintype Cl] (g : Rr → ℕ → Option X) (vw : X → Cl × ℕ) (E : Rr → Cl → Prop)
    (h : ∀ r j, (∀ x, g r j = some x → (vw x).2 = j ∧ ∀ c, E r c ↔ c = (vw x).1) ∧ (g r j = none → ∀ c, ¬ E r c)) (φ m) :
    ∀ j, avg (fun ω => φ ((first g m j ω).map vw)) = loop (fun c => Pr (E · c)) φ m j := by
  induction m with
  | zero => exact fun j => avg_const (φ none)
  | succ m ih =>
    intro j
    have e : avg (fun ω : Fin (m + 1) → Rr => φ ((first g (m + 1) j ω).map vw)) = avg fun r => avg fun ω => φ (((g r j).or (first g m (j + 1) ω)).map vw) := by
      rw [← avg_prod fun p : Rr × (Fin m → Rr) => φ (((g p.1 j).or (first g m (j + 1) p.2)).map vw), avg, avg,
        ← (Fin.consEquiv fun _ => Rr).sum_comp, Fintype.card_congr (Fin.consEquiv fun _ => Rr)]; rfl
    rw [e, loop, ← ih, ← avg_const (Ω := Rr) 1]
    simp only [Pr, ← avg_sum, ← avg_sub, ← avg_mul, ← avg_add]
    refine congrArg avg (funext fun r => ?_)
    cases q : g r j with
    | none => simp [ind, (h r j).2 q]
    | some x => simp [ind, ((h r j).1 x q).2, ← ((h r j).1 x q).1, avg_const]
variable {F σ ι κ : Type} [Field F] [Fintype F] [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq σ] [DecidableEq ι] [DecidableEq κ]
  {Rr Ee Cl Ky Kc Rq Y I : Type} [Fintype Rr] [Fintype Ee] [Fintype Cl] [Fintype Ky] [Fintype Kc] [Nonempty Rr] [Nonempty Ee] [Nonempty Cl] [Nonempty Kc]
  [AddCommGroup Y] (ρ : Rr → ι → σ → F) (ε : Ee → κ × σ → F) (del : Cl → κ × σ → F) (ok : Rr → Ee → Prop)
  (ω : (κ × σ → ι → F) × (κ × σ → F)) (s : Ky → (ι → σ → F) × (κ × σ → F))
/-- key, r, cell t1 and try number of a try that passes -/
def Try := {x : Ky × Rr × Cl × ℕ // ∃ e, ok x.2.1 e ∧ mv ω.1 (ρ x.2.1 + (s x.1).1) + (s x.1).2 + ω.2 = del x.2.2.1 + ε e}
noncomputable def rand (i : Ky) (r : Rr) (j : ℕ) : Option (Try ρ ε del ok ω s) :=
  if h : ∃ c e, ok r e ∧ mv ω.1 (ρ r + (s i).1) + (s i).2 + ω.2 = del c + ε e then some ⟨(i, r, h.choose, j), h.choose_spec⟩ else none
/-- the viewer's chance to output 1 in world b; c t1 m = the challenge H(mu, Hi F(y)), any function of (t1, request, y) -/
noncomputable def world {P : Rq → Pub Y I} (w : Try ρ ε del ok ω s → ∀ m, Wit (P m)) (c : Cl → Rq → Y → I → Bool) (cap : ℕ)
    (A : Vw Ky (Option (Cl × ℕ)) Rq Y) (b : Bool) : ℝ≥0∞ :=
  A.val (fun i j => law fun t => some (first (rand ρ ε del ok ω s (if b then j else i)) cap 0 t)) (Option.map (·.1.2.2))
    (fun x m z => x.elim 0 fun x => (w x m).pass (c x.1.2.2.1 m) fun u => if u = z then 1 else 0) none []
theorem unlink (inj : Injective fun x : Cl × Ee => del x.1 + ε x.2) (fam) (hf : ∀ r r', (zs (ρ r - ρ r')).Nonempty → zs (ρ r - ρ r') ∈ fam)
    (cc : Finset σ → ℝ) (hc : ∀ S ∈ fam, 0 ≤ cc S ∧ ∀ r r', cov ε S (fun e => ind (ok r e)) (fun e => ind (ok r' e)) ≤ cc S)
    (s : Kc → Ky → _) {p f X : ℝ} (hp : p = Pr fun t : Rr × Ee => ok t.1 t.2) (p0 : 0 < p) (f0 : 0 < f) (X0 : 0 < X)
    (hX : Fintype.card Ky * XX ρ fam cc ≤ X) : ∃ Δ : _ → Kc → ℝ, (∀ ω k, 0 ≤ Δ ω k) ∧ Pr (fun ω => √(X / f) / p < avg (Δ ω)) ≤ f ∧
      ∀ ω k (P : Rq → Pub Y I) w c cap A (q n : ℕ) d, (∀ m, (P m).d ≤ d) → (∀ x m, Wit.Inv (w x m) (c x.1.2.2.1 m) (P m).l) → A.Le q n →
        world ρ ε del ok ω (s k) (P := P) w c cap A false ≤ world ρ ε del ok ω (s k) w c cap A true + (q * (2 * .ofReal (Δ ω k)) + n * d) := by
  obtain ⟨Δ, z, a, b⟩ := shift_law ρ ε del ok inj fam hf cc hc s hp p0 f0 X0 hX
  refine ⟨Δ, z, a, fun ω k P w c cap A q n d hd inv l => ?_⟩
  have v := views (fun i t => first (rand ρ ε del ok ω (s k) i) cap 0 t) (Option.map (·.1.2.2)) _ fun i φ h => by
    rw [first_loop _ _ (fun r c => ∃ e, ok r e ∧ mv ω.1 (ρ r + (s k i).1) + (s k i).2 + ω.2 = del c + ε e) fun r j => ?_]
    · exact b ω k i φ cap h
    unfold rand; split
    · next e =>
      refine ⟨fun x z => ?_, nofun⟩
      cases z; obtain ⟨e', u⟩ := e.choose_spec
      exact ⟨rfl, fun c => ⟨fun ⟨e'', t⟩ => congrArg Prod.fst (@inj (c, e'') (_, e') (t.2.symm.trans u.2)), fun z => z ▸ ⟨e', u⟩⟩⟩
    · next e => exact ⟨nofun, fun _ c z => e ⟨c, z⟩⟩
  refine view_bound (fun x m => ?_) _ (fun i => (v i).1) _ (fun i => (v i).2) (fun x x' m φ e h => ?_) A l
  · cases x with
    | none => simp
    | some x => exact (trial_near _ _ (inv x m) (inv x m) (φ := fun _ => 1) fun _ => le_rfl).1
  · rcases x with _ | x <;> rcases x' with _ | x' <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at e
    · exact le_self_add
    · simp only [Option.elim, e]; exact (trial_near _ _ (e ▸ inv x m) (inv x' m) h).2.trans (add_le_add_right (hd m) _)
end EitherOrderSigning.ManyMessageSet
#print axioms EitherOrderSigning.ManyMessageSet.unlink
