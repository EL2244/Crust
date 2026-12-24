import Graupel.Proof.IdealKeygen.Rows
import Graupel.Proof.Strong.Release.SignRows
import Graupel.Turns.Keys.Strong.Proof.LowCounts
open Common.Hop
/-! # After key generation, the strong forms: the three stages of a run against the ideal signer

These are the stages of the proof for the ideal key generation, with the record of points. The last step also counts the
outputs that up names as wins. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Uniform
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Common (Layer)
open Graupel.Tamper (Named Near any late mm mb bm)
open Graupel.IdealKeygen (Drawn Late Both Next waiting waiting' early drop serve_first early_via early_avg early_congr
  inside spread settled halves bare)
open Graupel.Release.Marks (Points noting noting_eq)
open WithTokens (low)
open scoped ENNReal
variable {D D₀ ρ τ β Z σ : Type} {V : Z → Type} (C : Caps) (E : Two.Sign.Engine) (up : Sign.Output → Prop)

abbrev Now := Table.State E × Points
abbrev Code (α : Type) := Prog Top (Top.Ans E) α
abbrev fresh (k : Holder × GeneratorSeed) : Now E := ((k, Tries.start, ()), .start)
abbrev signer := noting C (Sign.signing C E) (·.1.pk)
abbrev verdict (y : Sign.Output) (s : Now E) : Code E Bool := won up s.2 ((Sign.signing C E s.1.1).hash s.1.2.2) s.1.1.1.pk y
theorem noting_ora (r : (z : Top) → Prog Z V (z.Ans E)) (z) (s : Now E) : (signer C E (.ora z) s).via r = (·, s) <$> (call z).via r :=
  (Hop.via_map ..).trans ((congrArg _ ((Hop.via_map ..).trans (congrArg _ (Hop.via_map ..)))).trans ((mm ..).trans (mm ..)))
/-- The run from the choice on, where mv gives the holder and the seed at the change. -/
def middle (mv : D → Code E (Holder × GeneratorSeed)) : Late E D → Code E Bool := early (waiting E) fun d g => mv d >>= fun k =>
  (drop (fun _ => ()) (g ())).serve (signer C E) (fresh E k) >>= fun y => verdict C E up y.1 y.2
/-- The whole run, where law gives the reply to the choice. -/
def whole (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed)) : Both E D D₀ ρ → Code E Bool :=
  early (waiting' E) fun c f => law c >>= fun r => middle C E up (mv r.2) (drop (fun _ => none) (f (some r.1)))

section
variable (r : (z : Top) → Prog Z V (z.Ans E)) {l : Sign.Output → σ → Prog Z V Bool}
section
variable {h : (x : (Sign.Call Top Sign.Batch ⊕ D) ⊕ D₀) → σ → Prog Z V (Drawn (Named (Sign.Reply E) D) D₀ ρ x × σ)}
/-- A host after the choice, whose states before the change and after it are s₁ and s₂. -/
theorem run_chosen (mv : D → Code E (Holder × GeneratorSeed)) (s₁ : σ) (s₂ : Now E → σ)
    (pre : ∀ x, h (.inl (.inl x)) s₁ = (·, s₁) <$> (waiting E x).via r)
    (step : ∀ x s, h (.inl (.inl x)) (s₂ s) = (fun y => (y.1, s₂ y.2)) <$> (signer C E x s).via r)
    (change : ∀ d, h (.inl (.inr d)) s₁ = (fun k => ((), s₂ (fresh E k))) <$> (mv d).via r)
    (idle₁ : ∀ c, h (.inr c) s₁ = pure (none, s₁)) (idle₂ : ∀ c s, h (.inr c) (s₂ s) = pure (none, s₂ s))
    (idle₃ : ∀ d s, h (.inl (.inr d)) (s₂ s) = pure ((), s₂ s)) (last₁ : ∀ a, l a s₁ = pure false)
    (last₂ : ∀ a s, l a (s₂ s) = (verdict C E up a s).via r) (q : Both E D D₀ ρ) :
    (q.serve h s₁ >>= fun y => l y.1 y.2) = (middle C E up mv (drop (fun _ => none) q)).via r := by
  have third (q : Both E D D₀ ρ) (s) : (q.serve h (s₂ s) >>= fun y => l y.1 y.2) = ((drop (fun _ => ())
      (drop (fun _ => none) q)).serve (signer C E) s >>= fun y => verdict C E up y.1 y.2).via r := by
    induction q generalizing s with
    | ret a => exact last₂ ..
    | draw μ f ih => exact congrArg _ (funext fun b => ih b s)
    | ask y f ih =>
      refine (Law.bind_assoc ..).trans ?_
      rcases y with (x | d) | c
      · refine (congrArg (· >>= _) (step ..)).trans ((bm ..).trans ((bind_congr fun y => ih ..).trans ?_))
        exact (Hop.via_bind ..).symm.trans (congrArg _ (Law.bind_assoc ..).symm)
      · exact (congrArg (· >>= _) (idle₃ ..)).trans (ih ..)
      · exact (congrArg (· >>= _) (idle₂ ..)).trans (ih ..)
  induction q with
  | ret a => exact last₁ ..
  | draw μ f ih => exact congrArg _ (funext ih)
  | ask y f ih =>
    refine (Law.bind_assoc ..).trans ?_
    rcases y with (x | d) | c
    · exact (congrArg (· >>= _) (pre ..)).trans ((bm ..).trans ((bind_congr ih).trans (Hop.via_bind ..).symm))
    · exact (congrArg (· >>= _) (change ..)).trans ((bm ..).trans ((bind_congr fun k => third ..).trans (Hop.via_bind ..).symm))
    · exact (congrArg (· >>= _) (idle₁ ..)).trans (ih ..)
/-- A host whose states before the choice, before the change and after it are s₀, s₁ and s₂. -/
theorem run_whole (law : D₀ → Code E (ρ × τ)) (mv : τ → D → Code E (Holder × GeneratorSeed))
    (s₀ : σ) (s₁ : τ → σ) (s₂ : τ → Now E → σ) (pre₀ : ∀ x, h (.inl x) s₀ = (·, s₀) <$> (waiting' E x).via r)
    (pre₁ : ∀ t x, h (.inl (.inl x)) (s₁ t) = (·, s₁ t) <$> (waiting E x).via r)
    (step : ∀ t x s, h (.inl (.inl x)) (s₂ t s) = (fun y => (y.1, s₂ t y.2)) <$> (signer C E x s).via r)
    (choose : ∀ c, h (.inr c) s₀ = (fun y => (some y.1, s₁ y.2)) <$> (law c).via r)
    (change : ∀ t d, h (.inl (.inr d)) (s₁ t) = (fun k => ((), s₂ t (fresh E k))) <$> (mv t d).via r)
    (idle₁ : ∀ t c, h (.inr c) (s₁ t) = pure (none, s₁ t)) (idle₂ : ∀ t c s, h (.inr c) (s₂ t s) = pure (none, s₂ t s))
    (idle₃ : ∀ t d s, h (.inl (.inr d)) (s₂ t s) = pure ((), s₂ t s)) (last₀ : ∀ a, l a s₀ = pure false)
    (last₁ : ∀ t a, l a (s₁ t) = pure false) (last₂ : ∀ t a s, l a (s₂ t s) = (verdict C E up a s).via r) (p : Both E D D₀ ρ) :
    (p.serve h s₀ >>= fun y => l y.1 y.2) = (whole C E up law mv p).via r := by
  refine (serve_first pre₀ last₀ p).trans (Eq.trans (congrArg (early _ · p) (funext₂ fun c f => ?_)) (early_via ..).symm)
  exact (congrArg (· >>= _) (choose c)).trans ((bm ..).trans ((bind_congr fun y => run_chosen C E up r _ _ _ (pre₁ _) (step _) (change _)
    (idle₁ _) (idle₂ _) (idle₃ _) (last₁ _) (last₂ _) _).trans (Hop.via_bind ..).symm))
end
/-- A host that takes the change alone. -/
theorem run_middle {h : (x : Sign.Call Top Sign.Batch ⊕ D) → σ → Prog Z V (Named (Sign.Reply E) D x × σ)}
    (mv : D → Code E (Holder × GeneratorSeed)) (s₁ : σ) (s₂ : Now E → σ) (pre : ∀ x, h (.inl x) s₁ = (·, s₁) <$> (waiting E x).via r)
    (step : ∀ x s, h (.inl x) (s₂ s) = (fun y => (y.1, s₂ y.2)) <$> (signer C E x s).via r)
    (change : ∀ d, h (.inr d) s₁ = (fun k => ((), s₂ (fresh E k))) <$> (mv d).via r)
    (idle : ∀ d s, h (.inr d) (s₂ s) = pure ((), s₂ s)) (last₁ : ∀ a, l a s₁ = pure false)
    (last₂ : ∀ a s, l a (s₂ s) = (verdict C E up a s).via r) (q : Late E D) :
    (q.serve h s₁ >>= fun y => l y.1 y.2) = (middle C E up mv q).via r := by
  have := run_chosen C E up r (D₀ := Empty) (ρ := Unit) (h := fun | .inl x => h x | .inr e => e.elim) mv s₁ s₂ pre step change nofun nofun
    idle last₁ last₂ (q.via fun x => call (Sum.inl x))
  rw [Common.serve_via, drop, Table.via_via] at this
  refine Eq.trans (congrArg (Prog.serve · q s₁ >>= _) (funext₂ fun x s => (bind_pure (h x s)).symm)) (this.trans ?_)
  exact congrArg (fun p => (middle C E up mv p).via r) (Table.via_self q)
end
section
variable {I I' I₀ Q τ₀ : Type} {R : Q → Type} (M : Layer I (Sign.Reply E) Sign.Output I' R Bool)
  (r : (z : Top) → Prog (Q ⊕ M.Z) (Two R M.V) (z.Ans E)) (φ : Now E → M.σ)
  (step : ∀ x s, M.host x (φ s) = (fun y => (y.1, φ y.2)) <$> (signer C E x s).via r)
  (last : ∀ a s, M.last a (φ s) = (verdict C E up a s).via r) (mv : D → Holder × GeneratorSeed → Holder × GeneratorSeed)
  {move : D → M.σ → Prog (Q ⊕ M.Z) (Two R M.V) (Bool × M.σ)}  (moved : ∀ d k, move d (φ (fresh E k)) = pure (true, φ (fresh E (mv d k))))
include step last moved
/-- A layer that plays the ideal signer on the routes r, with the change. -/
theorem run_late (k) (q : Late E D) : let L := late M Sign.Call.isOra any false move
    (q.serve L.host (none, φ (fresh E k)) >>= fun y => L.last y.1 y.2) = (middle C E up (fun d => pure (mv d k)) q).via r := by
  refine run_middle C E up r _ _ (fun s => (some true, φ s)) (fun x => ?_) (fun x s => (congrArg _ (step ..)).trans (mm ..))
    (fun d => congrArg (_ <$> ·) (moved d k)) (fun _ _ => rfl) (fun _ => rfl) (fun a s => (id_map _).trans (last a s)) q
  rcases x with z | _ | _
  exacts [(congrArg _ ((step ..).trans ((congrArg _ (noting_ora ..)).trans (mm ..)))).trans (mm ..), rfl, rfl]
/-- The same, with the choice and the change. -/
theorem run_layer {first : I₀ → _} {choose} (law : D₀ → Code E (ρ × Holder × GeneratorSeed)) (t : τ₀) (k)
    (chosen : ∀ c, choose c t (none, φ (fresh E k)) = (fun y => (y.1, none, φ (fresh E y.2))) <$> (law c).via r) (p : Both E D D₀ ρ) :
    let L := IdealKeygen.drawn (late M Sign.Call.isOra any false move) (onBelow Sign.Call.isOra) any first choose
    (p.serve L.host (some t, none, φ (fresh E k)) >>= fun y => L.last y.1 y.2) = (whole C E up law (fun k d => pure (mv d k)) p).via r := by
  have ora (z s) : M.host (.ora z) (φ s) = (·, φ s) <$> (call z).via r :=
    (step ..).trans ((congrArg _ (noting_ora ..)).trans (mm ..))
  refine run_whole C E up r law _ _ (fun k => (none, none, φ (fresh E k))) (fun _ s => (none, some true, φ s)) (fun x => ?_)
    (fun k x => ?_) (fun _ x s => ?_) (fun c => ?_) (fun k d => ?_) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (id_map _).trans (last a s)) p
  · rcases x with (z | _ | _) | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl, rfl]
  · rcases x with z | _ | _
    exacts [(mm ..).trans ((congrArg _ (ora ..)).trans (mm ..)), rfl, rfl]
  · exact (mm ..).trans ((congrArg _ (step ..)).trans (mm ..))
  · exact (congrArg _ (chosen c)).trans (mm ..)
  · exact (mm ..).trans (congrArg _ (moved ..))
end
theorem via_ending {Q Q' Z β γ ρ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (r : (x : Q) → Prog Q' R' (R x))
    (c : Sign.Code R V β γ ρ σ) (n pk s y) : (won up n (c.hash s) pk y).via r = won up n ((Table.routed r c).hash s) pk y :=
  Low.via_won ..
theorem lowered (n) (hash : Bytes → Prog Z V Out) (pk y) :
    (if up y then pure true else lower (n.beaten hash pk y)) = lower (won up n hash pk y) := by
  unfold won; split_ifs <;> rfl
section
variable {Q : Type} {R : Q → Type} (P : Plant E)
theorem planted_step (x) (s : Now E) : noting C (planted C E (R := R)) (·.2.1.pk) x (((P, s.1.1), s.1.2), s.2) =
    (fun y => (y.1, ((P, y.2.1.1), y.2.1.2), y.2.2)) <$> (signer C E x s).via (inside E P) := by
  simp only [noting_eq, Hop.via_map, via_code, planted_eq, Functor.map_map]
theorem planted_last (a) (s : Now E) :
    won up s.2 ((planted C E (R := R) (P, s.1.1)).hash s.1.2.2) s.1.1.1.pk a = (verdict C E up a s).via (inside E P) := by
  simp only [via_ending, planted_eq]
theorem core_last (a) (s : Now E) : raise (right (V₀ := Fixed.Ans E) ((raised up (Graupel.Release.Marks.core C E)).last a s)) =
    (verdict C E up a s).via fun z => (route P z).via (swapped E) := by
  refine (congrArg (fun q => raise (right q)) (lowered up s.2 ((coring C E s.1.1).hash s.1.2.2) s.1.1.1.pk a)).trans
    ((raise_right _).trans ?_)
  rw [Hop.second, via_ending, via_ending, coring_eq, second_eq]; rfl
theorem core_under : (fun y t => raise ((raised up (Graupel.Release.Marks.core C E)).inner (Fixed.Ans E) y t)) =
    Hop.under _ (noting C (coring C E) (·.1.pk)) := by
  funext y t; rcases y with x | z
  exacts [raise_right _, rfl]
end

/-! ## Values -/
def after (T : Tab (Top.Ans E)) (q : Late E D) (m : Next D) : ℝ≥0∞ := lazy (Top.dist E) (middle C E up (fun d => sample (m d)) q) T true
/-- The chance of a win from the table T, where law gives the reply to the choice and the law at the change. -/
def value (T : Tab (Top.Ans E)) (p : Both E D D₀ ρ) (law : D₀ → PMF (ρ × Next D)) : ℝ≥0∞ :=
  lazy (Top.dist E) (whole C E up (fun c => sample (law c)) (fun m d => sample (m d)) p) T true
variable {C E up} {T : Tab (Top.Ans E)}
theorem after_avg (q : Late E D) (μ : PMF β) (m : β → Next D) :
    avg μ (fun b => after C E up T q (m b)) = after C E up T q fun d => μ.bind (m · d) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) q T
theorem value_avg (p : Both E D D₀ ρ) (μ : PMF β) (law : β → D₀ → PMF (ρ × Next D)) :
    avg μ (fun b => value C E up T p (law b)) = value C E up T p fun c => μ.bind (law · c) :=
  early_avg _ μ (fun _ _ _ => by simp only [Table.lazy_sample, avg_then]) p T
theorem value_congr (p : Both E D D₀ ρ) {law law' : D₀ → PMF (ρ × Next D)} (e : ∀ c T (q : ρ → Late E D),
    avg (law c) (fun r => after C E up T (q r.1) r.2) = avg (law' c) fun r => after C E up T (q r.1) r.2) :
    value C E up T p law = value C E up T p law' :=
  early_congr _ (fun c f T => (Table.lazy_sample ..).trans ((e c T fun r => drop (fun _ => none) (f (some r))).trans
    (Table.lazy_sample ..).symm)) p T
theorem middle_after (q : Late E D) {mv : D → Code E (Holder × GeneratorSeed)} (m : Next D)
    (e : ∀ d f T, lazy (Top.dist E) (mv d >>= f) T true = avg (m d) fun r => lazy (Top.dist E) (f r) T true) :
    lazy (Top.dist E) (middle C E up mv q) T true = after C E up T q m :=
  early_congr _ (fun _ _ _ => (e ..).trans (Table.lazy_sample ..).symm) q T
theorem whole_value (p : Both E D D₀ ρ) {law : D₀ → Code E (ρ × τ)} {mv : τ → D → Code E (Holder × GeneratorSeed)} (μ : D₀ → PMF (ρ × τ))
    (m : τ → Next D) (e : ∀ c f T, lazy (Top.dist E) (law c >>= f) T true = avg (μ c) fun r => lazy (Top.dist E) (f r) T true)
    (e' : ∀ t d f T, lazy (Top.dist E) (mv t d >>= f) T true = avg (m t d) fun r => lazy (Top.dist E) (f r) T true) :
    lazy (Top.dist E) (whole C E up law mv p) T true = value C E up T p fun c => (μ c).map fun r => (r.1, m r.2) := by
  refine early_congr _ (fun c f T => (e ..).trans (Eq.symm ((Table.lazy_sample ..).trans ((avg_map ..).trans ?_)))) p T
  exact congrArg _ (funext fun r => (middle_after _ _ (e' r.2)).symm)

/-! ## The game with the ideal signer -/
/-- The moves of the generator's seed and of Γ. -/
abbrev Moves := GeneratorSeed × Near
variable (up) in
theorem sign_value (o : Origin) (B) : Game.chance (sign o up) B = (spread fun rho seed A k =>
    avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => avg rowsSk.secret fun x => avg rowsOk.secret fun x' =>
      avg (rowsSk.body a x (engine.pay x k.s k.γ)) fun b => avg (rowsOk.body a' x' (engine.fed x k x')) fun b' =>
        value caps engine up (cells ⟨rho, seed, A, a, a'⟩) (B ⟨rho, k.T, seed, 0, 0⟩) fun c =>
          (low o c ⟨⟨⟨rho, k.T, seed, b, b'⟩, A, a, a'⟩, k, x, x'⟩).map fun κ => settled (halves κ) κ.k κ.k.γ (seedOf κ.x)).toReal := by
  have run (κ : Up.Keys engine) := run_layer caps engine up (I₀ := Unit) (raised up (Graupel.Release.Marks.sign caps engine))
    (fun z => call (Sum.inr z)) id (fun _ _ => (id_map _).symm) (fun a s => lowered up s.2 _ _ a) Tamper.shifted (move := fun d s => pure (true, (Tamper.shifted d s.1.1, s.1.2), s.2))
    (fun _ _ => rfl) (first := fun _ => pure (bare κ.table.toPublic, κ, none, fresh engine (κ.k, seedOf κ.x)))
    (fun c : o.Choice => (fun κ => (halves κ, κ.k, seedOf κ.x)) <$> sample (low o c κ)) κ (κ.k, seedOf κ.x)
    (choose := fun c κ s => (fun κ => (halves κ, s.1, ((κ.k, seedOf κ.x), s.2.1.2), s.2.2)) <$> sample (low o c κ)) (fun _ => rfl)
    (B (bare κ.table.toPublic))
  have one (κ : Up.Keys engine) (p T) : lazy _ (whole caps engine up (fun c : o.Choice => (fun κ => (halves κ, κ.k, seedOf κ.x)) <$>
      sample (low o c κ)) (fun k d => pure (Tamper.shifted d k)) p) T true =
      value caps engine up T p fun c => (low o c κ).map fun κ => settled (halves κ) κ.k κ.k.γ (seedOf κ.x) :=
    (whole_value p (fun c : o.Choice => (low o c κ).map fun κ => (halves κ, κ.k, seedOf κ.x)) (fun t d => .pure (Tamper.shifted d t))
      (fun c f T => by rw [bm, Table.lazy_sample, avg_map]; rfl) IdealKeygen.moved_now).trans (congrArg _ (funext fun c => PMF.map_comp ..))
  refine congrArg ENNReal.toReal ((congrArg (· true) (fixed_aside ..)).trans ?_)
  refine (congrArg (fun p => lazy _ (raise p) _ true) ((bm ..).trans ((bm ..).trans ((bm ..).trans
    ((bind_congr run).trans (Hop.via_bind ..).symm))))).trans ((congrArg (lazy _ · _ true) (raise_lower _)).trans ?_)
  refine (IdealKeygen.lazy_start ..).trans ?_
  simp only [one]; rfl
end Graupel.Turns.Keys.Strong.Uniform
