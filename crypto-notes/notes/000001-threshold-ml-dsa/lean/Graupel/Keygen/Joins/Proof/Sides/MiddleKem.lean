import Graupel.Keygen.Joins.Proof.Sides.Plan
import Graupel.Proof.Resharing.KeyHybrid
open Common Common.Hop Graupel.Proof
/-! # Resharing beside a second PRF: the stores over the problem on ML-KEM -/
noncomputable section
namespace Graupel.Reshare.Joins.Sides
open Classical Function Common Graupel.Proof.Hops.Tool _root_.Graupel.Reshare.Keys
open Common (Tab avg avg_pure Game Layer Closed Nothing)
open Common.Hop (play)
open Graupel.Proof.Text (fixed_sample serve_then serve_const serve_along map_twice map_then then_assoc)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Z W σ : Type} {V : W → Type} {γ : Key → kem.CT → Z → Key}
  (F : Prims E L (kem.showing γ).CT) (C : Finset (Seat L))

/-- The stores h, with the answers side to the calls for γ. -/
def ext (h : (x : StoreCall L kem.CT) → σ → Prog W V (x.Ans × σ)) (side : Side L kem Z → σ → Prog W V Key) :
    (y : StoreCall L kem.CT ⊕ Side L kem Z) → σ → Prog W V (Calls y × σ)
  | .inl x, s => h x s | .inr y, s => (·, s) <$> side y s
abbrev bared (k : Lasts L (kem.showing γ)) : Lasts L (kem.showing γ) := (bare k.1, k.2)
def lev (back : Bool) : ℕ := if back then 4 else 3
variable (back b : Bool) (k : Lasts L (kem.showing γ)) (use : Keys.Use L kem.CT V)
def plainAt (x : StoreCall L kem.CT) (s : Vault L kem.CT × Made L kem.CT) : Prog W V (x.Ans × Vault L kem.CT × Made L kem.CT) :=
  (fun y => (y.1, y.2, s.2)) <$> vault F C (lev back) false (kemMeans b k use s.2) x s.1
def hostAt : (x : StoreCall L kem.CT) → Vault L kem.CT × Made L kem.CT → Prog W V (x.Ans × Vault L kem.CT × Made L kem.CT)
  | (s, .send r me fresh j tid dest), t => if s ∉ C ∧ dest ∉ C then sample (unif Key) >>= fun u =>
      (if b then pure (kem.encaps (k.1 dest).1 u).2 else sample (unif Key)) >>= fun w => let c := (kem.encaps (k.1 dest).1 u).1
        pure (c, afterSend C t.1 s r j (c, if back then .inr (.capsule c) else .inl w, dest) (.capsule me fresh j tid), ((dest, c), w) :: t.2)
      else plainAt F C back b k use (s, .send r me fresh j tid dest) t
  | x, t => plainAt F C back b k use x t
def kemSide (y : Side L kem Z) (t : Vault L kem.CT × Made L kem.CT) : Prog W V Key := pure (γ (if y.1 ∈ C then kem.decaps (k.2 y.1).dk y.2.1
  else ((t.2.lookup (y.1, y.2.1)).filter fun _ => !b).getD (kem.decaps (k.2 y.1).dk y.2.1)) y.2.1 y.2.2)
/-- The run of the caller, with the test fin. -/
def kemRunAt (fin : Bool → Vault L kem.CT × Made L kem.CT → Bool) (B : Caller L γ) : Prog _ (PrfAsk.Ans (L := L) (CT := kem.CT)) Bool :=
  closed (rings L (kem.showing γ)) >>= fun k => ran (ext (hostAt F C back b (bared k) useL) (kemSide C b (bared k))) fin
    (B (issued C (bared k))) (Vault.start (kem := kem.showing γ) C (lev back) k.2, [])
def verdictAt (a : Bool) (v : Vault L kem.CT) : Bool := if back then !sound a v else fitting a v
def finK (a : Bool) (t : Vault L kem.CT × Made L kem.CT) : Bool := verdictAt back a t.1 && (b || decide (t.2.map (·.1.2)).Nodup)
def askSide (g : Seat L → Ring (kem.showing γ)) (y : Side L kem Z) (_ : Vault L kem.CT) :
    Prog _ (Two (KemCall.Ans (L := L) (CT := kem.CT)) (PrfAsk.Ans (L := L) (CT := kem.CT))) Key :=
  (γ · y.2.1 y.2.2) <$> if y.1 ∈ C then pure (kem.decaps (g y.1).dk y.2.1) else call (Sum.inl (KemCall.dec y.1 y.2.1))
theorem toKems_run (B : Caller L γ) (ek) : (toKems F C back).run B ek = aside lawL (closed (rings L (kem.showing γ)) >>= fun k =>
    let ek' : Seat L → (kem.showing γ).EK := fun s => (if s ∈ C then (k.1 s).1 else ek s, 0)
    ran (ext (vault F C (lev back) false (asking ek')) (askSide (kem := kem) C k.2)) (verdictAt back) (B (issued C (ek', k.2)))
      (Vault.start (kem := kem.showing γ) C (lev back) k.2)) := by
  have e : (toKems F C back).host = fun x (t : Lasts L (kem.showing γ) × Vault L kem.CT) => (fun r => (r.1, t.1, r.2)) <$>
      ext (vault F C (lev back) false (asking t.1.1)) (askSide (kem := kem) C t.1.2) x t.2 := by
    funext x t
    rcases x with x | ⟨d, c, z⟩
    · rfl
    · dsimp only [ext, askSide]
      rw [map_twice, map_twice]; rfl
  unfold Layer.run ran
  rw [e]
  unfold toKems
  dsimp only
  rw [map_then]
  congr 2; funext k
  exact (congrArg (· >>= _) (serve_const (fun k : Lasts L (kem.showing γ) =>
    ext (vault F C (lev back) false (asking k.1)) (askSide (kem := kem) C k.2)) ..)).trans (map_then ..)
theorem nest_kems {k₀ : Pairs L kem} {g : Seat L → Ring (kem.showing γ)} (e : ∀ d ∉ C, k₀ d.1 d.2 = ((k.1 d).1, (k.2 d).dk))
    (e' : ∀ d ∈ C, (g d).dk = (k.2 d).dk) (x v l) :
    Law.nest (ext (vault F C (lev back) false (asking k.1)) (askSide (kem := kem) C g)) (atop (kemBox (kem := kem) b)) x (v, k₀, l) =
      (fun r => (r.1, r.2.1, k₀, r.2.2)) <$> ext (hostAt F C back b k useL) (kemSide C b k) x (v, l) := by
  rcases x with ⟨s, x⟩ | ⟨d, c, z⟩
  swap
  · by_cases m : d ∈ C
    · simp only [Law.nest, ext, askSide, kemSide, if_pos m, e' d m]; rfl
    · have : kem.decaps (k.2 d).dk c = kem.decaps (k₀ d.1 d.2).2 c := by rw [e d m]
      simp only [Law.nest, ext, askSide, kemSide, if_neg m, this]; rfl
  have three : 3 ≤ lev back := by unfold lev; split <;> omega
  have fin (no : ∀ r me f j tid dest, x = .send r me f j tid dest → ¬ (3 ≤ lev back ∧ s ∉ C ∧ dest ∉ C)) :
      Law.nest (vault F C (lev back) false (asking k.1)) (atop (kemBox (kem := kem) b)) (s, x) (v, k₀, l) =
      (fun r => (r.1, r.2.1, k₀, r.2.2)) <$> plainAt F C back b k useL (s, x) (v, l) := by
    rw [Law.nest, vault_serve F C (level := lev back) (m₀ := kemMeans b k useL l) (t := (k₀, l)) (H := atop (kemBox (kem := kem) b))
      (m := asking k.1) (fun _ _ _ => rfl) (fun d c y => ?_) rfl s x v no, plainAt, map_twice, map_twice]
    have : (kem.decaps (k.2 d).dk y) = kem.decaps (k₀ d.1 d.2).2 y := by rw [e d c]
    rw [kemMeans]; dsimp only; rw [this]; rfl
  show Law.nest (vault F C (lev back) false (asking k.1)) (atop (kemBox (kem := kem) b)) (s, x) (v, k₀, l) =
    _ <$> hostAt F C back b k useL (s, x) (v, l)
  cases x
  case send r me fresh j tid dest =>
    rw [hostAt]
    by_cases c : s ∉ C ∧ dest ∉ C
    · rw [if_pos c, Law.nest, vault_send, if_pos ⟨three, c⟩]
      rw [show kem.encaps (k.1 dest).1 = kem.encaps (k₀ dest.1 dest.2).1 by rw [e dest c.2]]
      cases back
      · simp only [show ¬ (4 ≤ lev false ∧ s ∉ C ∧ dest ∉ C) by simp [lev], if_false]
        cases b <;> rfl
      · simp only [if_pos (show 4 ≤ lev true ∧ s ∉ C ∧ dest ∉ C from ⟨le_rfl, c⟩)]
        cases b <;> rfl
    · rw [if_neg c]; exact fin fun _ _ _ _ _ _ u w => by cases u; exact c w.2
  all_goals exact fin nofun

/-! ## The keys with their tables -/
theorem avg_lift {α β Y : Type} {U : Y → Type} (g : (z : Y) → U z) {n : ℕ} {f : Fin n → Prog Y U α} {f' : Fin n → Prog Y U β} (m : β → α)
    (h : ∀ i φ, avg (fixed g (f i)) φ = avg (fixed g (f' i)) fun a => φ (m a)) :
    ∀ φ, avg (fixed g (each n f)) φ = avg (fixed g (each n f')) fun a => φ fun i => m (a i) := by
  induction n with
  | zero => exact fun φ => (avg_pure ..).trans ((congrArg φ (Subsingleton.elim ..)).trans (avg_pure _ fun a : Fin 0 → β => φ fun i => m (a i)).symm)
  | succ n ih =>
    intro φ
    simp only [each, fixed_bind, fixed_pure, Hyb.avg_bind', avg_pure]
    rw [h 0]
    refine congrArg _ (funext fun a => (ih (f := fun i => f i.succ) (f' := fun i => f' i.succ) (fun i => h i.succ) _).trans ?_)
    refine congrArg _ (funext fun u => congrArg φ (funext fun i => ?_))
    cases i using Fin.cases <;> rfl
theorem pairs_lift (φ : Pairs L kem → ℝ≥0∞) :
    avg (pairsLaw L kem) φ = avg (pairsLaw L (kem.showing γ)) fun k => φ fun p j => ((k p j).1.1, (k p j).2) :=
  avg_lift (U := Nothing) (fun _ => ()) (fun (a : Party → (kem.showing γ).EK × kem.DK) j => ((a j).1.1, (a j).2))
    (f := fun _ => each 128 fun _ => sample kem.keygen) (f' := fun _ => each 128 fun _ => sample (kem.showing γ).keygen)
    (fun _ => avg_lift _ (fun y : (kem.showing γ).EK × kem.DK => (y.1.1, y.2)) fun _ φ => by
      rw [fixed_sample, fixed_sample]; exact (avg_map kem.keygen (fun k => ((k.1, fun c => γ (kem.decaps k.2 c) c), k.2))
        fun a : (kem.showing γ).EK × kem.DK => φ (a.1.1, a.2)).symm) φ
theorem kems_at (B : Caller L γ) : (kems L kem b).chance ((toKems F C back).run B) =
    (wins lawL (kemRunAt F C back b (finK back b) B) fun _ => none).toReal := by
  rw [kems_def, chance_on, play, map_then, ← closed_self (each ..)]
  refine congrArg _ ((wins_first ..).trans ((pairs_lift (γ := γ) _).trans ?_))
  rw [kemRunAt, wins_first, avg_rings]
  refine Eq.trans ?_ (avg_each (m := fun p a b j => if (p, j) ∈ C then b j else a j) (fun _ => ()) (fun p =>
    avg_each (m := fun j a b => if (p, j) ∈ C then b else a) _ fun j φ => by
      split_ifs; exacts [avg_const .., congrArg _ (funext fun _ => avg_const ..)]) _)
  refine congrArg _ (funext fun k₀ => ?_)
  rw [toKems_run]
  refine (serve_aside lawL _ _ _ _ _ _ _).trans ?_
  rw [serve_then, closed, Text.serve_via, Text.serve_kept (r := (·.elim)) (·.elim), map_then, then_assoc,
    ← closed, wins_first, avg_rings]
  refine congrArg _ (funext fun k₁ => congrArg _ (funext fun hk => congrArg _ (funext fun K => congrArg (wins lawL · _) ?_)))
  generalize e : mkRings (fun p j => if (p, j) ∈ C then k₁ p j else k₀ p j) hk K = kk
  have e₁ : (fun s => ((if s ∈ C then ((mkRings k₁ hk K).1 s).1 else (k₀ s.1 s.2).1.1, 0) : (kem.showing γ).EK)) = bare kk.1 := by
    subst e; funext s; simp only [mkRings, bare]; split_ifs <;> rfl
  have e₂ : issued C (bare kk.1, (mkRings k₁ hk K).2) = issued C (bared kk) := by
    subst e; refine Prod.ext rfl (funext fun s => ite_congr rfl (fun c => ?_) fun _ => rfl)
    simp only [mkRings, show (s.1, s.2) ∈ C from c, if_true]
  have e₃ : Vault.start C (lev back) (mkRings k₁ hk K).2 = Vault.start C (lev back) kk.2 := by subst e; rfl
  have e₄ (d) (c : d ∉ C) : ((k₀ d.1 d.2).1.1, (k₀ d.1 d.2).2) = (((bared kk).1 d).1, ((bared kk).2 d).dk) := by
    subst e; simp only [mkRings, bare, show (d.1, d.2) ∉ C from c, if_false]
  have e₅ (d) (c : d ∈ C) : ((mkRings k₁ hk K).2 d).dk = ((bared kk).2 d).dk := by
    subst e; simp only [mkRings, show (d.1, d.2) ∈ C from c, if_true]
  dsimp only
  rw [e₁, e₂, e₃, ran, serve_then, then_assoc, ran]
  refine (map_then (fun r : (Bool × Vault L kem.CT) × Pairs L kem × Made L kem.CT => (r.1.1, r.1.2, r.2)) _ fun r =>
    pure (verdictAt back r.1 r.2.1 && (b || decide (r.2.2.2.map (·.1.2)).Nodup))).symm.trans ?_
  rw [← Law.serve_serve, serve_along (h := ext (hostAt F C back b (bared kk) useL) (kemSide C b (bared kk)))
    (fun s => (s.1, (fun p j => ((k₀ p j).1.1, (k₀ p j).2)), s.2))
    (fun x t => nest_kems F C back b (bared kk) e₄ e₅ x t.1 t.2) _ (_, []), map_then]
  rfl
end Graupel.Reshare.Joins.Sides
