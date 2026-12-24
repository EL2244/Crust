import Quantum.Proof.ReprogramGlueHost
import Quantum.Proof.BaseServe
import Common.OracleGames.Proof.ReprogramLaw
import Common.Prog
import Common.Oracle
/-! # Reprogram as the case of ReprogramMany with one point a call -/
noncomputable section
namespace Quantum.Reset
open Classical Common Function
open scoped ENNReal
variable {Q Q₁ Q₂ Q₃ X D Y Z α β σ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {V : Z → Type}

/-- The program with each call x made as e x, and the answer read by r. -/
def tr (e : Q₁ → Q₂) (r : (x : Q₁) → R₂ (e x) → R₁ x) : Prog Q₁ R₁ α → Prog Q₂ R₂ α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => tr e r (k b)
  | .ask x k => .ask (e x) fun y => tr e r (k (r x y))
variable (e : Q₁ → Q₂) (r : (x : Q₁) → R₂ (e x) → R₁ x)
theorem tr_bind (p : Prog Q₁ R₁ α) (f : α → Prog Q₁ R₁ β) : tr e r (p.bind f) = (tr e r p).bind fun a => tr e r (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (e x)) (funext fun y => ih _)
theorem tr_map (g : α → β) (p : Prog Q₁ R₁ α) : tr e r (g <$> p) = g <$> tr e r p := tr_bind e r p _
theorem tr_serve (h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => tr e r (h x s)) s = tr e r (p.serve h s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih => exact (congrArg (tr e r (h x s)).bind (funext fun y : R x × σ => ih y.1 y.2)).trans (tr_bind e r _ _).symm
theorem tr_plain {o : Q₁ → Bool} {o' : Q₂ → Bool} (ho : ∀ x, o x → o' (e x)) {p : Prog Q₁ R₁ α} {k} (h : Law.Plain o p k) :
    Law.Plain o' (tr e r p) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x f ih => exact ⟨ho x h.1, h.2.1, fun y => ih _ (h.2.2 _)⟩
theorem tr_calls {o : Q₁ → Bool} {o' : Q₂ → Bool} (ho : ∀ x, o' (e x) = o x) {p : Prog Q₁ R₁ α} {n} (h : Law.Calls o p n) :
    Law.Calls o' (tr e r p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨ho x ▸ h.1, fun y => ho x ▸ ih _ (h.2 _)⟩
/-- The same change on calls of the game, beside side oracles. -/
def sideR : (x : Q₁ ⊕ Z) → Two R₂ V (Sum.map e id x) → Two R₁ V x | .inl x, y => r x y | .inr _, y => y
theorem tr_keeps (ν : (z : Z) → PMF (V z)) (p : Prog (Q₁ ⊕ Z) (Two R₁ V) α) (T) :
    (tr (Sum.map e id) (sideR e r) p).serve (keeps ν) T = tr e r (p.serve (keeps ν) T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask (e x)) (funext fun y => ih _ T)
    | inr z =>
      show (keeps ν (.inr z) T).bind _ = tr e r ((keeps ν (.inr z) T).bind _)
      cases h : T z with
      | some v => simp only [keeps, h]; exact ih v T
      | none => simp only [keeps, h]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _)
/-- The relay whose calls of the game are changed by e. -/
def into (W : Relay R R₁) : Relay R R₂ := { W with answer := fun x s => tr (Sum.map e id) (sideR e r) (W.answer x s) }
theorem into_run (W : Relay R R₁) (p : Prog Q R α) : (into e r W).run p = tr e r (W.run p) := by
  show Prod.fst <$> (Prod.fst <$> p.serve (fun x s => tr (Sum.map e id) (sideR e r) (W.answer x s)) W.start).serve
    (keeps W.ν) (fun _ : W.Z => none) = _
  rw [tr_serve, ← tr_map, tr_keeps, ← tr_map]; rfl
theorem into_marked (W : Relay R R₁) (o : Q → Bool) :
    (into e r W).marked o = into (R₂ := fun g : Q₂ × Bool => R₂ g.1) (Prod.map e id) (fun g => r g.1) (W.marked o) := by
  unfold Relay.marked into
  dsimp only
  congr 1
  funext x s
  generalize W.answer x s = p
  rw [tr_map]
  congr 1
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask y k ih => cases y <;> exact congrArg (Prog.ask _) (funext fun v => ih _)
theorem into_fits {W : Relay R R₁} {o : Q → Bool} {a c : Q₁ → Bool} {a' c' : Q₂ → Bool} (ha : ∀ x, a' (e x) = a x)
    (hc : ∀ x, c' (e x) = c x) {p : Prog Q R α} {k n} (h : W.Fits o a c p k n) : (into e r W).Fits o a' c' p k n := by
  refine ⟨fun x s hx => ?_, ?_⟩
  · obtain ⟨f, hf, eq⟩ := h.1 x s hx
    refine ⟨tr _ (sideR e r) f, tr_plain _ _ (fun y hy => ?_) hf, (congrArg (tr _ _) eq).trans (tr_map _ _ _ _)⟩
    cases y with
    | inl y => exact (ha y).trans hy
    | inr z => rfl
  · rw [into_marked, into_run]
    exact tr_calls _ _ (fun g : Q₁ × Bool => by show (c' (e g.1) && g.2) = (c g.1 && g.2); rw [hc]) h.2

/-! ## The case of Reprogram -/
def one (z : X × D) : List X × X × D := ([z.1], z)
def toFresh : Reprogram.Call X D → ReprogramMany.Call X (X × D) | .ask x => .ask x | .set p => .set (p.map one)
def fromFresh : (x : Reprogram.Call X D) → (toFresh x).Reply Y → x.Reply Y | .ask _, y => y | .set _, z => z.2
variable [Fintype Y] [Nonempty Y]
theorem law_tr (b : Bool) (P : Reprogram.Player X D Y α) (T) : ReprogramMany.law b (tr toFresh fromFresh P) T = Reprogram.lawForget b P T := by
  induction P generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun x => ih x T)
  | ask x k ih =>
    cases x with
    | ask x =>
      show ReprogramMany.law b (.ask (.ask x) fun y : Y => tr toFresh fromFresh (k y) : ReprogramMany.Player X (X × D) Y α) T = _
      rw [ReprogramMany.law]
      cases h : T x with
      | some y => simp only [Reprogram.lawForget, h]; exact ih y T
      | none => simp only [Reprogram.lawForget, h]; exact congrArg (unif Y).bind (funext fun y => ih y _)
    | set p =>
      show ReprogramMany.law b (.ask (.set (p.map one)) _) T = _
      simp only [ReprogramMany.law, Reprogram.lawForget, PMF.bind_map]
      refine congrArg p.bind (funext fun z => (ih z _).trans (congrArg _ ?_))
      funext x
      cases b <;> simp [one, update_apply]
theorem top_one (p : PMF (X × D)) : top (p.map one) = ⨆ x, p.map Prod.fst x := by
  refine iSup_congr fun x => ?_
  rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
  exact tsum_congr fun z => by simp [one]
theorem masses_tr (P : Reprogram.Player X D Y α) (T) : masses (tr toFresh fromFresh P) T = Reprogram.masses P T := by
  induction P generalizing T with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun x => congrArg _ (ih x T)
  | ask x k ih =>
    cases x with
    | ask x =>
      show masses (.ask (.ask x) fun y : Y => tr toFresh fromFresh (k y) : ReprogramMany.Player X (X × D) Y α) T = _
      rw [masses]
      cases h : T x with
      | some y => simp only [Reprogram.masses, h]; exact ih y T
      | none => simp only [Reprogram.masses, h]; exact tsum_congr fun y => congrArg _ (ih y _)
    | set p =>
      show masses (.ask (.set (p.map one)) _) T = _
      simp only [masses, Reprogram.masses]
      rw [top_one, tsum_map]
      exact congrArg _ (tsum_congr fun z => congrArg _ (ih z T))
theorem embed : Embed := fun mr Q R A o j q d h hA k n m P hP X D Y _ _ W fit hm hM => by
  have key := mr Q R A o j q d h hA k n m P hP X (X × D) Y (into toFresh fromFresh W)
    (into_fits _ _ (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) fit)
    (by rw [into_run]; exact tr_calls _ _ (fun x => by cases x <;> rfl) hm) (by rw [into_run, masses_tr]; exact hM)
  simp only [into_run, ReprogramMany.chance, law_tr] at key
  simp only [Reprogram.gap, Reprogram.chance, Reprogram.forgets _ _ _ _ _ _ _]
  exact key
end Quantum.Reset
