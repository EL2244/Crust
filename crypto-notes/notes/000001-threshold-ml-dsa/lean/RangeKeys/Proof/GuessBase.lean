import RangeKeys.Proof.Around
import RangeKeys.Proof.Frame
import ShortLived.Proof.Late
import Common.Tools.Coupled
import Common.OracleGames.Proof.Move
/-! # Both sides of the last hop as runs on fixed oracles, with the short vectors drawn as they are read -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- The short vectors drawn so far. -/
abbrev Vecs (G : Setting) := Label G → Option Pair
abbrev OnCells (G : Setting) := Prog (Cell G) (Cell.Ans G)
abbrev Cells (G : Setting) := (z : Cell G) → Cell.Ans G z
/-- Keeps the short vectors in a table of its own, and passes other calls on. -/
def keepVecs : (z : Cell G) → Vecs G → OnCells G (Cell.Ans G z × Vecs G)
  | .inr (.vec e), T => (T e).elim ((fun x => (x, update T e (some x))) <$> sample (lotLaw e.2.2)) fun x => pure (x, T)
  | z, T => (·, T) <$> call z
def merge (T : Vecs G) (T₀ : Tab (Cell.Ans G)) : Tab (Cell.Ans G)
  | .inr (.vec e) => T e
  | z => T₀ z
def isVec : Cell G → Prop | .inr (.vec _) => True | _ => False
theorem keep_other {z : Cell G} (h : ¬ isVec z) (T : Vecs G) : keepVecs z T = (·, T) <$> call z := by
  rcases z with x | z
  · rfl
  · cases z <;> first | rfl | exact absurd trivial h
theorem merge_other {z : Cell G} (h : ¬ isVec z) (T : Vecs G) (T₀) : merge T T₀ z = T₀ z := by
  rcases z with x | z
  · rfl
  · cases z <;> first | rfl | exact absurd trivial h
theorem vec_cases (z : Cell G) : (∃ e, z = .inr (.vec e)) ∨ ¬ isVec z := by
  rcases z with x | z
  · exact .inr id
  · cases z <;> first | exact .inr id | exact .inl ⟨_, rfl⟩
theorem upd_ne {ι : Type} {W : ι → Type} {d : DecidableEq ι} {y z : ι} (c : y ≠ z) (T : (i : ι) → W i) (v : W z) :
    @update _ _ d T z v y = T y := update_of_ne c ..
theorem upd_self {ι : Type} {W : ι → Type} {d : DecidableEq ι} (z : ι) (T : (i : ι) → W i) (v : W z) :
    @update _ _ d T z v z = v := update_self ..
theorem lazy_keep (p : OnCells G α) (T : Vecs G) (T₀) :
    lazy (Cell.law G) (Prod.fst <$> p.serve keepVecs T) T₀ = lazy (Cell.law G) p (merge T T₀) := by
  show lazy _ ((p.serve keepVecs T).bind fun r => .ret r.1) T₀ = _
  induction p generalizing T T₀ with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T₀)
  | ask z k ih =>
    rcases vec_cases z with ⟨e, rfl⟩ | h
    · cases hT : T e with
      | some x =>
        refine Eq.trans ?_ (lazy_ask_some k (show merge T T₀ (.inr (.vec e)) = some x from hT)).symm
        rw [← ih, Prog.serve, keepVecs, hT]; rfl
      | none =>
        refine Eq.trans ?_ (lazy_ask_none k (show merge T T₀ (.inr (.vec e)) = none from hT)).symm
        rw [Prog.serve, keepVecs, hT]
        refine congrArg (lotLaw e.2.2).bind (funext fun x => (ih x (update T e (some x)) T₀).trans (congrArg _ ?_))
        funext y
        by_cases c : y = .inr (.vec e)
        · subst c; exact (upd_self ..).trans (upd_self (Sum.inr (Own.vec e) : Cell G) (merge T T₀) _).symm
        · refine Eq.trans ?_ (upd_ne c (merge T T₀) _).symm
          rcases vec_cases y with ⟨e', rfl⟩ | h'
          · exact update_of_ne (fun x : e' = e => c (by rw [x])) ..
          · rw [merge_other h', merge_other h']
    · rw [Prog.serve, keep_other h]
      show lazy _ (.ask z fun v => ((k v).serve keepVecs T).bind fun r => .ret r.1) T₀ = _
      cases hT : T₀ z with
      | some v => rw [lazy_ask_some _ hT, lazy_ask_some (T := merge T T₀) k ((merge_other h ..).trans hT), ih]
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none (T := merge T T₀) k ((merge_other h ..).trans hT)]
        refine congrArg (Cell.law G z).bind (funext fun v => (ih ..).trans (congrArg _ ?_))
        funext y
        by_cases c : y = z
        · subst c; exact (merge_other h ..).trans ((upd_self ..).trans (upd_self y (merge T T₀) _).symm)
        · refine Eq.trans ?_ (upd_ne c (merge T T₀) _).symm
          rcases vec_cases y with ⟨e', rfl⟩ | h'
          · rfl
          · rw [merge_other h', merge_other h']; exact upd_ne c ..
/-- The host of the cells: fixed values, but for short vectors. -/
def cells (g : Cells G) (z : Cell G) (T : Vecs G) : PMF (Cell.Ans G z × Vecs G) := fixed g (keepVecs z T)
instance countableCells (z : Cell G) : Countable (Cell.Ans G z) := by
  rcases z with x | z
  · infer_instance
  · cases z <;> infer_instance
/-- A bound at each choice of the fixed values holds for random oracles. -/
theorem lazy_le_of_cells {p : OnCells G α} {p' : OnCells G β} {φ : α → ℝ≥0∞} {φ' : β → ℝ≥0∞}
    (h : ∀ g, mean (lawWith (cells g) p fun _ => none) (fun r => φ r.1) ≤ mean (lawWith (cells g) p' fun _ => none) fun r => φ' r.1) :
    mean (lazy (Cell.law G) p fun _ => none) φ ≤ mean (lazy (Cell.law G) p' fun _ => none) φ' := by
  have e : merge (G := G) (fun _ => none) (fun _ => none) = fun _ => none := by
    funext y
    rcases vec_cases y with ⟨e', rfl⟩ | h'
    · rfl
    · exact merge_other h' ..
  rw [← e, ← lazy_keep, ← lazy_keep]
  refine averaged _ _ _ _ _ _ _ φ φ' fun g => ?_
  show mean _ _ ≤ mean _ _
  rw [fixed_map, fixed_map, mean_map, mean_map, fixed_serve', fixed_serve']
  exact h g

/-! ## The right side -/
abbrev Signs (G : Setting) := ShortLived.State G.signer
def onH (p : P α) : OnCells G α := p.via fun x => call (Sum.inl x)
def late (a : Rho × Mat) : (m : ToSigner G) → Signs G → P (m.Reply × Signs G) := lateStep G.signer a
/-- The signer, on the cells. -/
def signing (a : Rho × Mat) : (y : ToSigner G ⊕ Own G) → Signs G → OnCells G (Two ShortLived.Move.Reply Own.Ans y × Signs G)
  | .inl m, st => onH (late a m st)
  | .inr z, st => (·, st) <$> call (Sum.inr z)
theorem onH_keeps (p : P α) (T) : (onH p : OnCells G α).serve (keeps Own.law) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem signing_keeps (a : Rho × Mat) (b : Lower G α) (fin : α → Signs G → P β) (st : Signs G) (T) :
    Prod.fst <$> (b.serve (signing a) st >>= fun r => onH (fin r.1 r.2)).serve (keeps Own.law) T =
      (Prod.fst <$> b.serve (keeps Own.law) T).serve (late a) st >>= fun r => fin r.1 r.2 := by
  induction b using Prog.induction_do generalizing st T with
  | hp x => simp [onH_keeps]
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢; simp only [ih]
  | hc y k ih =>
    rcases y with m | z
    · simp only [serve_seq, serve_call, signing, onH_keeps, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      simp only [ih]
    · simp only [serve_seq, serve_call, signing, keeps, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind] at ih ⊢
      cases T z <;> simp only [serve_map, serve_pure, serve_sample, bind_map_left, pure_bind, ih]
variable (E : Fin G.f ↪ Party G)
def lowH (x : Bytes) : Lower G Out := call (Sum.inl (ShortLived.Move.hash x : ToSigner G))
/-- The reduction's run, with or without a session of the signer's. -/
def simRun (τ : Option (Fin G.U)) (𝒜 : Adversary G) (a : Rho × Mat) :=
  middle (R' := ShortLived.Move.Reply) lowH (fun _ => none : Shown G) (fun A x u => simulated E A τ x u) 𝒜 a
def start (G : Setting) : Signs G := ⟨0, none, 0, fun _ => none⟩
def rightRun (τ : Fin G.U) (𝒜 : Adversary G) : OnCells G Prop := do
  let a ← sample (unif (Rho × Mat)); let r ← (simRun E (some τ) 𝒜 a).serve (signing a) (start G)
  onH (winsWith G.signer call a (r.1.2.1.1.msg, r.1.2.1.1.sigs) r.2.t r.2.sessions)
theorem toOne_simRun (τ : Fin G.U) (𝒜 : Adversary G) (a) :
    toOne E 𝒜 τ a = aside Own.law ((fun r => (r.2.1.1.msg, r.2.1.1.sigs)) <$> simRun E (some τ) 𝒜 a) := by
  simp only [toOne, simRun, middle, _root_.map_bind, Functor.map_map, bind_pure_comp]
  congr 1; refine congrArg _ (funext fun k => ?_); congr 2; funext x K; cases x <;> rfl
theorem right_eq (τ : Fin G.U) (𝒜 : Adversary G) : ShortLived.chance G.signer (toOne E 𝒜 τ) =
    (mean (lazy (Cell.law G) (rightRun E τ 𝒜) fun _ => none) ind).toReal := by
  have m := moved _ _ _ _ _ (fun _ : Bytes => unif Out) Own.law (rightRun E τ 𝒜) (fun _ => none) fun _ => none
  have e : lateGame G.signer (toOne E 𝒜 τ) = Prod.fst <$> (rightRun E τ 𝒜).serve (keeps Own.law) fun _ => none := by
    simp only [lateGame, rightRun, serve_seq (keeps Own.law) (sample _), serve_sample, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    refine Eq.trans ?_ (signing_keeps a (simRun E (some τ) 𝒜 a) (fun r st =>
      winsWith G.signer call a (r.2.1.1.msg, r.2.1.1.sigs) st.t st.sessions) (start G) fun _ => none).symm
    rw [toOne_simRun, aside]
    show Prog.serve (late a) _ (start G) >>= _ = _
    simp only [serve_map, Functor.map_map, bind_map_left]
  rw [chance_late, Pr, law_eq_lazy, e, m, mean_ind_true]
  congr 3 <;> (funext z; rcases z with z | z <;> rfl)

/-! ## The left side -/
def routed (y : ToSigner G ⊕ Own G) : OnCells G (Two ShortLived.Move.Reply Own.Ans y) := raise (route y)
def leftRun (𝒜 : Adversary G) : OnCells G ((Rho × Mat) × Forgery G × Facts × State G) := do
  let a ← sample (unif (Rho × Mat)); let r ← (simRun E none 𝒜 a).via routed
  pure (a, r.2.1.1, ← onH (facts a r.1 r.2.1.1), r.2.1.2)
theorem middle_route (𝒜 : Adversary G) (a) : middle (R' := Nothing) cellH (fun _ => none : Shown G)
    (fun A x u => (simulated E A none x u).via route) 𝒜 a = (simRun E none 𝒜 a).via route := by
  simp only [simRun, middle, Common.via_bind, Common.via_map, via_each, Common.via_via, Common.via_serve]
  refine congrArg _ (funext fun k => ?_); congr 2; funext x K
  cases x
  · rfl
  · simp only [meetAll, Common.via_map, Common.via_via]; rfl
theorem left_eq (𝒜 : Adversary G) : (idealGame E true).chance 𝒜 =
    (mean (lazy (Cell.law G) (leftRun E 𝒜) fun _ => none) fun r => ind (Core true r.1 r.2.1 r.2.2.1 r.2.2.2)).toReal := by
  have e : raise (sample (unif (Rho × Mat)) >>= fun a => middle (R' := Nothing) cellH (fun _ => none : Shown G)
      (fun A x u => (simulated E A none x u).via route) 𝒜 a >>= fun r =>
        (fun x => decide (Core true a r.2.1.1 x r.2.1.2)) <$> (facts a r.1 r.2.1.1).via cellH) =
      (fun r => decide (Core true r.1 r.2.1 r.2.2.1 r.2.2.2)) <$> leftRun E 𝒜 := by
    simp only [middle_route, leftRun, raise, Common.via_bind, Common.via_map, Common.via_via, via_sample, _root_.map_bind,
      bind_pure_comp, Functor.map_map]
    rfl
  have := judged_chance (Cell.law G) cellH (fun _ => none : Shown G) (fun A x u => (simulated E A none x u).via route) true 𝒜
  rw [e, lazy_map, map_true] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · congr 2; funext r; simp [indB, ind]
end RangeKeys
