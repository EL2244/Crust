import Rime.Counted.Proof.Laws.Held
import Rime.Counted.Proof.Laws.HeldSpare
import Rime.Counted.Proof.Laws.Join
import Rime.Counted.Proof.Laws.Ready
import Rime.Counted.Proof.Laws.Route
open Cost Cost.Tight
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen
open Rime.Counted.Library.Programs (split Returns worth worth_bind worth_map worth_each lazy_each lazy_call mean_side split_host split_first split_last step_same limit_same)
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif)
open Quantum (Same)
open scoped ENNReal
variable {Q β γ δ Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} [_root_.Cost.Data Q] [∀ z, _root_.Cost.Data (R z)] {b : ℕ} {e : ℝ≥0∞}

theorem close_of {p p' q : Prog Q R β} (h : Same p p') (c : Close b e p' q) : Close b e p q := fun σ H s u φ v => by
  rw [h σ H s]; exact c σ H s u φ v
theorem spares_all {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {P : L.Z → Prop} (h : ∀ z, P z) : Spares L P :=
  have (z : Q' ⊕ L.Z) : Side P z := by cases z; exacts [trivial, h _]
  ⟨fun _ => .all _ this, fun _ _ => .all _ this, fun _ _ => .all _ this⟩
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
@[reducible] def restart (L : Layer I R α I' R' α') (f : I' → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × L.σ)) : Layer I R α I' R' α' :=
  { L with first := f }
variable {L : Layer I R α I' R' α'} {M : Layer I' R' α' I'' R'' α''} {i : I''} {l : PMF γ}
theorem inner_restart (f) : (restart M f).inner V = M.inner V := funext fun | .inl _ => rfl | .inr _ => rfl
theorem host_restart (f) : (L.comp (restart M f)).host = (L.comp M).host := congrArg (Law.nest L.host) (inner_restart f)
theorem last_restart (f a s) : (L.comp (restart M f)).last a s = (L.comp M).last a s :=
  congrArg (fun h => (L.last a s.1).serve h s.2 >>= fun r => right (M.last r.1 r.2)) (inner_restart f)
theorem first_draw {f : γ → I'' → _} (h : M.first i = .draw l fun b => f b i) : (L.comp M).first i = .draw l fun b => (L.comp (restart M (f b))).first i := by
  change (right (M.first i)).bind _ = _
  rw [h]
  exact congrArg (Prog.draw l) (funext fun b => congrArg (fun h => right (f b i) >>= fun y =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve h y.2) (inner_restart (f b)).symm)
theorem limited_host {f h k o N d} (e : h = L.host) :
    (limited (⟨L.σ, L.Z, L.V, L.ν, f, h, k⟩ : Layer I R α I' R' α') o N d).host = (limited L o N d).host := by subst e; rfl
theorem run_draw {f : γ → I'' → _} (h : M.first i = .draw l fun b => f b i) (A) : M.run A i = .draw l fun b => (restart M (f b)).run A i := by
  rw [Layer.run, h]; rfl
end
theorem close_draw {ν' : (z : Z') → PMF (V' z)} (l : PMF γ) (l' : PMF δ) {p : γ → Prog Q R β}
    {q : δ → γ → Prog (Q ⊕ Z') (Two R V') β} (c : ∀ a, Close b e (p a) (aside ν' (.draw l' (q · a)))) :
    Close b e (.draw l p) (aside ν' (.draw l' fun d => .draw l (q d))) := fun σ H s u φ v => by
  have this (a : γ) : avg (lawWith H (p a) s) φ ≤ avg l' (fun d => mean ν' H φ (q d a) (fun _ => none) s) + e := by
    have := c a σ H s u φ v
    rw [avg_aside] at this
    exact this.trans (add_le_add_left (mean_draw ..).le _)
  rw [avg_aside]
  change avg (PMF.bind _ _) _ ≤ mean _ H φ _ _ s + _
  simp only [mean_draw]
  rw [avg_bind', avg_swap, ← avg_add]
  exact avg_mono _ fun a _ => this a
variable (x : Caps)
theorem laid_lat (row : x.ρ ∈ Rime.rows) (r ρ₀) : Laid x ρ₀ true (fun n => n = 1 ∨ n = 2) (latP x) (lat₁ x r).ν (latWay x) :=
  ((((laid_void.join laid_void nofun).join (laid_box row) nofun).join (laid_side row) (by grind)).join laid_void nofun).mono (by grind)
    (by rintro (((_ | _) | _) | _) h <;> first | exact h | trivial | (rename_i a; cases a <;> trivial))
theorem after_draw {I' Q' α' : Type} {R' : Q' → Type} (L : Chain x (Key × Mat) (Core.Call.Reply (t := .cells x.ρ.t)) (Bytes × Bytes))
    (M : Solve x I' R' α') {i : I'} {l : PMF γ} {f : γ → I' → _} {H K : γ → _} (h : M.first i = .draw l fun b => f b i) (hH : ∀ b, H b = M.host) (hK : ∀ b, K b = M.last)
    (m : Merges x (L.comp M).V) (lay at₀ D P) : @after x _ _ _ _ (L.comp M) m lay at₀ D i P =
      .draw l fun b => @after x _ _ _ _ (L.comp ⟨M.σ, M.Z, M.V, M.ν, f b, H b, K b⟩) m lay at₀ D i P := by
  obtain rfl : H = fun _ => M.host := funext hH
  obtain rfl : K = fun _ => M.last := funext hK
  have a (g z s) : (@merged x _ _ _ _ (L.comp (restart M g)) m).host z s = (@merged x _ _ _ _ (L.comp M) m).host z s :=
    (split_host ..).trans ((congrArg (fun h => Prog.via _ (h z s)) (host_restart g)).trans (split_host (L := Layer.comp L M) z s).symm)
  have b (g z s) : (@merged x _ _ _ _ (L.comp (restart M g)) m).last z s = (@merged x _ _ _ _ (L.comp M) m).last z s :=
    (split_last ..).trans ((congrArg (Prog.via _) (last_restart g z s)).trans (split_last (L := Layer.comp L M) z s).symm)
  have c (g) : (@flat' x _ _ _ _ (L.comp (restart M g)) m lay (@fat x _ _ _ _ (L.comp (restart M g)) m at₀)).host =
      (@flat' x _ _ _ _ (L.comp M) m lay (@fat x _ _ _ _ (L.comp M) m at₀)).host := by
    funext z s
    rcases z with (y | y) | y
    · rfl
    · exact congrArg (fun p => (·, s) <$> Prog.ask (.inr (Piece.str y)) fun o => (fun r : (x.C.sort y).Ans × _ => x.C.fill (x.C.sort y) r.1 o) <$> p)
        (a g (.inl (x.C.sort y)) s.1)
    · exact congrArg (_ <$> ·) (a g _ s.1)
  have d : (@merged x _ _ _ _ (L.comp M) m).first i = .draw l fun b => (@merged x _ _ _ _ (L.comp (restart M (f b))) m).first i :=
    (split_first _).trans ((congrArg (Prog.via _) (first_draw h)).trans (congrArg (Prog.draw l) (funext fun b => (split_first (L := Layer.comp L (restart M (f b))) i).symm)))
  unfold after
  rw [d]
  refine congrArg (Prog.draw l) (funext fun e => congrArg (Prog.bind _) (funext fun y => ?_))
  exact (congrArg₂ (fun h k => Prog.bind (Prog.serve h (D y.1) y.2) k) (c (f e)) (funext fun r => b (f e) r.1 r.2.1)).symm
section
variable (row : x.ρ ∈ Rime.rows) (fit : Bound.Fit (G := x.G) x.U x.dl) {D} (h : Sends Sum.isLeft D x.N) (r : ℕ)
include row fit h
theorem law_kem (j m i) : Close (2 ^ 23) (1 / 2 ^ 1100) (heldKem x D r j m i)
    ((flat' x (kemChain x r j m) (fun _ => pure 0) (fat x _ fun _ => none)).run D i) := by
  refine close_of (held_kem x row fit h r j m i) ?_
  rw [← tools.composes]
  exact core (spare := false) row (maps_kem x r j m) (spares_all _ (by rintro (_ | ((_ | _) | _) | _) <;> trivial))
    (((laid_void.join laid_void nofun).join (laid_box row) nofun).join laid_pair (by grind)) (by grind) (ready_kem x r j m i) rfl D _
theorem law_prf (j i) : Close (2 ^ 23) (1 / 2 ^ 1100) (heldPrf x D r j i)
    ((flat' x (prfChain x r j) (fun _ => pure 0) (fat x _ fun _ => none)).run D i) := by
  refine close_of (held_prf x row fit h r j i) ?_
  rw [← tools.composes]
  exact core (spare := false) row (maps_prf x r j) (spares_all _ (by rintro (_ | ((_ | _) | _) | _) <;> trivial))
    (((laid_void.join laid_void nofun).join (laid_box row) nofun).join laid_key (by grind)) (by grind) (ready_prf x r j i) rfl D _
theorem law_key (i) : Close (2 ^ 23) (1 / 2 ^ 1100) (heldKey x D r i)
    ((flat' x (keyChain x r) (fun i => patch i.1) (fat x _ (latRho x r))).run D i) := by
  refine close_of (held_lat x row fit h r _ i) ?_
  have e (P) : after (keyChain x r) (fun i => patch i.1) (latRho x r) D i P =
      .draw (unif Key) fun rho => after (keyOn x r rho i) (fun i => patch i.1) (latRho x r) D i P :=
    let M (rho) := endP x (split (keyAt x rho i) (Piece.law x.L) (fWay x))
    after_draw x (latChain x r) (keyL x) (f := fun rho => (M rho).first) (H := fun rho => (M rho).host) (K := fun rho => (M rho).last) rfl
      (fun rho => limited_host (L := split (Core.toKey (frame x) (.claim x.weak)) (Piece.law x.L) (fWay x))
        (f := (split (keyAt x rho i) (Piece.law x.L) (fWay x)).first) (k := (split (keyAt x rho i) (Piece.law x.L) (fWay x)).last)
        (funext₂ fun z s => (split_host (L := keyAt x rho i) (ν := Piece.law x.L) z s).trans (split_host (L := Core.toKey (frame x) (.claim x.weak)) z s).symm))
      (fun rho => funext₂ fun z s => (split_last ..).trans
        (split_last (L := Core.toKey (frame x) (.claim x.weak)) (ν := Piece.law x.L) z s.2).symm) _ _ _ D P
  rw [tools.composes, run_draw (M := endP x (Core.toKey (frame x) (.claim x.weak))) (l := unif Key) (f := fun rho => (endP x (keyAt x rho i)).first) rfl]
  refine Eq.mpr (congrArg (fun q => Close _ _ _ (aside (Piece.law x.L) (.draw (patch i.1) q))) (funext e)) (close_draw _ _ fun rho => ?_)
  change Close _ _ ((endP x (keyAt x rho i)).run _ i) _
  rw [← tools.composes, ← tools.composes]
  obtain ⟨Inv, H⟩ := ready_key x r rho i
  exact core (X := keyOn x r rho i) (lay := fun i => patch i.1) row (maps_key x r rho i) (spares_lat x r _) ((laid_lat x row r _).join (laid_f row) (by grind)) (by grind) H rfl D _
theorem law_sis (i) : Close (2 ^ 23) (1 / 2 ^ 1100) (heldSis x D r i)
    ((flat' x (sisChain x r) (fun i => patch i.1) (fat x _ (latRho x r))).run D i) := by
  refine close_of (held_lat x row fit h r _ i) ?_
  have e (P) : after (sisChain x r) (fun i => patch i.1) (latRho x r) D i P =
      .draw (unif Key) fun rho => after (sisOn x r rho i) (fun i => patch i.1) (latRho x r) D i P :=
    after_draw x (latChain x r) (sisL x) (f := fun rho => (endP x (sisAt x rho i)).first) rfl (fun _ => rfl) (fun _ => rfl) _ _ _ D P
  rw [tools.composes, run_draw (M := endP x (Core.toSis (frame x))) (l := unif Key) (f := fun rho => (endP x (sisAt x rho i)).first) rfl]
  refine Eq.mpr (congrArg (fun q => Close _ _ _ (aside (Piece.law x.L) (.draw (patch i.1) q))) (funext e)) (close_draw _ _ fun rho => ?_)
  change Close _ _ ((endP x (sisAt x rho i)).run _ i) _
  rw [← tools.composes, ← tools.composes]
  obtain ⟨Inv, H⟩ := ready_sis x r rho i
  exact core (X := sisOn x r rho i) (lay := fun i => patch i.1) row (maps_sis x r rho i) (spares_lat x r _) ((laid_lat x row r _).join laid_void nofun) (by grind) H rfl D _
end
theorem laws : Laws x := fun row fit _ h r =>
  ⟨law_kem x row fit h r, law_prf x row fit h r, law_key x row fit h r, law_sis x row fit h r⟩
end Rime.Counted.Laws
