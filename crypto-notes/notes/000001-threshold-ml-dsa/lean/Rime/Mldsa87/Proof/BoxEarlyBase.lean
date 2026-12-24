import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.BoxBook
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.Guard
import Shared.Circuit.Base1
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box.Soon
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (realHead)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (rho : Key) (A : Mat)

section
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_each_pure {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ k, fixed g (f k) = .pure (v k)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun j => f j.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → α)) = _
    rw [fixed_bind, h, PMF.pure_bind, fixed_bind, ih fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
def pickOn (o : Bytes → Out) (filt : ℕ) (x : Bytes) : Option Pick := (challenge filt (o (take 64 (o x)))).map (⟨x, take 64 (o x), ·⟩)
theorem pickOn_admissible {o filt x} {y : Challenge} (h : y ∈ (pickOn o filt x).map (·.c)) : admissible filt y := by
  have one (v : Out) (c : Challenge) (e : challenge filt v = some c) : admissible filt c := by
    unfold challenge at e
    generalize sampleInBall v = w at e
    split_ifs at e with a
    obtain rfl := Option.some.inj e
    exact a
  unfold pickOn at h
  generalize o (take 64 (o x)) = v at h
  cases e : challenge filt v with
  | none => simp [e] at h
  | some c => rw [e] at h; exact (Option.some.inj h : c = y) ▸ one v c e
theorem fixed_pick {hash : Bytes → Prog Z V Out} {o : Bytes → Out} (h : ∀ y, fixed g (hash y) = .pure (o y)) (filt x) :
    fixed g (pick hash filt x) = .pure (pickOn o filt x) := by
  simp only [pick, fixed_bind, fixed_map, h, PMF.pure_bind, PMF.pure_map, fixed_pure, pickOn]
theorem fixed_accepted {Z' : Type} {V' : Z' → Type} (g' : (z : Z') → V' z) {hash : Bytes → Prog Z V Out}
    {hash' : Bytes → Prog Z' V' Out} {o : Bytes → Out} (h : ∀ y, fixed g (hash y) = .pure (o y))
    (h' : ∀ y, fixed g' (hash' y) = .pure (o y)) (k mu y) : fixed g (accepted hash k mu y) = fixed g' (accepted hash' k mu y) := by
  unfold accepted
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, fixed_bind, h, h', PMF.pure_bind, fixed_pure]
end
def Checked (shares : Fin ρ.n → Option (Pieces ρ W)) : Prop :=
  ∀ i, ∀ E ∈ shares i, ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf E i S)
structure Sound (shares : Fin ρ.n → Option (Pieces ρ W)) (b : Book ρ W) (body : Fin W.qC → Body ρ) (x : Kept ρ W) : Prop where
  ok : b.Ok
  lead : ∀ n i S, b.toks n = some (i, S) → Leads i S → x.head n = realHead A (body n)
  rest : ∀ n i S, b.toks n = some (i, S) → ¬ Leads i S → x.body n = body n
  core : ∀ n y, b.toks n = some y → (shares y.1).isSome ∧ ∀ k, (body n).x k ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support
def Dead (s : State ρ W) : Prop := s.lost ∨ s.star = some none ∧ s.img = none
def start : State ρ W := ⟨rho, A, none, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩
def blank : Kept ρ W := ⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, fun _ => pure none⟩, 0⟩
def first (r : Fin 64) (E : Pair) : Front ρ W (Kept ρ W) := ⟨⟨rho, A, r, E⟩, false, none, fun _ => none, false, .empty, blank⟩
def ahead : PMF (Front ρ W (Kept ρ W)) := (count (Gs ρ W)).bind fun r => ρ.dist.given.map (first rho A r)
theorem avg_ahead (F : Front ρ W (Kept ρ W) → ℝ≥0∞) : avg (ahead rho A) F =
    avg (count (Gs ρ W)) fun r => avg ρ.dist.given fun s => F (first rho A r s) := by
  simp only [ahead, avg_bind', avg_map']
inductive Mixed : State ρ W → ℝ≥0∞ → PMF (Front ρ W (Kept ρ W)) → Prop
  | before : Mixed (start rho A) (.ofReal (1 / passRate (Gs ρ W))) (ahead rho A)
  | dead (s p) : Dead s → Mixed s 0 p
  | live (r E img shares b body x) : Checked shares → Sound A shares b body x →
      Mixed ⟨rho, A, some (some (r, E)), img, shares, false, b, body, x.bares⟩ 1 (.pure ⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩)
theorem dead_stays (x : Call ρ W) (s : State ρ W) (h : Dead s) : Leaves (fun r => Dead r.2) (answer C' x s) := by
  obtain ⟨rho, A, star, img, shares, lost, b, body, bares⟩ := s
  cases x with
  | tries =>
    simp only [answer]; split_ifs with c
    · exact leaves_map _ fun _ => h.elim .inl fun e => by simp [c] at e
    · exact h
  | deal rest => rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩; simp only [answer]; split <;> exact .inl h
  | load j e =>
    rcases h with h | ⟨rfl, rfl⟩; swap; exact .inr ⟨rfl, rfl⟩
    simp only [answer]; split
    · split_ifs <;> first | exact .inl h | exact .inl rfl
    · exact .inl h
  | commit i S =>
    simp only [answer]; split
    · exact leaves_if (leaves_map _ fun | some _ => h | none => h) h
    · exact h
  | activate tk total lists => exact h
  | ask n tk mu =>
    simp only [answer]; split
    · exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_if (leaves_any _ fun _ => leaves_if h
        (leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => h)) h
    · exact h
  | askOff n ct c =>
    simp only [answer]; split
    · exact leaves_any _ fun _ => leaves_if h (leaves_any _ fun _ => h)
    · exact h
  | _ => exact leaves_map _ fun _ => h
section Steps
variable {rho A} {κ : Type} {F : κ × State ρ W → ℝ≥0∞} {F' : κ × Front ρ W (Kept ρ W) → ℝ≥0∞}
  (H : ∀ r s c p, Mixed rho A s c p → F (r, s) ≤ Core.Mix.mix c p fun t => F' (r, t))
include H
theorem dead_zero {r s} (h : Dead s) : F (r, s) ≤ 0 := (H r s 0 (ahead rho A) (.dead _ _ h)).trans (by simp [Core.Mix.mix])
theorem alive {y r E img shares b body x} (h : Checked shares) (h' : Sound A shares b body x) :
    F (y, ⟨rho, A, some (some (r, E)), img, shares, false, b, body, x.bares⟩) ≤
      F' (y, ⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩) :=
  (H _ _ _ _ (.live r E img shares b body x h h')).trans (mix_pure ..).le
theorem sure {y r E img shares b body x} (h : Checked shares) (h' : Sound A shares b body x) :
    avg (.pure (y, ⟨rho, A, some (some (r, E)), img, shares, false, b, body, x.bares⟩)) F ≤
      avg (.pure (y, ⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩)) F' := by
  rw [avg_pure, avg_pure]; exact alive H h h'
theorem idle {y : κ} {law : Front ρ W (Kept ρ W) → PMF (κ × Front ρ W (Kept ρ W))}
    (e : ∀ r E, law (first rho A r E) = .pure (y, first rho A r E)) : avg (.pure (y, start rho A)) F ≤
      Core.Mix.mix (.ofReal (1 / passRate (Gs ρ W))) (ahead rho A) fun t => avg (law t) F' := by
  rw [avg_pure]
  refine (H _ _ _ _ .before).trans ?_
  simp only [Core.Mix.mix, avg_ahead, e, avg_pure, le_refl]
end Steps
end Rime.Mldsa87.Box.Soon
