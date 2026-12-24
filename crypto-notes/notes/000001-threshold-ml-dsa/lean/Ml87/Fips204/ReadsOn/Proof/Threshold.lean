import Ml87.Fips204.ReadsOn.Proof.Tools
import Common.Threshold
-- A copy of `Fips204.ReadsOn.Proof.Threshold` at the constants of ML-DSA-87.
/-! The calls of a run of the common threshold game. -/
noncomputable section
namespace ReadsOn
open Common Common.Hop Common.Threshold Classical
variable {τ : Types} {O α β σ Q : Type} {RO : O → Type} {R : Q → Type} {c : O → Bool}

theorem calls_host {o : Q → Bool} {h : (x : Q) → σ → Prog O RO (R x × σ)} (hh : ∀ x s, Law.Calls c (h x s) (o x).toNat) {p : Prog Q R β} {n : ℕ}
    (hp : Law.Calls o p n) (s) : Law.Calls c (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact calls_le (p := h x s) (hh x s) (fun y => ih y.1 (hp.2 _) y.2) (Nat.add_sub_cancel' hp.1).le
theorem calls_through {o : Q → Bool} {h : (x : Q) → Prog O RO (R x)} (hh : ∀ x, Law.Calls c (h x) (o x).toNat) {p : Prog Q R β} {n : ℕ}
    (hp : Law.Calls o p n) : Law.Calls c (p.via h) n := by
  simpa using calls_via (k := 1) hp fun x => by simpa using hh x
/-- Code with no marked call. -/
theorem zero_bind {p : Prog O RO α} {f : α → Prog O RO β} {n : ℕ} (h : Law.Calls c p 0) (hf : ∀ a, Law.Calls c (f a) n) : Law.Calls c (p >>= f) n :=
  calls_le h hf (by omega)
theorem zero_each {k : ℕ} {f : Fin k → Prog O RO α} (h : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each k f) 0 := calls_each (n := 0) h
theorem zero_map {p : Prog O RO α} {f : α → β} {n : ℕ} (h : Law.Calls c p n) : Law.Calls c (f <$> p) n := Law.calls_map.2 h
theorem zero_call {x : O} {n : ℕ} (h : c x = false) : Law.Calls c (call x : Prog O RO (RO x)) n := calls_call x (by simp [h])
theorem zero_elim {o : Option α} {p : Prog O RO β} {f : α → Prog O RO β} {n : ℕ} (h : Law.Calls c p n) (hf : ∀ a, Law.Calls c (f a) n) :
    Law.Calls c (o.elim p f) n := by cases o; exacts [h, hf _]
theorem calls_game {S : Scheme τ O RO} (M : Model S) (C) {win : Goal S α} {A : Adversary S α} {a w t q m : ℕ}
    (setup : Law.Calls c S.setup a) (step : ∀ i run x r s, Law.Calls (Sum.elim c fun _ => false) (S.step i run x r s) w)
    (ideal : ∀ bad i x z, Law.Calls c (S.ideal bad i x z) 0) (last : ∀ y g, Law.Calls c (win y g) t)
    (hq : ∀ x, Law.Calls Move.isOracle (A x) q) (hm : ∀ x, Law.Calls (!·.isOracle) (A x) m) :
    Law.Calls c (M.game C win A) (a + (q + w * m + t)) := by
  unfold Model.game Model.play
  rw [LawfulMonad.bind_assoc]
  refine calls_add setup fun y => Law.calls_mono (calls_serve' (k := 1) (w := w) (fun x g => ?_) (hq _) (hm _) _ fun y => last _ _) (by omega)
  cases x with
  | oracle x => exact Law.calls_map.2 (calls_one x)
  | step i run x =>
    refine calls_ite (fun r _ => calls_add (m := 0) (p := Prog.serve _ _ _) (calls_host (fun y z => ?_) (step i run x r _) _) fun _ => trivial) trivial
    cases y with
    | inl y => exact Law.calls_map.2 (calls_call y le_rfl)
    | inr y => exact ideal ..
  | corrupt i => trivial
  | ideal i x => exact calls_ite (Law.calls_map.2 (Law.calls_mono (ideal ..) (Nat.zero_le _))) trivial
theorem calls_forged {S : Scheme τ O RO} (M : Model S) {t : ℕ} (h : ∀ p k m s, Law.Calls c (S.verify p k m s) t) (level P f g) :
    Law.Calls c (M.forged level P f g) t :=
  calls_add (m := 0) (calls_add (m := 0) (h ..) fun _ => trivial) fun _ => trivial
end ReadsOn
