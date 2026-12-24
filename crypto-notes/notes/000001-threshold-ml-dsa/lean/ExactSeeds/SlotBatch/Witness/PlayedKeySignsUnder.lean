import ExactSeeds.SlotBatch.Proof.Joined.KeysOneTop
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsGuess
import ExactSeeds.SlotBatch.Witness.PlayedKeySignsShape
import ExactSeeds.SlotBatch.Witness.PlayedSuiteMirror
import ExactSeeds.SlotBatch.Statement.Played
/-! # A session under a stored key runs as the session under an ideal key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Proof Proof.Keys Proof.Keys.One
open Setup (Session toAll hashing)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ}
section One
variable {J : Setup Γ G} (C : Finset G.H)
/-- The call is for an oracle or an honest party, or it names streams. -/
def Fair : J.Calls → Prop
  | .inl _ => True
  | .inr a => ∀ i ∈ a.party, i ∉ C
theorem Plain.fair {v} {c : J.Calls} (h : Plain C v c) : Fair C c := by
  rcases c with _ | a
  · trivial
  · cases a <;> first | exact h | exact h.elim | exact at_honest C h.1
variable {C}
/-- An answer for a call that is not taken. -/
def spare : (c : J.Calls) → J.Answers c
  | .inl (.inl z) => (SeedEngine.Setting.Hash.law _ z).support_nonempty.some
  | .inl (.inr z) => (G.uniform z).support_nonempty.some
  | .inr _ => .refused
end One

theorem coupled_only {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {ok : Q → Prop} {Rel : σ → τ → Prop}
    (step : ∀ x s t, ok x → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {p : Prog Q R α} (hp : Only ok p) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, hs⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (k₂ := 1) (ε₂ := 0) (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (by rintro a _ rfl; exact ih a (hp a) hs)
    rwa [one_mul, add_zero] at this
  | ask c k ih =>
    have := (step c s t hp.1 hs).bind (k₂ := 1) (ε₂ := 0) (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
      (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (by rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, e⟩; exact ih a (hp.2 a) e)
    rwa [one_mul, add_zero] at this

variable {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H)
/-- A call under a key. -/
def below (kid : S.Kid) (c : kid.J.Calls) : S.Caller (kid.J.Answers c) :=
  (·.getD (spare c)) <$> call (R := S.Answers) (.inr (.under kid c))
theorem below_taken {kid : S.Kid} {c : kid.J.Calls} {m : S.Memory} (w : S.Worlds) (e) (t : m.Takes C kid c) :
    lawWith (Keygen.parties H C) (below kid c) ((m, w), e) = (((w kid).elim Setup.World.start pure).bind
      (Setup.World.answer H C kid.pk (fun i => (m.keys i kid).getD 0) c)).map fun r => (r.1, (m, update w kid (some r.2)), e) := by
  refine ext_mean fun φ => (mean_lawWith_map _ _ _ _ _).trans ?_
  rw [lawWith_call, Keygen.parties, Common.under, host, if_pos t, mean_map, mean_map]
  exact (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_sample _ _ _ _))
/-- **A program under a stored key fails a test no more often than under the ideal key.** -/
theorem below_le {α : Type} {rid rho s y} {m : S.Memory} {w : S.Worlds} {e}
    (keys : ∀ i ∉ C, m.keys i (rid, rho, image (S.K.expandA rho) s) = some (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i))
    (one : ∃ i, i ∉ C) (new : w (rid, rho, image (S.K.expandA rho) s) = none) {v} {P : (S.J (S.K.expandA rho)).Caller α}
    (hP : Only (Plain C v) P) (t u k) (φ : α → (S.J (S.K.expandA rho)).State → Prop) (ψ : α → (S.J (S.K.expandA rho)).State → Prop)
    (pass : ∀ a st, φ a (keyed y st) → (∀ msg σ, (keyed y st).Given H C (rho, S.K.expandA rho) s msg σ → st.GivenOn H C
      ((rho, S.K.expandA rho), image (S.K.expandA rho) s) (fun i => (m.keys i (rid, rho, image (S.K.expandA rho) s)).getD 0) msg σ) →
      ψ a st) :
    mean (lawWith (Keygen.parties H C) ((Prog.ask (.inr (.fix t u k)) fun _ => P).via (below (rid, rho, image (S.K.expandA rho) s)))
      ((m, w), e)) (fun r => ind ¬ (r.2.1.1 = m ∧ ψ r.1 ((r.2.1.2 (rid, rho, image (S.K.expandA rho) s)).elim (.start _) (·.1.1)))) ≤
    mean ((SeedEngine.Setting.real (S.J (S.K.expandA rho)).X).law (Setup.play H C (rho, S.K.expandA rho) s (.ask (.inr (.fix t u y)) fun _ => P)))
      fun r => ind ¬ φ r.1 r.2 := by
  let kid : S.Kid := (rid, rho, image (S.K.expandA rho) s)
  have true (i) (hi : i ∉ C) : (m.keys i kid).getD 0 = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i := by rw [keys i hi]; rfl
  have hand : P.via (handOn (S := S) rho rfl y) = P := via_only hP fun c h => by
    rcases c with _ | a
    · rfl
    · cases a <;> first | rfl | exact h.elim
  have eq : (Prog.ask (.inr (.fix t u y)) fun _ => P) =
      (Prog.ask (.inr (.fix t u k)) fun _ => P : (S.J (S.K.expandA rho)).Caller α).via (handOn (S := S) rho rfl y) :=
    congrArg (Prog.ask (R := Setup.Answers _) (.inr (.fix t u y))) (funext fun _ => hand.symm)
  rw [Ends.mean_play H C s (rho, S.K.expandA rho) _ fun a st => ind ¬ φ a st,
    Ends.mean_lazily _ _ _ _ Ends.start_state _ fun a st => ind ¬ φ a st, eq, lawWith_via, lawWith_via]
  have c := coupled_only (h := fun c u => lawWith (Keygen.parties H C) (below kid c) u)
    (h' := fun c u => lawWith (late H C (rho, S.K.expandA rho) s) (handOn (S := S) rho rfl y c) u) (ok := Fair C)
    (Rel := fun u v => u.1.1 = m ∧ Side (some y) (· ∉ C) (u.1.2 kid) v) (fun c ⟨⟨m', w⟩, e⟩ v ok ⟨same, side⟩ => by
      obtain rfl : m' = m := same
      have allowed : Allowed (some y) (· ∉ C) c := by
        rcases c with _ | a
        exacts [trivial, ⟨nofun, ok⟩]
      have takes : m'.Takes C kid c := by
        rcases c with _ | a
        · trivial
        · show a.party.elim _ _
          cases p : a.party with
          | none => obtain ⟨i, hi⟩ := one; exact ⟨i, hi, by rw [keys i hi]; nofun⟩
          | some i => show m'.keys i kid ≠ none; rw [keys i (ok i p)]; nofun
      have := hand_step (H := H) (C := C) (key := fun i => (m'.keys i kid).getD 0) side
        (fun _ e i hi => by cases e; exact true i hi) allowed
      rw [below_taken H C w e takes, ← PMF.map_id (lawWith _ (handOn ..) v)]
      exact Coupled.map (this.mono (fun r r' k => ⟨k.1, rfl, by simpa using k.2⟩) le_rfl le_rfl))
    (p := .ask (.inr (.fix t u k)) fun _ => P) ⟨nofun, fun _ => hP.mono fun _ => Plain.fair C⟩
    (s := ((m, w), e)) (t := none) ⟨rfl, .inl ⟨new, rfl⟩⟩
  refine (c _ (fun r => ind ¬ φ r.1 (r.2.elim (.start _) (·.1.1))) (fun _ => ind_le_one _) fun r r' ⟨e₁, e₂, side⟩ =>
    ind_mono fun n k => n ⟨e₂, ?_⟩).trans_eq (by rw [one_mul, add_zero]; rfl)
  rw [e₁]
  rcases side with ⟨a, b⟩ | ⟨z, a, b, f⟩ <;> rw [a] <;> rw [b] at k
  · exact pass _ _ k fun _ _ ⟨_, _, _, hu, _⟩ => nomatch hu
  · exact pass _ _ k fun _ _ => given_on f fun i hi => true i hi
end ExactSeeds.SlotBatch.Joined.Witness.Signing
