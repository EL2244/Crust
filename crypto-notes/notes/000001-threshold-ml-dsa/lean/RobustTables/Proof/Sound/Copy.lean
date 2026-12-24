import RobustTables.Proof.Sound.Plan
import Common.Tools.Prog

/-! # Progress: the coordinator with a record is the coordinator -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open Firm
namespace Copied
variable {p : Profile} {X : Firm p} {α β : Type}

/-- A run of (Z1) draws its bytes and calls for the weights. -/
def unfold : (x : X.Deed) → X.Office x.Reply
  | .inl z => call z
  | .inr x => do let s ← sample (unif Salt); let χ : Vec 5 X.F ← order (.late (.lanes x.v x.i s)); pure (s, χ)
def erase (A : X.Office' α) : X.Office α := A.via unfold
def eraseW (A : X.Work' α) : X.Work α := ExceptT.mk (erase A.run)
theorem erase_pure (a : α) : erase (pure a : X.Office' α) = pure a := rfl
theorem erase_bind (A : X.Office' α) (f : α → X.Office' β) : erase (A >>= f) = erase A >>= fun a => erase (f a) := via_bind _ _ _
theorem erase_map (f : α → β) (A : X.Office' α) : erase (f <$> A) = f <$> erase A := via_map _ _ _
theorem erase_plain (A : X.Office α) : erase (plain A) = A := by
  rw [erase, plain, lift, via_via]
  exact (congrArg A.via (funext fun z => via_call _ _)).trans (via_self A)
theorem erase_ite (c : Prop) [Decidable c] (A B : X.Office' α) : erase (if c then A else B) = if c then erase A else erase B := by split <;> rfl
theorem erase_run (A : X.Work' α) : erase A.run = (eraseW A).run := rfl
theorem eraseW_pure (a : α) : eraseW (pure a : X.Work' α) = pure a := rfl
theorem eraseW_bind (A : X.Work' α) (f : α → X.Work' β) : eraseW (A >>= f) = eraseW A >>= fun a => eraseW (f a) := by
  refine (erase_bind A.run _).trans (congrArg (erase A.run >>= ·) (funext fun a => ?_))
  cases a <;> rfl
theorem eraseW_works (A : X.Work α) : eraseW (works A) = A := erase_plain _
theorem eraseW_does (A : X.Office' α) : eraseW (does' A) = does (erase A) := erase_map _ _
theorem eraseW_ite (c : Prop) [Decidable c] (A B : X.Work' α) : eraseW (if c then A else B) = if c then eraseW A else eraseW B := by split <;> rfl

theorem erase_laneTest (x : Check p) (k : p.Party → X.R.K) : erase (laneTest' x k) = laneTest x.v x.i x.c k x.S x.Ok := by
  rw [laneTest', erase_bind]
  simp only [erase_plain]
  rw [erase, own, via_call, unfold, laneTest]
  simp only [bind_assoc, pure_bind]
  rfl
theorem erase_rescue (v : View p) (i : Fin 16) (c : Chal) (k : p.Party → X.R.K) (Z : p.Party → Vec 5 Fq) :
    erase (rescue' v i c k Z) = rescue v i c k Z := by
  simp only [rescue', rescue, erase_bind, erase_ite, erase_pure, erase_plain, erase_laneTest]
  rfl
variable (k : Public) (e : Name → Vec 5 Fq)
theorem erase_release (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) (l : List ℕ) (W : X.Walk) :
    eraseW (release' k e m l W) = release k e m l W := by
  induction l generalizing W with
  | nil => rfl
  | cons n l ih =>
    simp only [release', release, eraseW_bind, eraseW_ite, eraseW_pure, eraseW_works, eraseW_does, erase_rescue, ih]
    refine congrArg _ (funext fun b => congrArg _ (funext fun no => congrArg _ (funext fun yes => ?_)))
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl ?_ rfl)
    refine congrArg _ (funext fun lock => congrArg _ (funext fun σ => congrArg _ (funext fun t => if_congr Iff.rfl rfl (congrArg _ (funext fun r => ?_)))))
    rcases r with _ | ⟨x, z⟩
    · rfl
    · simp only [eraseW_bind, eraseW_pure, eraseW_works]
theorem erase_rounds (toss : Toss) (plan : List ℕ) (D : List Fp) (W : X.Walk) : eraseW (rounds' k e toss plan D W) = Firm.rounds k e toss plan D W := by
  induction plan generalizing D W with
  | nil => rfl
  | cons n l ih =>
    simp only [rounds', Firm.rounds, eraseW_bind, eraseW_works]
    refine congrArg _ (funext fun picks => ?_)
    cases picks.find? (·.2.isNone) with
    | some y => simp only [eraseW_bind, eraseW_pure, eraseW_works]
    | none =>
      simp only [eraseW_bind, eraseW_ite, eraseW_pure, eraseW_works, erase_release]
      refine congrArg _ (funext fun m => ?_)
      refine if_congr Iff.rfl (congrArg _ (funext fun fit => if_congr Iff.rfl (congrArg _ (funext fun r => ?_)) rfl))
        (congrArg _ (funext fun fit => if_congr Iff.rfl (congrArg _ (funext fun r => ?_)) rfl)) <;> cases r <;> first | exact ih _ _ | rfl
theorem erase_serve (l : Listing p) (plan : List ℕ) : erase (serve' (X := X) k e l plan) = serve k e l plan := by
  simp only [serve', serve, erase_bind, erase_run, eraseW_bind, eraseW_ite, eraseW_pure, eraseW_works, erase_rounds, erase_plain, erase_pure]
  rfl
theorem erase_session (Q : ℕ) (next : Books p → Turn p) (n : ℕ) (B : Books p) : erase (session' (X := X) k Q next n B) = session k Q next n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    simp only [session', session]
    split
    · cases next B <;> simp only [erase_bind, erase_map, erase_plain, erase_serve, erase_pure, ih]
    · simp only [erase_bind, erase_pure, ih]
theorem erase_coordinator (Q : ℕ) (next : Books p → Turn p) (n : ℕ) : erase (coordinator' X Q next n) = coordinator X Q next n := by
  simp only [coordinator', coordinator, erase_bind, erase_plain]
  refine congrArg _ (funext fun k => ?_)
  cases k
  · rfl
  · exact erase_session ..
theorem calls_of_map {Q : Type} {R : Q → Type} {o : Q → Bool} (f : α → β) (A : Prog Q R α) (m : ℕ) (h : Law.Calls o (f <$> A) m) : Law.Calls o A m := by
  induction A generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b m (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
end Copied
open Copied

theorem copy : Copy := fun p X C Z Q next n => by
  have e : (fun r => (r.1, r.2.1)) <$> noted C Z Q next n = together C Z Q next n := by
    rw [together, ← erase_coordinator, Copied.erase, serve_via, noted]
    refine serve_abs (Prod.fst : X.Net Z.σ × X.Log → X.Net Z.σ) (fun x s => ?_) _ _
    obtain ⟨N, L⟩ := s
    cases x with
    | inl z => simp only [noting, unfold, serve_call, Functor.map_map]; exact id_map _
    | inr x =>
      simp only [noting, unfold, order, serve_seq, serve_sample, map_bind, bind_map_left, Functor.map_map, bind_pure_comp]
      refine congrArg _ (funext fun a => ?_)
      rw [serve_map]; erw [serve_call]
      simp only [network, Functor.map_map]
  refine ⟨e, fun h h' m c => ?_⟩
  rw [← e] at c
  exact ⟨calls_of_map _ _ _ c.1, calls_of_map _ _ _ c.2.1, calls_of_map _ _ _ c.2.2⟩

end RobustTables.Sound
