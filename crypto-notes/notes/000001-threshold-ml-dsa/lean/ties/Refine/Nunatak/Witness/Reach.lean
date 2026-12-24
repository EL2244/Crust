import Refine.Nunatak.Proof.Game.Sim
import Refine.Nunatak.Proof.Sound
/-! # Ends that a run reaches with a positive chance -/
noncomputable section
namespace Refine.Nunatak.Witness
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Code Classical Function

variable {α β : Type} {P Q : α → Prop} {p : world.Prog α}
/-- Some draws of positive chance lead to an end that meets P. -/
def Reach (P : α → Prop) : world.Prog α → Prop
  | .ret a => P a
  | .draw l k => ∃ x ∈ l.support, Reach P (k x)
  | .ask x _ => x.elim
theorem Reach.odds (h : Reach P p) : odds (P <$> p) ≠ 0 := by
  induction p with
  | ret a => rw [odds_ret, eq_true (show P a from h)]; simp
  | draw l k ih =>
    obtain ⟨x, hx, h⟩ := h
    rw [odds_draw]
    exact fun e => mul_ne_zero hx (ih x h) (ENNReal.tsum_eq_zero.1 e x)
  | ask x => exact x.elim
theorem Reach.pos (h : Reach P p) : 0 < world.Pr (P <$> p) := ENNReal.toReal_pos h.odds (PMF.apply_ne_top _ _)
theorem Reach.and (h : Reach P p) (l : Leaves Q p) : Reach (fun a => P a ∧ Q a) p := by
  induction p with
  | ret a => exact ⟨h, l⟩
  | draw l' k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h (l x)⟩
  | ask x => exact x.elim
theorem Reach.bind {R : β → Prop} {f : α → world.Prog β} (h : Reach P p) (hf : ∀ a, P a → Reach R (f a)) : Reach R (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask x => exact x.elim
theorem Reach.mono (h : Reach P p) (i : ∀ a, P a → Q a) : Reach Q p := by simpa using h.bind (f := pure) i
theorem Reach.map {R : β → Prop} {f : α → β} (h : Reach (fun a => R (f a)) p) : Reach R (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun _ x => x
theorem reach_of_leaves (l : Leaves P p) : Reach P p := by
  induction p with
  | ret a => exact l
  | draw l' k ih => exact ⟨_, l'.support_nonempty.choose_spec, ih _ (l _)⟩
  | ask x => exact x.elim
/-- An end of the second run that is not bad comes from an end of the first. -/
theorem Reach.transfer {R : α → β → Prop} {Bad S : β → Prop} {q} (h : Sim R Bad p q) (r : Reach (fun b => ¬ Bad b ∧ S b) q) :
    Reach (fun a => ∃ b, R a b ∧ S b) p := by
  induction h with
  | ret x => exact ⟨_, x, r.2⟩
  | draw _ _ ih => obtain ⟨x, hx, r⟩ := r; exact ⟨x, hx, ih x r⟩
  | bad b => exact ((r.and b).mono fun _ x => x.1.1 x.2).odds.elim (odds_of_never (leaves_mono (leaves_true _) fun _ _ => id))
theorem mem_unif {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) : x ∈ (unif γ).support := by simp
theorem zero_key : (0 : Pair) ∈ Stock.key.support := by
  have box (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, mem_unif _, by funext i; rfl⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 5, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 6, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩

/-- The first attempt has the pieces P, on a nonce with the pieces X under the roles ρ. -/
def First (P : Piece → AttemptPiece) (X : Piece → NoncePiece) (ρ : Roles) (st : MState) : Prop :=
  ∃ r k, st.find 0 = some (r, k) ∧ r.P = P ∧ k.X = X ∧ k.roles = ρ
variable {P : Piece → AttemptPiece} {X : Piece → NoncePiece} {ρ : Roles} {st : MState}
theorem First.put (h : First P X ρ st) {j r k r' k' more} (f : st.find j = some (r, k))
    (a : r'.P = r.P ∧ r'.nonce = r.nonce := by exact ⟨rfl, rfl⟩) (b : k'.X = k.X ∧ k'.roles = k.roles := by exact ⟨rfl, rfl⟩) :
    First P X ρ (st.put j r' k' more) := by
  obtain ⟨r₀, k₀, f₀, x, y, z⟩ := h
  by_cases e : j = 0
  · subst e
    obtain ⟨rfl, rfl⟩ : r = r₀ ∧ k = k₀ := by simpa [f] using f₀
    exact ⟨r', k', find_put f a.2, a.1.trans x, b.1.trans y, b.2.trans z⟩
  by_cases e' : r₀.nonce = r'.nonce
  · obtain ⟨u, v⟩ := find_iff.1 f₀
    obtain rfl : k = k₀ := by
      have := (find_iff.1 f).2; rw [← a.2, ← e', v] at this; exact (Option.some.inj this).symm
    have := (List.getElem?_eq_some_iff.1 v).1
    exact ⟨r₀, k', find_iff.2 ⟨by simpa [State.put, List.getElem?_set, e] using u, by simp [State.put, ← e', this]⟩, x,
      b.1.trans y, b.2.trans z⟩
  · exact ⟨r₀, k₀, find_put_ne f₀ (Ne.symm e) e', x, y, z⟩
theorem First.endSession (h : First P X ρ st) (p : Party) : First P X ρ (st.endSession p) := by
  obtain ⟨r, k, f, x⟩ := h; exact ⟨r, _, find_endSession f, x⟩
theorem First.abort (h : First P X ρ st) (c roles i) : First P X ρ (st.abort c roles i) := by
  unfold State.abort; split; exacts [h, h.endSession _]
theorem First.nonce (h : First P X ρ st) (n) : First P X ρ { st with nonces := st.nonces ++ n } := by
  obtain ⟨r, k, f, x⟩ := h
  obtain ⟨u, v⟩ := find_iff.1 f
  exact ⟨r, k, find_iff.2 ⟨u, by rw [← v]; exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1⟩, x⟩
theorem First.attempt (h : First P X ρ st) (t) : First P X ρ { st with attempts := st.attempts ++ t } := by
  obtain ⟨r, k, f, x⟩ := h
  obtain ⟨u, v⟩ := find_iff.1 f
  exact ⟨r, k, find_iff.2 ⟨by rw [← u]; exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1, v⟩, x⟩
/-- No step of the model changes these pieces. -/
theorem First.model (c K x st) (h : First P X ρ st) : Leaves (fun y => First P X ρ y.2) (model c K x st) := by
  rcases x with x | x
  · exact x.elim
  have d (pk m) : ∃ y, digest world.hash pk m = pure y := ⟨_, rfl⟩
  have ch (mu w) : ∃ y, challengeOf world.hash mu w = pure y := ⟨_, rfl⟩
  choose d₁ d using d
  choose ch₁ ch using ch
  cases x <;> simp only [Refine.Nunatak.model, Protocol.parties, logEntry_eq, accepts_eq, d, ch, pure_bind]
  case batch => exact fun _ => h
  case abandon => exact h.endSession _
  case nonce => split; exacts [h, fun _ => h.nonce _]
  case prepare => repeat' split
                  all_goals first | exact h | exact fun _ _ _ => h.attempt _
  all_goals
    repeat' split
    all_goals first | exact h | exact h.abort _ _ _ | exact h.put ‹_› | exact (h.put ‹_›).abort _ _ _

end Refine.Nunatak.Witness
