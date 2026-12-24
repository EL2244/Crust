import Nunatak.Engine.Keygen.Proof.Wire.Rounds
import Nunatak.Engine.Keygen.Proof.Completes.Eval
/-! # Heads on fixed answers

The programs that form heads draw nothing, so on fixed answers each has one result. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Nunatak.Protocol Sound Honest
variable {G : FieldQ} {κ : Kem} {α β : Type}

theorem noDraw_seq {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (h : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem result_of_ev {Q : Type} {R : Q → Type} {h : (x : Q) → R x} {p : Prog Q R α} (hp : NoDraw p) {a : α} :
    Ev (fun x y => y = h x) p a ↔ result h p = some a := by
  induction p with
  | ret b => exact ⟨fun e => congrArg some e, fun e => Option.some.inj e⟩
  | draw l k ih => exact hp.elim
  | ask x k ih => exact ⟨fun ⟨_, e, t⟩ => by subst e; exact (ih _ (hp _)).1 t, fun e => ⟨_, rfl, (ih _ (hp _)).2 e⟩⟩
theorem result_some {Q : Type} {R : Q → Type} (h : (x : Q) → R x) {p : Prog Q R α} (hp : NoDraw p) : ∃ a, result h p = some a := by
  induction p with
  | ret b => exact ⟨b, rfl⟩
  | draw l k ih => exact hp.elim
  | ask x k ih => exact ih _ (hp _)
/-- The party's program draws nothing. -/
def Calm (p : PProg G κ α) : Prop := NoDraw p.run
namespace Calm
theorem pure (a : α) : Calm (Pure.pure a : PProg G κ α) := trivial
theorem fail : Calm (failure : PProg G κ α) := trivial
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} (hp : Calm p) (h : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  unfold Calm
  rw [OptionT.run_bind, Option.elimM]
  exact noDraw_seq hp fun o => by cases o; exacts [trivial, h _]
theorem map {p : PProg G κ α} {f : α → β} (hp : Calm p) : Calm (f <$> p) := by
  rw [← bind_pure_comp]; exact hp.bind fun _ => pure _
theorem ask (x : Call G κ) : Calm (ask x) := fun _ => trivial
theorem ok {p : PProg G κ α} (hp : Calm p) {h : (x : PCall G κ) → x.Reply} {a : α} :
    Ok (fun x y => y = h x) p a ↔ ev h p = some a := by
  unfold Ok ev
  rw [result_of_ev hp]
  obtain ⟨o, e⟩ := result_some h hp
  rw [e]; simp
theorem result {p : PProg G κ α} (hp : Calm p) (h : (x : PCall G κ) → x.Reply) : result h p.run = some (ev h p) := by
  obtain ⟨o, e⟩ := result_some h hp
  rw [ev, e]; rfl
variable (st : PState G κ)
theorem values (K : Piece) : Calm (st.values K) := fun _ => trivial
theorem body (r : ℕ) (j : Party) : Calm (st.body r j) := by unfold PState.body; split <;> trivial
theorem dealtOne : Calm st.dealtOne := (values st _).bind fun _ => pure _
theorem digits (K : Piece) : Calm (st.digits K) := (values st _).bind fun _ => pure _
theorem dealtTwoAtD : Calm st.dealtTwoAtD := (digits st _).bind fun _ => (digits st _).bind fun _ => (dealtOne st).bind fun _ => pure _
theorem held (K : Piece) (o : Dealt) : Calm (st.held K o) := (values st _).bind fun _ => ask _
theorem delta (a : Role) : Calm (st.delta a) := by
  unfold PState.delta
  split_ifs
  · exact (dealtOne st).bind fun _ => held st _ _
  · exact (dealtTwoAtD st).bind fun _ => held st _ _
  · refine Calm.bind ((body st _ _).bind fun _ => ?_) fun _ => held st _ _
    split <;> trivial
  all_goals
    refine (body st _ _).bind fun _ => ?_
    split <;> trivial
theorem digestsOf (p : Fin 3) (δ : Str64) (x : Dealt ⊕ ModPair) (lv : Levels G) : Calm (st.digestsOf p δ x lv) := by
  refine Calm.bind ((values st _).bind fun _ => ?_) fun _ => (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ =>
    (ask _).bind fun _ => (ask _).bind fun _ => (ask _).bind fun _ => pure _
  dsimp only
  split
  exacts [pure _, ask _]
theorem myDigests (p : Fin 3) : Calm (st.myDigests p) := by
  unfold PState.myDigests
  dsimp only
  split <;> split <;> refine (body st _ _).bind fun _ => ?_ <;> split <;> first | trivial | exact digestsOf st _ _ _ _
theorem deltaOf (a : Role) : Calm (deltaOf st a) := by
  unfold Wire.deltaOf; split
  exacts [pure _, (delta st a).map]
theorem chainOf (o : Option (Fin 3)) : Calm (chainOf st o) := by
  cases o
  exacts [pure _, (myDigests st _).map]
theorem headsFrom (r : ℕ) (j : Party) : Calm (headsFrom st r j) := by
  rw [headsFrom_eq]; exact (deltaOf st _).bind fun _ => (chainOf st _).bind fun _ => pure _
end Calm

end Nunatak.Engine.Keygen.Wire
