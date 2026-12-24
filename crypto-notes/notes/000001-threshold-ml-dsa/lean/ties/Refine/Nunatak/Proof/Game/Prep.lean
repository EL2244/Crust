import Refine.Nunatak.Proof.Game.Hold
/-! # The records of a batch: the same draws from any two states with alike records -/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

/-- Records appended to a state. -/
def app (st : MState) (bs : List BatchRec) (ns : List NRec) (rs : List ARec) : MState :=
  { st with batches := st.batches ++ bs, nonces := st.nonces ++ ns, attempts := st.attempts ++ rs }
@[simp] theorem app_nil (st : MState) : app st [] [] [] = st := by simp [app]
theorem app_app (st : MState) (bs ns rs bs' ns' rs') :
    app (app st bs ns rs) bs' ns' rs' = app st (bs ++ bs') (ns ++ ns') (rs ++ rs') := by simp [app]
@[simp] theorem app_log (st : MState) (bs ns rs) : (app st bs ns rs).log = st.log := rfl

/-- A program of the model's draws, mapped two ways, gives related results. -/
theorem sim_draws {α β γ : Type} {R : α → β → Prop} {Bad : β → Prop} (D : world.Prog γ) (f : γ → α) (g : γ → β)
    (h : ∀ d, R (f d) (g d)) : Sim R Bad (f <$> D) (g <$> D) := by
  induction D with
  | ret d => exact .ret (h d)
  | draw l k ih => exact .draw l ih
  | ask x k ih => exact x.elim
theorem Sim.mono {α β : Type} {R R' : α → β → Prop} {Bad : β → Prop} {p q} (h : Sim R Bad p q)
    (i : ∀ a b, R a b → R' a b) : Sim R' Bad p q := by
  induction h with
  | ret r => exact .ret (i _ _ r)
  | draw l _ ih => exact .draw l ih
  | bad b => exact .bad b
/-- Records were appended on both sides, the same ones. -/
def Appended (s st : MState) (s' st' : MState) : Prop := ∃ bs ns rs, s' = app s bs ns rs ∧ st' = app st bs ns rs
theorem forall₂_app {α : Type} {R : α → α → Prop} (refl : ∀ a, R a a) {l l' : List α} (h : List.Forall₂ R l l') (m : List α) :
    List.Forall₂ R (l ++ m) (l' ++ m) := by
  induction h with
  | nil => exact List.forall₂_same.2 fun a _ => refl a
  | cons x _ ih => exact .cons x ih
theorem alike_app {s st : MState} (a : Alike s st) (bs ns rs) : Alike (app s bs ns rs) (app st bs ns rs) :=
  ⟨by simp [app, a.batches], forall₂_app SameN.refl a.nonces ns, forall₂_app SameR.refl a.attempts rs⟩

/-- An ask of a batch's preparation. -/
def Ask.isPrep : Protocol.Ask etaMac → Prop
  | .batch .. | .nonce .. | .prepare .. => True
  | _ => False
variable {c : Corruption} {K : Keys}
/-- A step of the preparation reads only the values of the records, and appends. -/
theorem prep_step (x : Protocol.Ask etaMac) (hx : Ask.isPrep x) {s st : MState} (a : Alike s st) :
    Sim (fun r r' => r.1 = r'.1 ∧ Appended s st r.2 r'.2) (fun _ => False) (model c K (.inr x) s) (model c K (.inr x) st) := by
  cases x with
  | batch roles keys tags =>
    exact sim_draws (sample (unif (Signer → BatchKey))) _ _ fun d =>
      ⟨rfl, [newBatch c K.piece roles keys d tags], [], [], by simp [app], by simp [app]⟩
  | nonce b X =>
    simp only [model, Protocol.parties]
    rw [a.batches]
    cases s.batches[b]? with
    | none => exact .ret ⟨rfl, [], [], [], by simp, by simp⟩
    | some B =>
      exact sim_draws (sample (unif NoncePiece)) _ _ fun d =>
        ⟨rfl, [], [⟨B.roles, update X (lackedBy (c.role B.roles)) d, gOf (update X (lackedBy (c.role B.roles)) d),
          fun _ => none, fun _ => false⟩], [], by simp [app], by simp [app, a.batches]⟩
  | prepare b k P eta keys tags =>
    simp only [model, Protocol.parties]
    rw [a.batches]
    obtain ⟨n₁, n₂⟩ := forall₂_get? a.nonces (a := k)
    cases e : s.nonces[k]? with
    | none =>
      have e' : st.nonces[k]? = none := by
        cases o : st.nonces[k]? with
        | none => rfl
        | some y => obtain ⟨x, hx, -⟩ := n₂ y o; rw [e] at hx; cases hx
      rw [e']; cases s.batches[b]? <;> exact .ret ⟨rfl, [], [], [], by simp, by simp⟩
    | some n =>
      obtain ⟨n', e', sn⟩ := n₁ n e
      rw [e']
      cases s.batches[b]? with
      | none => exact .ret ⟨rfl, [], [], [], by simp, by simp⟩
      | some B =>
        obtain ⟨r₁, r₂, r₃⟩ := sn
        simp only [r₁]
        split
        · have na : ∀ P' eta' w1 named uniform, newAttempt c K.a.2 B k n P' eta' w1 named uniform tags =
              newAttempt c K.a.2 B k n' P' eta' w1 named uniform tags := by
            intro _ _ _ _ _; simp only [newAttempt, r₁, r₂, r₃]
          refine .draw _ fun u₁ => .draw _ fun u₂ => .draw _ fun u₃ => .ret ⟨?_, ?_⟩
          · simp only [r₂, r₁, na]
          · simp only [r₁, r₂, na]
            exact ⟨[], [], [newAttempt c K.a.2 B k n' (update P (lackedBy (c.role n.roles)) u₁)
              (etaValues (c.role n.roles) eta u₂) (w1Of (x's K.a.2 n.X (fun J => maskImage K.a.2
                (update P (lackedBy (c.role n.roles)) u₁ J)) fun J => dither'Of (update P (lackedBy (c.role n.roles)) u₁ J)) +
                etaValues (c.role n.roles) eta u₂ 0 + etaValues (c.role n.roles) eta u₂ 1) keys u₃ tags],
              by simp [app], by simp [app, a.batches]⟩
        · exact .ret ⟨rfl, [], [], [], by simp, by simp⟩
  | _ => exact hx.elim

/-- All asks of the program are steps of a preparation. -/
inductive Prep {α : Type} : Below α → Prop
  | ret (a : α) : Prep (.ret a)
  | draw {γ : Type} (l : PMF γ) {k : γ → Below α} : (∀ y, Prep (k y)) → Prep (.draw l k)
  | ask (x : Protocol.Ask etaMac) (hx : Ask.isPrep x) {k} : (∀ y, Prep (k y)) → Prep (.ask (.inr x) k)
theorem Prep.bind {α β : Type} {p : Below α} {f : α → Below β} (h : Prep p) (hf : ∀ a, Prep (f a)) : Prep (p >>= f) := by
  induction h with
  | ret a => exact hf a
  | draw l _ ih => exact .draw l ih
  | ask x hx _ ih => exact .ask x hx ih
theorem Prep.pure {α : Type} (a : α) : Prep (Pure.pure a : Below α) := .ret a
theorem Prep.askModel (x : Protocol.Ask etaMac) (hx : Ask.isPrep x) : Prep (askModel x) := .ask x hx fun _ => .ret _
theorem Prep.mapM {α β : Type} (l : List α) {f : α → Below β} (h : ∀ a, Prep (f a)) : Prep (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem prep_prepare (M roles sid plan v) : Prep (prepare M roles sid plan v) := by
  unfold prepare
  refine (Prep.askModel _ (by exact trivial)).bind fun _ => ?_
  refine (Prep.mapM _ fun j => ?_).bind fun _ => ?_
  · exact Prep.askModel _ trivial
  refine (Prep.mapM _ fun y => ?_).bind fun _ => Prep.ret _
  rcases y with ⟨a, t⟩
  exact Prep.askModel _ trivial
/-- A preparation from two states with alike records makes the same draws, gives the same reply, and appends the same records. -/
theorem prep_sim {α : Type} {q : Below α} (h : Prep q) {s st : MState} (a : Alike s st) :
    Sim (fun r r' => r.1 = r'.1 ∧ Appended s st r.2 r'.2) (fun _ => False) (q.serve (model c K) s) (q.serve (model c K) st) := by
  induction h generalizing s st with
  | ret x => exact .ret ⟨rfl, [], [], [], by simp, by simp⟩
  | draw l _ ih => exact .draw l fun y => ih y a
  | @ask x hx k _ ih =>
    show Sim _ _ ((model c K (.inr x) s) >>= fun r => (k r.1).serve (model c K) r.2)
      ((model c K (.inr x) st) >>= fun r => (k r.1).serve (model c K) r.2)
    refine (prep_step x hx a).bind (fun r r' e => ?_) fun _ x => x.elim
    obtain ⟨e₁, bs, ns, rs, h₁, h₂⟩ := e
    rw [e₁, h₁, h₂]
    refine (ih r'.1 (alike_app a bs ns rs)).mono fun u u' w => ⟨w.1, ?_⟩
    obtain ⟨bs', ns', rs', h₁, h₂⟩ := w.2
    exact ⟨bs ++ bs', ns ++ ns', rs ++ rs', by rw [h₁, app_app], by rw [h₂, app_app]⟩

end Refine.Nunatak.Code
