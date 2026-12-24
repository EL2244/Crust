import Graupel.Keygen.Joins.Witness.OneKeySpec
import Graupel.Keygen.Joins.Proof.OneKey.Back
import Graupel.Keygen.Joins.Proof.Resharing.Goals
import Graupel.Keygen.Joins.Proof.Resharing.Hashes
/-! # One KEM key: a capsule of key generation in round 2 of a move -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving.Control
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links (Trim.Near Trim.Calm)
open Links.Joins.OneKey (opens)

section
variable {O Y W V β γ τ : Type} {RO : O → Type} {RY : Y → Type} (v : (y : Y) → RY y) {P : β → Prop}
/-- P holds on all paths where the calls Y have the answers v. -/
def Told (P : β → Prop) : Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) β → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Told P (k b)
  | .ask (.inl (.inr y)) k => Told P (k (v y))
  | .ask (.inl (.inl _)) k => ∀ r, Told P (k r)
  | .ask (.inr _) k => ∀ r, Told P (k r)
variable {v}
theorem Told.bind {Q : γ → Prop} {p : Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) β} {f : β → Prog _ (Two (Two RO RY) fun _ => V) γ}
    (h : Told v P p) (e : ∀ a, P a → Told v Q (f a)) : Told v Q (p >>= f) := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with (_ | _) | _; exacts [fun r => ih r (h r), ih _ h, fun r => ih r (h r)]
theorem told_leaves {p : Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) β} (h : Leaves P p) : Told v P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with (_ | _) | _; exacts [fun r => ih r (h r), ih _ (h _), fun r => ih r (h r)]
theorem told_each : ∀ {n : ℕ} {f : Fin n → Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) β} {Q : Fin n → β → Prop},
    (∀ i, Told v (Q i) (f i)) → Told v (fun x => ∀ i, Q i (x i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ a => (told_each fun i => h i.succ).bind fun _ b => Fin.cases a b
theorem Told.leaves [Fintype V] [Nonempty V] {p : Prog ((O ⊕ Y) ⊕ W) (Two (Two RO RY) fun _ => V) β} (h : Told v P p)
    {H : (y : (O ⊕ Y) ⊕ W) → (W → Option V) → Prog (O ⊕ Y) (Two RO RY) (Two (Two RO RY) (fun _ => V) y × (W → Option V))}
    {K : (y : O ⊕ Y) → τ → Prog O RO (Two RO RY y × τ)} {w : τ} (a : ∀ z t, H (.inl z) t = (·, t) <$> call z)
    (b : ∀ z t, H (.inr z) t = Suite.lookup t z) (c : ∀ z, K (.inl z) w = (·, w) <$> call z) (d : ∀ y, K (.inr y) w = pure (v y, w)) (t) :
    Leaves (fun r => P r.1.1) ((p.serve H t).serve K w) := by
  induction p generalizing t with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) t
  | ask x k ih =>
    show Leaves _ ((H x t >>= fun r => (k r.1).serve H r.2).serve K w)
    rw [serve_seq]
    rcases x with (z | y) | z
    · rw [a, serve_map, serve_call, c]; exact fun r => ih r (h r) t
    · rw [a, serve_map, serve_call, d]; exact ih _ h t
    · rw [b, Suite.lookup]
      cases t z
      exacts [fun r => ih r (h r) _, ih _ (h _) _]
end

theorem greeted_keeps {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (z : Machine E L kem) (r u caps k key)
    (e : z.2.1.sent r k = none ∧ z.2.1.made r k = key) : Leaves (fun y => y.2.2.1.made r k = key) (running F r (.inr (.inr (.greetings u caps))) z) := by
  let ok : Ask E L kem.CT → Prop | .key (.send ..) => False | _ => True
  have calm : Trim.Calm ok (z.1.step (EK := kem.EK) r (.inr (.inr (.greetings u caps)))) := by
    refine Links.Trim.Near.map (p := advance z.1 r (.greetings u caps)) ?_ fun _ => trivial
    unfold advance
    cases z.1.runs r
    case greeted =>
      refine .ite (fun _ => .seq (.call trivial) fun _ => .seq (.each fun j => ?_) fun _ => .map (.each fun _ =>
        .ite (fun _ => .map (.call trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
      cases caps j; exacts [trivial, .call trivial]
    all_goals trivial
  refine then_map (serve_kept (J := fun g : Ring kem => g.sent r k = none ∧ g.made r k = key) ?_ calm _ e) fun _ u => u.2.2
  rintro (_ | _ | x) g go u
  · exact fun _ => u
  · exact u
  cases x
  case send => exact go.elim
  case link r' me j tid got =>
    show (Option.elim (g.sent r' j) g _ : Ring kem).sent r k = none ∧ (Option.elim (g.sent r' j) g _ : Ring kem).made r k = key
    rcases q : g.sent r' j with _ | ⟨c, mine⟩
    · exact u
    have ne : ¬ (r = r' ∧ k = j) := fun ⟨a, b⟩ => by rw [← a, ← b, u.1] at q; cases q
    have put_ne {β : Type} (f : ℕ → Number → β) (x) : Reshare.put f r' j x r k = f r k := by
      unfold Reshare.put
      by_cases a : r = r'
      · subst a; rw [update_self, update_of_ne fun b => ne ⟨rfl, b⟩]
      · rw [update_of_ne a]
    exact ⟨(put_ne ..).trans u.1, (put_ne ..).trans u.2⟩
  case tag ref _ => cases ref <;> exact u
  case test ref _ _ => cases ref <;> exact u
  all_goals exact u

theorem inMove : InMove := fun c E L kem C R J σ _ party G F inj α win out b t w a r u caps k y => by
  intro m x go ok want same right
  have here : (∃ j, m = seat party j) ∧ Runs b.stored m ∧ Allowed (kem := shown C J party G) F b.g.log m r x := ⟨⟨_, rfl⟩, go, ok⟩
  have host : here.1.choose = σ.host a := (inj here.1.choose_spec).symm
  let key := xor y.2.2 (half F (w.2 a).2 y.2.1)
  refine then_map (P := fun v => ∃ b', v.1.2.1 = .inr b' ∧ (b'.g.state m).2.1.made r k = key) ?_ fun _ => id
  refine (congrArg (Leaves _) (serve_map ..)).mpr (then_map (Told.leaves (v := opens (fun k y => half F k y.1) w)
    (P := fun v => ∃ b', v.2 = .inr b' ∧ (b'.g.state m).2.1.made r k = key) ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) t) fun _ => id)
  refine Told.bind (P := (· = b)) rfl ?_
  rintro _ ⟨⟩
  refine (congrArg (Told _ _) (dif_pos here)).mpr (Told.bind (P := fun b₁ : Board (kem := shown C J party G) F => b₁.stored = b.stored ∧
    (b₁.g.state m).2.1.sent r k = none ∧ (b₁.g.state m).2.1.made r k = key) ?_ fun b₁ e => ?_)
  · refine (told_each (Q := fun j v => j = k → v = half F (w.2 a).2 y.2.1) fun j => ?_).bind fun v all => ⟨rfl, ?_⟩
    · by_cases q : j = k
      · rw [q, want]; exact fun _ => by rw [← right, ← host]; rfl
      · cases wanted (kem := shown C J party G) F (b.g.state m) r x j <;> exact fun n => absurd n q
    · show (update b.g.state m _ m).2.1.sent r k = none ∧ (update b.g.state m _ m).2.1.made r k = key
      erw [update_self]
      simp only [linked, update_self, want, all k rfl, Option.isSome_some, if_true, Option.elim_some]
      exact ⟨trivial, rfl⟩
  · refine told_leaves (then_map (Links.Trim.leaves_via (P := fun v => (v.2.g.state m).2.1.made r k = key) ?_ _) fun v q => ⟨v.2, rfl, q⟩)
    refine (congrArg (Leaves _) (if_pos (e.1 ▸ go))).mpr (then_map (P := fun v => (v.2.state m).2.1.made r k = key) ?_ fun _ => id)
    rw [answer_step (kem := shown C J party G)]
    split_ifs
    · refine fun _ => then_map (greeted_keeps (kem := shown C J party G) F _ r u caps k key e.2) fun v q => ?_
      show (update b₁.g.state m v.2 m).2.1.made r k = key
      erw [update_self]; exact q
    · exact e.2.2
end Graupel.Reshare.Joins.Moving.Control
