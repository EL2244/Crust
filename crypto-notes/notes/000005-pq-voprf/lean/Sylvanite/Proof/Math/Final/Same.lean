import Sylvanite.Proof.Math.Final.Lengths
import Sylvanite.Proof.Math.Protocol.Correct
/-! Programs that return the same under two hash functions that agree where it matters. -/
namespace Sylvanite
open _root_.Sylvanite.Comp Suite Seeding

/-- The program has one law under `H` and `H'`. -/
def SameLaw {Q : Type} {R : Q → Type} (H H' : ∀ q, R q) {α : Type} (c : Comp Q R α) : Prop :=
  c.eval H = c.eval H'

namespace SameLaw
variable {Q : Type} {R : Q → Type} {H H' : ∀ q, R q} {α β : Type}

theorem pure (a : α) : SameLaw H H' (Pure.pure a : Comp Q R α) := rfl
theorem coin (p : PMF α) : SameLaw H H' (Comp.coin p : Comp Q R α) := by simp [SameLaw]
theorem ask {q : Q} (h : H q = H' q) : SameLaw H H' (Comp.ask q) := congrArg PMF.pure h

theorem bind' {c : Comp Q R α} {f : α → Comp Q R β} (h : SameLaw H H' c)
    (hf : ∀ a ∈ (c.eval H').support, SameLaw H H' (f a)) : SameLaw H H' (c >>= f) := by
  unfold SameLaw at *
  rw [Comp.eval_bind, Comp.eval_bind, h]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases e : a ∈ (c.eval H').support
  · rw [hf a e]
  · rw [(PMF.apply_eq_zero_iff _ _).2 e, zero_mul, zero_mul]

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : SameLaw H H' c)
    (hf : ∀ a, SameLaw H H' (f a)) : SameLaw H H' (c >>= f) := h.bind' fun a _ => hf a

theorem map {c : Comp Q R α} (h : SameLaw H H' c) (f : α → β) : SameLaw H H' (f <$> c) := by
  unfold SameLaw at *; rw [Comp.eval_map, Comp.eval_map, h]

theorem forFin {n : ℕ} {c : Fin n → Comp Q R α} (h : ∀ i, SameLaw H H' (c i)) :
    SameLaw H H' (Suite.forFin c) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _

theorem retryN {c : Comp Q R (Option α)} (h : SameLaw H H' c) (n) : SameLaw H H' (Suite.retryN c n) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact h.bind fun | none => ih.map _ | some _ => pure _

theorem firstSome {T : Type} {c : T → Comp Q R (Option α)} (h : ∀ t, SameLaw H H' (c t)) (ts) :
    SameLaw H H' (Seeding.firstSome c ts) := by
  induction ts with
  | nil => exact pure _
  | cons t ts ih => exact (h t).bind fun | none => ih | some _ => pure _

theorem firstSomeN {T : Type} {c : T → Comp Q R (Option α)} (h : ∀ t, SameLaw H H' (c t)) (ts) :
    SameLaw H H' (Seeding.firstSomeN c ts) := by
  induction ts with
  | nil => exact pure _
  | cons t ts ih => exact (h t).bind fun | none => ih.map _ | some _ => pure _

theorem mapM {l : List α} {f : α → Comp Q R β} (h : ∀ a, SameLaw H H' (f a)) :
    SameLaw H H' (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _

theorem liftR {Q' : Type} {R' : Q' → Type} {H H' : ∀ q, SumR R' R q} {c : Comp Q R α}
    (h : SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q)) c) : SameLaw H H' (Sylvanite.liftR c) :=
  (eval_subst_of _ _ _ (fun _ => rfl) c).trans (h.trans (eval_subst_of _ _ _ (fun _ => rfl) c).symm)

end SameLaw

variable {S : Suite} (Z : Seeding S) (okCl : S.cl.Proof → Prop) (okPk : S.pk.Proof → Prop)

/-- The functions agree for the protocol, as long as the proofs that are checked are `ok`. -/
structure Seeding.Near (H H' : ∀ q, Z.R q) : Prop where
  hash : ∀ q : S.HQ, (∀ pk π, q ≠ .kid pk π) → H (.inl (.inl q)) = H' (.inl (.inl q))
  extra : ∀ q : Z.XQ, (∀ π, q = .kid2 π → okPk π) → H (.inr q) = H' (.inr q)
  verifyCl : ∀ st K π, okCl π →
    SameLaw (fun q => H (.inl (.inr (.inl q)))) (fun q => H' (.inl (.inr (.inl q)))) (S.cl.verify st K π)
  proveCl : ∀ st K w m r,
    SameLaw (fun q => H (.inl (.inr (.inl q)))) (fun q => H' (.inl (.inr (.inl q)))) (Z.proveCl st K w m r)
  prove : ∀ st K w m,
    SameLaw (fun q => H (.inl (.inr (.inl q)))) (fun q => H' (.inl (.inr (.inl q)))) (S.cl.prove st K w m)
  verifyPk : ∀ pk A π, okPk π →
    SameLaw (fun q => H (.inl (.inr (.inr q)))) (fun q => H' (.inl (.inr (.inr q)))) (S.pk.verify pk A π)
  provePk : ∀ pk A w m r,
    SameLaw (fun q => H (.inl (.inr (.inr q)))) (fun q => H' (.inl (.inr (.inr q)))) (Z.provePk pk A w m r)
  okPk : ∀ pk A w m r G π, some π ∈ ((Z.provePk pk A w m r).eval G).support → okPk π

namespace Seeding.Near
variable {Z okCl okPk} {H H' : ∀ q, Z.R q} (h : Z.Near okCl okPk H H') {α : Type}

/-- `SameLaw` for programs of the suite. -/
abbrev Sm (H H' : ∀ q, Z.R q) (c : S.M α) : Prop := SameLaw (induced H) (induced H') c

theorem lift {c : S.M α} (e : Sm H H' c) : SameLaw H H' (Z.lift c) :=
  (eval_lift H c).trans (e.trans (eval_lift H' c).symm)

theorem liftCl {c : Comp S.cl.Q S.cl.R α}
    (e : SameLaw (fun q => H (.inl (.inr (.inl q)))) (fun q => H' (.inl (.inr (.inl q)))) c) :
    Sm H H' (Suite.liftCl c) := (eval_liftCl (induced H) c).trans (Eq.trans e (eval_liftCl (induced H') c).symm)

theorem liftPk {c : Comp S.pk.Q S.pk.R α}
    (e : SameLaw (fun q => H (.inl (.inr (.inr q)))) (fun q => H' (.inl (.inr (.inr q)))) c) :
    Sm H H' (Suite.liftPk c) := (eval_liftPk (induced H) c).trans (Eq.trans e (eval_liftPk (induced H') c).symm)

include h

theorem x (q : Z.XQ) (e : ∀ π, q = .kid2 π → okPk π := by nofun) : SameLaw H H' (Seeding.extra q) :=
  .ask (h.extra q e)

theorem hsh (q : S.HQ) (e : ∀ pk π, q ≠ .kid pk π := by nofun) : Sm H H' (Suite.hash q) := by
  refine .ask ?_
  cases q <;> first | exact absurd rfl (e _ _) | exact h.hash _ e

theorem kid (pk) {π} (e : okPk π) : Sm H H' (Suite.hash (.kid pk π)) := by
  refine .ask ?_
  simp only [induced]
  rw [h.extra (.kid1 pk) nofun, h.extra (.kid2 π) (by rintro _ ⟨⟩; exact e), h.extra (.kid0 ..) nofun]

theorem checkKey (pk) {π} (e : okPk π) : Sm H H' (S.checkKey pk π) := by
  refine (h.hsh _).bind fun r => ?_
  split
  · refine (liftPk (h.verifyPk _ _ _ e)).bind fun b => ?_
    split
    · exact (h.kid _ e).bind fun _ => .pure _
    · exact .pure _
  · exact .pure _

theorem respond (kid tag ct z) : Sm H H' (S.respond kid tag ct z) := by
  unfold Suite.respond; dsimp only; split
  · exact .pure _
  · exact (h.hsh _).bind fun _ => .pure _

theorem evaluate (sk tag) {r : S.Request} (e : okCl r.π) : Sm H H' (S.evaluate sk tag r) := by
  refine (h.hsh _).bind fun r => ?_
  split
  · refine (liftCl (h.verifyCl _ _ _ e)).bind fun b => ?_
    split
    · exact (h.respond ..).map _
    · exact .pure _
  · exact .pure _

theorem finalize (st r) : Sm H H' (S.finalize st r) := by
  refine SameLaw.bind ?_ fun b => ?_
  · unfold Suite.accept; split_ifs
    · exact .pure _
    · exact .pure _
    · exact (h.hsh _).bind fun _ => .pure _
  · split
    · exact (SameLaw.forFin fun i => h.hsh (.h2 _ _ (st.inputs i) _)).map _
    · exact .pure _

theorem prf (kid k tag x) : Sm H H' (S.prf kid k tag x) := by
  refine (h.hsh _).bind fun r => ?_
  split
  · refine (h.hsh _).bind fun _ => ?_
    dsimp only; split
    · exact .pure _
    · exact (h.hsh _).map _
  · exact .pure _

theorem simAccept (kid tag ct z r) : Sm H H' (S.simAccept kid tag ct z r) := by
  unfold Suite.simAccept; split_ifs
  · exact .pure _
  · exact .pure _
  · exact (SameLaw.coin _).bind fun _ => (h.hsh _).bind fun _ => .pure _

theorem dummyBlind (ck tag) : Sm H H' (S.dummyBlind ck tag) := by
  refine (h.hsh _).bind fun r => ?_
  split
  · refine liftCl (SameLaw.retryN ((SameLaw.coin _).bind fun c => ?_) _)
    split
    · refine (h.prove ..).bind fun o => ?_
      split
      · split <;> exact .pure _
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem blindN (ck tag xs rnd) : SameLaw H H' (Z.blindN ck tag xs rnd) := by
  refine SameLaw.bind ((h.x _).bind fun _ => (SameLaw.forFin fun a => h.x (.bseed a _)).bind fun σ =>
    .forFin fun a => h.x (.btape (σ a))) fun ts => lift ((h.hsh _).bind fun r => ?_)
  split
  · refine (SameLaw.forFin fun _ => (h.hsh _).map _).bind fun x => ?_
    split
    · exact .pure _
    refine liftCl (SameLaw.firstSomeN (fun t => ?_) _)
    unfold Seeding.blindAttempt; dsimp only
    split
    · split
      · refine (h.proveCl ..).bind fun o => ?_
        split
        · split <;> exact .pure _
        · exact .pure _
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem keyAttempt (t) : Sm H H' (Z.keyAttempt t) := by
  refine (h.hsh _).bind fun r => ?_
  split
  · dsimp only
    split
    · exact .pure _
    split
    · refine (liftPk (h.provePk ..)).bind' fun o ho => ?_
      split
      · rw [eval_liftPk] at ho
        exact (h.kid _ (h.okPk _ _ _ _ _ _ _ ho)).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem keyGen (seed) : SameLaw H H' (Z.keyGen seed) :=
  SameLaw.bind ((SameLaw.forFin fun a => h.x (.kseed a _)).bind fun σ => .forFin fun a => h.x (.ktape (σ a))) fun _ =>
    lift (.firstSome (fun _ => (h.keyAttempt _).map _) _)

theorem kidFrom (pk d) : SameLaw H H' (Z.kidFrom pk d) := (h.x _).bind fun _ => h.x _

end Seeding.Near
end Sylvanite
