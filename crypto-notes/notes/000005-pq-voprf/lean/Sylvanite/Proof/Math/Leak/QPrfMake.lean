import Sylvanite.Proof.Math.Leak.QPrfDefs
import Sylvanite.Proof.Math.Leak.KeyMain
import Sylvanite.Proof.Math.Leak.KeyRom
import Sylvanite.Proof.Math.Leak.KeyFail
import Sylvanite.Proof.Math.Quantum.PrfPhase
import Sylvanite.Proof.Math.Quantum.PrfPwPhase
/-! What the keys phase with leakage asks and returns. -/
open ENNReal
namespace Sylvanite

theorem Comp.Ends.of_mapped {Q R} {α β : Type} {f : α → β} {c : Comp Q R α} {p : β → Prop}
    (h : (f <$> c).Ends p) : c.Ends fun a => p (f a) := by
  induction c with
  | pure a => have h : (Comp.pure (f a) : Comp Q R β).Ends p := h
              cases h with | pure _ h => exact .pure _ h
  | query q k ih =>
    have h : (Comp.query q fun r => f <$> k r).Ends p := h
    cases h with | query _ _ h => exact .query _ _ fun r => ih r (h r)
  | sample d k ih =>
    have h : (Comp.sample d fun r => f <$> k r).Ends p := h
    cases h with | sample _ _ h => exact .sample _ _ fun r => ih r (h r)

namespace Final.QPrfL
open Quantum Suite Suite.QPrf QPrf Seeding Leak Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} (hL : L.Ok)
  (T : Setting C N)

section
include hL

theorem cost_keyGenK {w : (C.seeding N).Q → ℕ} {a n s} (ha : ∀ ρ, w (.inl (.inl (.expA ρ))) ≤ a)
    (h : ((C.seeding N).keyGen s).Cost w n) : (keyGenK L s).Cost w (n + a) := by
  refine (cost_keyGen hL h).bind fun ⟨l, o⟩ => ?_
  cases o
  exacts [.pure _ _, Cost.map (Cost.map ((Cost.ask _).mono (ha _)) _) _]

/-- KeyGen of `typK` costs `n + a + a` under `w` when the seeding KeyGen costs `n` under `w` on `.inr` queries and `w`
is at most `a` on the `expA` and `kid2` queries. -/
theorem cost_typK {w : TQ C N → ℕ} {a n} (ha : ∀ ρ, w (.inr (.inl (.inl (.expA ρ)))) ≤ a)
    (hb : ∀ π, w (.inr (.inr (.kid2 π))) ≤ a)
    (h : ∀ s, ((C.seeding N).keyGen s).Cost (fun q => w (.inr q)) n) (s) :
    ((typK L T).keyGen s).Cost w (n + a + a) := by
  simp only [typK, typed]
  split
  · exact .pure _ _
  refine Cost.subst (w := fun q => w (.inr q)) (fun _ => Cost.ask _)
    ((cost_keyGenK hL ha (h _)).bind fun o => ?_)
  obtain ⟨l, _ | ⟨i, k⟩⟩ := o
  exacts [.pure _ _, ((Cost.ask (w := fun q => w (.inr q)) _).mono (hb _)).bind (m := 0)
    fun _ => .pure _ _]

theorem cost_keyGenTK (s) : ((typK L T).keyGen s).Cost QPrf.wKey 0 :=
  cost_typK hL T (a := 0) (n := 0) (fun _ => le_rfl) (fun _ => le_rfl) cost_keyGenZ s

omit hL in
theorem ask₂_one (q : TQ C N) : (ask₂ C N q).QBound 1 := by
  rcases q with _ | (_ | _ | _) | _
  exacts [.pure _ _, Cost.ask _, .pure _ _, Cost.ask _, Cost.ask _]

theorem mkK_cost : (mkK L T).QBound (P.keyTries * (3 * T.cpk + 8) + 2) :=
  Cost.subst (w := fun _ => 1) ask₂_one (.sample _ _ _ fun s => cost_typK hL T (a := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (BW.qb_keyGen T.faithful T.costPk) s)

include T in
theorem ends_keyGenK (seed) : (keyGenK L seed).Ends fun o => ∀ k, o.2 = some k → Decrypts k.2 := by
  have e := keyGen_decrypts (C := C) (N := N) T.noWrap seed
  rw [← snd_keyGen hL] at e
  refine (Ends.of_mapped e).bind fun ⟨l, o⟩ h => ?_
  cases o with
  | none => exact .pure _ fun _ e => by cases e
  | some k => exact Ends.bind' _ fun _ => .pure _ h

/-- The keys decrypt, and the public string is the encoding of the public key. -/
theorem ends_typK (s) : ((typK L T).keyGen s).Ends fun o => ∀ k, o.2 = some k →
    Decrypts k.1.1 ∧ k.2 = T.W.pk (k.1.1.pk, k.1.1.π) := by
  simp only [typK, typed]
  split
  · exact .pure _ (by simp)
  rename_i seed _
  refine ends_subst ((ends_keyGenK hL T seed).bind ?_) _
  rintro ⟨l, _ | ⟨a, k⟩⟩ h
  · exact .pure _ (by simp)
  · refine Ends.bind' _ fun _ => .pure _ fun k' e => ?_
    obtain rfl := Option.some.inj e
    exact ⟨h (a, k) rfl, rfl⟩

theorem mkK_ends : (mkK L T).Ends fun o => ∀ k, o.2 = some k →
    Decrypts k.1.1 ∧ k.2 = T.W.pk (k.1.1.pk, k.1.1.π) :=
  ends_subst (.sample _ _ (ends_typK hL T)) _

end

variable {kept : Kept C N} {n : ℕ} (h : KeyShows L kept n)
include h

theorem ownK_cost (k) : (ownK L kept k).QBound (P.keyTries * (T.cpk + 4) + n + 1) := by
  refine Cost.subst (w := fun _ => 1) ask₂_one ((qb_up (n := P.keyTries * (T.cpk + 2) + n + 1)
    (m := P.keyTries * 1 + 0 + 0) ?_ ?_).mono (le_of_eq (by ring)))
  · exact (cost_own h.ok (qb_attempt T) h.cost ..).bind fun _ => ((Cost.ask _).map _).map _
  · exact (cost_own h.ok kid_attempt h.noKid ..).bind fun _ => ((Cost.ask _).map _).map _

theorem ownK_bare (hk : ∀ pk π p, (kept pk π p).Cost wElse 0) (k) :
    (ownK L kept k).Cost wUse₂ 0 := by
  let v : (C.suite N).Q → ℕ := fun q => wUseZ (.inl q)
  have one : ∀ t, ((C.seeding N).keyAttempt t).Cost v 0 := fun t => by
    rw [keyAttempt_made]
    refine .bind (m := 0) (made_cost (b := 0) (n := 0) (fun _ => le_rfl) (fun _ _ _ _ _ =>
      Cost.subst (fun q => Cost.ask (w := v) (.inr (.inr q))) (Cost.zero _)) t) ?_
    rintro (_ | x)
    exacts [.pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]
  refine Cost.subst (w := Sum.elim (fun _ => 0) wUseZ) ?_ (Cost.liftR (Cost.subst (w := v) ?_ ?_))
  · rintro (_ | (_ | _ | _) | _) <;> first | exact Cost.ask _ | exact .pure _ _
  · rintro ((_ | _ | _ | _ | _ | _) | q)
    case inl.kid =>
      exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · refine Cost.bind (m := 0) ((cost_own (c := 0) (n := 0) h.ok one (fun pk π p =>
      (hk pk π p).mono_weight ?_) ..).mono (by simp)) fun _ => ((Cost.ask _).map _).map _
    rintro ((_ | _ | _ | _ | _ | _) | _ | _) <;> simp [v, wUseZ, wUse, wElse]

end Final.QPrfL
end Sylvanite
