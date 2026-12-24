import Sylvanite.Spec.Val
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Lemmas.Eqns.Spec.Seeded
/-!
Values (`Comp.val`) of oracle computations under fixed hash functions, for `forFin`, `firstSome` search, lifts, and
seeded `keyGen` via per-attempt key tapes and `induced` hashes.
-/
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α : Type}
variable {H : ∀ q, R q}

theorem Det.val_of_eval {c : Comp Q R α} (hc : c.Det) {a : α} (h : c.eval H = PMF.pure a) :
    c.val H = some a := by
  induction hc with
  | pure b =>
    have : b ∈ (PMF.pure a).support := by rw [← h]; simp
    simpa using this
  | query q k _ ih => exact ih _ h

end Comp

open _root_.Sylvanite.Comp
namespace Suite
variable {Q : Type} {R : Q → Type} {α : Type} {H : ∀ q, R q}
theorem val_forFin {n : ℕ} {c : Fin n → Comp Q R α} {v : Fin n → α}
    (h : ∀ i, (c i).val H = some (v i)) : (forFin c).val H = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [forFin, val_bind, h, Option.bind_some, ih fun i => h i.succ, val_pure]
    exact congrArg some (Fin.cons_self_tail v)

variable {S : Suite} (H : ∀ q, S.R q)
@[simp] theorem val_hash (q : S.HQ) :
    @Comp.val _ _ (no_index (S.HR q)) H (hash q) = some (H (.inl q) : S.HR q) := rfl
@[simp] theorem val_liftPk (c : Comp S.pk.Q S.pk.R α) :
    (liftPk c).val H = c.val fun q => H (.inr (.inr q)) := val_subst _ _ _ (fun _ => rfl) c

end Suite

namespace Seeding
open Suite
section
variable {Q : Type} {R : Q → Type} {α T : Type} {H : ∀ q, R q} {c : T → Comp Q R (Option α)}

@[simp] theorem val_firstSome_nil : (firstSome c []).val H = some none := rfl
theorem val_firstSome_some {t ts a} (h : (c t).val H = some (some a)) :
    (firstSome c (t :: ts)).val H = some (some a) := by simp [firstSome, h]
theorem val_firstSome_none {t ts} (h : (c t).val H = some none) :
    (firstSome c (t :: ts)).val H = (firstSome c ts).val H := by simp [firstSome, h]
theorem mem_of_val_firstSome {ts a} (h : (firstSome c ts).val H = some (some a)) :
    ∃ t ∈ ts, (c t).val H = some (some a) := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rcases e : (c t).val H with _ | _ | b
    · simp [firstSome, e] at h
    · rw [val_firstSome_none e] at h; obtain ⟨t, ht, h⟩ := ih h; exact ⟨t, by simp [ht], h⟩
    · rw [val_firstSome_some e] at h; exact ⟨t, by simp, e.trans h⟩

end

variable {S : Suite} {Z : Seeding S} (H : ∀ q, Z.R q)

@[simp] theorem val_extra (q : Z.XQ) :
    @Comp.val _ _ (no_index (Z.XR q)) H (extra q) = some (H (.inr q) : Z.XR q) := rfl

/-- The hash functions that the protocol sees: the key id is hashed in two levels. -/
def induced : ∀ q : S.Q, S.R q
  | .inl (.kid pk π) => H (.inr (.kid0 (H (.inr (.kid1 pk))) (H (.inr (.kid2 π)))))
  | q => H (.inl q)

theorem val_base (q : S.Q) : (Z.base q).val H = some (induced H q) := by
  rcases q with (_ | _ | _ | _ | _ | _) | _ <;> rfl

@[simp] theorem val_lift {α} (c : S.M α) : (Z.lift c).val H = c.val (induced H) :=
  val_subst _ _ _ (val_base H) c

/-- The tape of KeyGen attempt `a`. -/
def keyTapeOf (seed : Z.Sd) (a : Fin S.P.keyTries) : Z.KT :=
  H (.inr (.ktape (H (.inr (.kseed a seed)))))

theorem val_keyGen (seed : Z.Sd) : (Z.keyGen seed).val H =
    (firstSome (fun a => Option.map (a, ·) <$> Z.keyAttempt (keyTapeOf H seed a))
      (List.finRange _)).val (induced H) := by
  have : (Z.keyTapes seed).val H = some (keyTapeOf H seed) := by
    rw [keyTapes, val_bind, val_forFin fun a => val_extra H (.kseed a seed), Option.bind_some]
    exact val_forFin fun _ => rfl
  rw [keyGen, val_bind, this, Option.bind_some, val_lift]

end Seeding
end Sylvanite
