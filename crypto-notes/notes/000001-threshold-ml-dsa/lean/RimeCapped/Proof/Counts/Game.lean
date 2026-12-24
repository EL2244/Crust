import RimeCapped.Proof.Counts.Holds
import Common.Laws
/-! # The game moves the books by their steps alone -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row Relation

namespace Counts
section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_all {P : α → Prop} (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Leaves (fun a => Leaves P (k a)) p) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind (k := fun a => pure (f a)) h
theorem leaves_each {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Q R α} (h : ∀ j, Leaves (P j) (f j)) :
    Leaves (fun v => ∀ j, P j (v j)) (each n f) := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    exact leaves_bind (leaves_mono (h 0) fun a ha => leaves_bind (leaves_mono (ih fun j => h j.succ) fun v hv => Fin.cases ha hv))
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (keep : ∀ x s, I s → Leaves (fun r => I r.2) (h x s))
    (p : Prog Q R α) {s : σ} (hs : I s) : Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_bind (k := fun r : R x × σ => (k r.1).serve h r.2) (leaves_mono (keep x s hs) fun r hr => ih r.1 hr)
/-- Each value that a step can give meets P. -/
def Yields (P : α → Prop) (x : OptionT (Prog Q R) α) : Prop := Leaves (fun o => ∀ a ∈ o, P a) x.run
theorem yields_all {P : α → Prop} (h : ∀ a, P a) (x : OptionT (Prog Q R) α) : Yields P x := leaves_all (fun _ a _ => h a) _
theorem yields_mono {P P' : α → Prop} {x : OptionT (Prog Q R) α} (h : Yields P x) (i : ∀ a, P a → P' a) : Yields P' x :=
  leaves_mono h fun _ h a ha => i a (h a ha)
theorem yields_bind {P : β → Prop} {x : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : Yields (fun a => Yields P (f a)) x) :
    Yields P (x >>= f) := leaves_bind (leaves_mono h fun
  | none, _ => fun _ h => nomatch h
  | some a, h => h a rfl)
theorem yields_any {P : β → Prop} (x : OptionT (Prog Q R) α) {f : α → OptionT (Prog Q R) β} (h : ∀ a, Yields P (f a)) :
    Yields P (x >>= f) := yields_bind (yields_all h x)
theorem yields_pure {P : α → Prop} {a : α} (h : P a) : Yields P (pure a : OptionT (Prog Q R) α) := fun _ e => Option.some.inj e ▸ h
theorem yields_failure {P : α → Prop} : Yields P (failure : OptionT (Prog Q R) α) := fun _ h => nomatch h
theorem yields_need {P : α → Prop} {o : Option α} (h : ∀ a ∈ o, P a) : Yields P (need o : OptionT (Prog Q R) α) := h
theorem yields_test {P : Unit → Prop} {p : Prop} (h : p → P ()) : Yields P (test p : OptionT (Prog Q R) Unit) :=
  yields_need fun _ e => h (by_contra fun n => by simp [n] at e)
theorem yields_lift {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Yields P (liftM p : OptionT (Prog Q R) α) :=
  leaves_bind (leaves_mono h fun _ h _ e => Option.some.inj e ▸ h)
end Leaves

variable {ρ : Row} {D : Draws ρ}
/-- Each attempt with a set flag has a challenge under the peak. -/
def Peaked : Session ρ → Prop
  | .flagged _ ready => ∀ j, ∀ r ∈ ready j, Peak ρ.P r.c
  | _ => True
/-- The books came by their steps, and all flagged challenges lie under the peak. -/
def Sound (s : State ρ) : Prop := ReflTransGen Books.Step .empty s.books ∧ ∀ u ∈ s.sessions, Peaked u
theorem peaked_set {l : List (Session ρ)} (h : ∀ u ∈ l, Peaked u) (k : ℕ) {v : Session ρ} (hv : Peaked v) : ∀ u ∈ l.set k v, Peaked u :=
  fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun e => e ▸ hv
theorem peaked_getD {l : List (Session ρ)} (h : ∀ u ∈ l, Peaked u) (k : ℕ) : Peaked (l.getD k .gone) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[k]? with
  | none => trivial
  | some u => exact h u (List.mem_of_getElem? e)
theorem sound_take {β : Type} {s : State ρ} (hs : Sound s) (h : ℕ) {step : Session ρ → RimeCapped.Step D (β × State ρ)}
    (ok : ∀ u, Peaked u → Yields (fun r => Sound r.2) (step u)) : Leaves (fun r => Sound r.2) (s.take D h step) :=
  leaves_map (leaves_mono (ok _ (peaked_getD hs.2 h)) fun
    | none, _ => ⟨hs.1.tail (.close _ _), peaked_set hs.2 h trivial⟩
    | some r, a => a r rfl)
theorem sign_peaked (ad : ∀ I c, ρ.admits I c → Peak ρ.P c) (A : Mat) (gid : Dig) (x : Pair) (s : Revealed ρ) (sds : Fin ρ.T → Seed) :
    Yields (fun v => ∀ j, ∀ r ∈ v j, Peak ρ.P r.c) (sign D A gid x s sds) := by
  refine yields_any _ fun _ => yields_lift (leaves_each (P := fun _ o => ∀ r : Ready ρ, r ∈ o → Peak ρ.P r.c) fun j => ?_)
  refine yields_any (P := fun r : Ready ρ => Peak ρ.P r.c) _ fun _ => ?_
  refine yields_any _ fun _ => ?_
  refine yields_any _ fun ⟨_, c⟩ => ?_
  refine yields_any _ fun _ => ?_
  exact yields_bind (yields_test fun t => yields_pure (ad _ _ t.1))
theorem sound_answer (ad : ∀ I c, ρ.admits I c → Peak ρ.P c) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (m : Move ρ) (s : State ρ)
    (hs : Sound s) : Leaves (fun r => Sound r.2) (answer D i a x m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => hs) _)
  | ask c => exact leaves_map (leaves_all (fun _ => hs) _)
  | deal rest => show Sound (Prod.snd (ite _ _ _)); split_ifs <;> exact hs
  | name gid => show Sound (ite _ _ _); split_ifs <;> exact hs
  | commit =>
    show Leaves _ (s.gid.elim _ _)
    cases s.gid with
    | none => exact hs
    | some gid =>
      refine leaves_map (leaves_all (fun r => ⟨hs.1, fun u hu => (List.mem_append.1 hu).elim (hs.2 u) fun hu => ?_⟩) _)
      cases r with
      | none => exact nomatch hu
      | some r => exact List.mem_singleton.1 hu ▸ trivial
  | «open» h list S =>
    rw [answer]
    refine sound_take (D := D) hs h fun u _ => ?_
    cases u with
    | committed u =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun _ => s.books.att + ρ.K ≤ ρ.Qa ∧ s.books.Holds ρ.ns) ?_ fun v t =>
        yields_pure ⟨hs.1.tail (.open _ t.1 t.2), peaked_set hs.2 h trivial⟩)
      exact yields_bind (yields_test fun t => yields_all (fun _ => t.2) _)
    | _ => exact yields_failure
  | refine h sds es =>
    rw [answer]
    refine sound_take (D := D) hs h fun u _ => ?_
    cases u with
    | opened u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨hs.1, peaked_set hs.2 h trivial⟩
    | _ => exact yields_failure
  | reveal h msg live =>
    rw [answer]
    refine sound_take (D := D) hs h fun u _ => ?_
    cases u with
    | refined u => exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨hs.1, peaked_set hs.2 h trivial⟩
    | _ => exact yields_failure
  | sign h sds =>
    rw [answer]
    refine sound_take (D := D) hs h fun u _ => ?_
    cases u with
    | revealed u =>
      exact yields_any _ fun gid => yields_bind (yields_mono (sign_peaked ad _ gid x u sds) fun r hr =>
        yields_pure ⟨hs.1, peaked_set hs.2 h hr⟩)
    | _ => exact yields_failure
  | respond h j =>
    rw [answer]
    refine sound_take (D := D) hs h fun u hu => ?_
    cases u with
    | flagged first ready =>
      exact yields_bind (yields_need fun r hr => yields_bind (yields_test fun t => yields_pure ⟨hs.1.tail (.answer _ _ _ _ t (hu j r hr)), hs.2⟩))
    | _ => exact yields_failure
  | expire h => exact leaves_map (sound_take hs h fun _ _ => yields_failure)
end Counts

theorem booksKeep : BooksKeep := fun _ L => ⟨fun _ => Books.within_of_reach L, fun ad _ i a x p =>
  Counts.leaves_mono (Counts.leaves_serve (Counts.sound_answer ad i a x) p ⟨.refl, fun _ h => nomatch h⟩) fun _ h => h.1⟩
end RimeCapped
