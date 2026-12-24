import Refine.MoulinMajorityFull.Proof.CoordinatorLateRest
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteBlame (taking)
variable {G : Setup} {α β ι : Type} {X : Tables}

theorem ends_unique {p : Play G α} {a b} (h : Ends X p a) (h' : Ends X p b) : a = b := by
  induction h with
  | ret a => cases h'; rfl
  | ora _ ih => cases h' with | ora h' => exact ih h'
  | fn _ ih => cases h' with | fn h' => exact ih h'
theorem evals_unique {p : ByteBlame.Coordinator G α} {a b} (h : Evals X p a) (h' : Evals X p b) : a = b :=
  congrArg Prod.fst (ends_unique (h ([], ∅)) (h' _))
theorem evals_ora (z : Ora) : Evals X (ByteBlame.oracles (G := G) (call z)) (X.ora z) := fun _ => .ora (.ret _)
theorem computes_gAt (w y) : Computes X (gAt w y) (X.gOf w y) := computes_fn _
theorem computes_hashAt (w y) : Computes X (hashAt w y) (X.hashed w y) := (computes_fn _).map _
theorem evals_mapM {f : ι → ByteBlame.Coordinator G α} {v : ι → α} (l : List ι) (h : ∀ x ∈ l, Evals X (f x) (v x)) : Evals X (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact evals_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind ((ih fun x m => h x (by simp [m])).bind (evals_pure _))
theorem computes_mapM {f : ι → Prg α} {v : ι → α} (l : List ι) (h : ∀ x ∈ l, Computes X (f x) (v x)) : Computes X (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact computes_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind ((ih fun x m => h x (by simp [m])).bind (computes_pure _))
theorem evals_each : ∀ (n : ℕ) {f : Fin n → ByteBlame.Coordinator G α} {v : Fin n → α}, (∀ x, Evals X (f x) (v x)) → Evals X (each n f) v
  | 0, _, _, _ => by rw [each]; exact (funext fun i => i.elim0 : Fin.elim0 = _) ▸ evals_pure _
  | n + 1, f, v, h => by
    rw [each]
    exact (h 0).bind ((evals_each n fun x => h x.succ).bind (Fin.cons_self_tail v ▸ evals_pure _))
theorem computes_each : ∀ (n : ℕ) {f : Fin n → Prg α} {v : Fin n → α}, (∀ x, Computes X (f x) (v x)) → Computes X (each n f) v
  | 0, _, _, _ => by rw [each]; exact (funext fun i => i.elim0 : Fin.elim0 = _) ▸ computes_pure _
  | n + 1, f, v, h => by
    rw [each]
    exact (h 0).bind ((computes_each n fun x => h x.succ).bind (Fin.cons_self_tail v ▸ computes_pure _))
theorem filterM_cons {M : Type → Type 1} [Monad M] [LawfulMonad M] (f : ι → M Bool) (a : ι) (l : List ι) :
    (a :: l).filterM f = f a >>= fun b => (fun r => if b then a :: r else r) <$> l.filterM f := by
  have aux (l : List ι) : ∀ acc, List.filterAuxM f l acc = (· ++ acc) <$> List.filterAuxM f l [] := by
    induction l with
    | nil => intro acc; simp [List.filterAuxM]
    | cons a l ih =>
      intro acc
      simp only [List.filterAuxM, map_eq_pure_bind, LawfulMonad.bind_assoc]
      congr; funext b
      rw [ih, ih (cond b [a] [])]
      cases b <;> simp
  simp only [List.filterM, List.filterAuxM, LawfulMonad.bind_assoc]
  congr; funext b
  rw [aux]
  cases b <;> simp
theorem evals_filterM {f : ι → ByteBlame.Coordinator G Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Evals X (f x) (v x)) :
    Evals X (l.filterM f) (l.filter v) := by
  induction l with
  | nil => exact evals_pure _
  | cons a l ih =>
    rw [filterM_cons, List.filter_cons]
    exact (h a (by simp)).bind ((ih fun x m => h x (by simp [m])).map _)
theorem computes_filterM {f : ι → Prg Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Computes X (f x) (v x)) :
    Computes X (l.filterM f) (l.filter v) := by
  induction l with
  | nil => exact computes_pure _
  | cons a l ih =>
    rw [filterM_cons, List.filter_cons]
    exact (h a (by simp)).bind ((ih fun x m => h x (by simp [m])).map _)
theorem asked_filterM {f : ι → Prg Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Computes X (f x) (v x)) :
    ∀ x ∈ l, asked X (f x).run (taped []) ⊆ asked X (l.filterM f).run (taped []) := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    intro x m
    rw [filterM_cons, (h a (by simp)).asked_bind]
    rcases List.mem_cons.1 m with rfl | m
    · exact List.subset_append_right _ _
    · have c := computes_filterM l fun x m => h x (by simp [m])
      rw [map_eq_pure_bind, c.asked_bind]
      exact List.Subset.trans (List.Subset.trans (ih (fun x m => h x (by simp [m])) x m) (List.subset_append_right _ _)) (List.subset_append_left _ _)
theorem evals_anyM {f : ι → ByteBlame.Coordinator G Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Evals X (f x) (v x)) :
    Evals X (l.anyM f) (l.any v) := by
  induction l with
  | nil => exact evals_pure _
  | cons a l ih =>
    rw [List.anyM, List.any_cons]
    refine (h a (by simp)).bind ?_
    cases v a
    exacts [ih fun x m => h x (by simp [m]), evals_pure _]
theorem computes_anyM {f : ι → Prg Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Computes X (f x) (v x)) :
    Computes X (l.anyM f) (l.any v) := by
  induction l with
  | nil => exact computes_pure _
  | cons a l ih =>
    rw [List.anyM, List.any_cons]
    refine (h a (by simp)).bind ?_
    cases v a
    exacts [ih fun x m => h x (by simp [m]), computes_pure _]
theorem asked_anyM {f : ι → Prg Bool} {v : ι → Bool} (l : List ι) (h : ∀ x ∈ l, Computes X (f x) (v x)) (no : l.any v = false) :
    ∀ x ∈ l, asked X (f x).run (taped []) ⊆ asked X (l.anyM f).run (taped []) := by
  induction l with
  | nil => nofun
  | cons a l ih =>
    intro x m
    rw [List.any_cons, Bool.or_eq_false_iff] at no
    rw [List.anyM, (h a (by simp)).asked_bind, no.1]
    rcases List.mem_cons.1 m with rfl | m
    · exact List.subset_append_right _ _
    · exact List.Subset.trans (ih (fun x m => h x (by simp [m])) no.2 x m) (List.subset_append_left _ _)

def took (X : Tables) (l : Link G) (v : ByteBlame.View G) : Link G × Broadcast G × Cut G :=
  let x := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
  let rid := if l.n = 0 then X.hashed "rid" (l.parts ++ l.task.partyList.map x.bytes) else l.sid
  let l : Link G := { l with sid := rid, n := l.n + 1, digest := X.hashed "view" [if l.n = 0 then rid else l.digest, v.common] }
  let a := if l.n = 3 then X.gOf "audit" [rid, x.word] else 0
  let r := l.common x ⟨fun _ => [], [], [], [], []⟩ a v.common
  ({ l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }, r, x)
theorem evals_taking (l : Link G) (v) : Evals X (taking l v) (took X l v) := by
  unfold taking
  by_cases h0 : l.n = 0
  · rw [if_pos h0]
    refine (evals_hashAt _ _).bind ((evals_hashAt _ _).bind ?_)
    simp only [h0, zero_add, OfNat.one_ne_ofNat, if_false]
    refine (evals_pure _).bind ?_
    simp only [took, h0, zero_add, OfNat.one_ne_ofNat, if_false, if_true]
    exact evals_pure _
  · rw [if_neg h0]
    refine (evals_pure _).bind ((evals_hashAt _ _).bind ?_)
    by_cases h3 : l.n + 1 = 3
    · rw [if_pos h3]
      refine (evals_gAt _ _).bind ?_
      simp only [took, h0, h3, if_false, if_true]
      exact evals_pure _
    · rw [if_neg h3]
      refine (evals_pure _).bind ?_
      simp only [took, h0, h3, if_false]
      exact evals_pure _
theorem took_eq {l : Link G} {v y} (h : Evals X (taking l v) y) : y = took X l v := evals_unique h (evals_taking l v)
end Refine.MoulinMajorityFull.Coordinator.Early
