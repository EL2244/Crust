import Proof.Left.Under
import Proof.Dsa.Keys
/-! # The contracts of the routines do not depend on the bytes past the end of a string -/
namespace PQ
open Top

theorem bang_same {i i' : List Bytes} {D : List Nat} (e : ∀ j ∉ D, i[j]? = i'[j]?) {j} (h : j ∉ D) : i[j]! = i'[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, e j h]

theorem ignores_none {μ : Meaning} (h : μ.sig.overrun.isEmpty = true) : μ.Ignores μ.sig.overrun := List.isEmpty_iff.1 h ▸ μ.ignores_nil

theorem wipe_ignores [Perm] (a n) : ((Common.wipe a n).meaning 0).Ignores ((Common.wipe a n).meaning 0).sig.overrun := ignores_none rfl
theorem memcmp_ignores (n) : (memcmp n).Ignores (memcmp n).sig.overrun := ignores_none rfl
theorem spoil_ignores (n) : (spoil n).Ignores (spoil n).sig.overrun := fun _ _ _ _ _ _ _ _ => trivial

namespace Kem

def PE.avoids (j : Nat) : PE → Bool
  | .cbd _ k | .expand _ k | .decode12 k => k != j
  | .ntt e | .inv e => e.avoids j
  | .add a b | .sub a b => a.avoids j && b.avoids j
  | _ => true

def Job.avoids (J : Job) (j : Nat) : Bool :=
  (match J.ins[j]? with | some (.form _) => false | _ => true) &&
    match J.out with
    | .form _ e | .pack12 e | .squeeze _ e => e.avoids j
    | .unpack => j != 0

theorem PE.eval_same {i i' : List Bytes} {D : List Nat} (h : ∀ j ∉ D, i[j]? = i'[j]?) (g) : ∀ {e : PE}, (∀ j ∈ D, e.avoids j = true) → e.eval g i = e.eval g i'
  | .held _, _ | .dot .., _ => rfl
  | .cbd _ k, a | .expand _ k, a | .decode12 k, a => by rw [eval, eval, bang_same h fun m => by simpa [avoids] using a k m]
  | .ntt e, a | .inv e, a => by rw [eval, eval, eval_same h g (e := e) a]
  | .add .., a | .sub .., a => by
    simp only [avoids, Bool.and_eq_true] at a
    rw [eval, eval, eval_same h g fun j m => (a j m).1, eval_same h g fun j m => (a j m).2]

theorem jobs_ignore {T s Js D} (h : ∀ j ∈ D, ∀ J ∈ Js, Job.avoids J j = true) : (jobs T s Js).Ignores D := fun i i' o _ _ _ e p J hJ g given => by
  have a := fun j m => Bool.and_eq_true_iff.1 (h j m J hJ)
  have := p J hJ g fun j s f => bang_same e (fun m => by simpa [f] using (a j m).1) ▸ given j s f
  have b := fun j m => (a j m).2
  cases c : J.out <;> simp only [c, Out.Is] at this b ⊢
  any_goals rwa [← PE.eval_same e g b]
  rwa [← bang_same e fun m => by simpa using b 0 m]

def Call.blunt (T : Target) (s : Nat) (c : Call) : Bool :=
  let D := (@Call.meaning Spec.Keccak.onLanes T s c).sig.overrun
  match c with
  | .jobs Js => D.all fun j => Js.all (·.avoids j)
  | .sample _ => D.all [2].contains
  | _ => D.isEmpty

def Build.blunt (B : Build) : Bool := B.calls.all fun e => e.2.1.blunt B.L.T e.2.2

variable [Perm]

theorem Call.ignores {T s} {c : Call} (h : c.blunt T s = true) : (c.meaning T s).Ignores (c.meaning T s).sig.overrun := by
  cases c with
  | jobs Js => exact jobs_ignore fun j m => List.all_eq_true.1 (List.all_eq_true.1 h j m)
  | sample b =>
    refine Meaning.Ignores.mono (fun i i' o _ _ _ e p => ?_) h
    simp only [meaning, Kem.sample] at p ⊢
    rwa [← bang_same e (j := 0) (by decide), ← bang_same e (j := 1) (by decide), ← bang_same e (j := 3) (by decide)]
  | _ => exact ignores_none (sig_eq .. ▸ h)

theorem Build.ignores {B : Build} (h : B.blunt = true) (f μ) (r : B.Routines f μ) : μ.Ignores μ.sig.overrun := by
  rcases r.cases with ⟨i, x, e, -, rfl⟩ | ⟨-, n, rfl⟩ | ⟨-, n, rfl⟩
  exacts [Call.ignores (List.all_eq_true.1 h x (List.mem_of_getElem? e)), wipe_ignores _ _, memcmp_ignores n]

end Kem

namespace Dsa

def Own.skipped : Own → List Nat
  | .sample _ | .eta _ => [2]
  | .packEta _ | .nttSmall | .maskNtt _ | .z .. | .maskWith _ => [1]
  | .keyRow n => [2 * (setOf n).l + 1]
  | _ => []

def Build.blunt (B : Build) : Bool :=
  B.own.all (fun e => (@Own.meaning Spec.Keccak.onLanes B.T B.stack e.2).sig.overrun.all e.2.skipped.contains) &&
    B.commons.all fun e => (@Common.meaning Spec.Keccak.onLanes e.2.2 e.2.1).sig.overrun.isEmpty

variable [Perm]

theorem Own.ignores (T s) (c : Own) : (c.meaning T s).Ignores c.skipped := fun i i' o a b d e p => by
  have q := fun j => bang_same e (j := j)
  cases c with
  | sample | eta =>
    simp only [meaning, Dsa.sample, Dsa.eta, Appends] at p ⊢
    rwa [← q 0 (by simp [skipped]), ← q 1 (by simp [skipped]), ← q 3 (by simp [skipped])]
  | packEta | nttSmall | maskNtt =>
    simp only [meaning, Meaning.total, Dsa.packEta, Dsa.nttSmall, Dsa.maskNtt] at p ⊢
    rwa [← q 0 (by simp [skipped])]
  | z =>
    have : i.drop 2 = i'.drop 2 := List.ext_getElem? fun j => by simpa using e (2 + j) (by simp [skipped]; omega)
    simp only [meaning, Meaning.total, Dsa.z] at p ⊢
    rwa [← q 0 (by simp [skipped]), ← this]
  | maskWith log =>
    have (l : List Bytes) : (l.take 2)[0]! = l[0]! := take_at (by decide)
    have n : (Dsa.maskNtt T s (2 ^ log)).sig.inSizes.length = 2 := rfl
    simp only [meaning, carrying, n] at p ⊢
    simp only [Dsa.maskNtt, this] at p ⊢
    rwa [← q 0 (by simp [skipped]), ← q 2 (by simp [skipped]), ← q (2 + 1) (by simp [skipped])]
  | keyRow n =>
    simp only [skipped, List.mem_singleton] at e q
    have t1 : i.take (setOf n).l = i'.take (setOf n).l := List.ext_getElem? fun j => by
      simp only [List.getElem?_take]; split
      · exact e _ (by omega)
      · rfl
    have t2 : (i.drop (setOf n).l).take (setOf n).l = (i'.drop (setOf n).l).take (setOf n).l := List.ext_getElem? fun j => by
      simp only [List.getElem?_take, List.getElem?_drop]; split
      · exact e _ (by omega)
      · rfl
    simp only [meaning, Meaning.total, Dsa.keyRow, Row, matrix] at p ⊢
    rwa [← q _ (by omega), ← t1, ← t2]
  | _ => exact Meaning.ignores_nil _ i i' o a b d e p

theorem Build.ignores {B : Build} (h : B.blunt = true) (f μ) (r : B.Routines f μ) : μ.Ignores μ.sig.overrun := by
  simp only [Build.blunt, Bool.and_eq_true, List.all_eq_true (l := B.own), List.all_eq_true (l := B.commons)] at h
  cases r with
  | @own x m => exact (Own.ignores _ _ _).mono (by have := h.1 x m; cases c : x.2 <;> rw [c] at this <;> exact this)
  | pool m => exact ignores_none (Common.sig_eq .. ▸ h.2 _ m)
  | wipe => exact wipe_ignores _ _
  | memcmp => exact memcmp_ignores _
  | spoil => exact spoil_ignores _
  | verify => exact ignores_none rfl

end Dsa

theorem Sha3.Pair.ignores [Perm] (N : Sha3.Pair) (f μ) (r : N.Routines f μ) : μ.Ignores μ.sig.overrun := by
  obtain ⟨n, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := r <;> exact ignores_none rfl

end PQ
