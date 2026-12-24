import Sylvanite.Spec.Math.Quantum.PrfFamily
import Sylvanite.Proof.Math.Quantum.PrfMake
import Sylvanite.Proof.Math.Quantum.PrfExp
/-! The experiments on the keys of the keys phase see only the public side of their own key. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type} (i : Fin u)

/-- The programs agree until they corrupt key `i`. -/
inductive Till : Adv S u RR M α → Adv S u RR M α → Prop
  | pure (a) : Till (.pure a) (.pure a)
  | sample {γ : Type} (p : PMF γ) (k k') : (∀ b, Till (k b) (k' b)) → Till (.sample p k) (.sample p k')
  | query (x k k') : (∀ r, Till (k r) (k' r)) → Till (.query x k) (.query x k')
  | stop (k k') : Till (.query (.inr (.inr (.corrupt i))) k) (.query (.inr (.inr (.corrupt i))) k')

variable {i}
theorem Till.refl (c : Adv S u RR M α) : Till i c c := by
  induction c with
  | pure a => exact .pure a
  | query x k ih => exact .query _ _ _ ih
  | sample p k ih => exact .sample _ _ _ ih

theorem Till.bind {c c' : Adv S u RR M α} {f f' : α → Adv S u RR M β} (h : Till i c c')
    (hf : ∀ a, Till i (f a) (f' a)) : Till i (c >>= f) (c' >>= f') := by
  induction h with
  | pure a => exact hf a
  | sample p k k' _ ih => exact .sample _ _ _ ih
  | query x k k' _ ih => exact .query _ _ _ ih
  | stop k k' => exact .stop _ _

theorem Till.sim {X σ : Type} {RX : X → Type} {h h' : ∀ x, σ → Adv S u RR M (RX x × σ)}
    (e : ∀ x s, Till i (h x s) (h' x s)) (c : Comp X RX α) (s) : Till i (c.sim h s) (c.sim h' s) := by
  induction c generalizing s with
  | pure a => exact .pure _
  | sample p k ih => exact .sample _ _ _ fun b => ih b s
  | query x k ih => exact (e x s).bind fun o => ih o.1 o.2

theorem Till.cut_eq {c c' : Adv S u RR M α} (h : Till i c c') : cut i c = cut i c' := by
  induction h with
  | pure a => rfl
  | sample p k k' _ ih => exact congrArg (Comp.sample p) (funext ih)
  | stop k k' => simp [cut]
  | query x k k' _ ih => rcases x with o | q | (_ | _ | j) <;> simp only [cut, ih]

end Sylvanite.Suite.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey)

/-- The lists agree, except for the secret side of key `n`. -/
structure Like (n : Fin u) (ks ks' : List (Made C N)) : Prop where
  shown : shown ks = shown ks'
  pub : ∀ j, (key? ks j).map (·.1.1.pub) = (key? ks' j).map (·.1.1.pub)
  off : ∀ j, j ≠ n.1 → key? ks j = key? ks' j

theorem like_blank {ks : List (Made C N)} {n : Fin u} (sk s) :
    Like n (ks.insertIdx n (0, some ((sk, s), T.W.pk (sk.pk, sk.π))))
      (ks.insertIdx n (blank T d sk.pub)) := by
  refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
  · simp only [shown, List.map_insertIdx]; rfl
  · simp only [key?, List.getElem?_insertIdx]; split_ifs <;> rfl
  · simp only [key?, List.getElem?_insertIdx]; split_ifs <;> rfl

namespace Like
variable {n : Fin u} {ks ks' : List (Made C N)} (h : Like n ks ks')
include h

theorem ids : Ids u ks = Ids u ks' := by
  have : ∀ ks : List (Made C N), Ids u ks = fun f => Injective f ∧ ∀ j : Fin u, ∀ p,
      (key? ks j).map (·.1.1.pub) = some p → f j = p.kid := fun ks => by
    funext f
    simp only [Ids, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  simp only [this, h.pub]

theorem distinct : Distinct u ks = Distinct u ks' := by simp only [Distinct, h.ids]

theorem isSome (j : ℕ) : (key? ks j).isSome = (key? ks' j).isSome := by
  simpa using congrArg Option.isSome (h.pub j)

theorem stand (j : Fin u) : (open Classical in if h : Distinct u ks then h.choose j else d.kid) =
    (open Classical in if h : Distinct u ks' then h.choose j else d.kid) := by
  unfold Distinct; rw [h.ids]

theorem pubs : (fun j => (sks u d ks j).pub) = fun j => (sks u d ks' j).pub := by
  funext j
  have := h.pub j
  simp only [sks, h.stand d j]
  cases e : key? ks j <;> cases e' : key? ks' j <;> simp_all

theorem sks_off {j : Fin u} (hj : j ≠ n) : sks u d ks j = sks u d ks' j := by
  simp only [sks, h.stand d j, h.off j fun e => hj (Fin.ext e)]

theorem keys : keysOf (sks u d ks) = keysOf (sks u d ks') :=
  congrArg (fun p : Fin u → (C.suite N).Pub => (⟨fun j => (p j).kid, fun j => (p j).full⟩ :
    Keys (C.suite N) u)) (h.pubs d)

theorem syms : update (symsOf (sks u d ks)) n 0 = update (symsOf (sks u d ks')) n 0 := by
  funext j
  by_cases e : j = n
  · subst e; simp
  · simp only [update_of_ne e]; unfold symsOf; rw [h.sks_off d e]

theorem secs_off {j : Fin u} (hj : j ≠ n) : secs u ks j = secs u ks' j := by
  simp only [secs, h.off j fun e => hj (Fin.ext e)]

theorem advB (X : QExtractor C N u) {M : Reg (TQ C N)} {α} (A₁ sec) :
    advB T X d (M := M) (α := α) A₁ ks sec = QPrf.advB T X d A₁ ks' sec := by
  have e₁ : pos u ks = pos u ks' := funext fun j => by simp only [pos, h.isSome]
  have e₂ : failed u ks = failed u ks' := by
    simp only [failed, ← Option.not_isSome, h.isSome]
  rw [QPrf.advB, QPrf.advB, e₁, e₂, h.pubs d, h.shown]

end Like

theorem cut_advB {X : QExtractor C N u} {dl cm} (hX : X.Sound (C.suite N).RelCl dl cm) {M : Reg (TQ C N)}
    {α} (A₁ ks) {n : Fin u} {sec sec' : Fin u → Bytes} (h : ∀ j, j ≠ n → sec j = sec' j) :
    Suite.QPrf.cut n (advB T X d (M := M) (α := α) A₁ ks sec) =
      Suite.QPrf.cut n (advB T X d A₁ ks sec') := by
  refine Till.cut_eq ((Till.refl _).bind fun _ => ?_)
  unfold extracted
  erw [sim_subst, sim_subst]
  refine Till.sim (fun x s => ?_) _ _
  rcases x with (o | q) | q
  · exact .refl _
  · exact .refl _
  cases q
  case corrupt i =>
    simp only [trans, transC]
    cases pos u ks i with
    | none => exact .refl _
    | some j =>
      by_cases e : j = n
      · subst e
        simp only [Option.elim, callP, liftR, subst_map, subst_ask]
        erw [sim_map, sim_map, sim_ask, hX.pass]
        exact .stop _ _
      · simp only [Option.elim, h j e]; exact .refl _
  all_goals exact .refl _
end Sylvanite.Final.QPrf
