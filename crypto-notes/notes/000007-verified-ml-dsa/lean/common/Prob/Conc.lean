import Prob.Dom
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog

abbrev Hist (Q A : Type) := List (Q × A)

section
variable {Q A α : Type} [DecidableEq A]

def post (S : Sys Q A) : Hist Q A → Dist S.σ
  | [] => S.init
  | (q, a) :: h => (post S h).bind (fun s =>
      (S.step s q).bind (fun r => if r.1 = a then Dist.pure r.2 else Dist.zero))

def beh (S : Sys Q A) (h : Hist Q A) : Rat := (post S h).mass

theorem beh_nonneg (S : Sys Q A) (h : Hist Q A) : 0 ≤ beh S h := (post S h).mass_nonneg

theorem E_post_cons (S : Sys Q A) (q : Q) (a : A) (h : Hist Q A) (G : S.σ → Rat) :
    (post S ((q, a) :: h)).E G
      = (post S h).E (fun s => (S.step s q).E (fun r => if r.1 = a then G r.2 else 0)) := by
  simp only [post, E_bind]
  exact E_congr _ (fun s => E_congr _ (fun r => by split <;> simp))

def treeE (uA : List A) (p : Hist Q A → Rat) : Prog Q A α → Hist Q A → (α → Rat) → Rat
  | .ret x, h, f => p h * f x
  | .ask q k, h, f => lsum uA (fun a => treeE uA p (k a) ((q, a) :: h) f)
  | .coin d k, h, f => d.E (fun b => treeE uA p (k b) h f)

theorem E_run_post {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA) (S : Sys Q A)
    (T : Prog Q A α) (h : Hist Q A) (f : α → Rat) :
    (post S h).E (fun s => (T.run S.step s).E (fun r => f r.1)) = treeE uA (beh S) T h f := by
  induction T generalizing h with
  | ret x => simp only [run, E_pure, treeE, beh]; exact E_const _ _
  | ask q k ih =>
    simp only [run, E_bind, treeE]
    have h1 : ∀ a, treeE uA (beh S) (k a) ((q, a) :: h) f
        = (post S h).E (fun s => (S.step s q).E (fun r =>
            if r.1 = a then ((k a).run S.step r.2).E (fun r => f r.1) else 0)) :=
      fun a => by rw [← ih a, E_post_cons]
    rw [lsum_congr (fun a _ => h1 a), ← E_lsum]
    apply E_congr; intro s
    rw [← E_lsum]
    apply E_congr; intro r
    exact (lsum_ite_eq hn (hA r.1) (fun a => ((k a).run S.step r.2).E (fun r => f r.1))).symm
  | coin d k ih =>
    simp only [run, E_bind, treeE]
    rw [E_comm]; exact E_congr _ (fun b => ih b h)

theorem E_out {uA : List A} (hn : uA.Nodup) (hA : ∀ a, a ∈ uA) (S : Sys Q A)
    (T : Prog Q A α) (f : α → Rat) : (T.out S).E f = treeE uA (beh S) T [] f := by
  rw [← E_run_post hn hA]; simp [out, post]

end

end Skel
