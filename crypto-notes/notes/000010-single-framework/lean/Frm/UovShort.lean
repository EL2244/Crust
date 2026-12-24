import Frm.KeyJoin
namespace Frm.Key
open Skel Skel.Dist Comp Lean.Grind Frm.Std
set_option linter.unusedSectionVars false

/-- Stored values: salt, M, v', and the oil map (in the key record). -/
abbrev MX (Sa Mat V Oil : Type) := Sa × Mat × V × Oil
structure Mayo (Sa Mat T U V Oil Pk HY : Type) where
  gen : Dist (MX Sa Mat V Oil)
  pub : MX Sa Mat V Oil → Pk
  P : Pk → V → T
  /-- the distribution of vinegar and kernel element -/
  draw : MX Sa Mat V Oil → Dist (V × U)
  pinv : MX Sa Mat V Oil → V → T → U
  mat : MX Sa Mat V Oil → V → Mat
  salt : Dist Sa
  tgt : HY → T
  app : Mat → T → V
  oil : Oil → U → V
variable {Sa Mat T U V Oil Pk HY : Type}
structure Mayo.Ok (M : Mayo Sa Mat T U V Oil Pk HY) (K : Type) [CommRing K] [Mod K Mat] [Mod K T] [Mod K U] [Mod K V] : Prop where
  app_l : ∀ a b (r : K) t, M.app (a + Mod.smul r b) t = M.app a t + Mod.smul r (M.app b t)
  oil_r : ∀ o x y, M.oil o (x + y) = M.oil o x + M.oil o y
  pinv_r : ∀ k v t t', M.pinv k v (sub K t t') = sub K (M.pinv k v t) (M.pinv k v t')
  mat : ∀ k v t, M.app (M.mat k v) t = M.oil k.2.2.2 (M.pinv k v t)

namespace Mayo
variable (M : Mayo Sa Mat T U V Oil Pk HY) (K : Type) [CommRing K] [Mod K Sa] [Mod K Mat] [Mod K T] [Mod K U] [Mod K V] [Mod K Oil]
  {Pt In : Type}
/-- The single-party signer. -/
def alg : Alg (MX Sa Mat V Oil) (Pk ⊕ List Pt) In (Sa × V) (In × Sa) HY where
  gen := M.gen
  pub k := .inl (M.pub k)
  eval k m := .coin M.salt fun s => .ask (m, s) fun y => .coin (M.draw k) fun d =>
    .ret (s, d.1 + M.oil k.2.2.2 (M.pinv k d.1 (sub K (M.tgt y) (M.P (M.pub k) d.1)) + d.2))
def slot (k : MX Sa Mat V Oil) : Dist (MX Sa Mat V Oil) := M.salt.bind fun s => (M.draw k).map fun d =>
  (s, M.mat k d.1, d.1 + M.oil k.2.2.2 (sub K d.2 (M.pinv k d.1 (M.P (M.pub k) d.1))), 0)
def prog : Prg Pt (Pk ⊕ List Pt) In Nat (MX Sa Mat V Oil) (Sa × V) (In × Sa) HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, .inr W] => some W | _ => none
  o0 := 0
  next a _ m vs := match vs with
    | [] => .ret (some fun x => ((x (a + 1)).1, 0))
    | [o] => .ask (m, o.1) fun y => .ret (some fun x => (0, (x (a + 1)).2.2.1 + M.app (x (a + 1)).2.1 (M.tgt y)))
    | _ => .ret none
/-- The two values are the two parts of the signature. -/
def sim (_ : Nat) (_ : List (Pk ⊕ List Pt)) (_ : In) (o : Sa × V) : Prog (In × Sa) HY (List (Sa × V)) := .ret [(o.1, 0), (0, o.2)]

theorem shape : Shape (M.prog K (Pt := Pt) (In := In)) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => Option.some.inj (h'.trans h.symm)⟩
  depth _ _ _ vs h := match vs, h with | _ :: _ :: _, _ => rfl
  reads a _ _ vs := match vs with
    | [] => fun _ e v v' h => by cases e; simp only [h (a + 1) (by simp [prog])]
    | [_] => fun _ _ e v v' h => by cases e; simp only [h (a + 1) (by simp [prog])]
    | _ :: _ :: _ => fun _ e => nomatch e

theorem outSim (h : M.Ok K) (uY : List HY) :
    OutSim (M.prog K (Pt := Pt) (In := In)) (M.alg K) (M.slot K) Sum.inr some 2 uY (sim K) 0 where
  key _ _ _ _ _ e := nomatch e
  slot k a g W m τ _ _ := fun G _ => by
    rw [Rat.add_zero]
    refine le_of_eq' ?_
    simp only [slot, E_bind, E_map, trace, prog, hbind, HP.prog, two, List.nil_append, List.cons_append, E_ask, E_ret, alg,
      Prog.bind, E_coin, sim]
    refine E_congr _ fun s => (E_comm _ _ _).trans (E_congr _ fun y => E_congr _ fun d => ?_)
    rw [h.mat, Mod.add_assoc (K := K), ← h.oil_r, h.pinv_r]
    congr 6; unfold sub
    rw [Mod.add_comm (K := K) _ d.2, Mod.add_assoc (K := K), Mod.add_comm (K := K) (Mod.smul _ _)]

theorem prog_lin (h : M.Ok K) : Maps (M.prog K (Pt := Pt) (In := In)) (Lin K) := fun a _ m vs => by
  have z : ∀ {N : Type} [Mod K N] (r : K), (0 : N) = 0 + Mod.smul r 0 := fun r => by rw [Lss.smul_zero, add_zero K]
  match vs with
  | [] => intro _ e; cases e; exact ⟨fun x y r => Prod.ext rfl (z r), fun v v' h => by simp only [h (a + 1) (by simp [prog])]⟩
  | [_] =>
    intro y _ e; cases e
    refine ⟨fun x w r => Prod.ext (z r) ?_, fun v v' h => by simp only [h (a + 1) (by simp [prog])]⟩
    show (_ + Mod.smul r _) + M.app (_ + Mod.smul r _) _ = (_ + _) + Mod.smul r (_ + _)
    rw [h.app_l, Mod.smul_add, Mod.add_assoc (K := K), Mod.add_assoc (K := K), ← Mod.add_assoc (K := K) (Mod.smul r _),
      Mod.add_comm (K := K) (Mod.smul r _), Mod.add_assoc (K := K)]
  | _ :: _ :: _ => exact fun _ e => nomatch e
end Mayo

end Frm.Key
