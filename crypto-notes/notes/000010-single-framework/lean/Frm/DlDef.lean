import Frm.LssLaw
import Frm.StdDef
namespace Frm.Dl
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Std
variable {Pt R K Pb X : Type} [CommRing K] [Mod K X]

/-- The rows of i in the plain sharing of x with the coins ρ. It reads the matrix only. -/
noncomputable def plain (S : Par Pt R K) (x : X) (ρ : Nat → X) (i : Pt) : R → X := fun k => if k ∈ S.rows i then S.row 0 x ρ k else 0
structure DSt (Pt X : Type) where
  s : SSt Pt X
  co : Nat → Option (Nat → X) := fun _ => none
/-- Draw the coins of record g, if it has none. -/
noncomputable def ensure (U : Dist (Nat → X)) (co : Nat → Option (Nat → X)) (g : Nat) : Dist (Nat → Option (Nat → X)) :=
  if co g = none then U.map fun ρ => put co g (some ρ) else .pure co
/-- **The dealer.** It draws the key's coins at the first give or corrupt peek of record 0, and a slot's coins when the slot is drawn. Only peek, the view of a corrupt party,
reads cor. -/
noncomputable def dealer (S : Par Pt R K) (cor : Pt → Bool) (U : Dist (Nat → X)) (gen : Dist X) (pub : X → Pb) (D : X → Dist X)
    (mk : List Pt → Pb) (n : Nat) : Src Pt Pb (R → X) ((Nat × Pt) ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) where
  σ := DSt Pt X
  init := (stdSrc gen pub D mk n).init.map fun s => ⟨s, fun _ => none⟩
  hon t q := ((stdSrc gen pub D mk n).hon t.s q).map fun r =>
    (r.1.map fun z => (z.1, plain S z.2 ((t.co q.2).getD fun _ => 0) q.1), t)
  adv t q := match q with
    | .inl (0, j) => if cor j then (ensure U t.co 0).map fun co =>
        (.inl (some (plain S t.s.k ((co 0).getD fun _ => 0) j)), ⟨t.s, co⟩) else .pure (.inl none, t)
    | .inl (g + 1, j) => .pure (.inl (if cor j then (t.s.slot g).map fun z => plain S z.2 ((t.co (g + 1)).getD fun _ => 0) j
        else none), t)
    | .inr (.give i) => (ensure U t.co 0).map fun co => (.inr (.inr true), ⟨{ t.s with given := i :: t.s.given }, co⟩)
    | .inr (.new g W) => if g < n ∧ t.s.slot g = none then (D t.s.k).bind fun x => U.map fun ρ =>
        (.inr (.inr true), ⟨{ t.s with slot := put t.s.slot g (some (W, x)) }, put t.co (g + 1) (some ρ)⟩)
        else .pure (.inr (.inr false), t)
    | .inr a => ((stdSrc gen pub D mk n).adv t.s a).map fun r => (.inr r.1, ⟨r.2, t.co⟩)

abbrev SP' (Pt R Pb X α : Type) := Prog (DN Pt X ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) α
/-- Draw a sharing of 0 for record g and set it, once. -/
noncomputable def setUp (U : Dist (Nat → X)) (l : List Nat) (g : Nat) : SP' Pt R Pb X (List Nat) :=
  if g ∈ l then .ret l else .coin U fun ρ => .ask (.inl (.set g 0 ρ)) fun _ => .ret (g :: l)
noncomputable def simD (cor : Pt → Bool) (U : Dist (Nat → X)) :
    Simu ((Nat × Pt) ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) (DN Pt X ⊕ SA Pt) (Option (R → X) ⊕ (Pb ⊕ Bool)) where
  τ := List Nat
  t0 := []
  step l q := match q with
    | .inl (0, j) => if cor j then (setUp U l 0).bind fun l' => .ask (.inl (.peek 0 j)) fun a => .ret (a, l') else .ret (.inl none, l)
    | .inl (g + 1, j) => if cor j = true ∧ g + 1 ∈ l then .ask (.inl (.peek (g + 1) j)) fun a => .ret (a, l) else .ret (.inl none, l)
    | .inr (.give i) => (setUp U l 0).bind fun l' => .ask (.inr (.give i)) fun a => .ret (a, l')
    | .inr (.new g W) => .ask (.inr (.new g W)) fun a => match a with
      | .inr (.inr true) => (setUp U l (g + 1)).map fun l' => (a, l')
      | _ => .ret (a, l)
    | .inr a => .ask (.inr a) fun c => .ret (c, l)
def shift (K : Type) [CommRing K] [Mod K X] (n : Nat) (a ρ : Nat → X) : Nat → X := fun j => if j < n then ρ j + a j else ρ j
/-- A shift of the coins by κ x keeps their distribution. -/
def Fair (S : Par Pt R K) (U : Dist (Nat → X)) : Prop := ∀ (x : X) (G : (Nat → X) → Rat),
  U.E G = U.E fun ρ => G (shift K (S.dim 0) (fun j => Mod.smul (S.κ 0 j) x) ρ)

theorem unif_shift {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (a : X) (f : X → Rat) :
    (unif u).E f = (unif u).E fun y => f (y + a) := by
  have p : (u.map (· + a)).Perm u := by
    refine (List.perm_ext_iff_of_nodup (List.pairwise_map.2 (hn.imp fun h e => h (add_cancel (K := K) e))) hn).2 fun y => ?_
    refine ⟨fun _ => hm y, fun _ => List.mem_map.2 ⟨y + Mod.smul (-1 : K) a, hm _, ?_⟩⟩
    rw [Mod.add_assoc (K := K), Mod.add_comm (K := K) _ a, add_neg, madd_zero]
  rw [E_unif, E_unif, ← Unif.lsum_perm' p f, Skel.lsum_map]
theorem coins_flat {d : Dist X} (hd : ∀ a f, d.E f = d.E fun y => f (y + a)) (a : Nat → X) (n : Nat) :
    ∀ F : (Nat → X) → Rat, (coins K d n).E F = (coins K d n).E fun ρ => F (shift K n a ρ) := by
  induction n with
  | zero => intro F; simp only [coins, E_pure]; rfl
  | succ n ih =>
    intro F
    simp only [coins, E_bind, E_map]
    rw [ih fun ρ => d.E fun y => F (put ρ n y)]
    refine E_congr _ fun ρ => (hd (a n) _).trans (E_congr _ fun y => congrArg F (funext fun j => ?_))
    unfold shift
    by_cases x : j = n
    · rw [x, put_self, put_self, if_pos (Nat.lt_succ_self n)]
    · rw [put_ne _ _ x, put_ne _ _ x]
      by_cases h : j < n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
theorem coins_exact {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (a : Nat → X) (n : Nat) :
    ∀ F : (Nat → X) → Rat, (coins K (unif u) n).E F = (coins K (unif u) n).E fun ρ => F (shift K n a ρ) :=
  coins_flat (unif_shift (K := K) hn hm) a n
/-- Uniform coefficients in a finite module are fair. -/
theorem fair_unif (S : Par Pt R K) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) : Fair S (coins K (unif u) (S.dim 0)) :=
  fun _ G => coins_exact hn hm _ _ G
def Agree (S : Par Pt R K) (x : X) (ρ ρ' : Nat → X) : Prop := ∀ k, S.row 0 x ρ k = S.row 0 0 ρ' k + Mod.smul (S.ell 0 k) x
theorem agree_shift (S : Par Pt R K) (x : X) (ρ : Nat → X) : Agree S x (shift K (S.dim 0) (fun j => Mod.smul (S.κ 0 j) x) ρ) ρ :=
  fun k => by
    rw [row_ell]
    exact congrArg _ (msum_congr fun j hj => by unfold shift; rw [if_pos (List.mem_range.1 hj)])
theorem Agree.share {S : Par Pt R K} (hc : ∀ i, S.com i = 0) {x : X} {ρ ρ'} (h : Agree S x ρ ρ') (i : Pt) :
    plain S x ρ i = S.share ρ' x i := funext fun k => by unfold plain Par.share; rw [hc, h k]
theorem Agree.peek {S : Par Pt R K} (hc : ∀ i, S.com i = 0) {cor : Pt → Bool} (hS : S.Hides cor) {x : X} {ρ ρ'} (h : Agree S x ρ ρ')
    {j : Pt} (hj : cor j = true) (y : X) : plain S x ρ j = S.share ρ' y j := funext fun k => by
  unfold plain Par.share
  by_cases m : k ∈ S.rows j
  · have z := hS j hj k m
    rw [hc] at z
    rw [if_pos m, if_pos m, hc, h k, z, Mod.zero_smul, Mod.zero_smul]
  · rw [if_neg m, if_neg m]

end Frm.Dl
