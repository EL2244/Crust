import Frm.SumStd
import Frm.SumOnce
namespace Frm.Sum
open Skel Skel.Dist Comp Lean.Grind
variable {Pt K P HX HY : Type} [CommRing K] {u : List K}

/-- On the key x and a slot below n with a value r and a mask w: open y = r, then w + y x, then (m − y) x − w. The last two values
add to m x. -/
def three (Pt P HX HY : Type) (n : Nat) : Prg Pt (P ⊕ List Pt) K Nat (K × (Fin 3 → K)) K HX HY where
  once := true
  G a := [0, a + 1]
  W a p := if a < n then p[1]?.bind Sum.getRight? else none
  next a _ m vs := .ret (match vs with
    | [] => some fun v => (v (a + 1)).1
    | [y] => some fun v => (v (a + 1)).2 2 + y * (v 0).1
    | [y, _] => some fun v => (m - y) * (v 0).1 - (v (a + 1)).2 2
    | _ => none)
  o0 := 0
/-- The holder of the key x answers m with m x. -/
def times (gen : Dist K) (pub : K → P) (Pt HX HY : Type) : Alg K (P ⊕ List Pt) K K HX HY := ⟨gen, fun x => .inl (pub x), fun x m => .ret (m * x)⟩
def threeSim (u : List K) (σ : K) : Prog HX HY (List K) := .coin (unif u) fun r => .coin (unif u) fun y => .ret [r, y, σ - y]

theorem three_own (n : Nat) : Own (three (K := K) Pt P HX HY n) twoSums (· + ·) (· + ·) (· + 1) (n + 1) where
  rng a p h := ⟨by
    by_cases e : a < n
    · omega
    · simp [three, e] at h, by simp [three]⟩
  adds a p m vs φ h k y v δ := by
    match vs, h, k, y with
    | [z], _, _, y =>
      cases y
      simp only [shiftV, bumpAt, List.length_cons, List.length_nil, setAt_self, setAt_ne _ _ (Nat.succ_ne_zero a).symm]; grind
    | _ :: _ :: _, _, k, _ => unfold twoSums at k; rw [if_neg (by simp only [List.length_cons]; omega)] at k; cases k
  ign a k a' p m vs φ h y v δ := by
    have one : ∀ g, (shiftV (· + ·) (a + 1) k δ v g).1 = (v g).1 := fun g => by
      unfold shiftV; by_cases e : g = a + 1
      · rw [e, setAt_self]
      · rw [setAt_ne _ _ e]
    have two : vs ≠ [] → (shiftV (· + ·) (a + 1) k δ v (a' + 1)).2 2 = (v (a' + 1)).2 2 := fun z => by
      unfold shiftV; by_cases e : a' = a
      · have := h.resolve_left fun x => x e
        have := List.length_pos_iff.2 z
        rw [e, setAt_self]; exact if_neg (show 2 ≠ k by omega)
      · rw [setAt_ne _ _ fun x => e (Nat.succ.inj x)]
    match vs, y, two with
    | [], y, _ => cases y; exact one _
    | [_], y, two => cases y; simp only [one, two (List.cons_ne_nil _ _)]
    | [_, _], y, two => cases y; simp only [one, two (List.cons_ne_nil _ _)]
    | _ :: _ :: _ :: _, y, _ => cases y
theorem three_shape (n : Nat) : Std.Shape (three (K := K) Pt P HX HY n) some 3 where
  groups _ := rfl
  fresh _ _ e := ⟨rfl, fun _ e' => Option.some.inj (e'.trans e.symm)⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _ :: _, _ => rfl
  reads a p m vs φ e v v' h := by
    have h0 := h 0 (by simp [three])
    have h1 := h (a + 1) (by simp [three])
    match vs, e with
    | [], e => cases e; simp only [h1]
    | [_], e => cases e; simp only [h0, h1]
    | [_, _], e => cases e; simp only [h0, h1]
theorem three_sim (hn : u.Nodup) (hm : ∀ x, x ∈ u) (gen : Dist K) (pub : K → P) (n : Nat) (uY : List HY) :
    Std.OutSim (three Pt P HX HY n) (padAlg (times gen pub Pt HX HY) (row (unif u) 0 3)) (fun _ => both (unif u) (row (unif u) 0 3))
      .inr some 3 uY (fun _ _ _ => threeSim u) 0 where
  key _ _ _ _ _ := nofun
  slot k a g W m τ _ _ := Close.of_eqv fun G => by
    have μ := mass_unif (List.ne_nil_of_mem (hm 0))
    simp only [both, row, E_bind, E_map, Std.trace, three, Std.hbind, HP.prog, E_ret, List.nil_append, List.cons_append, Std.two, padAlg,
      times, Prog.bind, threeSim, E_coin]
    refine E_congr _ fun r => (each_resample μ 0 (show 2 < 3 by decide) _).trans ?_
    simp only [show ((2 : Fin 3) : Nat) = 2 from rfl, setAt_self, E_const, each_mass μ, Rat.one_mul]
    rw [← unif_add hn hm (r * k.1) fun y => G ([r, y, m * k.1 - y], τ)]
    exact E_congr _ fun w => by rw [show (m - r) * k.1 - w = m * k.1 - (w + r * k.1) by grind]
/-- **The premises of masked_cma hold together** for a program whose second step is a plain sum on a reported value: over each
finite ring, for n slots with uniform values and masks, with ε = 0. -/
theorem masked_witness (hn : u.Nodup) (hm : ∀ x, x ∈ u) (gen : Dist K) (pub : K → P) (n : Nat) (uY : List HY) (x0) :
    Std.Shape (three (K := K) Pt P HX HY n) some 3 ∧
    Std.OutSim (three Pt P HX HY n) (padAlg (times gen pub Pt HX HY) (row (unif u) 0 3)) (fun _ => both (unif u) (row (unif u) 0 3))
      .inr some 3 uY (fun _ _ _ => threeSim u) 0 ∧
    Nonempty (Masked (three Pt P HX HY n) twoSums (masks (unif u) 0 (n + 1) 3) beside x0 (unif u)) :=
  have μ := mass_unif (List.ne_nil_of_mem (hm 0))
  ⟨three_shape n, three_sim hn hm gen pub n uY, ⟨(three_own n).masked μ (fun δ G => unif_add hn hm δ G) μ
    (fun y G => by rw [← unif_add hn hm y G]; exact E_congr _ fun δ => congrArg G (by grind)) 0 x0⟩⟩

end Frm.Sum
