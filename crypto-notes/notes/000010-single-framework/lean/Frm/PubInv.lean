import Frm.PubDef
import Frm.RunCall
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Frm.Run
variable {Pt Pb L X O σ : Type} {Z : Par X O} {B : BoxPar Pt X O}

def Firm (Z : Par X O) (B : BoxPar Pt X O) (g : Nat) (c : Cache Pb X) : Prop :=
  ∀ φ, Z.ψ g = some φ → B.adm (Z.D g) φ ∧ ∀ d ∈ Z.D g, (c d).isSome = true
theorem ext_val {c c' : Cache Pb X} (e : CExt c c') (x0 : X) {g} (h : (c g).isSome = true) : c'.val x0 g = c.val x0 g := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h; unfold Cache.val; rw [e _ _ hx, hx]
theorem Firm.ext {g} {c c' : Cache Pb X} (h : Firm Z B g c) (e : CExt c c') : Firm Z B g c' :=
  fun φ x => ⟨(h φ x).1, fun d hd => CExt.some e ((h φ x).2 d hd)⟩
theorem Firm.val (hB : B.Reads) {g} {c c' : Cache Pb X} (h : Firm Z B g c) (e : CExt c c') :
    (Z.ψ g).map (· (c'.val B.x0)) = (Z.ψ g).map (· (c.val B.x0)) := by
  cases x : Z.ψ g with
  | none => rfl
  | some φ => exact congrArg some (hB _ _ (h φ x).1 _ _ fun d hd => ext_val e _ ((h φ x).2 d hd))

structure CR (Z : Par X O) (B : BoxPar Pt X O) (got : Pt → Nat → Option O) (c : Cache Pb X) (tk : List (Pt × Nat))
    (co : Cache (Pb × Option O) X) : Prop where
  tk : ∀ i g, (got i g).isSome = true ↔ (Z.ψ g).isSome = true ∧ (i, g) ∈ tk
  gv : ∀ i g, (got i g).isSome = true → got i g = (Z.ψ g).map (· (c.val B.x0)) ∧ Firm Z B g c
  co : ∀ g z, co g = some z → c g = some (z.1.1, z.2) ∧ z.1.2 = (Z.ψ g).map (· (c.val B.x0)) ∧ Firm Z B g c
variable (hB : B.Reads) {got : Pt → Nat → Option O} {c c' : Cache Pb X} {tk : List (Pt × Nat)} {co : Cache (Pb × Option O) X}
include hB in
theorem CR.ext (h : CR Z B got c tk co) (e : CExt c c') : CR Z B got c' tk co where
  tk := h.tk
  gv i g x := ⟨(h.gv i g x).1.trans ((h.gv i g x).2.val hB e).symm, (h.gv i g x).2.ext e⟩
  co g z x := let ⟨a, b, d⟩ := h.co g z x; ⟨e _ _ a, b.trans (d.val hB e).symm, d.ext e⟩
theorem CR.clear (h : CR Z B got c tk co) (i g) : clear Z (got i) g = true ↔ ¬ ((Z.ψ g).isSome = true ∧ (i, g) ∉ tk) := by
  unfold Pub.clear; have := h.tk i g
  cases x : Z.ψ g <;> simp_all
theorem CR.now (h : CR Z B got c tk co) {i g} (k : Pub.clear Z (got i) g = true) :
    got i g = (Z.ψ g).map (· (c.val B.x0)) ∧ Firm Z B g c := by
  by_cases x : (got i g).isSome = true
  · exact h.gv i g x
  · have n : Z.ψ g = none := by unfold Pub.clear at k; cases y : Z.ψ g <;> simp_all
    exact ⟨by rw [n]; simpa using x, fun φ y => by rw [n] at y; cases y⟩
theorem CR.val (h : CR Z B got c tk co) {g} (x : (co g).isSome = true) : co.val B.x0 g = c.val B.x0 g := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 x; unfold Cache.val; rw [hz, (h.co g z hz).1]; rfl

noncomputable def shH (Z : Par X O) (x0 : X) : PSt Pt Pb X → Pt × Nat → SP Pt Pb X (Option ((Pb × Option O) × X) × PSt Pt Pb X) := (shown Z x0).hon
noncomputable def shN (Z : Par X O) (x0 : X) : PSt Pt Pb X → PN Pt → SP Pt Pb X (Option O × PSt Pt Pb X) := (shown (Pb := Pb) Z x0).net
noncomputable def outA (Z : Par X O) (x0 : X) (g : Nat) (r : Option Pb × Cache Pb X) : Option ((Pb × Option O) × X) :=
  r.1.map fun p => ((p, (Z.ψ g).map (· (r.2.val x0))), r.2.val x0 g)
variable (st : Step σ (Pt × Nat) (Option (Pb × X)))
theorem read_open (p : PSt Pt Pb X) (s : σ) {i g} (k : ¬ ((Z.ψ g).isSome = true ∧ (i, g) ∉ p.taken)) (G) :
    ((read1 co i g).run (wrap (shH Z B.x0) st) (p, s)).E G =
      (st s (i, g)).E fun r => G (rd co g (outA Z B.x0 g (rd p.c g r.1)), ({ p with c := (rd p.c g r.1).2 }, r.2)) := by
  have e : shH Z B.x0 p (i, g) = _ := if_neg k
  rw [E_read1, E_wrap, e, E_run_map, E_read1]; rfl
theorem read_shut (p : PSt Pt Pb X) (s : σ) {i g} (k : (Z.ψ g).isSome = true ∧ (i, g) ∉ p.taken) (G) :
    ((read1 co i g).run (wrap (shH Z B.x0) st) (p, s)).E G = G ((none, co), (p, s)) := by
  have e : shH Z B.x0 p (i, g) = _ := if_pos k
  rw [E_read1, E_wrap, e, E_ret]; rfl

include hB in
theorem CR.read (h : CR Z B got c tk co) {i g} (k : Pub.clear Z (got i) g = true) (a : Option (Pb × X)) :
    let r := rd c g a; let r' := rd co g (outA Z B.x0 g r)
    r'.1 = r.1.map (·, got i g) ∧ CR Z B got r.2 tk r'.2 ∧ (r.1.isSome = true → (r'.2 g).isSome = true) := by
  have h' := h.ext hB (rd_ext c g a)
  cases a with
  | none => exact ⟨rfl, h, nofun⟩
  | some x =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keep_some c g x)
    have n := h'.now k
    simp only [rd, outA, hy, Option.map_some] at n h' ⊢
    have v : (c.keep g x).val B.x0 g = y.2 := by unfold Cache.val; rw [hy]; rfl
    cases z : co g with
    | some w =>
      have e : ∀ u, Cache.keep co g u = co := fun u => by unfold Cache.keep; rw [z]; rfl
      obtain ⟨a, b, _⟩ := h'.co g w z
      rw [e, z, n.1, ← b]
      rw [hy] at a; cases a
      exact ⟨rfl, h', fun _ => rfl⟩
    | none =>
      have e : ∀ u, Cache.keep co g u = put co g (some u) := fun u => by unfold Cache.keep; rw [z]; rfl
      rw [e, n.1]
      refine ⟨by simp [put], ⟨h'.tk, h'.gv, fun g' w hw => ?_⟩, fun _ => by simp [put]⟩
      unfold put at hw; split at hw
      · next q => cases hw; subst q; exact ⟨by rw [hy, v], rfl, n.2⟩
      · exact h'.co g' w hw

include hB in
theorem readAll_le (i : Pt) (l : List Nat) (k : ∀ g ∈ l, Pub.clear Z (got i) g = true) (p : PSt Pt Pb X) (s : σ)
    (h : CR Z B got p.c p.taken co) {F F' : _ → Rat}
    (hF : ∀ b d d' t, CExt p.c d → CExt co d' → CR Z B got d p.taken d' → (b = true → ∀ g ∈ l, (d' g).isSome = true) →
      F ((b, d), t) ≤ F' ((b, d'), ({ p with c := d }, t))) :
    ((readAll i l p.c).run st s).E F ≤ ((readAll i l co).run (wrap (shH Z B.x0) st) (p, s)).E F' := by
  induction l generalizing p s co with
  | nil => unfold readAll; rw [E_ret, E_ret]; exact hF _ _ _ _ (CExt.refl _) (CExt.refl _) h fun _ _ x => nomatch x
  | cons g l ih =>
    unfold readAll
    rw [E_run_bind, E_run_bind, E_read1, read_open st p s ((h.clear i g).1 (k g (by simp)))]
    refine E_mono _ fun r => ?_
    obtain ⟨a, b, d⟩ := h.read hB (k g (by simp)) r.1
    dsimp only at a b d ⊢
    rw [a]
    cases o : (rd p.c g r.1).1 with
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]
      exact hF _ _ _ _ (rd_ext _ _ _) (rd_ext _ _ _) b nofun
    | some y =>
      simp only [Option.map_some, Option.isSome_some, if_true]
      refine ih (fun g' x => k g' (by simp [x])) { p with c := (rd p.c g r.1).2 } r.2 b fun b' e e' t x y z w => ?_
      refine hF _ _ _ _ ((rd_ext _ _ _).trans x) ((rd_ext _ _ _).trans y) z fun hb g' m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · exact CExt.some y (d (by rw [o]; rfl))
      · exact w hb g' m

noncomputable def inH (B : BoxPar Pt X O) : BSt Pt Pb (L ⊕ Nat) X O → BH Pt (L ⊕ Nat) X O → SP Pt Pb X (BB Pb O × BSt Pt Pb (L ⊕ Nat) X O) :=
  (box B).hon
theorem in_info (b : BSt Pt Pb (L ⊕ Nat) X O) (s : σ) (i g) (G) : (wrap (inH B) st (b, s) (.info i g)).E G =
    (st s (i, g)).E fun r => G (.pub (rd b.c g r.1).1, ({ b with c := (rd b.c g r.1).2 }, r.2)) := by
  have e : inH B b (.info i g) = (read1 b.c i g).map fun x => (.pub x.1, { b with c := x.2 }) := rfl
  rw [E_wrap, e, E_run_map, E_read1]
include hB in
theorem load_le (i : Pt) (l : List Nat) (k : l.all (Pub.clear Z (got i)) = false) (b : BSt Pt Pb (L ⊕ Nat) X O) (p : PSt Pt Pb X) (s : σ)
    (e : b.c = p.c) (h : CR Z B got p.c p.taken co) {F F' : _ → Rat}
    (hF : ∀ d d' t, CExt p.c d → CExt co d' → CR Z B got d p.taken d' →
      F ((), ({ b with c := d }, t)) ≤ F' ((false, d'), ({ p with c := d }, t))) :
    ((loadAll i (l.takeWhile (Pub.clear Z (got i)))).run (wrap (inH B) st) (b, s)).E F ≤
      ((readAll i l co).run (wrap (shH Z B.x0) st) (p, s)).E F' := by
  induction l generalizing b p s co with
  | nil => cases k
  | cons g l ih =>
    unfold readAll; rw [E_run_bind]
    cases x : Pub.clear Z (got i) g with
    | false =>
      rw [List.takeWhile_cons_of_neg (by simp [x]), read_shut st p s (Classical.not_not.1 fun y => by rw [(h.clear i g).2 y] at x; cases x)]
      simp only [loadAll, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]
      have := hF p.c co s (CExt.refl _) (CExt.refl _) h
      obtain ⟨bc, bl, ba⟩ := b; dsimp only at e; subst e; exact this
    | true =>
      rw [List.takeWhile_cons_of_pos x, read_open st p s ((h.clear i g).1 x)]
      unfold loadAll; rw [E_ask, in_info, e]
      refine E_mono _ fun r => ?_
      obtain ⟨a, b', _⟩ := h.read hB x r.1
      dsimp only at a b' ⊢
      rw [a]
      cases o : (rd p.c g r.1).1 with
      | none =>
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false, E_ret]
        exact hF _ _ _ (rd_ext _ _ _) (rd_ext _ _ _) b'
      | some y =>
        simp only [Option.map_some, Option.isSome_some, if_true]
        exact ih (by simpa [x] using k) { b with c := (rd p.c g r.1).2 } { p with c := (rd p.c g r.1).2 } r.2 rfl b'
          fun d d' t x y z => hF _ _ _ ((rd_ext _ _ _).trans x) ((rd_ext _ _ _).trans y) z

end Frm.Pub
