import Frm.ArrMutSum
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K : Type} [CommRing K]

/-- The request of the second step among two parties, after the false report 1. -/
noncomputable def again : Sum.GReq (Fin 2) (Lab Unit Unit) K K := ⟨⟨((), (), 2), [0, 1], [1], fun v => v 1⟩, [(fun _ => 0, 1)], false⟩
/-- Party 0 approves, begins, gets the false report 1 and sends its message for the second step, which is the guess. -/
noncomputable def misreport : Prog (SH (Fin 2) Unit Empty ⊕ SumA 2 K) (SB Unit Empty ⊕ SumC 2 K) Unit :=
  .ask (.inl (.approve (0, (), none))) fun _ => .ask (.inr (.inl (0, .begin () ()))) fun _ =>
  .ask (.inr (.inl (0, .report () 1))) fun _ => .ask (.inr (.inr (.inl (.inl (.inr (0, again)))))) fun a =>
  .ask (.inr (.inr (.inl (.inr (.inl (.inl (.inr (match a with | .inr (.inr (.inl (.inl (.inr (some y))))) => y | _ => 0))))))))
    fun _ => .ret ()
theorem misreport_wins (S : Lss.Par (Fin 2) (Fin 2) K) (co) (P : Pol (Fin 2)) (B : BoxPar (Fin 2) K K) (Q') (pad d : Dist K)
    (h1 : (1 : K) ≠ 0) (hP : P.cor = fun i => i == 1) (hB : B.cor = fun i => i == 1) (ok : P.ok [0, 1])
    (hQ : ∀ x : Sum.GReq (Fin 2) (Lab Unit Unit) K K, x.r.W = [0, 1] → x.gate = false → Q' x) (adm : B.adm [1] fun v => v 1)
    (adm0 : B.adm [1] fun _ => 0) (hr : S.rows 0 = [0]) (hc : ∀ x, co [0, 1] (0, 0) * S.share (fun _ => 0) x 0 0 = x) :
    ((check 0 misreport).out (Sum.schemeS (prog (X := K) true [1] [0, 1] leak (0 : K)) (fun _ => .sum) P []
      (Sum.padEngineAll S co B Q' pad ((Lss.deal S B.cor B.x0).on (vault (Fin 2) d fun x _ => x)))).sys).E ind = d.mass := by
  rw [pad_out]
  refine E_congr _ fun x => ?_
  simp [check, misreport, again, Prog.bind, E_ask, E_ret, s_appr, s_act, s_adv, s_key, hP, Sum.party, put, prog, Sum.infos, E_run_bind,
    E_run_map, both_l, padH, padA, low, E_wrap, Sum.sumH, Sum.sumN, Lss.E_bothL, Lss.E_bothR, Lss.paH, Lss.onCall, Lss.who, read1,
    readAll, Lss.dlH_eq, vH, vA, rd, Cache.keep, Approved, ok, Sum.advance, Sum.vals, leak, HP.prog, Sum.req, hB, hQ, adm, adm0,
    Sum.GReq.Ok, onAdv_l, onAdv_r, E_call, Sum.paAll, Sum.padsAll, Lss.lookup, Sum.Last, Sum.keys, Sum.piece, Lss.Par.ent, hr, Cache.val,
    Lss.Vis.at, Lss.msum, h1, Lss.Vis.fix, Sum.corSum]
  have ar : ∀ y : K, y = x → y + 0 + (-1 * 0 + -1 * (0 + 0)) = x := by intro y h; grind
  rw [if_pos (by exact ar _ (hc x))]; simp [E_ret]
/-- Sums under pads among two parties, one corrupt, degree 1, for a program of depth 2. -/
def sumDeep : Arr := ⟨⟨true, false, false, false, true, false⟩, .sum, .pads, 2, 2, 1, 1, 0, 2, false⟩
def other : World sumDeep := ⟨[(1 : Fin 2)], [], Nat.le_refl 1, Nat.zero_le _⟩
theorem cor_other : cor sumDeep other = fun i : Fin 2 => i == 1 := funext fun (i : Fin 2) =>
  Bool.eq_iff_iff.2 ((cor_iff other i).trans (List.mem_singleton.trans (beq_iff_eq (a := i) (b := 1)).symm))
theorem whole (E : Env sumDeep K K K) (x : K) : Sum.coOf (sh sumDeep other E) [(0 : Fin 2), (1 : Fin 2)] ((0 : Fin 2), (0 : Fin 2)) *
    (sh sumDeep other E).share (fun _ => 0) x (0 : Fin 2) (0 : Fin 2) = x := by
  obtain ⟨-, -, k, -, h1, h2⟩ := Sum.shamir_sums (L := Unit) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => 1) (inv := E.inv)
    (bad := fun _ => [(1 : Fin 2)]) (fun i j n _ => E.apart i j n) (Q' := fun x => x.gate = false ∧ x.r.W = [(0 : Fin 2), (1 : Fin 2)])
    (fun x h => ⟨h.1, h.2 ▸ (by simp : [(0 : Fin 2), 1].Nodup), 0, fun _ _ => rfl, h.2 ▸ Nat.le_refl 2⟩) ⟨⟨(), [(0 : Fin 2), (1 : Fin 2)], [], fun _ => 0⟩, [], false⟩ ⟨rfl, rfl⟩
  have s : (sh sumDeep other E).share (fun _ => 0) x (0 : Fin 2) (0 : Fin 2) =
      1 * 0 + (E.pt (0 : Fin 2) ^ 1 * 0 + 0) + (1 + (E.pt (0 : Fin 2) ^ 1 * (0 - E.inv (1 : Fin 2) * 1) + 0)) * x :=
    if_pos (List.mem_singleton.2 rfl)
  have a : ∀ y w p q i s : K, i * q = 1 → y * 1 + (w * 1 + 0) = 1 → y * p ^ 1 + (w * q ^ 1 + 0) = 0 →
      s = 1 * 0 + (p ^ 1 * 0 + 0) + (1 + (p ^ 1 * (0 - i * 1) + 0)) * x → y * s = x := by intro y w p q i s a b c d; grind
  exact a _ _ _ _ _ _ (E.unit (1 : Fin 2)) h1 (h2 0 Nat.one_pos) s
/-- **Depth 1 is needed for security.** If the parties open the second step too as a sum under pads, a false report of the first
value opens a value that the ideal execution hides. -/
theorem sumDeep_breaks (h1 : (1 : K) ≠ 0) (E : Env sumDeep K K K) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    let Γ := prog (X := K) true [1] [(0 : Fin 2), (1 : Fin 2)] leak (0 : K)
    let S := vault (Fin 2) (unif u) fun x _ => x
    Fits sumDeep K (Lin K) Γ ∧ ∀ σ δ, Realizes δ (Sum.schemeS Γ (fun _ => .sum) (pol sumDeep other) []
      (Sum.padEngineAll (sh sumDeep other E) (Sum.coOf (sh sumDeep other E)) (par sumDeep other K fun _ => False) (Plain sumDeep) E.pad
        ((Lss.deal (sh sumDeep other E) (cor sumDeep other) 0).on S))) σ (ideal Γ (pol sumDeep other) 0 [] S) →
      1 - (u.length : Rat)⁻¹ ≤ δ :=
  ⟨leak_fits (a := sumDeep) rfl _, fun σ δ h =>
    fails true [1] _ 0 0 (unif u) (L := [((0 : Fin 2), (), none)]) (0 : Fin 2) (T := misreport) (by simp [misreport, Only, okH])
      (leak_hidden hn _ _ _ _) (le_of_eq' (Eq.symm (Eq.trans (misreport_wins (sh sumDeep other E) (Sum.coOf (sh sumDeep other E))
        (pol sumDeep other) (par sumDeep other K fun _ => False) (Plain sumDeep) E.pad (unif u) h1 cor_other cor_other
        ⟨(by simp : [(0 : Fin 2), 1].Nodup), Nat.le_refl 2⟩ (fun x a b => ⟨b, a ▸ ⟨(by simp : [(0 : Fin 2), 1].Nodup), Nat.le_refl 2⟩⟩) (lin_at (List.mem_singleton.2 rfl)) lin_zero rfl (whole E))
        (mass_unif hu)))) h⟩

theorem row_one {Pt : Type} {pt inv : Pt → K} {g : Nat} {bad} (hu : ∀ i, inv i * pt i = 1) {l : List Pt} (h : l.length ≤ g) {i} (m : i ∈ l) :
    (Lss.shamir (fun _ => 0) (fun _ => g) pt inv bad).row 0 (1 : K) (Lss.coef inv l) i = 0 := by
  show 1 * 1 + Lss.ksum (List.range g) (fun t => pt i ^ (t + 1) * Lss.coef inv l t) = 0
  rw [Semiring.mul_one]; exact (Lss.coef_spec inv l (pt i) g h).2.trans (Lss.vanish_mem m (hu i))
theorem row_zero {Pt : Type} {pt inv : Pt → K} {g : Nat} {bad i} :
    (Lss.shamir (fun _ => 0) (fun _ => g) pt inv bad).row 0 (0 : K) (fun _ => 0) i = 0 := by
  show 1 * 0 + Lss.msum K (List.range g) (fun t => pt i ^ (t + 1) * 0) = 0
  rw [Lss.msum_congr (g := fun _ => 0) fun _ _ => Semiring.mul_zero _, Lss.msum_zero]; grind
/-- **Products need 2g + 1 parties.** On a set of at most 2g parties, no function of the products of the members' shares gives the
product of the two shared values: two sharings of 1 and two sharings of 0 have the same products, all 0. -/
theorem products_few {Pt : Type} {pt inv : Pt → K} {g : Nat} {bad} (h1 : (1 : K) ≠ 0) (hu : ∀ i, inv i * pt i = 1) {W : List Pt}
    (hW : W.length ≤ 2 * g) (c : List K → K) : let S := Lss.shamir (fun _ => 0) (fun _ => g) pt inv bad
    ¬ ∀ x ρ y σ, c (W.map fun i => S.row 0 x ρ i * S.row 0 y σ i) = x * y := by
  intro S h
  have a := h 1 (Lss.coef inv (W.take g)) 1 (Lss.coef inv (W.drop g))
  have b := h 0 (fun _ => 0) 0 fun _ => 0
  rw [List.map_congr_left (g := fun _ => 0) fun i _ => by rw [row_zero, Semiring.mul_zero]] at b
  rw [List.map_congr_left (g := fun _ => 0) fun i m => ?_, b] at a
  · exact h1 (by grind)
  rw [← List.take_append_drop g W] at m
  rcases List.mem_append.1 m with m | m
  · rw [row_one hu (List.length_take_le _ _) m, Semiring.zero_mul]
  · rw [row_one hu (by rw [List.length_drop]; omega) m, Semiring.mul_zero]

/-- **One sum needs g + 1 parties.** No function of the shares of at most g parties gives the shared value. -/
theorem shares_few {Pt : Type} {pt inv : Pt → K} {g : Nat} {bad} (h1 : (1 : K) ≠ 0) (hu : ∀ i, inv i * pt i = 1) {W : List Pt}
    (hW : W.length ≤ g) (c : List K → K) :
    ¬ ∀ x ρ, c (W.map fun i => (Lss.shamir (fun _ => 0) (fun _ => g) pt inv bad).row 0 x ρ i) = x := fun h => by
  have a := h 1 (Lss.coef inv W)
  have b := h 0 fun _ => 0
  rw [List.map_congr_left (g := fun _ => 0) fun i _ => row_zero] at b
  rw [List.map_congr_left (g := fun _ => 0) fun i m => row_one hu hW m, b] at a
  exact h1 a.symm

end Frm.Arr.Mut
