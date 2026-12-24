import Frm.ArrMutSumGate
import Frm.ArrWorld
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K U M : Type} [CommRing K] [Mod K M] {D : Dist U} {pad : Dist K} (V : Sum.Cover K U M D pad)

/-- For values that are marked neither finite nor a vector space, a setting may have pads 0. -/
noncomputable def openEnv {F : Type} [Field F] (a : Arr) (hv : a.cls.vectorSpace = false) (hf : a.cls.finiteValues = false) (pt : Fin a.N → F)
    (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) : Env a F F F where
  pt := pt
  inv i := (pt i)⁻¹
  unit i := by have := h0 i; grind
  apart i j h := ⟨(pt i - pt j)⁻¹, by have := h1 i j h; grind⟩
  keys _ := .pure fun _ _ _ => 0
  eps _ := 0
  coins := .pure (fun _ => none, none)
  pad := .pure 0
  mac h := nomatch hv.symm.trans h
  flat h := nomatch hf.symm.trans h

/-- One sum of shares of degree 0, with one corrupt party. -/
def sumFew : Arr := ⟨⟨true, true, false, false, true, false⟩, .sum, .pads, 2, 2, 0, 1, 0, 2, false⟩

def firstReq : Sum.GReq (Fin 3) (Lab Unit Unit) K K := ⟨⟨((), (), 1), [0, 1, 2], [1], fun v => v 1⟩, [], false⟩
/-- Party 0 approves, begins and sends its message y for the request r; the guess is c y. -/
def soon (c : K) (r : LR K M) : Prog (SH (Fin 3) Unit Empty ⊕ GatA K M) (SB Unit Empty ⊕ GatC K M) Unit :=
  .ask (.inl (.approve (0, (), none))) fun _ => .ask (.inr (.inl (0, .begin () ()))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inl (0, r)))))) fun a => .ask (.inr (.inr (.inl (.inr (.inr (.inl (.inr (c * msg a)))))))) fun _ => .ret ()
theorem soon_wins (γ kind) (S : Lss.Par (Fin 3) (Fin 3) K) (co) (P : Pol (Fin 3)) (B : BoxPar (Fin 3) K K) (Q') (d : Dist K) (c : K)
    (hk : kind 1 = Sum.Kind.sum) (hD : D.mass = 1) (hp : pad = .pure 0) (hP : P.cor = fun i => i == 2) (hB : B.cor = fun i => i == 2)
    (ok : P.ok [0, 1, 2]) (hQ : Q' firstReq) (adm : B.adm [1] fun v => v 1) (hr : ∀ i, S.rows i = [i])
    (hc : ∀ z : K × M, c * (co [0, 1, 2] (0, 0) * (S.share (fun _ => 0) z 0 0).1 + 0 + 0) = z.1) :
    ((check 0 (soon c (Sum.tr V γ firstReq true))).out (Sum.schemeS (prog (X := K) true [1] [0, 1, 2] (one fun v => v 1) (0 : K)) kind P []
      (Sum.gateEngineAll V γ S co B Q' ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault (Fin 3) d fun x _ => x))))).sys).E ind = d.mass := by
  subst hp
  rw [gate_out]
  refine (E_congr _ fun u => E_congr _ fun x => ?_).trans ((E_const D d.mass).trans (by rw [hD, Rat.one_mul]))
  have b1 : Sum.Below V γ B Q' (Sum.tr V γ firstReq true) := ⟨_, true, rfl, hQ, adm, nofun⟩
  unfold firstReq at b1 hQ
  have t1 : ∀ x b, (Sum.tr V γ x b).r.W = x.r.W := fun _ _ => rfl
  have t2 : ∀ x b, (Sum.tr V γ x b).r.G = x.r.G := fun _ _ => rfl
  have t3 : ∀ x v, x.gate = false → (Sum.tr V γ x true).r.fn v = x.r.fn fun g => (v g).1 := fun x v h => by simp [Sum.tr, h]
  have two : ∃ j : Fin 3, ¬j = 2 ∧ ¬j = 0 := ⟨1, by decide⟩
  simp [check, soon, msg, firstReq, Prog.bind, E_ask, E_ret, s_appr, s_act, s_adv, s_key, hP, Sum.party, put, prog, Sum.infos, E_run_bind, E_run_map,
    both_l, gateH, gateA, gtH, Sum.gater, quadH, lowG, E_wrap, Sum.quadH, Sum.quadN, Lss.E_bothL, Lss.E_bothR, read1, readAll,
    Lss.dlH_eq, mH, mA, rd, Cache.keep, Approved, ok, Sum.advance, Sum.vals, one, HP.prog, Sum.req, hB, hQ, adm, Sum.GReq.Ok, Sum.Live,
    onAdv_l, onAdv_r, E_call, Sum.paAll, Sum.padsAll, Lss.lookup, Sum.Last, Sum.keys, Sum.piece, Sum.locP, hr, Cache.val, Lss.Vis.at,
    Lss.msum, hk, b1, t1, t2, t3]
  rw [if_pos (by exact hc (x, V.cov u 1))]; simp [E_ret]
/-- Conditional release among three parties, one corrupt, for values that are not finite. -/
def gateOpen : Arr := ⟨⟨true, true, true, false, false, false⟩, .gated, .covers, 3, 3, 1, 1, 0, 3, false⟩
def third' : World gateOpen := ⟨[(2 : Fin 3)], [], Nat.le_refl 1, Nat.zero_le _⟩
theorem opens (E : Env gateOpen K K K) (z : K × M) : E.inv (1 : Fin 3) * (E.pt (1 : Fin 3) - E.pt (0 : Fin 3)) *
    (Sum.coM (sh gateOpen third' E) [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] ((0 : Fin 3), (0 : Fin 3)) *
      ((sh gateOpen third' E).share (fun _ => 0) z (0 : Fin 3) (0 : Fin 3)).1 + 0 + 0) = z.1 := by
  obtain ⟨-, k, -, ⟨h1, h2⟩, -, h3⟩ := Sum.shamir_mult (L := Unit) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => 1) (inv := E.inv)
    (bad := fun _ => [(2 : Fin 3)]) (fun i j n _ => E.apart i j n) (Q' := fun x => x.r.W = [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)])
    (fun x h => ⟨h ▸ nd012, 0, fun _ _ => rfl, h ▸ Nat.le_refl 3⟩) ⟨⟨(), [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)], [], fun _ => 0⟩, [], false⟩ rfl
  have s : ((sh gateOpen third' E).share (fun _ => 0) z (0 : Fin 3) (0 : Fin 3)).1 =
      1 * 0 + (E.pt (0 : Fin 3) ^ 1 * 0 + 0) + (1 + (E.pt (0 : Fin 3) ^ 1 * (0 - E.inv (2 : Fin 3) * 1) + 0)) * z.1 :=
    congrArg Prod.fst (if_pos (List.mem_singleton.2 rfl))
  have a : ∀ x y w p q r i j s : K, i * r = 1 → j * q = 1 → x * 1 + (y * 1 + (w * 1 + 0)) = 1 → x * p ^ 1 + (y * q ^ 1 + (w * r ^ 1 + 0)) = 0 →
      x * p ^ 1 * p ^ 1 + (y * q ^ 1 * q ^ 1 + (w * r ^ 1 * r ^ 1 + 0)) = 0 →
      s = 1 * 0 + (p ^ 1 * 0 + 0) + (1 + (p ^ 1 * (0 - i * 1) + 0)) * z.1 → j * (q - p) * (x * s + 0 + 0) = z.1 := by
    intro x y w p q r i j s a b c d e f; grind
  exact a _ _ _ _ _ _ _ _ _ (E.unit (2 : Fin 3)) (E.unit (1 : Fin 3)) h1 (h2 0 Nat.one_pos) (h3 0 0 Nat.one_pos Nat.one_pos) s
theorem all_three {W : List (Fin 3)} (nd : W.Nodup) (len : 3 ≤ W.length) : (1 : Fin 3) ∈ W := Classical.byContradiction fun n => by
  have := count_in (p := fun i => decide (i ∈ W)) (l := [(0 : Fin 3), 2]) nd fun i k => by
    have k := _root_.of_decide_eq_true k
    match i, k with
    | ⟨0, _⟩, _ => exact List.mem_cons_self
    | ⟨1, _⟩, k => exact absurd k n
    | ⟨2, _⟩, _ => exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [List.filter_eq_self.2 fun _ k => _root_.decide_eq_true k] at this
  exact absurd (Nat.le_trans len this) (by decide)
/-- **Conditional release needs uniform pads.** With pads 0, the first honest message shows the value before the input is accepted. -/
theorem gateOpen_breaks (E : Env gateOpen K K K) (hp : E.pad = .pure 0) (G : Gate gateOpen K Unit Unit K K E.pad) (hk : G.kind 1 = .sum)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    Breaks gateOpen third' E (prog (X := K) true [1] [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] (one fun v => v 1) (0 : K)) []
      (vault _ (unif u) fun x _ => x) (fun _ => G) (1 - (u.length : Rat)⁻¹) :=
  ⟨one_fits rfl _ (lin_at (List.mem_singleton.2 rfl)), fun σ δ h => by
    letI := G.mod
    have c : cor gateOpen third' = fun i : Fin 3 => i == 2 := cor_third
    refine fails true [1] _ 0 0 (unif u) (L := [((0 : Fin 3), (), none)]) (0 : Fin 3)
      (T := soon (E.inv (1 : Fin 3) * (E.pt (1 : Fin 3) - E.pt (0 : Fin 3))) (Sum.tr G.V G.at' firstReq true)) (by simp [soon, Only, okH]) ?_
      (le_of_eq' (Eq.symm (Eq.trans ?_ (mass_unif hu)))) h
    · refine hidden true [1] _ 0 0 (unif u) (Safe := fun _ _ => False) (Spent := fun _ => False) (unif_guess hn) (natInv_nonneg _)
        (fun _ _ _ k => k.elim) (fun e _ i _ ⟨W, ok, g⟩ => False.elim ?_) _ ⟨nofun, nofun, nofun⟩
      have ok : Big gateOpen W := ok
      rcases g (1 : Fin 3) (all_three ok.1 ok.2) (congrFun c (1 : Fin 3)) with k | k <;>
        exact absurd (congrArg Prod.fst (List.mem_singleton.1 (i.appr _ k))) (show (1 : Fin 3) ≠ 0 by decide)
    · exact soon_wins G.V G.at' G.kind (sh gateOpen third' E) (Sum.coM (sh gateOpen third' E)) (pol gateOpen third')
        (par gateOpen third' K fun _ => False) (Sum.GateSets G.V G.at' (fun _ => 0) (fun _ => 1) G.set) (unif u)
        (E.inv (1 : Fin 3) * (E.pt (1 : Fin 3) - E.pt (0 : Fin 3))) hk G.mass hp c c
        ⟨nd012, Nat.le_refl 3⟩ ⟨nd012, ⟨0, fun _ _ => rfl, Nat.le_refl 3⟩, nofun⟩ (lin_at (List.mem_singleton.2 rfl)) (fun _ => rfl)
        (opens E)⟩

end Frm.Arr.Mut
