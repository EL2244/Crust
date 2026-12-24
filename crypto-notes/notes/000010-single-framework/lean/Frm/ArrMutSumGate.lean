import Frm.ArrMutSum
import Frm.DlGate
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K U M : Type} [CommRing K] [Mod K M] {D : Dist U} {pad : Dist K} (V : Sum.Cover K U M D pad)

section
variable {Pt L : Type} (γ : Sum.GReq Pt L K K → Nat) (S : Lss.Par Pt Pt K) (co) (B : BoxPar Pt K K) (Q' : Sum.GReq Pt L K K → Prop)
  (d : Dist K) (val : K → Nat → K)
noncomputable def mH : Step (U × (K × Option K)) (Pt × Nat) (Option (Unit × (K × M))) :=
  fun s q => .pure ((rd val s.2 q.2).map fun x => (x.1, (x.2, V.cov s.1 q.2)), s)
noncomputable def mA : Step (U × (K × Option K)) K Unit := fun s v => .pure ((), (s.1, (s.2.1, s.2.2.or (some v))))
noncomputable def lowG := Lss.both (wrap (Lss.dlH S B.cor (B.x0, V.m0)) (mH (Pt := Pt) V val))
  (Sum.paAll (L := Sum.GReq Pt L K K × Bool) (X := K × M) K B.cor pad)
noncomputable def gtH : (Pt → Nat → Option (Sum.GReq Pt L K K)) → Sum.GH Pt L K K → Prog (Sum.GH Pt (Sum.GReq Pt L K K × Bool) (K × M) K)
    (BB Unit K) (BB Unit K × (Pt → Nat → Option (Sum.GReq Pt L K K))) := (Sum.gater V γ B Q').hon
noncomputable def quadH := wrap (Sum.quadH (Pb := Unit) B.cor (Sum.Below V γ B Q')) (lowG (L := L) V S B val)
noncomputable def gateH := wrap (gtH V γ B Q') (quadH V γ S B Q' val)
noncomputable def gateA := Lss.onAdv (N := Empty) (D := Empty) (fun (_ : Pt → Nat → Option (Sum.GReq Pt L K K)) q => q.elim) (quadH V γ S B Q' val)
  (Lss.onAdv (Sum.quadN (K := K) (Pb := Unit) (Sum.locP S co)) (lowG (L := L) V S B val)
    (Lss.both (Lss.onAdv (Lss.dlN Unit S B.cor (B.x0, V.m0)) (mH V val) mA) Sum.adAll))
theorem gate_out {In Sl α : Type} (Γ : Prg Pt Unit In Sl K K Empty Empty) (kind P) (γ) (Q' : Sum.GReq Pt (Lab Sl In) K K → Prop)
    (T : Prog _ _ α) (g) : (T.out (Sum.schemeS Γ kind P [] (Sum.gateEngineAll V γ S co B Q'
      ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault Pt d val))))).sys).E g =
      D.E fun u => d.E fun x => (T.run (stS Γ kind P (gateH V γ S B Q' val) (gateA V γ S co B Q' val)) (fun _ => {}, (fun _ _ => none,
        (fun _ _ => none, fun _ => {}), ((fun _ => none, fun _ => none), (u, (x, none))), (fun _ _ => 0, fun _ => [])), [])).E fun r => g r.1 := by
  have a1 : (Sum.covered V (vault Pt d val)).hon = mH V val := funext fun s => funext fun q => Dl.map_pure' _ _
  have a2 : (Sum.covered V (vault Pt d val)).adv = mA := funext fun s => funext fun q => Dl.map_pure' _ _
  have e0 : (Sum.quadEngineAll K (Sum.locP S co) B.cor (Sum.Below V γ B Q') pad
      ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault Pt d val)))).hon = quadH V γ S B Q' val := by
    show wrap _ (Res.par _ _).hon = _
    rw [Lss.par_hon]; unfold quadH lowG; rw [← a1]; rfl
  have e1 : (Sum.gateEngineAll V γ S co B Q' ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault Pt d val)))).hon =
      gateH V γ S B Q' val := by unfold gateH; rw [← e0]; rfl
  have e2 : (Sum.gateEngineAll V γ S co B Q' ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault Pt d val)))).adv =
      gateA V γ S co B Q' val := by
    refine (Lss.on_adv _ _).trans ?_
    unfold gateA; rw [← e0]
    refine congrArg _ ((Lss.on_adv _ _).trans ?_)
    rw [Lss.par_hon, Lss.par_adv, Lss.on_adv]; unfold lowG; rw [← a1, ← a2]; rfl
  rw [out_S, e1, e2]
  have ci : ∀ F : U × (K × Option K) → Rat, Dist.E (α := U × (K × Option K)) (Sum.covered V (vault Pt d val)).init F =
      D.E fun u => d.E fun x => F (u, (x, none)) := fun F => (E_bind D _ F).trans
    (E_congr _ fun u => (E_map _ _ _).trans (E_map (fun z => ((z, none) : K × Option K)) d _))
  exact (E_map _ _ _).trans ((E_map _ _ _).trans ((par_init _ _ _).trans ((E_map _ _ _).trans ((ci _).trans
    (E_congr _ fun u => E_congr _ fun x => E_pure _ _)))))
end
abbrev LR (K M : Type) := Sum.LReq (Fin 3) (Lab Unit Unit) K M K
abbrev GatA (K M : Type) := (Fin 3 × Sum.Act Unit Unit K) ⊕ ((Empty ⊕ ((Fin 3 × LR K M) ⊕ ((Lss.DN (Fin 3) (K × M) ⊕ K) ⊕
  Sum.Naming (Fin 3) (Sum.GReq (Fin 3) (Lab Unit Unit) K K × Bool) (K × M) K))) ⊕ Empty)
abbrev GatC (K M : Type) := Unit ⊕ ((Empty ⊕ (Option K ⊕ ((Option (Fin 3 → K × M) ⊕ Unit) ⊕ Unit))) ⊕ Empty)
/-- The request of the second step, after the false report 1. -/
noncomputable def second : Sum.GReq (Fin 3) (Lab Unit Unit) K K := ⟨⟨((), (), 2), [0, 1, 2], [1], fun v => v 1⟩, [(fun _ => 0, 1)], false⟩
def msg : SB Unit Empty ⊕ GatC K M → K | .inr (.inr (.inl (.inr (.inl (some y))))) => y | _ => 0
/-- Both honest parties approve, begin and get the false report 1. The guess is the sum of their messages for the request y. -/
def steer (y : LR K M) : Prog (SH (Fin 3) Unit Empty ⊕ GatA K M) (SB Unit Empty ⊕ GatC K M) Unit :=
  .ask (.inl (.approve (0, (), none))) fun _ => .ask (.inl (.approve (1, (), none))) fun _ =>
  .ask (.inr (.inl (0, .begin () ()))) fun _ => .ask (.inr (.inl (1, .begin () ()))) fun _ =>
  .ask (.inr (.inl (0, .report () 1))) fun _ => .ask (.inr (.inl (1, .report () 1))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inl (0, y)))))) fun a => .ask (.inr (.inr (.inl (.inr (.inl (1, y)))))) fun b =>
  .ask (.inr (.inr (.inl (.inr (.inr (.inl (.inr (msg a + msg b)))))))) fun _ => .ret ()
theorem steer_wins (γ) (S : Lss.Par (Fin 3) (Fin 3) K) (co) (P : Pol (Fin 3)) (B : BoxPar (Fin 3) K K) (Q') (d : Dist K)
    (h1 : (1 : K) ≠ 0) (hD : D.mass = 1) (hp : pad.mass = 1) (hP : P.cor = fun i => i == 2) (hB : B.cor = fun i => i == 2) (ok : P.ok [0, 1, 2])
    (hQ : ∀ x : Sum.GReq (Fin 3) (Lab Unit Unit) K K, x.r.W = [0, 1, 2] → x.gate = false → Q' x) (adm : B.adm [1] fun v => v 1)
    (adm0 : B.adm [1] fun _ => 0) (hr : ∀ i, S.rows i = [i]) (hcom : ∀ i, S.com i = 0)
    (hc : ∀ z : K × M, co [0, 1, 2] (0, 0) * (S.share (fun _ => 0) z 0 0).1 + co [0, 1, 2] (1, 1) * (S.share (fun _ => 0) z 1 1).1 = z.1) :
    ((check 0 (steer (Sum.tr V γ second true))).out (Sum.schemeS (prog (X := K) true [1] [0, 1, 2] leak (0 : K)) (fun _ => .sum) P []
      (Sum.gateEngineAll V γ S co B Q' ((Lss.deal S B.cor (B.x0, V.m0)).on (Sum.covered V (vault (Fin 3) d fun x _ => x))))).sys).E ind = d.mass := by
  rw [gate_out]
  refine (E_congr _ fun u => E_congr _ fun x => ?_).trans ((E_const D d.mass).trans (by rw [hD, Rat.one_mul]))
  have bel : ∀ x : Sum.GReq (Fin 3) (Lab Unit Unit) K K, x.r.W = [0, 1, 2] → x.gate = false → x.Ok B →
      Sum.Below V γ B Q' (Sum.tr V γ x true) := fun x a b c => ⟨x, true, rfl, hQ x a b, c⟩
  have b1 := bel ⟨⟨((), (), 1), [0, 1, 2], [1], fun _ => 0⟩, [], false⟩ rfl rfl ⟨adm0, nofun⟩
  have b2 := bel second rfl rfl ⟨adm, fun c m => by rw [List.mem_singleton.1 m]; exact adm0⟩
  unfold second at b2
  have ne : ∀ x y : Sum.GReq (Fin 3) (Lab Unit Unit) K K, Sum.tr V γ x true = Sum.tr V γ y true ↔ x = y := fun x y =>
    ⟨fun h => congrArg (·.r.lab.1) h, fun h => h ▸ rfl⟩
  have t1 : ∀ x b, (Sum.tr V γ x b).r.W = x.r.W := fun _ _ => rfl
  have t2 : ∀ x b, (Sum.tr V γ x b).r.G = x.r.G := fun _ _ => rfl
  have t3 : ∀ x v, x.gate = false → (Sum.tr V γ x true).r.fn v = x.r.fn fun g => (v g).1 := fun x v h => by simp [Sum.tr, h]
  simp [check, steer, msg, second, Prog.bind, E_ask, E_ret, s_appr, s_act, s_adv, s_key, hP, Sum.party, put, prog, Sum.infos, E_run_bind, E_run_map,
    both_l, gateH, gateA, gtH, Sum.gater, quadH, lowG, E_wrap, Sum.quadH, Sum.quadN, Lss.E_bothL, Lss.E_bothR, read1, readAll,
    Lss.dlH_eq, mH, mA, rd, Cache.keep, Approved, ok, Sum.advance, Sum.vals, leak, HP.prog, Sum.req, hB, hQ, adm, adm0, Sum.GReq.Ok, Sum.Live,
    onAdv_l, onAdv_r, E_call, Sum.paAll, Sum.padsAll, Lss.lookup, Sum.Last, Sum.keys, Sum.piece, Sum.locP, hr, Cache.val, Lss.Vis.at,
    Lss.msum, h1, b1, b2, ne, t1, t2, t3, Lss.Vis.fix, Sum.corSum, hcom]
  have ar : ∀ a s b t p : K, a * s + b * t = x → a * s + 0 + p + (b * t + 0 + (-1 * (p + 0) + -1 * (0 + 0))) = x := by
    intro a s b t p h; grind
  refine (E_congr (g := fun _ => 1) _ fun p => ?_).trans hp
  rw [if_pos (by exact ar _ _ _ _ p (hc (x, V.cov u 1)))]; simp [E_ret]
/-- Conditional release among three parties, one corrupt, for a program that is not suited to it. -/
def gateBare : Arr := ⟨⟨true, false, false, false, true, false⟩, .gated, .covers, 3, 3, 1, 1, 0, 3, false⟩
def third : World gateBare := ⟨[(2 : Fin 3)], [], Nat.le_refl 1, Nat.zero_le _⟩
theorem cor_third : cor gateBare third = fun i : Fin 3 => i == 2 := funext fun (i : Fin 3) =>
  Bool.eq_iff_iff.2 ((cor_iff third i).trans (List.mem_singleton.trans (beq_iff_eq (a := i) (b := 2)).symm))
theorem nd012 : [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)].Nodup := by simp
theorem adds (E : Env gateBare K K K) (z : K × M) :
    Sum.coM (sh gateBare third E) [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] ((0 : Fin 3), (0 : Fin 3)) *
      ((sh gateBare third E).share (fun _ => 0) z (0 : Fin 3) (0 : Fin 3)).1 +
    Sum.coM (sh gateBare third E) [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] ((1 : Fin 3), (1 : Fin 3)) *
      ((sh gateBare third E).share (fun _ => 0) z (1 : Fin 3) (1 : Fin 3)).1 = z.1 := by
  obtain ⟨-, k, -, ⟨h1, h2⟩, -⟩ := Sum.shamir_mult (L := Unit) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => 1) (inv := E.inv)
    (bad := fun _ => [(2 : Fin 3)]) (fun i j n _ => E.apart i j n) (Q' := fun x => x.r.W = [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)])
    (fun x h => ⟨h ▸ nd012, 0, fun _ _ => rfl, h ▸ Nat.le_refl 3⟩) ⟨⟨(), [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)], [], fun _ => 0⟩, [], false⟩ rfl
  have s : ∀ i, ((sh gateBare third E).share (fun _ => 0) z i i).1 =
      1 * 0 + (E.pt i ^ 1 * 0 + 0) + (1 + (E.pt i ^ 1 * (0 - E.inv (2 : Fin 3) * 1) + 0)) * z.1 := fun i =>
    congrArg Prod.fst (if_pos (List.mem_singleton.2 rfl))
  have a : ∀ x y w p q r i s t : K, i * r = 1 → x * 1 + (y * 1 + (w * 1 + 0)) = 1 → x * p ^ 1 + (y * q ^ 1 + (w * r ^ 1 + 0)) = 0 →
      s = 1 * 0 + (p ^ 1 * 0 + 0) + (1 + (p ^ 1 * (0 - i * 1) + 0)) * z.1 → t = 1 * 0 + (q ^ 1 * 0 + 0) + (1 + (q ^ 1 * (0 - i * 1) + 0)) * z.1 →
      x * s + y * t = z.1 := by intro x y w p q r i s t a b c d e; grind
  exact a _ _ _ _ _ _ _ _ _ (E.unit (2 : Fin 3)) h1 (h2 0 Nat.one_pos) (s _) (s _)
/-- **Conditional release needs masks.** With both steps as plain sums, a false report opens the value. -/
theorem gateBare_breaks (h1 : (1 : K) ≠ 0) (E : Env gateBare K K K) (G : Gate gateBare K Unit Unit K K E.pad) (hk : G.kind = fun _ => .sum)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    Breaks gateBare third E (prog (X := K) true [1] [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] leak (0 : K)) []
      (vault _ (unif u) fun x _ => x) (fun _ => G) (1 - (u.length : Rat)⁻¹) :=
  ⟨leak_fits (a := gateBare) rfl _, fun σ δ h => by
    letI := G.mod
    refine fails true [1] _ 0 0 (unif u) (L := [((0 : Fin 3), (), none), ((1 : Fin 3), (), none)]) (0 : Fin 3)
      (T := steer (Sum.tr G.V G.at' second true)) (by simp [steer, Only, okH]) (leak_hidden hn _ _ _ _) (le_of_eq' (Eq.symm (Eq.trans ?_ (mass_unif hu)))) h
    have := steer_wins G.V G.at' (sh gateBare third E) (Sum.coM (sh gateBare third E)) (pol gateBare third)
      (par gateBare third K fun _ => False) (Sum.GateSets G.V G.at' (fun _ => 0) (fun _ => 1) G.set) (unif u) h1 G.mass (E.flat rfl).mass
      cor_third cor_third ⟨nd012, Nat.le_refl 3⟩ (fun x a b => ⟨a ▸ nd012, ⟨0, fun _ _ => rfl, a ▸ Nat.le_refl 3⟩, fun c => nomatch b.symm.trans c⟩)
      (lin_at (List.mem_singleton.2 rfl)) lin_zero (fun _ => rfl) (fun _ => rfl) (adds E)
    rw [← hk] at this; exact this⟩

end Frm.Arr.Mut
