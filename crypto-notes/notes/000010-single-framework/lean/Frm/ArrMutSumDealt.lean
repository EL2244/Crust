import Frm.ArrMutKept
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {K : Type} [CommRing K]

abbrev DlA (K : Type) := (Fin 3 × Sum.Act Unit Unit K) ⊕ (((Lss.Dlv (Fin 3) (Fin 3) (Lab Unit Unit) K K ⊕
  (Fin 3 × Sum.GReq (Fin 3) (Lab Unit Unit) K K)) ⊕ ((((Nat × Fin 3) ⊕ (Nat ⊕ K)) ⊕ Unit) ⊕ Sum.Naming (Fin 3) (Lab Unit Unit) K K)) ⊕ Empty)
/-- Create record 1 and read the share z of the corrupt party 2. Party 0 approves for the set [0, 1], begins and sends its message
y; the guess is c y + c' z. -/
def earlyD (c c' : K) : Prog (SH (Fin 3) Unit Empty ⊕ DlA K) (SB Unit Empty ⊕ SumC 3 K) Unit :=
  .ask (.inr (.inr (.inl (.inr (.inl (.inl (.inr (.inl 1)))))))) fun _ => .ask (.inr (.inr (.inl (.inr (.inl (.inl (.inl (1, 2)))))))) fun b =>
  .ask (.inl (.approve (0, (), some [0, 1]))) fun _ => .ask (.inr (.inl (0, .begin () ()))) fun _ =>
  .ask (.inr (.inr (.inl (.inl (.inr (0, rq [0, 1] fun v => v 1)))))) fun a =>
  .ask (.inr (.inr (.inl (.inr (.inl (.inl (.inr (.inr (match a, b with
    | .inr (.inr (.inl (.inl (.inr (some y))))), .inr (.inr (.inl (.inr (.inl (.inl (.inl (some z))))))) => c * y + c' * z 2
    | _, _ => 0))))))))) fun _ => .ret ()
theorem earlyD_wins (S : Lss.Par (Fin 3) (Fin 3) K) (co) (P : Pol (Fin 3)) (B : BoxPar (Fin 3) K K) (Q') (d : Dist K) (U : Dist (Nat → K))
    (hU : U.mass = 1) (c c' : K) (hP : P.cor 0 = false) (hB : B.cor = fun i => i == 2) (ok : P.ok [0, 1]) (hQ : Q' (rq [0, 1] fun v => v 1))
    (adm : B.adm [1] fun v => v 1) (hr : S.rows 0 = [0])
    (hc : ∀ x ρ, c * (co [0, 1] (0, 0) * Dl.plain S x ρ 0 0 + 0 + 0) + c' * Dl.plain S x ρ 2 2 = x) :
    ((check 0 (earlyD c c')).out (Sum.schemeS (prog (X := K) true [1] [0, 1] (one fun v => v 1) (0 : K)) Sum.first P []
      (Sum.padEngineAll S co B Q' (.pure 0) (Dl.dealerG S B.cor U (keptBorn d fun x _ => x)))).sys).E ind = d.mass := by
  unfold rq at hQ
  have hc' : ∀ x ρ, c * (Mod.smul (co [0, 1] (0, 0)) (Dl.plain S x ρ 0 0) + 0 + 0) + c' * Dl.plain S x ρ 2 2 = x := hc
  simp [check, earlyD, Prog.out, Sum.schemeS, Sum.runS, Sum.padEngineAll, Sum.summers, Res.sys, Proto.on, Res.par, oracle, wrap, Prog.run,
    Prog.map, Prog.bind, kept, keptBorn, Dl.dealerG, Dl.dealerAt, Dl.gH, Dl.gA, Dl.ensure, inL, inR, call, Dist.map, hP, Sum.party, put, prog, Sum.infos,
    Sum.sumH, Sum.sumN, Lss.paH, Lss.onCall, Lss.who, Lss.tags, read1, readAll, rd, Cache.keep, Approved, ok, Sum.advance, Sum.vals, one, HP.prog,
    Sum.first, Sum.req, hB, hQ, adm, Sum.GReq.Ok, rq, Sum.padsAll, Lss.lookup, Sum.Last, Sum.keys, Sum.piece, Lss.Par.ent, hr,
    Cache.val, Lss.msum, hc', E_const, hU]
/-- **Sums need uniform pads, also on the dealer of uniform sharings.** -/
theorem sumOpen_dealt (E : Env sumOpen K K K) (hp : E.pad = .pure 0) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    let Γ := prog (X := K) true [1] [(0 : Fin 3), (1 : Fin 3)] (one fun v => v 1) (0 : K)
    let S := kept (Fin 3) (unif u) fun x _ => x
    ∀ σ δ, Realizes δ (Dl.onDealer outside E S (keptBorn _ _) Γ [] u (fun e => Form.noConfusion e) fun e => Form.noConfusion e).R σ
      (ideal Γ (target _ outside) 0 [] S) → 1 - (u.length : Rat)⁻¹ ≤ δ := by
  intro Γ S σ δ h
  have k := h.trans (kept_ideal _ _ Γ _ 0)
  rw [Rat.add_zero] at k
  obtain ⟨c, hc⟩ := weight E
  let y := Sum.coOf (sh sumOpen outside E) [(0 : Fin 3), (1 : Fin 3)] ((0 : Fin 3), (0 : Fin 3))
  refine fails true [1] _ 0 0 (unif u) (L := [((0 : Fin 3), (), some [0, 1])]) (0 : Fin 3)
    (T := earlyD c (-(c * y * E.pt (0 : Fin 3) * E.inv (2 : Fin 3)))) (by simp [earlyD, Only, okH, any]) ?_ ?_ k
  · exact hidden true [1] _ 0 0 (unif u) (Safe := fun _ _ => False) (Spent := fun _ => False) (unif_guess hn) (natInv_nonneg _)
      (fun _ _ _ k => k.elim) (fun e _ i _ s => (not_signed (fun a m => List.mem_singleton.1 (i.appr a m)) s).elim) _ ⟨nofun, nofun, nofun⟩
  · refine le_of_eq' (Eq.symm (Eq.trans ?_ (mass_unif hu)))
    have := earlyD_wins (sh sumOpen outside E) (Sum.coOf (sh sumOpen outside E)) (pol sumOpen outside)
      (par sumOpen outside K fun _ => False) (Plain sumOpen) (unif u) (Lss.coins K (unif u) 1) (Lss.coins_mass (mass_unif hu) 1) c
      (-(c * y * E.pt (0 : Fin 3) * E.inv (2 : Fin 3))) (congrFun cor_outside (0 : Fin 3)) cor_outside ⟨nd01, Nat.le_refl 2⟩
      ⟨rfl, nd01, Nat.le_refl 2⟩ (lin_at (List.mem_singleton.2 rfl)) rfl fun x ρ => by
        have s : (sh sumOpen outside E).share (fun _ => 0) (1 : K) (0 : Fin 3) (0 : Fin 3) =
            1 * 0 + (E.pt (0 : Fin 3) ^ 1 * 0 + 0) + (1 + (E.pt (0 : Fin 3) ^ 1 * (0 - E.inv (2 : Fin 3) * 1) + 0)) * 1 :=
          if_pos (List.mem_singleton.2 rfl)
        have p : ∀ i : Fin 3, Dl.plain (sh sumOpen outside E) x ρ i i = 1 * x + (E.pt i ^ 1 * ρ 0 + 0) := fun i =>
          if_pos (List.mem_singleton.2 rfl)
        have a : ∀ p r j t s a b : K, j * r = 1 → c * (y * s + 0 + 0) = 1 → s = 1 * 0 + (p ^ 1 * 0 + 0) + (1 + (p ^ 1 * (0 - j * 1) + 0)) * 1 →
            a = 1 * x + (p ^ 1 * t + 0) → b = 1 * x + (r ^ 1 * t + 0) → c * (y * a + 0 + 0) + -(c * y * p * j) * b = x := by
          intro p r j t s a b h1 h2 h3 h4 h5; grind
        exact a _ _ _ _ _ _ _ (E.unit (2 : Fin 3)) (hc 1) s (p 0) (p 2)
    rw [← hp] at this; exact this

end Frm.Arr.Mut
