import Frm.KeyPoolShare
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Sig
open Frm.Mod (smul)
variable {Pt In X HX HY J K Y α : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

abbrev ShP (Pt In X Y HX HY J α : Type) := Prog
  (SH Pt (J × In) HX ⊕ ((Pt × Act (Nat × J) (J × In)) ⊕ ((BN Pt (Lab (Nat × J) (J × In)) (J → X) (Y × X) ⊕ Std.SA Pt) ⊕ HX)))
  (SB (J → Pub Pt Y) HY ⊕ (Unit ⊕ ((BD Pt (Lab (Nat × J) (J × In)) (J → X) (Y × X) ⊕ ((J → Pub Pt Y) ⊕ Bool)) ⊕ HY))) α
def atSrc (q : Std.SA Pt) (k : ShP Pt In X Y HX HY J α) : ShP Pt In X Y HX HY J α := .ask (.inr (.inr (.inl (.inr q)))) fun _ => k
def atH (x : HX) (k : HY → ShP Pt In X Y HX HY J α) : ShP Pt In X Y HX HY J α :=
  .ask (.inr (.inr (.inr x))) fun h => match h with | .inr (.inr (.inr h)) => k h | _ => Prog.fail
/-- Deliver the last request in the log, and let its party go on. -/
def goOn (a : Nat × J) (m : J × In) (k : ShP Pt In X Y HX HY J α) : ShP Pt In X Y HX HY J α :=
  .ask (.inr (.inr (.inl (.inl .log)))) fun l => match l with
    | .inr (.inr (.inl (.inl (.log (v :: _))))) =>
      .ask (.inr (.inr (.inl (.inl (.allow v.1 v.2.1))))) fun _ => .ask (.inr (.inl (v.1, .next a m))) fun _ => k
    | _ => Prog.fail
/-- The party i approves (j, m) and signs on the slot g. The adversary reads R and z in the log, and keeps the challenge and z. -/
def signOn (p : J → Pub Pt Y) (i : Pt) (g : Nat) (j : J) (m : In) (k : K → X → ShP Pt In X Y HX HY J α) : ShP Pt In X Y HX HY J α :=
  .ask (.inl (.approve (i, (j, m), none))) fun _ => .ask (.inr (.inl (i, .begin (g, j) (j, m)))) fun _ =>
  goOn (g, j) (j, m) <| goOn (g, j) (j, m) <| .ask (.inr (.inr (.inl (.inl .log)))) fun l => match l with
    | .inr (.inr (.inl (.inl (.log (z :: r :: _))))) => atH (S.enc (keyOf 0 (p j)) r.2.2.1 m) fun h => k (S.chal h) z.2.2.2
    | _ => Prog.fail
/-- The attack of slot_once on the parties. -/
def shareRun (i : Pt) (W : List Pt) (j j' : J) (m : Fin 5 → In) : ShP Pt In X Y HX HY J (Pt × (J × In) × Y × X) :=
  atSrc (.give i) <| atSrc (.new 0 W) <| atSrc (.new 1 W) <| atSrc (.hand 0 i) <| atSrc (.hand 1 i) <|
  .ask (.inl (.key i)) fun b => match b with
    | .inl (.key (some p)) => signOn S p i 0 j (m 0) fun a z₁ => signOn S p i 0 j' (m 1) fun b z₂ =>
      signOn S p i 1 j (m 2) fun c z₃ => signOn S p i 1 j' (m 3) fun d z₄ => atH (S.enc (keyOf 0 (p j)) 0 (m 4)) fun h =>
        .ret (i, (j, m 4), 0, smul (S.chal h) (solve a b c d z₁ z₂ z₃ z₄))
    | _ => Prog.fail

set_option maxHeartbeats 2000000 in
/-- **slot_once for the parties over F_open**, in a set with one honest member. -/
theorem slot_once_run {P : Pol Pt} (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (Q : List Pt → Prop) (u : List J) (j0 : J) {j j' : J}
    (hj : j' ≠ j) {m : Fin 5 → In} (hm : ∀ a b, m a = m b → a = b) (he : ∀ y y' r r' a b, S.enc y r a = S.enc y' r' b → a = b) {i W}
    (ok : P.ok W) (hQ : Q W) (hi : P.cor i = false) (hW : i ∈ W) (one : ∀ j ∈ W, P.cor j = false → j = i) (hg : S.gen.mass = 1)
    (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) {β : Rat} (hβ : ∀ c, (unif uY).Pr (fun h => decide (S.chal h = c)) ≤ β) :
    1 - 2 * β ≤ forge P true (fun p m o => S.vf (p m.1) m.2 o) (scheme (perKey (late S) j0) P uY
      ((box (linBox K P.cor Q)).on (poolSrc S.alg 0 u (unif S.uX) mkSlot 2))) (shareRun S i W j j' m) := by
  have ns : ¬ P.Signed true [(i, (j', m 3), none), (i, (j, m 2), none), (i, (j', m 1), none), (i, (j, m 0), none)] (j, m 4) :=
    fun ⟨V, o, g⟩ => by
      obtain ⟨a, b, c⟩ := hP V o
      have n : ∀ b : Fin 5, b ≠ 4 → m 4 ≠ m b := fun b x y => x (hm _ _ y).symm
      rcases g a b c with x | x <;> simp [n] at x
  have ne : ∀ {y y' r r'} {a b : Fin 5}, a ≠ b → S.enc y r (m a) ≠ S.enc y' r' (m b) := fun h e => h (hm _ _ (he _ _ _ _ _ _ e))
  have a0 : Lin K [] fun _ : Nat → J → X => ((0, 0) : Y × X) := ⟨fun _ _ r => Prod.ext (zero_lin r) (zero_lin r), fun _ _ _ => rfl⟩
  have up : ∀ {G} {φ : (Nat → X) → Y × X} (t : J), Lin K G φ → Lin K G fun v : Nat → J → X => φ fun g => v g t := fun t h =>
    ⟨fun x y r => h.lin (fun g => x g t) (fun g => y g t) r, fun _ _ r => h.reads _ _ fun g hg => congrFun (r g hg) _⟩
  have a1 : ∀ t, Lin K [0, 1] fun v : Nat → J → X => ((S.φ (v 1 t), 0) : Y × X) := fun t => up t (lin_com S 0)
  have a2 : ∀ t (c : K), Lin K [0, 1] fun v : Nat → J → X => ((0, v 1 t + smul c (v 0 t)) : Y × X) := fun t c => up t (lin_resp 0 c)
  have a3 : ∀ t, Lin K [0, 2] fun v : Nat → J → X => ((S.φ (v 2 t), 0) : Y × X) := fun t => up t (lin_com S 1)
  have a4 : ∀ t (c : K), Lin K [0, 2] fun v : Nat → J → X => ((0, v 2 t + smul c (v 0 t)) : Y × X) := fun t c => up t (lin_resp 1 c)
  have al : ∀ c r v l a, (∀ j ∈ W, P.cor j = false → BSt.Asked (Pb := J → Pub Pt Y) (L := Lab (Nat × J) (J × In))
      (X := J → X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ j r) ↔ True :=
    fun _ _ v _ _ => iff_true_intro fun j a b => ⟨v, one j a b ▸ List.mem_cons_self⟩
  have as : ∀ c r v l a, BSt.Asked (Pb := J → Pub Pt Y) (L := Lab (Nat × J) (J × In))
      (X := J → X) (O := Y × X) ⟨c, (i, r, v) :: l, a⟩ i r ↔ True := fun _ _ v _ _ => iff_true_intro ⟨v, List.mem_cons_self⟩
  unfold forge Pr
  rw [E_out]
  simp only [scheme, poolSrc, stdSrc, oracle, E_map, E_bind, E_pure]
  refine Lss.le_E (prodF_mass (k := fun _ => S.gen) (fun _ => 0) (fun _ => hg) u) fun k => ?_
  simp (maxSteps := 3000000) [game, shareRun, signOn, goOn, atSrc, atH, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name,
    perKey, pool, many, late, infos, box, call, read1, inR, Cache.keep, ok, hW, Approved, advance, HP.map, HP.prog, opn,
    mkSlot, Sigma.alg, look, linBox, hQ, a0, a1, a2, a3, a4, readAll, lazy, ns, ne, hj, hj.symm, keyOf, Sigma.vf, viaHash, Cache.val, al, as]
  refine Lss.le_E (mass_unif hX) fun x => Lss.le_E (mass_unif hX) fun x' => Rat.le_trans (det_rare hY hβ) <|
    E_mono _ fun a => E_mono _ fun b => E_mono _ fun c => E_mono _ fun d => Lss.le_E (mass_unif hY) fun h => ?_
  by_cases z : S.chal a * S.chal d - S.chal b * S.chal c ≠ 0
  · rw [solve_eq z, decide_eq_true (phi_smul S _ _)]; exact ind_le_one _
  · rw [decide_eq_false z]; exact ind_nonneg _
end Frm.Key
