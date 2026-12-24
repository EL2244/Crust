import Frm.KeyEcdsaMove
namespace Frm.Key.Ecdsa
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Inv
variable {Pt K G In HX HY J α : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

abbrev TiP (Pt K G In HX HY J α : Type) := Prog
  (SH Pt (J × In) HX ⊕ ((Pt × Act Nat (J × In)) ⊕ ((BN Pt (Lab Nat (J × In)) (J → V K) (W K G) ⊕ Std.SA Pt) ⊕ HX)))
  (SB (J → PK Pt G) HY ⊕ (Unit ⊕ ((BD Pt (Lab Nat (J × In)) (J → V K) (W K G) ⊕ ((J → PK Pt G) ⊕ Bool)) ⊕ HY))) α
def atSrc (q : Std.SA Pt) (k : TiP Pt K G In HX HY J α) : TiP Pt K G In HX HY J α := .ask (.inr (.inr (.inl (.inr q)))) fun _ => k
/-- Deliver the last request in the log, and let its party go on. -/
def goOn (m : J × In) (k : TiP Pt K G In HX HY J α) : TiP Pt K G In HX HY J α :=
  .ask (.inr (.inr (.inl (.inl .log)))) fun l => match l with
    | .inr (.inr (.inl (.inl (.log (v :: _))))) =>
      .ask (.inr (.inr (.inl (.inl (.allow v.1 v.2.1))))) fun _ => .ask (.inr (.inl (v.1, .next 0 m))) fun _ => k
    | _ => Prog.fail
/-- The party i approves (j1, m) and signs on slot 0. The values in the log are given out as a signature on m under the key j0. -/
def swapRun (W : List Pt) (i : Pt) (j0 j1 : J) (m : In) : TiP Pt K G In HX HY J (Pt × (J × In) × K × K) :=
  .ask (.inl (.approve (i, (j1, m), none))) fun _ => atSrc (.give i) <| atSrc (.new 0 W) <| atSrc (.hand 0 i) <|
  .ask (.inr (.inl (i, .begin 0 (j1, m)))) fun _ => goOn (j1, m) <| goOn (j1, m) <|
  .ask (.inr (.inr (.inl (.inl .log)))) fun l => match l with
    | .inr (.inr (.inl (.inl (.log (s :: R :: _))))) => .ret (i, (j0, m), conv R.2.2.2.2, s.2.2.1)
    | _ => Prog.fail

/-- **Slots tied to one key**: the parties over F_open, in a set with one honest member, sign under this key an input approved for another. -/
theorem tied_run {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t) (hu : Inv.All u) (hg : g ≠ 0)
    {uY : List HY} (hY : uY ≠ []) {js : List J} (hj : ∀ j, j ∈ js) {j0 j1 : J} (hne : j0 ≠ j1) (j : J) (P : Pol Pt)
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (Q : List Pt → Prop) {W : List Pt} (ok : P.ok W) (hQ : Q W) {i : Pt} (hW : i ∈ W)
    (hi : P.cor i = false) (one : ∀ j ∈ W, P.cor j = false → j = i) (n : Nat) (m : In) :
    1 - 2 * Inv.slotErr u t ≤ forge P true (fun p m σ => ecdsaVf g conv pt hs (p m.1) m.2 σ) (scheme (pool (prg g conv pt hs) j) P uY
      ((box (linBox K P.cor Q)).on (tied u g conv pt hs js j0 (n + 1)))) (swapRun conv W i j0 j1 m) := by
  have gm : (many (alg (Pt := Pt) u g conv pt hs) z4 js).gen.mass = 1 := prodF_mass _ (fun _ => (Unif.map_mass _ _).trans (nz_mass u hu)) _
  have ns : ¬ P.Signed true [(i, (j1, m), none)] (j0, m) := fun ⟨V, o, q⟩ => by
    obtain ⟨a, ha, c⟩ := hP V o
    rcases q a ha c with y | y <;> simp [hne] at y
  have a0 : Lin K [] fun _ : Nat → J → V K => ((0, 0, 0) : Inv.W K G) :=
    ⟨fun x y r => ((Mod.zero_add (K := K) _).trans (Lss.smul_zero (M := Inv.W K G) r)).symm, fun _ _ _ => rfl⟩
  have a1 : ∀ c₁ c₂ c₃ (B : G), Lin K [0, 1] fun v : Nat → J → V K => form c₁ c₂ c₃ B (v 0 j1) (v 1 j1) := fun c₁ c₂ c₃ B =>
    have h := form_lin c₁ c₂ c₃ B 0
    ⟨fun x y r => h.lin (fun g => x g j1) (fun g => y g j1) r, fun _ _ r => h.reads _ _ fun g hg => congrFun (r g hg) _⟩
  have a2 : ∀ h r : K, Lin K [0, 1] fun v : Nat → J → V K => sMap (G := G) h r (v 0 j1) (v 1 j1) := fun h r => a1 _ _ _ _
  have al : ∀ c r v l a, (∀ j ∈ W, P.cor j = false → BSt.Asked (Pb := J → PK Pt G) (L := Lab Nat (J × In))
      (X := J → V K) (O := Inv.W K G) ⟨c, (i, r, v) :: l, a⟩ j r) ↔ True :=
    fun _ _ v _ _ => iff_true_intro fun j a b => ⟨v, one j a b ▸ List.mem_cons_self⟩
  have as : ∀ c r v l a, BSt.Asked (Pb := J → PK Pt G) (L := Lab Nat (J × In))
      (X := J → V K) (O := Inv.W K G) ⟨c, (i, r, v) :: l, a⟩ i r ↔ True := fun _ _ v _ _ => iff_true_intro ⟨v, List.mem_cons_self⟩
  unfold forge Pr
  rw [E_out]
  simp only [scheme, tied, stdSrc, oracle, E_map, E_bind, E_pure]
  refine le_E gm fun k hk => ?_
  obtain ⟨x, hx, ek⟩ := supp_gen (Pt := Pt) u g conv pt hs (prodF_supp hk j0 (hj _))
  simp [game, swapRun, goOn, atSrc, via, note, Prog.bind, Prog.map, Prog.run, wrap, Frm.run, party, put, hi, Prg.name,
    pool, many, prg, alg, slot, Inv.mkSlot, infos, box, call, read1, inR, Cache.keep, ok, hW, Approved, advance, HP.map, HP.prog, opn,
    look, linBox, hQ, a0, a1, a2, readAll, lazy, ns, ecdsaVf, viaHash, Cache.val, al, as, r_val, s_val, ek, key]
  rw [E_comm]
  exact le_E (mass_unif hY) fun h _ => mostly u g conv ht hu hx (hs h) (fun _ => ind_nonneg _) fun r r0 a b =>
    le_of_eq' (congrArg ind (_root_.decide_eq_true ((ecdsa_correct g conv hg _ _ r0).2 ⟨hx, a, b⟩))).symm
end Frm.Key.Ecdsa
