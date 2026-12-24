import LedgerRules.SpreadExtractor
import TowerBytes.GappedCapClass
/-! The release form for the seal: margins 4 and 8 and the child's 2^-160 are part of the premise; three steps in closed numbers, each at all calls. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open TowerProofs.SliceQuantum.Lf (κ0)
def marginsX (I : Im) : Bool := 4 ≤ I.mX ∧ 8 ≤ mK I
/-- steps in the cap of lane j; the caps are not consecutive; their last steps -/
def capX (I : Im) (j : ℕ) : ℕ := let s := nlOf (I.shpX j) (sec I.m (7 + 11 * j)); s.nblk s.nc
def gapX (I : Im) : Bool := capX I 0 - 1 + 1 ≠ capX I 1 - 1 ∧ capX I 1 - 1 + 1 ≠ capX I 0 - 1
def EndsX (I : Im) (z : FamilyFormats.St) : Prop := FamilyFormats.IsStep κ0 z ∧ ∃ j < 2, FamilyFormats.jj κ0 z = capX I j - 1
variable {τ ρ : Type} {adv : ByteArray → (ℕ → AdF) × Crt} (c : Cfg) (I : Inst) (Ln : Lane W4) (i : (famX τ ρ adv).ι) (Φ : Chn → List (Bool × Asg) → Prop) (C : Lg → Prop)
/-- classical: ideal hash G, ideal permutation (weight 3/4; 1/2 if gapX, the last steps of the caps shown with their seeds), ideal cipher; quantum: random functions on the slices; then the chain -/
def RelE : Prop := let J := FTwoLanes.opn i.1; let G := (¬ StepGQ I c.P c.Hs Ln i ·); let K := (¬ StepKQ I c.P c.Hs Ln i Φ ·)
  (∀ Q : ℕ, GSeal.ideal.Rare G ∅ Q (cG 4 Q) ∧ (FamilyFormats.ideal κ0 Lf.h0).Rare K ∅ Q (cW (3 / 4) Q) ∧ (gapX J = true → (FamilyFormats.wS κ0 Lf.h0 (EndsX J)).Rare K ∅ Q (cW (1 / 2) Q)) ∧ TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ C ·) ∅ Q (cC 160 Q)) ∧
  (∀ T, QGB T G (1 / 2 ^ 132) ∧ Lf.QK1 T K (1 / 2 ^ 136) ∧ QC T (¬ C ·) (1 / 2 ^ 160)) ∧ ChainQ I c.P c.Hs Ln i Φ
variable {c I Ln i Φ C}
attribute [local irreducible] nlOf KeccakPrograms.ByteWires.cid Im.shpX Im.kx sec FTwoLanes.opn in
theorem capX_eq {j} (l : j < 2) : (((famX τ ρ adv).t i).lf j).ncap = capX (FTwoLanes.opn i.1) j := (congrArg Lf.ncap (lfX_eq _ l)).trans rfl
attribute [local irreducible] capX Lf.KnowU Lf.ncap in
theorem menu2 {t : TL} (h : t.Ok) (n : t.nL = 2) (d : (t.lf 0).cid ≠ (t.lf 1).cid) (u : ∀ j < 2, 8 ≤ 4 + (t.lf j).nl.mx) {J} (p : ∀ j < 2, (t.lf j).ncap = capX J j) {K : Finset (FamilyFormats.St × FamilyFormats.Cell κ0) → Prop}
    (k : ∀ D, (∀ j u, Lf.KnowU (h.2 j u).1 D) → K D) : (∀ Q : ℕ, (FamilyFormats.ideal κ0 Lf.h0).Rare (¬ K ·) ∅ Q (cW (3 / 4) Q) ∧ (gapX J = true → (FamilyFormats.wS κ0 Lf.h0 (EndsX J)).Rare (¬ K ·) ∅ Q (cW (1 / 2) Q))) ∧ ∀ T, Lf.QK1 T (¬ K ·) (1 / 2 ^ 136) := by
  have o : ∀ j : Fin 2, (t.lf j).Ok := fun j => (h.2 j (j.2.trans_eq n.symm)).1
  have ne : Function.Injective fun j : Fin 2 => (t.lf j).cid := by rintro ⟨_ | _ | _, _⟩ ⟨_ | _ | _, _⟩ e <;> first | rfl | omega | exact (d e).elim | exact (d e.symm).elim
  replace u := fun j : Fin 2 => u j j.2
  have b : ∀ D : Finset (FamilyFormats.St × FamilyFormats.Cell κ0), (∀ j, Lf.KnowU (o j) D) → K D := fun D z => k D fun j l => z ⟨j, l.trans_eq n⟩
  have e := fun {α} {p : α → Prop} (x : α) (m : x ∈ (∅ : Finset α)) => ((Finset.notMem_empty _ m).elim : p x)
  have y : ∀ {S} {C : Type} [Fintype C] [Nonempty C] (col : FamilyFormats.St → C), (∀ z, S z → FamilyFormats.IsStep κ0 z) → (∀ (j : Fin 2) z, FamilyFormats.IsStep κ0 z → FamilyFormats.jj κ0 z = (t.lf j).ncap - 1 → S z) → (∀ y z, S y → S z → col y = col z → FamilyFormats.jj κ0 z + 1 ≠ FamilyFormats.jj κ0 y) →
      ∀ Q : ℕ, (FamilyFormats.wS κ0 Lf.h0 S).Rare (¬ K ·) ∅ Q (cW (1 - 1 / (2 * Fintype.card C)) Q) := fun _ x y z Q =>
    ((Lf.menuC o ne u (by omega) x y z ∅ Q (fun _ => 1) ((Ideal.mem_con _).2 e) e).imp fun D => mt (b D)).le (by rw [Finset.card_empty, Nat.cast_zero, zero_add, cW])
  refine ⟨fun Q => ⟨(y (S := FamilyFormats.IsStep κ0) (fun z => Fin.ofNat 2 (FamilyFormats.jj κ0 z)) (fun _ => id) (fun _ _ a _ => a) (fun y z _ _ c => by have c : FamilyFormats.jj κ0 y % 2 = FamilyFormats.jj κ0 z % 2 := congrArg Fin.val c; omega) Q).le (by norm_num),
    fun a => (y (S := EndsX J) (fun _ => ()) (fun _ a => a.1) (fun j _ x y => ⟨x, j, j.2, y.trans (congrArg (· - 1) (p j j.2))⟩) (fun _ _ ⟨_, j, _, x⟩ ⟨_, l, _, y⟩ _ => ?_) Q).le (by norm_num)⟩,
    fun T => (Lf.QK1.imp (P := fun D => ¬ ∀ j, Lf.KnowU (o j) D) (e := 1 / 2 ^ (128 + 8)) (Lf.menuQ o ne u (by omega)) fun D => mt (b D)).le (by norm_num)⟩
  have := of_decide_eq_true a; interval_cases j <;> interval_cases l <;> omega
attribute [local irreducible] FTwoLanes.opn Im.gsX Im.tX Im.gdX Im.okX Im.mX mK capX gapX EndsX StepGQ StepKQ ChainQ Down1 LeafDown QGB QC Lf.QK1 in
theorem relE (s : marginsX (FTwoLanes.opn i.1) = true) (k : ∀ D, LeafDown i D → StepKQ I c.P c.Hs Ln i Φ D) (w : RareQ C) : c.RelE I Ln i Φ C := by
  obtain ⟨g, s⟩ := of_decide_eq_true s; obtain ⟨_, _, o⟩ := i.2; have v := FinGSeal (τ := τ) (ρ := ρ) (adv := adv) 4
  have m := menu2 (hkX i) tSeal_k.1 (okX_all o).2.1.2.2 (fun j l => s.trans (mK_seal j l)) (fun _ => capX_eq) fun D z => k D (leafDown z)
  exact ⟨fun Q => ⟨(v.1 Q).imp fun _ => mt fun z => stepGQ (z i g), (m.1 Q).1, (m.1 Q).2, w.1 Q⟩, fun T => ⟨(v.2 T).imp fun _ => mt fun z => stepGQ (z i g), m.2 T, w.2 T⟩, chainQ⟩
variable (c Ln) (d : AdC) (y : ByteArray) (f : ℕ → AdF) (ct : Crt) (aL : ℕ → AdL τ ρ) (pin : Rows.D)
/-- The release tests: the plain S file, the spread S file -/
def relQ : Bool := marginsX (FTwoLanes.opn y) && c.imageQ d y f ct aL pin
def relX : Bool := marginsX (FTwoLanes.opn y) && c.imageX d y f ct aL pin
variable (τ ρ) in
def RelSeal (En : c.ts = 1 → c.ok = true → Lg → Chn → List (Bool × Asg) → Prop) : Prop := ∃ (n : c.ts = 1) (h : c.ok = true), GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB y = pin ∧ ∃ i : (famX τ ρ fun _ => (f, ct)).ι, i.1 = y ∧
  c.RelE (c.instQ n c.chid QuadByteHash.p12) Ln i (LastE (sec y 7) (sec y 18) n Ln (En n h)) (StepE (sec y 7) (sec y 18) n Ln (En n h))
variable {c d y f ct aL pin}
attribute [local irreducible] FTwoLanes.opn Im.okX marginsX RelE RareQ StepGQ StepKQ ChainQ LastE StepE QGB QKB check checkCWide sec
theorem rel_seal {En} (s : marginsX (FTwoLanes.opn y) = true) (xv : exact (sec y 7) = true) (xs : exact (sec y 18) = true) : EndsE τ ρ c y f ct pin Ln En → RelSeal τ ρ c Ln y f ct pin En
  | ⟨n, h, p, i, e, _, _, w, _⟩ => by subst e; exact ⟨n, h, p, i, rfl, relE s (stepKE Ln xv xs) w⟩
theorem relX_end (o : c.relX d y f ct aL pin = true) : RelSeal τ ρ c Ln y f ct pin (EndX d (c.dcK d.μ)) :=
  have ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have ⟨v, _, _, k, _⟩ := partX (Bool.and_eq_true_iff.1 o).1; rel_seal Ln s (file_q (kidWide v).1).2.1 (exactG k) (imageX_know Ln o)
theorem relQ_end (o : c.relQ d y f ct aL pin = true) : RelSeal τ ρ c Ln y f ct pin fun n h => EndQ d.L d.L' d.g d.gs n h (c.dcK d.μ) := by
  obtain ⟨s, o⟩ := Bool.and_eq_true_iff.1 o; have v := kidWide (laneV o); have ⟨h, n, _⟩ := okQ v.1; have k := o
  simp only [imageQ, cellsQ, sec_eq, Bool.and_eq_true] at k
  exact rel_seal Ln s (file_q v.1).2.1 (exactG (parts (fitInst n h c.chid QuadByteHash.p12) k.1.1.2).2.2.1) ((endsQ_iff Ln).1 (imageQ_know Ln o))
set_option exponentiation.threshold 300 in
/-- arithmetic only: the three terms at one budget are below 1 at 2^127.55 (3/4), 2^127.66 (1/2); with two collision terms 2^127.24, 2^127.30 -/
theorem bitsX : (let Q := 1.473 * 2 ^ 127; cG 4 Q + cW (3 / 4) Q + cC 160 Q < 1) ∧ (let Q := 1.588 * 2 ^ 127; cG 4 Q + cW (1 / 2) Q + cC 160 Q < 1) ∧
    (let Q := 1.1815 * 2 ^ 127; cG 4 Q + cW (3 / 4) Q + cC 160 Q + 2 * (Q ^ 2 / 2 ^ 257) < 1) ∧ let Q := 1.238 * 2 ^ 127; cG 4 Q + cW (1 / 2) Q + cC 160 Q + 2 * (Q ^ 2 / 2 ^ 257) < 1 := by
  simp only [cG, cW, cC, BlakeCipher.ρ]; norm_num
#print axioms relX_end
#print axioms relQ_end
#print axioms bitsX
end CompiledCircuits.Cfg
