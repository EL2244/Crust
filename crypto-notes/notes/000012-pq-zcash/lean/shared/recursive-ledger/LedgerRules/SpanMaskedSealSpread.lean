import LedgerRules.SpanMaskedSeal
import LedgerRules.SpanSpreadImages
import LedgerRules.SealPerBlock
/-! span_mix for images with the spread file, under the release tests. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
variable {σ τ ρ : Type}
namespace Cfg
open CompiledCircuits.MaskedVerifierText
/-- the four steps of one image, each rare with its one primitive ideal, at the image's margins -/
def RareStepsK {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (c : Cfg) (i : (famA τ ρ adv).ι) : Prop := let t := (famA τ ρ adv).t i
  (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ DownI i ·) ∅ Q (Q * (1 / 2 ^ (128 + mG (opn i.1))) + Q ^ 2 / 2 ^ 257)) ∧ RareX (hkA i) (mH (opn i.1)) ((opn i.1).DownU t) ∧
  (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) →
    (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ DownKU i ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (opn i.1))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
  ∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))
attribute [local irreducible] check checkP baseS0 TowerProofs.ByteImages.sec leafOf DecK checkC in
theorem downTopS {c : Cfg} {n m d} {a : ListProofImage.Ad σ} {f} {aL : ℕ → AdL τ ρ} {row pin A μ g} (kc : c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) (o : c.baseS0 m d a f aL row pin = true) (x : exact (aB m true).ex = true) {W : List (Bool × Asg)}
    (y : ∀ q ∈ A, HasTop (c.instQ n c.chid QuadByteHash.p12) (fun b y => ∃ w, (b, w) ∈ W ∧ (leafOf (pB m b) (cB m b) (aB m b)).Cell y w) q.1) : c.Down4S m d μ (c.UnitsS n A) W := fun D r k => by
  classical
  choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => kid_know n kc k (decW (Leaf.d4 w 169)) w z
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  have fl : ∀ w y, (true, w) ∈ W → (leafOf (pB m true) (cB m true) (aB m true)).Cell y w → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w := fun w y u z => by
    unfold leafOf at z; have t := (cell_bytes x).1 z
    exact ⟨⟨t.one, fun b l => ⟨r w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
  have ok : ∀ w ∈ W, ∀ y, (leafOf (pB m w.1) (cB m w.1) (aB m w.1)).Cell y w.2 → UOkS (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.G c.r c.d (decW y) (c.rdS d T w).1 (c.rdS d T w).2 := by
    rintro ⟨_ | _, w⟩ u y z
    · have k := (fitInst n (partS0 o).1 c.chid QuadByteHash.p12).cv ▸ (partS0 o).2
      unfold leafOf at z; have ⟨e, r⟩ := sS_ok (Hs := c.Hs) k ((cell_bytes (Rel.exact (Bool.and_eq_true_iff.1 k).1)).1 z); exact ⟨e, nofun, r⟩
    have z := fl w y u z; obtain ⟨_, u', b, i, f⟩ := (t w ⟨z.1, rfl⟩).2
    show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w) _
    rw [b]; exact ⟨i.trans (congrArg decW z.2), nofun, [], by cases u' <;> exact f, nofun⟩
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (t w ⟨(fl w _ u z).1, rfl⟩).1, forall_mem_map.2 fun w u => have ⟨u, y, z⟩ := (e _).1 u; ⟨_, ok w u y z⟩,
    fun q v => (y q v).mono fun b y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (b, w)).2 ⟨u, y, z⟩), ok _ u y z⟩⟩
attribute [local irreducible] opn Im.gs Im.tLanes pinF Im.okDisj okBase TowerProofs.ByteImages.FTwoLanes.Cel DownI DownKU Im.DownU cids setB tie mG mH mK RareX DownC Down3 Down4S UnitsS tagLift HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk HiddenChild.checkAsk check checkP TowerProofs.ByteImages.sec leafOf stamp in
theorem asksS {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {c : Cfg} {m d μ g} {aL : ℕ → AdL τ ρ} {row pin} (o : c.imgSpread m d μ g (adv m).1 (adv m).2 aL row pin = true) : TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB m = pin ∧ ∃ n, ∃ i : (famA τ ρ adv).ι, i.1 = m ∧ c.RareStepsK i ∧
    ∀ ptr pa cut A, (∀ q ∈ A, stamp (opn m) cut ((opn m).pre ptr pa) q = true) → Down3 i ptr pa cut A (c.Down4S m d μ (c.UnitsS n A)) := by
  obtain ⟨w, o⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨w, w'⟩ := Bool.and_eq_true_iff.1 w
  have ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; replace v := (Bool.and_eq_true_iff.1 v).1
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by simp only [checkC, Bool.and_eq_true, and_assoc] at u; exact u.1
  have n : c.ts = 1 := by unfold checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k; exact k.1.1.2.1
  have F := fitInst n (okP k) c.chid QuadByteHash.p12; have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP F k).2.1).1
  have g : (c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it ≠ Leaf.Z ∧ (opn m).h = pq ((c.instQ n c.chid QuadByteHash.p12).cv DomainTagNumber.it) := F.cv ▸ tagS0 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 v).1).1)
  obtain ⟨p, y, -⟩ := FinGraded (τ := τ) (ρ := ρ) (adv := adv); obtain ⟨p, ⟨i, rfl⟩, -⟩ := p _ _ _ _ (okGraded_of w w' (Bool.and_eq_true_iff.1 v).2); have z := FinGradedN i w
  have j := u; unfold checkC at j; simp only [Bool.and_eq_true] at j
  have e := fun b => cel_leaf i.1 b ((Bool.forall_bool (p := fun b => exact (aB i.1 b).ex = true)).2 ⟨Rel.exact (Bool.and_eq_true_iff.1 (partS0 v).2).1, x⟩ b)
  exact ⟨p, n, i, rfl, ⟨fun Q => (y _ Q).imp fun _ => mt fun z => z i le_rfl, z.1, z.2.1, capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) j.1.2 ((CompiledPolyTest.omOk_eq _).symm.trans j.2) l A b)⟩,
    fun _ _ _ _ k => downStamp g.1 g.2 k fun _ y => downTopS u v x fun q m => (y q m).mono fun b y ⟨w, u, v⟩ => ⟨w, List.mem_map.2 ⟨_, u, by cases b <;> rfl⟩, by rw [← e b]; exact v⟩⟩
theorem monoS {adv} {i : (famA τ ρ adv (σ := σ)).ι} {c : Cfg} {μ m d ptr pa cut A Ψ Ψ'} (k : ∀ Z, Ψ Z → Ψ' Z) (h : Down3 i ptr pa cut A (c.Down4S m d μ Ψ)) : Down3 i ptr pa cut A (c.Down4S m d μ Ψ') := fun DG a b => (h DG a b).imp fun _ x => ⟨x.1, x.2.1,
  fun DH a b => (x.2.2 DH a b).imp fun _ x => ⟨x.1, fun DK a b c => (x.2 DK a b c).imp fun _ x => ⟨x.1, x.2.1, fun D a b => (x.2.2 D a b).imp fun _ x => x.imp fun _ x => ⟨x.1, x.2.1, k _ x.2.2⟩⟩⟩⟩
attribute [local irreducible] check TowerProofs.ByteImages.sec DecK checkCWide in
theorem downTopQS {c : Cfg} {n : c.ts = 1} {m} {d : AdTop} {A W μ g} {Ψ : Ut → Prop} (kv : c.checkCWide (sec m 6) (sec m 7) d.p d.L d.gh d.x μ g = true) (h : c.ok = true) (ks : (sRS c.P c.r c.d).checkG c.cv c.G (sec m 18) 8192 d.p' d.L' d.gs = true) (f : ∀ Z, c.UnitsS n A Z → Ψ Z)
    (y : ∀ q ∈ A, HasQ (c.instQ n c.chid QuadByteHash.p12) (fun y A => ∃ w, (true, w) ∈ W ∧ OnFile (sec m 7) y w ∧ d4 w 176 = A) (fun y => ∃ w, (false, w) ∈ W ∧ OnFile (sec m 18) y w) q.1) : c.Down4S m d μ Ψ W := fun D r k => by
  classical
  choose! T t using downKAll n kv k
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, OnFile (sec m (if w.1 then 7 else 18)) y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  let I := c.instQ n c.chid QuadByteHash.p12; have F : c.Fit I := fitInst n h c.chid QuadByteHash.p12
  have tv := fun w y (u : (true, w) ∈ W) (z : OnFile (sec m 7) y w) => have ⟨_, z⟩ := z; t w ⟨z.one, fun b l => ⟨r w u b l (z.bk b l).1, (z.bk b l).2⟩, z.rows⟩
  have ov : ∀ w y, (true, w) ∈ W → OnFile (sec m 7) y w → UOkS I c.P c.Hs c.G c.r c.d (I.o.H LedgerRules.ChainCircuits.DomainTagNumber.it [decW (d4 w 169), decW (d4 w 176)]) (c.rdS d T (true, w)).1 (c.rdS d T (true, w)).2 := fun w y u z => by
    obtain ⟨_, u', b, i, f⟩ := (tv w y u z).2.item
    show UOkS _ _ _ _ _ _ _ (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w) _
    rw [b]; exact ⟨i, nofun, [], by cases u' <;> exact f, nofun⟩
  have os : ∀ w y, OnFile (sec m 18) y w → UOkS I c.P c.Hs c.G c.r c.d (decW y) (c.rdS d T (false, w)).1 (c.rdS d T (false, w)).2 := fun w y ⟨_, v⟩ =>
    have ⟨e, r⟩ := sS_ok (Hs := c.Hs) (F.cv ▸ ks) v; ⟨e, nofun, r⟩
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (tv w _ u z).1, f _ ⟨forall_mem_map.2 ?_, fun q v => (y q v).hasTop
    (fun y A ⟨w, u, z, a⟩ => ⟨_, mem_map_of_mem ((e (true, w)).2 ⟨u, _, z⟩), ?_⟩) fun y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (false, w)).2 ⟨u, _, z⟩), os w y z⟩⟩⟩
  · rintro ⟨_ | _, w⟩ u <;> obtain ⟨u, y, z⟩ := (e _).1 u
    exacts [⟨_, os w y z⟩, ⟨_, ov w y u z⟩]
  · have := ov w _ u z; obtain ⟨_, z⟩ := z; rw [z.pub, a] at this; exact this
/-- The test of a row; none: a tower, some ct: a seal (ct is advice; head word 56 tells the kinds apart) -/
def okKS (x : Ln3 σ τ ρ) : Option Crt → Bool
  | none => let r := x.2.1; r.c.relSpreadImg r.m r.d r.μ r.g x.2.2.1 x.2.2.2 r.aL r.row r.pin
  | some ct => x.2.1.c.relY x.2.1.adC x.2.1.m x.2.2.2 ct x.2.1.aL x.2.1.pin
/-- what the test gives: the steps, each rare with one primitive ideal, and Dn = the chain of the row's logs -/
def GivesKS (x : Ln3 σ τ ρ) (_n : x.2.1.c.ts = 1) (Dn : (TowerProofs.ReferenceVerifier.Tm → ℕ) → (Array TowerProofs.Q → ℕ) → (LedgerRules.Bytes → LedgerRules.Bytes) → List Ask → (Ut → Prop) → Prop) : Option Crt → Prop
  | none => let r := x.2.1; ∃ i : (famA τ ρ fun _ => x.2.2).ι, i.1 = r.m ∧ r.c.RareStepsK i ∧ Dn = fun ptr pa bl A Ψ => Down3 i ptr pa (fun q => cutT (opn r.m) (q.1, bl q.2)) A (r.c.Down4S r.m r.d r.μ Ψ)
  | some ct => let r := x.2.1; let adv := fun _ => (x.2.2.2, ct); ∃ i : (famX τ ρ adv).ι, i.1 = r.m ∧ let t := (famX τ ρ adv).t i
    (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ Down1 τ ρ adv · i) ∅ Q (Q * (1 / 2 ^ (128 + (opn r.m).mX)) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) →
      (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ LeafDown i ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (opn r.m))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK r.c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    Dn = fun ptr pa bl A Ψ => Down2 i ptr pa (cutQ (opn r.m) bl) A (r.c.Down4S r.m r.d r.μ Ψ)
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.mX mK Down1 LeafDown DownCChild check checkCWide TowerProofs.ByteImages.sec Down2 Down3 Down4S UnitsS RareStepsK HiddenChild.checkAsk imgSpread margins gapped marginsX cellsX Im.disjSeal cids tie setB Im.pre Im.preX topClosed in
theorem gives_kS {x : Ln3 σ τ ρ} : ∀ {g}, okKS x g = true → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB x.2.1.m = x.2.1.pin ∧ ∃ n Dn, GivesKS x n Dn g ∧
    ∀ ptr pa bl A Φ, (∀ q ∈ A, ckK ptr pa bl x.2.1.cap x.2.1.m g.isSome q = true) → (∀ Z, x.2.1.c.UnitsS n A Z → Φ Z) → Dn ptr pa bl A Φ
  | none, o => have ⟨p, n, i, e, q, k⟩ := asksS (adv := fun _ => x.2.2) (Bool.and_eq_true_iff.1 o).2
    ⟨p, n, _, ⟨i, e, q, rfl⟩, fun _ _ bl _ _ a f => monoS f (k _ _ _ _ fun y m => closed_stamp _ (y.1, bl y.2) (a y m))⟩
  | some ct, o => by
    obtain ⟨_, ⟨c, pin, cap, m, d, μ, g, aL, row⟩, a, f⟩ := x
    obtain ⟨k, o⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).2).2; obtain ⟨kv, -, -, k, -⟩ := partX k
    obtain ⟨u, i, e⟩ := (TowerProofs.ByteImages.FTwoLanes.FinSeal τ ρ fun _ => (f, ct)).1 _ _ _ o; dsimp only at e; subst e; have z := (okX_all o).2.1.2.2
    obtain ⟨h, n, -⟩ := okQ (kidWide kv).1
    have xv := (file_q (kidWide kv).1).2.1
    have xs := exactG k
    refine ⟨u, n, _, ⟨i, rfl, fun Q => rare_mono (fun _ => mt fun k => k i le_rfl) ((FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) (opn i.1).mX).1 Q),
      fun _ _ _ r s => TowerProofs.Ideal.cap TowerProofs.BlakeCipher.rho1 (by positivity) fun l => rare_mono (fun _ => mt leafDown) (stepKU (hkX i) tSeal_k.1 z mK_seal r s l),
      capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A e => (TowerProofs.Ideal.PrC_empty ..).trans_le (HiddenChild.child_know (pk := c.chid) (kidWide kv).2.1 (kidWide kv).2.2.1 l A e), rfl⟩,
      fun ptr pa bl A Φ a f => downInj (I := c.instQ n c.chid QuadByteHash.p12) (fun q v => ?_) fun W p => downTopQS kv h k f fun q v =>
        (p q v).mono (fun _ _ => .imp fun _ e => ⟨e.1, celX_tab 0 two_pos xv e.2.1, e.2.2⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two xs e.2⟩⟩
    obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 (a q v)).2
    rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact k
section
variable (Dn : ℕ → (Ut → Prop) → Prop) (U : ℕ → Ut → Prop) (Ψ : (ℕ → Ut) → Prop)
/-- Nest for any back ends; says nothing until Dn is named -/
def NestKS : List ℕ → (ℕ → Ut) → Prop
  | [], Y => Ψ Y
  | r :: l, Y => Dn r fun Z => U r Z ∧ NestKS l (Function.update Y r Z)
variable {Dn U Ψ}
theorem nestKS (k : ∀ r Φ, (∀ Z, U r Z → Φ Z) → Dn r Φ) {S : ℕ → Prop} (f : ∀ Y, (∀ r, S r → U r (Y r)) → Ψ Y) : ∀ l Y, (∀ r, S r → r ∈ l ∨ U r (Y r)) → NestKS Dn U Ψ l Y
  | [], Y, g => f Y fun r s => (g r s).resolve_left nofun
  | r :: l, Y, g => k r _ fun Z u => ⟨u, nestKS k f l _ fun x s => if e : x = r then .inr (by subst e; rwa [Function.update_self]) else
      (g x s).imp (fun m => (mem_cons.1 m).resolve_left e) fun v => by rwa [Function.update_of_ne e]⟩
end
variable (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt)
/-- The test; g = the kind of the row with a given pin -/
def mixOkS : Bool := tabOk b l && ((b :: l).map fun x => Task.spawn (prio := .dedicated) fun _ => okKS x (g x.2.1.pin)).all (·.get)
variable {b l g}
attribute [local irreducible] NestKS SafeT GivesKS okKS ckK tabOk UnitsS in
/-- End for towers and seals, with the spread file; Ck = any check at least as strict as ckK (salt, one seal a block) -/
theorem span_mixS (o : mixOkS b l g = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl L (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ckK ptr pa bl r.cap r.m (g r.pin).isSome q = true) →
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsS (n r) (As r)) (fun Y => SafeT h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb ls ch s A, AccS I P (H0 cs) (schC cs) L Lb Ck ls ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ ls ch s A, AccS I P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o q) Ck ls ch s A → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨k, a⟩ := Bool.and_eq_true_iff.1 o
  replace a := forall_mem_map.1 (all_eq_true.1 a)
  choose p n Dn q z using fun r => gives_kS (a _ (row_mem b l r))
  refine ⟨k, n, Dn, fun r => ⟨p r, q r⟩, fun ptr pa bl L Ck ck => ?_⟩
  intro End
  have e : ∀ Lb ls ch s (A : List (ℕ × Ask)), AccS (I0 (tab_el k)) (cfg b l 0).P (H0 (cfg b l)) (schC (cfg b l)) L Lb Ck ls ch s A → LaneRun (I0 (tab_el k)).o (cfg b l 0).P Lb ls ch s.2 ∧ ∀ Fr : Prop, (Fr → Fresh ch) → End Fr ch A := fun Lb ls ch s A u => by
    have y := AccS.node (I := I0 (tab_el k)) (F := fam (tab_el k) QuadByteHash.p12) u
    refine ⟨y.2.2, fun Fr fr => nestKS (U := fun r => (rw b l r).c.UnitsS (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => floorX (Z := Y ∘ idx l) (tab_el k) u
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact ck _ _ (y.1 x w).1
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms gives_kS
#print axioms span_mixS
end Cfg
end CompiledCircuits
