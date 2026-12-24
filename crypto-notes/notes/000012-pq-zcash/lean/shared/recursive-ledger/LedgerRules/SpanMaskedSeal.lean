import LedgerRules.SpanBranchTable
import LedgerRules.PlainLedgerEnd
/-! The masked seal, no chain (stamps > three logs > Units), and one end for tables of towers and seals. Classical steps only. Each row's extractors are those of its own tested advice. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
variable {σ τ ρ : Type}
section
variable {adv : ByteArray → (ℕ → AdF) × Crt} (i : (famX τ ρ adv).ι) (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (cut : Ask → List ByteArray) (A : List Ask) (Φ : List (Bool × (ℕ → TowerField.K)) → Prop)
/-- ChainQ for a list A of stamps, on its own good events -/
def Down2 : Prop := let J := opn i.1; let t := (famX τ ρ adv).t i
  ∀ DG, (∀ e ∈ A.flatMap (obsQ J cut), ∀ c ∈ (chkX i.1 ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, TowerProofs.GSeal.prim (· ∈ DG) c) → Down1 τ ρ adv DG i →
  ∃ X : List (Ob × _), X.map (·.1) = A.flatMap (obsQ J cut) ∧ (∀ x ∈ X, GotQ i DG x) ∧ let L := X.flatMap tabs
  ∀ DK, (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → TowerProofs.FamilyFormats.zc (TowerProofs.FamilyFormats.prim t.κ2 (· ∈ DK)) (TowerProofs.KeccakPrograms.gate y.2 c)) → LeafDown i DK →
  ∃ W : List (ℕ × (ℕ → TowerField.K)), W.length ≤ L.length ∧ (∀ w ∈ W, DecK (hkX i) DK w.1 w.2) ∧ Φ (W.map fun w => (w.1 == 0, w.2))
variable {i ptr pa cut A Φ} {I : Inst}
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.chkSeal Im.preX chkX in
theorem downInj (k : ∀ q ∈ A, stampQ (opn i.1) cut ((opn i.1).preX ptr pa) q = true)
    (f : ∀ W : List (Bool × (ℕ → TowerField.K)), (∀ q ∈ A, HasQ I (fun y A => ∃ w, (true, w) ∈ W ∧ (opn i.1).CelX 0 y w ∧ d4 w 176 = A) (fun y => ∃ w, (false, w) ∈ W ∧ (opn i.1).CelX 1 y w) q.1) → Φ W) :
    Down2 i ptr pa cut A Φ := fun D r0 d => by
  classical
  obtain ⟨_, _, o⟩ := i.2
  replace k : ∀ q ∈ A, (q.1.list true).length ≤ (opn i.1).big * (cut q).length ∧ ∀ e ∈ obsQ (opn i.1) cut q, (chkX i.1 ptr pa e).Runs (TowerProofs.GSeal.prim (· ∈ D)) true := fun q m => by
    obtain ⟨l, u⟩ := TowerProofs.GSeal.ImagePinning.gd_ok ((show OP.run _ _ = true from k q m) ▸ TowerProofs.GSeal.ImagePinning.run_runs TowerProofs.GSeal.ImagePinning.gB _)
    exact ⟨length_map encW ▸ l.1, fun e v => by
      have z := OP.runs_of_calls _ _ (r0 e (mem_flatMap.2 ⟨q, m, v⟩)); rwa [show (chkX i.1 ptr pa e).run TowerProofs.GSeal.ImagePinning.gB = true from (chkX_eq (okX_all o).1.2).trans (Im.run_of (chksSeal_run _ u e v))] at z⟩
  let t := (famX τ ρ adv).t i
  obtain ⟨X, g, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × _ => GotQ i D z ∧ Im.claimX (fun y A => ∃ ln, ((0, y), ln) ∈ tabs z ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A) (fun y => ∃ ln, ((1, y), ln) ∈ tabs z ∧ (t.lf 1).Row Bt.RealK y ln) z.1)
    (A.flatMap (obsQ (opn i.1) cut)) (forall_mem_flatMap.2 fun q m ⟨_, _, _, _⟩ o => by
      obtain ⟨s, g, W, a, b, z⟩ := d ptr pa _ ((k q m).2 _ o)
      refine ⟨g, ⟨s, W, a, b⟩, ?_⟩
      simp only [Prod.mk.injEq] at a; obtain ⟨rfl, rfl, rfl, -⟩ := a
      have n : s.L.length - s.nt = 2 * s.n := by have := s.len.1; rw [tSeal_k.2] at this; omega
      intro j l y m; dsimp only [tabs] at l m ⊢; rw [n] at l ⊢
      obtain ⟨p, r⟩ := z j l y m
      have v := mem_map_of_mem (f := fun y : Dg × ℕ => ((y.2 % 2, y.1), g y.2)) (mem_zipIdx_iff_getElem?.2 (show (s.L.take (2 * s.n))[(y, j).2]? = some (y, j).1 from (getElem?_take_of_lt l).trans m))
      split
      · next e => rw [e] at p; simp only [e] at v; exact ⟨_, r e, _, v, p, rfl⟩
      · have e : j % 2 = 1 := by omega
        rw [e] at p; simp only [e] at v; exact ⟨_, v, p⟩)
  refine ⟨X, u, fun z m => (g z m).1, fun DK r1 d1 => ?_⟩
  obtain ⟨W, a, b, c⟩ := pick (Q := fun (z : Ty × _) (w : ℕ × _) => w.1 = z.1.1 ∧ DecK (hkX i) DK w.1 w.2 ∧ (opn i.1).CelX w.1 z.1.2 w.2 ∧ (w.1 = 0 → d4 w.2 176 = anc z.2))
    ((X.flatMap tabs).filter fun z => z.1.1 < 2 ∧ (t.lf z.1.1).Row Bt.RealK z.1.2 z.2) fun z m => have ⟨m, u⟩ := mem_filter.1 m; have u := of_decide_eq_true u
      have ⟨w, v⟩ := d1 _ u.1 _ _ ⟨u.2.1, fun j l => r1 _ m j l (u.2.2 j l)⟩; ⟨(_, w), rfl, v⟩
  refine ⟨W, a.trans (length_filter_le ..), fun w m => have ⟨_, v⟩ := b w m; v.2.1, f _ fun q v => (hasQ (I := I) (v := fun y A => ∃ ln, ((0, y), ln) ∈ X.flatMap tabs ∧ (t.lf 0).Row Bt.RealK y ln ∧ anc ln = A)
    (s := fun y => ∃ ln, ((1, y), ln) ∈ X.flatMap tabs ∧ (t.lf 1).Row Bt.RealK y ln) (k q v).1 fun o w0 j l y e => ?_).mono (fun y A ⟨ln, m, r, e⟩ => ?_) fun y ⟨ln, m, r⟩ => ?_⟩
  · obtain ⟨z, w, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w0⟩ : o ∈ X.map (·.1))
    have := (g z w).2 j l y e; split at this <;> simp only [*, ite_true, ite_false]
    exacts [this.imp fun _ => .imp_right (.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩), this.imp fun _ => .imp_left fun p => mem_flatMap.2 ⟨z, w, p⟩]
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, z⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨two_pos, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v, (z rfl).trans e⟩
  · obtain ⟨⟨_, w⟩, u, rfl, -, v, -⟩ := c _ (mem_filter.2 ⟨m, decide_eq_true ⟨one_lt_two, r⟩⟩); exact ⟨w, mem_map.2 ⟨_, u, rfl⟩, v⟩
end
namespace Cfg
open CompiledCircuits.MaskedVerifierText
/-- Down4 with the child's event on its file -/
def Down4Q (c : Cfg) (n : c.ts = 1) (m : ByteArray) (d : AdTop) (Ψ : Us → Prop) (W : List (Bool × Asg)) : Prop := ∀ D, (∀ w, (true, w) ∈ W → ∀ b < (parse (sec m 7)).NB,
  Leaf.Gate Leaf.RealLg (RowChecker.blk w b) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w b)) → DownCChild (sec m 7) d.L d.gh n (c.dcC d.gh) D →
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecC D (ev w (d.gh.2.var 247)) (tb w)) ∧ Ψ (X.map (c.rd d tb))
attribute [local irreducible] check TowerProofs.ByteImages.sec DecC in
theorem downTopQ {c : Cfg} {n : c.ts = 1} {m} {d : AdTop} {A W} {Ψ : Us → Prop} (h : c.ok = true) (ks : c.check .s (sec m 17) (sec m 18) d.p' d.L' d.gs d.x' = true) (f : ∀ Z, c.Units n A Z → Ψ Z)
    (y : ∀ q ∈ A, HasQ (c.instQ n c.chid QuadByteHash.p12) (fun y A => ∃ w, (true, w) ∈ W ∧ OnFile (sec m 7) y w ∧ d4 w 176 = A) (fun y => ∃ w, (false, w) ∈ W ∧ OnFile (sec m 18) y w) q.1) : c.Down4Q n m d Ψ W := fun D r k => by
  classical
  choose! T t using k
  have e : ∀ w, w ∈ W.filter (fun w => ∃ y, OnFile (sec m (if w.1 then 7 else 18)) y w.2) ↔ w ∈ W ∧ _ := fun _ => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  generalize W.filter _ = X at e
  let I := c.instQ n c.chid QuadByteHash.p12; have F : c.Fit I := fitInst n h c.chid QuadByteHash.p12
  have tv := fun w y (u : (true, w) ∈ W) (z : OnFile (sec m 7) y w) => have ⟨_, z⟩ := z; t w ⟨z.one, fun b l => ⟨r w u b l (z.bk b l).1, (z.bk b l).2⟩, z.rows⟩
  have ov : ∀ w y, (true, w) ∈ W → OnFile (sec m 7) y w → UOk I c.P c.Hs c.Au c.G true (I.o.H LedgerRules.ChainCircuits.DomainTagNumber.it [decW (d4 w 169), decW (d4 w 176)]) (c.rd d T (true, w)).1 (c.rd d T (true, w)).2 := fun w y u z => by
    obtain ⟨_, _, b, i, f⟩ := (tv w y u z).2.item
    show UOk _ _ _ _ _ _ _ (.inr (unitP c.cut d.L (fun _ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (T w)).rows) w)) _
    rw [b]; exact ⟨rfl, i, ⟨Option.isSome_of_eq_some f, nofun⟩, nofun⟩
  have os : ∀ w y, OnFile (sec m 18) y w → UOk I c.P c.Hs c.Au c.G true (decW y) (c.rd d T (false, w)).1 (c.rd d T (false, w)).2 := fun w y ⟨_, v⟩ =>
    have ⟨a, _, b, d⟩ := s_ok (Hs := c.Hs) c.au_nat (parts F ks).2.2.1 v; ⟨rfl, a, true_s ((c.ok_P h).on _) b d, nofun⟩
  refine ⟨T, X, fun w u => ((e w).1 u).1, fun w u => have ⟨u, _, z⟩ := (e _).1 u; (tv w _ u z).1, f _ ⟨forall_mem_map.2 ?_, fun q v => (y q v).hasTop
    (fun y A ⟨w, u, z, a⟩ => ⟨_, mem_map_of_mem ((e (true, w)).2 ⟨u, _, z⟩), ?_⟩) fun y ⟨w, u, z⟩ => ⟨_, mem_map_of_mem ((e (false, w)).2 ⟨u, _, z⟩), os w y z⟩⟩⟩
  · rintro ⟨_ | _, w⟩ u <;> obtain ⟨u, y, z⟩ := (e _).1 u
    exacts [⟨_, os w y z⟩, ⟨_, ov w y u z⟩]
  · have := ov w _ u z; obtain ⟨_, z⟩ := z; rw [z.pub, a] at this; exact this
def Rw.adC (r : Rw τ ρ) : AdC := ⟨r.d.p, r.d.p', r.d.L, r.d.L', r.d.gh, r.g, r.d.gs, r.d.x, r.d.x', r.μ⟩
/-- The test of a row; none: a tower, some ct: a seal (ct is advice; head word 56 tells the kinds apart) -/
def okK (x : Ln3 σ τ ρ) : Option Crt → Bool
  | none => x.2.1.ok fun _ => x.2.2
  | some ct => x.2.1.c.imageQ x.2.1.adC x.2.1.m x.2.2.2 ct x.2.1.aL x.2.1.pin
/-- the stamp check of a row -/
def ckK (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (bl : LedgerRules.Bytes → LedgerRules.Bytes) (cap : ℕ) (m : ByteArray) (sl : Bool) (q : Ask) : Bool :=
  if sl then closedTop cap (sealTop (opn m) ((opn m).preX ptr pa)) (q.1, bl q.2) else ckM ptr pa bl cap m q
/-- what the test gives: the steps, each rare with one primitive ideal, and Dn = the chain of the row's logs -/
def GivesK (x : Ln3 σ τ ρ) (n : x.2.1.c.ts = 1) (Dn : (TowerProofs.ReferenceVerifier.Tm → ℕ) → (Array TowerProofs.Q → ℕ) → (LedgerRules.Bytes → LedgerRules.Bytes) → List Ask → (Us → Prop) → Prop) : Option Crt → Prop
  | none => let r := x.2.1; ∃ i : (famA τ ρ fun _ => x.2.2).ι, i.1 = r.m ∧ r.c.RareSteps n i r.d ∧ Dn = fun ptr pa bl => r.Down ptr pa bl n i
  | some ct => let r := x.2.1; let adv := fun _ => (x.2.2.2, ct); ∃ i : (famX τ ρ adv).ι, i.1 = r.m ∧ let t := (famX τ ρ adv).t i
    (∀ Q, TowerProofs.GSeal.ideal.Rare (¬ Down1 τ ρ adv · i) ∅ Q (Q * (1 / 2 ^ (128 + (opn r.m).mX)) + Q ^ 2 / 2 ^ 257)) ∧
    (∀ D0 Q, ∀ ω ∈ (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).con D0, (∀ e ∈ D0, ¬ TowerProofs.FamilyFormats.Wf t.κ2 e.1) →
      (TowerProofs.FamilyFormats.ideal t.κ2 t.hK).Rare (¬ LeafDown i ·) D0 Q (TowerProofs.BlakeCipher.ρ ^ 2 * (Q * (1 / 2 ^ (128 + mK (opn r.m))) + 5 / 6 * (D0.card + Q) ^ 2 / 2 ^ 256))) ∧
    (∀ Q : ℕ, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ DownCChild (sec r.m 7) r.d.L r.d.gh n (r.c.dcC r.d.gh) ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ eC) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    Dn = fun ptr pa bl A Ψ => Down2 i ptr pa (cutQ (opn r.m) bl) A (r.c.Down4Q n r.m r.d Ψ)
attribute [local irreducible] opn Im.gsX Im.tX Im.gdX Im.okX Im.CelX Im.mX mK Down1 LeafDown DownCChild check checkCWide TowerProofs.ByteImages.sec Down2 Down3 Down4 Down4Q Units RareSteps imageBase cids tie setB Im.pre Im.preX topClosed in
theorem gives_k {x : Ln3 σ τ ρ} : ∀ {g}, okK x g = true → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB x.2.1.m = x.2.1.pin ∧ ∃ n Dn, GivesK x n Dn g ∧
    ∀ ptr pa bl A Φ, (∀ q ∈ A, ckK ptr pa bl x.2.1.cap x.2.1.m g.isSome q = true) → (∀ Z, x.2.1.c.Units n A Z → Φ Z) → Dn ptr pa bl A Φ
  | none, o => have n := (partsCheck (Bool.and_eq_true_iff.1 o).2).1; have ⟨p, i, e, q, k⟩ := image_asks (adv := fun _ => x.2.2) (n := n) o
    ⟨p, n, _, ⟨i, e, q, rfl⟩, fun _ _ bl _ _ a f => Rw.Down.mono f (k _ _ _ _ fun y m => closed_stamp _ (y.1, bl y.2) (a y m))⟩
  | some ct, o => by
    obtain ⟨_, ⟨c, pin, cap, m, d, μ, g, aL, row⟩, a, f⟩ := x
    have kv := laneV o; obtain ⟨k, o⟩ := Bool.and_eq_true_iff.1 o
    obtain ⟨u, i, e⟩ := (TowerProofs.ByteImages.FTwoLanes.FinSeal τ ρ fun _ => (f, ct)).1 _ _ _ o; dsimp only at e; subst e; have z := (okX_all o).2.1.2.2
    simp only [cellsQ, sec_eq, Bool.and_eq_true] at k
    obtain ⟨h, n, -⟩ := okQ (kidWide kv).1
    have xv := (file_q (kidWide kv).1).2.1
    have xs := Rel.exact (Bool.and_eq_true_iff.1 (parts (fitInst n h c.chid QuadByteHash.p12) k.1.2).2.2.1).1
    refine ⟨u, n, _, ⟨i, rfl, fun Q => rare_mono (fun _ => mt fun k => k i le_rfl) ((FinGSeal (τ := τ) (ρ := ρ) (adv := fun _ => (f, ct)) (opn i.1).mX).1 Q),
      fun _ _ _ r s => TowerProofs.Ideal.cap TowerProofs.BlakeCipher.rho1 (by positivity) fun l => rare_mono (fun _ => mt leafDown) (stepKU (hkX i) tSeal_k.1 z mK_seal r s l),
      capC fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A e => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepKidQ n kv l A e), rfl⟩,
      fun ptr pa bl A Φ a f => downInj (I := c.instQ n c.chid QuadByteHash.p12) (fun q v => ?_) fun W p => downTopQ h k.1.2 f fun q v =>
        (p q v).mono (fun _ _ => .imp fun _ e => ⟨e.1, celX_tab 0 two_pos xv e.2.1, e.2.2⟩) fun _ => .imp fun _ e => ⟨e.1, celX_tab 1 one_lt_two xs e.2⟩⟩
    obtain ⟨b, e, k⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 (a q v)).2
    rw [stampQ, cutQ, show openTop (bl q.2) = some b from e]; exact k
section
variable (Dn : ℕ → (Us → Prop) → Prop) (U : ℕ → Us → Prop) (Ψ : (ℕ → Us) → Prop)
/-- Nest for any back ends; says nothing until Dn is named -/
def NestK : List ℕ → (ℕ → Us) → Prop
  | [], Y => Ψ Y
  | r :: l, Y => Dn r fun Z => U r Z ∧ NestK l (Function.update Y r Z)
variable {Dn U Ψ}
theorem nestK (k : ∀ r Φ, (∀ Z, U r Z → Φ Z) → Dn r Φ) {S : ℕ → Prop} (f : ∀ Y, (∀ r, S r → U r (Y r)) → Ψ Y) : ∀ l Y, (∀ r, S r → r ∈ l ∨ U r (Y r)) → NestK Dn U Ψ l Y
  | [], Y, g => f Y fun r s => (g r s).resolve_left nofun
  | r :: l, Y, g => k r _ fun Z u => ⟨u, nestK k f l _ fun x s => if e : x = r then .inr (by subst e; rwa [Function.update_self]) else
      (g x s).imp (fun m => (mem_cons.1 m).resolve_left e) fun v => by rwa [Function.update_of_ne e]⟩
end
variable (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt)
/-- The test; g = the kind of the row with a given pin -/
def mixOk : Bool := tabOk b l && ((b :: l).map fun x => Task.spawn (prio := .dedicated) fun _ => okK x (g x.2.1.pin)).all (·.get)
variable {b l g}
attribute [local irreducible] NestK SafeS GivesK okK ckK tabOk Units in
/-- End for towers and seals, in the form of span_all -/
theorem span_mix (o : mixOk b l g = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesK ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl L, let Ck := fun t => let r := R (idx l t); ckK ptr pa bl r.cap r.m (g r.pin).isSome
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestK (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.Units (n r) (As r)) (fun Y => SafeS h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb ls ch s A, AccS I P (H0 cs) (schC cs) L Lb Ck ls ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ ls ch s A, AccS I P (H0 cs) (schC cs) L (laneNet (primL ln v0) I.o q) Ck ls ch s A → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨k, a⟩ := Bool.and_eq_true_iff.1 o
  replace a := forall_mem_map.1 (all_eq_true.1 a)
  choose p n Dn q z using fun r => gives_k (a _ (row_mem b l r))
  refine ⟨k, n, Dn, fun r => ⟨p r, q r⟩, fun ptr pa bl L => ?_⟩
  intro Ck End
  have e : ∀ Lb ls ch s (A : List (ℕ × Ask)), AccS (I0 (tab_el k)) (cfg b l 0).P (H0 (cfg b l)) (schC (cfg b l)) L Lb Ck ls ch s A → LaneRun (I0 (tab_el k)).o (cfg b l 0).P Lb ls ch s.2 ∧ ∀ Fr : Prop, (Fr → Fresh ch) → End Fr ch A := fun Lb ls ch s A u => by
    have y := AccS.node (I := I0 (tab_el k)) (F := fam (tab_el k) QuadByteHash.p12) u
    refine ⟨y.2.2, fun Fr fr => nestK (U := fun r => (rw b l r).c.Units (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => floorS (Z := Y ∘ idx l) (tab_el k) u
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact (y.1 x w).1
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms gives_k
#print axioms span_mix
end Cfg
end CompiledCircuits
