import LedgerRules.RegistryEndChecked
import LedgerRules.RegistryServiceChild
import ServiceChild.WitnessDecode
import ServiceChild.ServiceChild
/-! The chain theorem rec_all, which removes the hypothesis Svc from rec_mix. Both children use one joint slice of the cipher, and each child's event has its own bound. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → AdQ)
def mixS : Bool := mixK b l g sh ex m cap cbLn L S z ct && (b :: l).all fun x => !isC ex x || svOk (S := S x.2.1.pin) x.2.1.c (z x.2.1.pin) (sv x.2.1.pin)
variable {b l g sh ex m cap cbLn L S z ct sv}
attribute [local irreducible] ServiceTables.checkAsk ServiceTables.okAll ServicePolyTest.omOk Rel.checkCL cE glueC DecSK Chains rt CachedHistory.Kid in
theorem svc [Shp] {c : Cfg} {z s} (n : c.ts = 1) (k : svOk c z s = true) : (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ G, AllSK c.chid G → let I := c.instQ n c.chid QuadByteHash.p12; ∃ ts : Asg → _, ∀ w,
    let Y := rt I.x.o ChildRows.KA0 ((c.tabSv (ts w)).calls I.x.o); (∀ a ∈ Y, domD a) ∧ (DerivationTables.Rows z.b z.d.xb 3 w → DerivationTables.Logs G w → c.DecSK G (w ∘ s.hm.c) (ts w) ∧ ∀ D, Y ⊆ D → Svc c z.e I (rt I.x.o (cE c 9) D) w) := by
  obtain ⟨k, e⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨e1, e2, e3, -⟩ := of_decide_eq_true e; have u := Bool.and_eq_true_iff.1 k
  refine ⟨fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A b => (TowerProofs.Ideal.PrC_empty ..).trans_le (ServiceTables.child_know (pk := c.chid) (Bool.and_eq_true_iff.1 u.1).2 ((ServicePolyTest.omOk_eq _).symm.trans u.2) l A b), fun G d => ?_⟩
  choose! ts t using fun w (r : DerivationTables.Rows z.b z.d.xb 3 w ∧ DerivationTables.Logs G w) => s_know n (h_nat true) k d w r.1.1 (fun j l => ⟨r.2 j l (r.1.2.1 j (e1 ▸ l)).1, (r.1.2.1 j (e1 ▸ l)).2⟩) r.1.2.2
  exact ⟨ts, fun w => ⟨fun a v => (svL_wf n _ a v).imp_left fun ⟨_, _, _, q⟩ => q ▸ ⟨.inr (by decide : 68 < 1044), (by decide : 1044 < 2 ^ 64)⟩, fun r g => (t w ⟨r, g⟩).imp_right fun y D v => by rw [Svc, e2, e3]; exact kid_rt y v⟩⟩
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] DevX NestKS GivesKS UnitsS tabX LostP LostC FrameRows.GoodFrame Files TwoLoose OrBreak sealOk ckK okKS kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk blkW DerivationTables.kept DerivationTables.Rows DerivationTables.Logs mixK recWide svOk AllSK DecSK tabSv BrkD Dec cal Svc Ver sgs Links DerivationTables.pool AllK digest hdr FrameRows.trap rt cE KeyHit in
/-- End, with the service child: rec_mix, where G also holds the real calls of each hv and Ds are the calls of its decoded table. Each child's event has its own bound. -/
theorem rec_all (o : mixS b l g sh ex m cap cbLn L S z ct sv = true) : ∃ k : tabX b l ex = true, let h := tab_ex k; let cs := cfg b l; let W := rw b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let kc := fun r => isC ex ((b :: l).getD r b); let cy := fun t => kc (idx l t); let gy := fun t => rgy sh (W (idx l t)).pin; let Z := fun t => z (W (idx l t)).pin; let N := fun t => S (W (idx l t)).pin
    (∀ R, TiedBase (famX cy h R) A c.d 1) ∧ (∀ t, cy t = true → recWide (S := N t) (cs t) (Z t) (ct (W (idx l t)).pin) (decW (gy t).key) = true ∧
      ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧
    (∀ t, cy t = true → ∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ AllSK c.chid ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∃ (n : ∀ r, (W r).c.ts = 1) (Dn : ℕ → _), (∀ r, kc r = false → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (W r).m = (W r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (W r).pin)) ∧
    ∀ G, AllK c.chid G → AllSK c.chid G → ∃ (tb : ℕ → _) (ts : ℕ → Asg → _), ∀ ptr pa (st : LedgerRules.Bytes → LedgerRules.Bytes) (Ck : ℕ → Ask → Bool) (Vf : ℕ → _), (∀ t q, let r := W (idx l t); cy t = false → Ck t q = true → ckK ptr pa st r.cap r.m (g r.pin).isSome q = true) →
    ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (Vf t) st y.1 y.2) ls ch s Ak Q0 →
    ∀ (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let ob := fun y => DerivationTables.pool (S := N y.1) (cs y.1) (Z y.1) I (X y); let sp := fun y => (ob y).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ v ∈ sgs (cs t) (Z t).d x.1 x.2, (cs t).Ver v (a, u))
    let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 (((cs y.1).tabSv (ts y.1 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds))
    let E := rt I.x.o (cE c 9) D
    (∀ y ∈ Q, DerivationTables.Tree (S := N y.1) (cs y.1) (Z y.1) (X y) G (digest I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) ∧ ∀ w, (3, w) ∈ X y → DerivationTables.Logs (S := N y.1) G w) →
    (∀ y ∈ Q, Dec (cs y.1) (Z y.1) (tb y.1) (X y) G) ∧ (∀ y ∈ Q, ∀ w, (3, w) ∈ X y → (cs y.1).DecSK G (w ∘ (sv (W (idx l y.1)).pin).hm.c) (ts y.1 w)) ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch); let As := fun r => (Ak.filter (idx l ·.1 = r)).map (·.2)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 (if Q = [] then [] else D)
      ((∃ y ∈ Q, KeyHit I E ∨ LostC (S := N y.1) (cs y.1) (Z y.1) (X y)) ∨ (∃ y ∈ Q, LostP c.nt c.chid ((gy y.1).n, hdr I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      NestKS (fun r => Dn r ptr pa st (As r)) (fun r => (W r).c.UnitsS (n r) (As r)) (fun Y => ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (Y ∘ idx l) R)
        ((range (l.length + 1)).filter (!kc ·)) fun _ => [])) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, ti, cz, n, Dn, gv, H⟩ := rec_mix o
  refine ⟨k, ?_⟩; intro h cs W I c F A kc cy gy Z N; have pl : ∀ t, (cs t).chid = c.chid := fun t => (next_el h t).2.2.2.2.2.2.1
  replace r := fun t (i : cy t = true) => @svc (N t) (cs t) _ _ (next_el h t).2.1 ((Bool.or_eq_true_iff.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))).resolve_left (by rw [show isC ex _ = true from i]; nofun))
  refine ⟨ti, cz, fun t i => pl t ▸ (r t i).1, n, Dn, gv, fun G ak as => ?_⟩
  obtain ⟨tb, H⟩ := H G ak; choose! ts gs using fun t i => (r t i).2 G (by rw [pl]; exact as)
  refine ⟨tb, ts, fun ptr pa st Ck Vf ck ln v0 sub must ls ch s Ak Q0 ac X => ?_⟩
  intro Q vs as ob sp sg Ds D E e
  replace gs := fun y (u : y ∈ Q) w => by have := gs _ (mem_filter.1 u).2 w; rw [(inst_eq h _).1, (inst_eq h _).2] at this; exact this
  have j := fun y u w v => (gs y u w).2 ((e y u).1.1 (3, w) v).1.2 ((e y u).2 w v)
  have H := H ptr pa st Ck Vf ck ln v0 sub must ls ch s Ak Q0 ac Ds X (forall_mem_flatMap.2 fun y u => forall_mem_flatMap.2 fun x _ => (gs y u _).1) fun y u => ⟨(e y u).1, fun w v => (j y u w v).2 _ fun _ q =>
    mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨y, u, mem_flatMap.2 ⟨_, mem_filter.2 ⟨v, rfl⟩, q⟩⟩)))⟩
  exact ⟨H.1, fun y u w v => (j y u w v).1, H.2⟩
#print axioms rec_all
end CompiledCircuits.Cfg
