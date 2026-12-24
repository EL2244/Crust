import LedgerRules.SpanMaskedSealSpread
import LedgerRules.SpreadFileLiveness
/-! Liveness on the chain (spread S, any t, towers and seals, upgrades). -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true)
/-- the host's own V witnesses -/
def ownV (t : ℕ) (r : Option (Pack W4 × List (Stp W4))) : List (ℕ × Fact W4 × Wit W4) := ((r.map (·.2)).getD []).filterMap fun | .own (.v x) w => some (t, .v x, w) | _ => none
/-- whole_live's premises for a built plan p whose rows fit (fitS); s = the chain's state and any lane state; the finders' lists are SafeT's -/
def LiveT (Fr : Prop) (ch : List (Blk W4 × List (Mt W4))) (Z : ℕ → Ut) : Prop := let b := cs 0; let P := b.P; let o := (I0 h).o; let F := fam h QuadByteHash.p12; let c := cs ch.length; let Q := F.at' ch.length
  let f1 := cs1 (I := I0 h) F (fun t => (cs t).r) b.d; let f2 := cs2 (I := I0 h) F
  ∀ (Lb : LaneB W4) (s : St W4 (Win W4 × Ch W4) × Lb.S) (_ : ChainS o P (H0 cs) F.sch (ch.map (mb o)) s.1) (_ : Fr) (_ : Q.Wide) (_ : Q.C ≤ c.m)
    (_ : ∀ t < ch.length, (cs t).room ≤ wideQuad P false c.dQuad) {Au' ks nk x q ck p all f fee n}
    (_ : Built o Q Au' ks nk x q ck p all f) (_ : n ≤ ch.length)
    (_ : ∀ y ∈ q.ins, accept o P (H0 cs) (now F ch) (ks y.1) y.2 = true ∧ (∃ l ∈ (now F ch).leaves.take n, y.2.cm o ∈ l) ∧
      min Q.C q.ins.length * (P.x n - (now F ch).born P (y.2.cm o)) ≤ c.K)
    (_ : q.ext.coin = 0 ∨ ∀ y ∈ bodies (ch.map (·.1)), y.coin ≠ q.ext.coin)
    (_ : (q.ext.till = 0 ∨ ch.length ≤ q.ext.till) ∧ p.q.hd.till.toNat < 2 ^ 32) (_ : ch.length < (P.x n + 2) * P.E)
    (_ : Q.win = 0 ∨ P.x n ≤ x + Q.win.toNat) (_ : fee ≤ q.cap) (_ : ch.length + 1 < 2 ^ P.dH)
    {rw Ky} (_ : FitS o Q c.r b.d p rw Ky), let X := ((range ch.length).flatMap fun t => (Z t).map (t, ·.1)) ++ ownV ch.length (prove o Q (upH (H0 cs) (F.h ch.length)) (now F ch) nk p [] fee n)
    ∃ B ⊆ liftS (I := I0 h) F ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧ let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B ++ versC (F.N ch.length).sc.core ks nk q ck p (now F ch) [] fee n)
      OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X f2 (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X f1
        ((∃ a ∈ C ++ X.flatMap f1, o.H a.1 a.2 = oneQuad (val o)) ∨ LivesS b.nt b.chid b.chid QuadByteHash.p12 b.d (dials h) ch Lb s nk p rw Ky fee n))
attribute [local irreducible] UOkS HasTop OrBreak Cover2 WitClean Ver LivesS FitS prove in
theorem floorL {L Lb Ck ls ch s A} {Z : ℕ → Ut} {As : ℕ → List Ask} (a : AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s A) (i : ∀ q ∈ A, q.2 ∈ As q.1)
    (u : ∀ t < ch.length, (cs t).UnitsS (next_el h t).2.1 (As t) (Z t)) {Fr} (fr : Fr → Fresh ch) : LiveT h Fr ch Z := by
  have ⟨a1, a2, _⟩ := AccS.node (I := I0 h) (F := fam h QuadByteHash.p12) a
  have tr : ∀ x ∈ (range ch.length).flatMap fun t => (Z t).map (t, ·.1), (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS (I0 h).o ((fam h QuadByteHash.p12).at' x.1) (upH (H0 cs) ((fam h QuadByteHash.p12).h x.1)) (cs x.1).r (cs 0).d 1 x.2.1 x.2.2 = some l ∧
      ∀ y ∈ l, ∃ z ∈ Z x.1, ∃ σ ∈ z.2, (cs x.1).Ver σ y := forall_mem_flatMap.2 fun t m => forall_mem_map.2 fun z v =>
    have ⟨_, k⟩ := (u t (mem_range.1 m)).1 z v; have ⟨_, p, l, q, w⟩ := unitS h k; ⟨p, l, q, fun y n => ⟨z, v, w y n⟩⟩
  have a3 := a2.mono (d := fun t => HasTop (I0 h) fun _ y => ∃ v, (t, v) ∈ ((range ch.length).flatMap fun t => (Z t).map (t, ·.1)) ∧ v.1.item (I0 h).o = decW y) fun t q ⟨e, m⟩ =>
    (((u t (a1 _ m).2).2 _ (i _ m)).mono fun _ _ ⟨z, v, k⟩ => ⟨z.1, mem_flatMap.2 ⟨t, mem_range.2 (a1 _ m).2, mem_map_of_mem v⟩, (unitS h k).1⟩).ops (by
      have e := (next_el h t).2.2.2.2.2; show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e.2.1, e.1])
  unfold LiveT; intro b P o F c Q f1 f2 Lb s cs' f wi hm wd Au' ks nk x q ck p all f0 fee n bt le ins coin till age win hfee room rw Ky fit X
  have tr' : ∀ x ∈ X, (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS o (F.at' x.1) (upH (H0 cs) (F.h x.1)) (cs x.1).r b.d 1 x.2.1 x.2.2 = some l ∧ ∀ y ∈ l, True := forall_mem_append.2
    ⟨fun x m => (tr x m).imp_right (.imp fun _ z => ⟨z.1, fun _ _ => trivial⟩), fun _ m => by
      obtain ⟨t, mt, e⟩ := mem_filterMap.1 m
      cases r : prove o Q (upH (H0 cs) (F.h ch.length)) (now F ch) nk p [] fee n with
      | none => rw [r] at mt; cases mt
      | some y =>
        obtain ⟨an, ws, _, _, ok, _, e2⟩ := LedgerRules.ChainCircuits.prove_inv _ _ _ (k := y.1) (st := y.2) r
        rw [r] at mt
        obtain ⟨z, mz, rfl⟩ := mem_map.1 (e2 ▸ (show t ∈ y.2 from mt))
        obtain ⟨j, w, mw, rfl | rfl⟩ := (mem_tabOf ..).1 mz <;> cases e
        exact ⟨nofun, [], (vOk_iff (Au := box) ..).1 (Bool.and_eq_true_iff.1 ok).2 j w mw, nofun⟩⟩
  obtain ⟨B, b1, b2, b3⟩ := (a3.mono fun _ _ => .mono fun _ _ => .imp fun _ => .imp_left (mem_append_left _)).coverS (X := X) (r := fun t => (cs t).r) (V := fun _ _ => True) (fun t => (next_el h t).2.2.2.2.2.2.2.1.trans (by decide)) tr'
  have w6 : ∀ x ∈ X, ∀ c ∈ f2 x, WfQuad c.1 c.2 := fun x m c q => by
    obtain ⟨-, _, g, -⟩ := tr' x m; obtain ⟨_, g⟩ := rs_bare g
    obtain ⟨hr, e, ps, rs, ok, q⟩ := slot_ok (F.ok x.1) g q
    exact rows_wf (P := upP _ (cs x.1).dial.par) (d := (cs x.1).dial.d) (m := (cs x.1).dial.m) (hr := hr) (x := e) (ps := ps) (rs := rs) ((dials h).each x.1).1 ok c q
  exact ⟨B, b1, b2, (node_break (F := F.boxed) (dials h).base.1 (LedgerRules.Safe.readsQuad ..) (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, fun c m => liftS_tg _ c (b1 m)⟩, versC_tg (scQuad (dials h) _) _ _ _ _ _ _ _ _ _⟩)
    (fun x _ => Tg_app.2 ⟨Tg_app.2 ⟨factC_tg _, witC_tg (scQuad (dials h) x.1) _⟩, spTg _⟩) (filesQuad (dials h) a3.toO) w6 a3.toO fun nc =>
    ⟨fr f, b3 _ _ (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_right _ q))) (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_left _ q))) nc⟩).imp
    (·.imp fun w => Decidable.or_iff_not_imp_left.2 fun one => lives_box (dials h) w cs' (fun a m e => one ⟨a, m, e⟩) (fun _ m => by
      iterate 6 refine mem_append_left _ ?_
      exact m) wi hm wd bt le ins coin till age win hfee room (fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ m))) (fun a m => by
      obtain ⟨t, mt, m⟩ := mem_flatMap.1 m
      match t, m with
      | .own (.v x) (.v ls w), m => exact mem_append_right _ (mem_flatMap.2 ⟨_, mem_append_right _ (mem_filterMap.2 ⟨_, mt, rfl⟩), m⟩)) fit)⟩
/-- what checkNode accepts with no test on stamps, nodeTop accepts once its stamps pass Ck -/
theorem nodeTop_of {o P Hs L Lb Ck s hd lb x y} (a : checkNode P o Hs L Lb (fun _ _ => true) s hd lb x = .ok y) (k : ∀ q ∈ askedTop o P s.1 y.2.1 x, Ck q = true) : nodeTop o P Hs L Lb Ck s hd lb x = .ok y :=
  have ⟨a, b⟩ := (withLane_ok ..).1 a; (withLane_ok ..).2 ⟨checkTop_ok.2 ⟨a, k⟩, b⟩
/-- so the accepted chain grows: LiveT's ChainS premise holds at the node's state, and LivesS's block (Check = true) is a step of AccS once its stamp passes Ck -/
theorem grow {L Lb Ck ls ch s A} (a : AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s A) : let F := fam h QuadByteHash.p12; let o := (I0 h).o; let Q := F.at' ch.length
    ChainS o (cs 0).P (H0 cs) F.sch (ch.map (mb o)) s.1 ∧ ∀ hd lb x y, checkNode Q o (upH (H0 cs) (F.h ch.length)) (L ch.length) Lb (fun _ _ => true) s hd lb x = .ok y →
      (∀ q ∈ askedTop o Q s.1 y.2.1 x, Ck ch.length q = true) → ∃ A', AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck (lb :: ls) (y.2 :: ch) y.1 A' := by
  have z := (AccS.node (I := I0 h) (F := fam h QuadByteHash.p12) a).2.1
  refine ⟨z.toO.split.1, ?_⟩; rw [← z.n]; exact fun hd _ x _ u k => ⟨_, .cons (hd := hd) (x := x) a (nodeTop_of u k)⟩
end
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt}
attribute [local irreducible] NestKS LiveT GivesKS okKS ckK tabOk UnitsS in
/-- End, liveness on the chain: the test mixOkS gives LiveT -/
theorem span_live (o : mixOkS b l g = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl L (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ckK ptr pa bl r.cap r.m (g r.pin).isSome q = true) →
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsS (n r) (As r)) (fun Y => LiveT h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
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
    refine ⟨y.2.2, fun Fr fr => nestKS (U := fun r => (rw b l r).c.UnitsS (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => floorL (Z := Y ∘ idx l) (tab_el k) u
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact ck _ _ (y.1 x w).1
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms span_live
#print axioms grow
end CompiledCircuits.Cfg
