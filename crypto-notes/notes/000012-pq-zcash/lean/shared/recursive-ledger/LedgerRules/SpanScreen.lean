import LedgerRules.SpanSpreadRows
import LedgerRules.ScreenEnd
/-! The screen's end on a chain with spread S, towers and seals, and upgrades. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (A : Table W4)
/-- Rel.Ok without the clause on rows: the request names the branch of height ρ.t -/
def RelA {R : LedgerRules.ChainCircuits.Reads W4} (ρ : DevicePress.Rel R) : Prop := let o := (I0 h).o
  ρ.T.press o ρ.sd R ρ.occ ρ.one ρ.sole ρ.ys ρ.gs ρ.c ρ.en ρ.ln ρ.own ρ.F ρ.x = some ρ.r ∧ consents ρ.M ρ.r.2 = true ∧ ρ.F.q.hd.branch = (cs ρ.t).P.branch ∧
  BranchPress.pick o (DefaultFormat.row ρ.T.tab) ρ.F.q.hd = some (ρ.Y, true) ∧ ρ.T.rows ⊆ A.rows ∧ ∀ m ∈ ρ.who, m.Z ∈ DefaultFormat.all A.tab ∧ m.Z.s.has m.j = true
/-- SafeT's lists and finders, with the calls of the releases L; N = honest notes -/
def ScrT (Fr : Prop) (ch : List (Blk W4 × List (Mt W4))) (Z : ℕ → Ut) : Prop := let b := cs 0; let o := (I0 h).o; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
  let X := (range ch.length).flatMap fun t => (Z t).map (t, ·.1); let f := cs1 (I := I0 h) F (fun t => (cs t).r) b.d; let g := cs2 (I := I0 h) F
  ∃ B ⊆ liftS (I := I0 h) F ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧ ∀ B' R N ms (L : List (DevicePress.Rel R)), B ⊆ B' → Tg B' → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ) →
    (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) → (NC o.H (zero o) B' → Fr) →
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X g (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o)
      (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ (B' ++ relC F b.d (bodies (ch.map (·.1))) J N L) ++ [])) X f
      (Screened o b.P (H0 cs) b.d (Kept F A J ch ms) (fun y => ∃ t < ch.length, ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y) J ch N L))
variable {h A}
attribute [local irreducible] OrBreak WitClean Screened Hon.Safe Own Ver in
theorem SafeT.screen {Fr ch Z s} (w : SafeT h Fr ch Z) (ok : A.ok = true) (rw : ∀ t, ∀ B ∈ A.rows, B.par.branch = (cs t).P.branch → B.par = (cs t).P ∧ B.d = (cs 0).d)
    (c : ChainS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch (ch.map (mb (I0 h).o)) s) : ScrT h A Fr ch Z := w.2.imp fun _ w => ⟨w.1, w.2.1, fun B' R N ms L x y la u nt f =>
  (w.2.2 (B' ++ relC (fam h QuadByteHash.p12) (cs 0).d (bodies (ch.map (·.1))) _ N L) ⟨[], []⟩ (fun _ q => mem_append_left _ (x q))
    (Tg_app.2 ⟨y, Tg_app.2 ⟨Hon.tg (scQuad (dials h)) _ _, Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩)
    ⟨nofun, nofun⟩ fun n => f (n.mono (subset_append_left ..))).imp (·.imp fun w => screened (F := (fam h QuadByteHash.p12).boxed) (la ok)
      (fun ρ m => have ⟨a, b, d, e, i, j⟩ := u ρ m; ⟨a, b, fun B v z => (rw ρ.t B (i v) (z.trans d)).imp_left (·.trans (next_el h ρ.t).2.2.1.symm), e, i, j⟩) nt
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ (mem_append_right _ q))))) (by omega) c
      (wit_imp (fun _ ⟨_, _, _, _, _, _, r, e, _, s⟩ p a b => (s p a b).imp fun _ v => ⟨r.length, e.length_le, v⟩) w.1))⟩
end
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap cbLn : ℕ} {L : Lim}
theorem own_row {au body} (k : tabOk b l = true) (o : rowsOk b l ex m cap au cbLn body = true) (t) : ∀ B ∈ (tableOf b l ex m cap).rows, B.par.branch = (cfg b l t).P.branch → B.par = (cfg b l t).P ∧ B.d = (cfg b l 0).d := fun B v e => by
  have z := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (rows_tab o).2).1).2
  have p := find_own z v; rw [e] at p
  cases p.symm.trans (find_own z (brAt_mem t))
  have := tab_el k t; simp only [next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at this
  exact ⟨rfl, this.2.2.2.2.2.2.2.2⟩
attribute [local irreducible] NestKS SafeT ScrT mixRows rowsOk GivesKS okKS ckK tabOk UnitsS in
/-- End, from bytes to the screen: span_mixS with the devices' table = the table of tested rows -/
theorem span_screen (o : mixRows b l g ex m cap cbLn L = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ckK ptr pa bl r.cap r.m (g r.pin).isSome q = true) →
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsS (n r) (As r)) (fun Y => SafeT h Fr ch (Y ∘ idx l) ∧ ScrT h (tableOf b l ex m cap) Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb ls ch s A, AccS I P (H0 cs) (schC cs) (fun _ => L) Lb Ck ls ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ ls ch s A, AccS I P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck ls ch s A → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨o, ro, -⟩ := mixRows_ok o; obtain ⟨k, a⟩ := Bool.and_eq_true_iff.1 o
  replace a := forall_mem_map.1 (all_eq_true.1 a)
  choose p n Dn q z using fun r => gives_kS (a _ (row_mem b l r))
  refine ⟨k, n, Dn, fun r => ⟨p r, q r⟩, fun ptr pa bl Ck ck => ?_⟩
  intro End
  have e : ∀ Lb ls ch s (A : List (ℕ × Ask)), AccS (I0 (tab_el k)) (cfg b l 0).P (H0 (cfg b l)) (schC (cfg b l)) (fun _ => L) Lb Ck ls ch s A → LaneRun (I0 (tab_el k)).o (cfg b l 0).P Lb ls ch s.2 ∧ ∀ Fr : Prop, (Fr → Fresh ch) → End Fr ch A := fun Lb ls ch s A u => by
    have y := AccS.node (I := I0 (tab_el k)) (F := fam (tab_el k) QuadByteHash.p12) u
    refine ⟨y.2.2, fun Fr fr => nestKS (U := fun r => (rw b l r).c.UnitsS (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => (fun w => ⟨w, w.screen (rows_tab ro).2 (own_row k ro) y.2.1.toO.split.1⟩) <| floorX (Z := Y ∘ idx l) (tab_el k) u
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact ck _ _ (y.1 x w).1
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms span_screen
end CompiledCircuits.Cfg
