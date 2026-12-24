import LedgerRules.SpanScreen
import LedgerRules.DeviceEndTheorem
/-! device_end on the table (spread S, any tmax, towers and seals, upgrades). -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (A : Table W4)
/-- SafeT's lists and finders, with the calls of all enrolments I and releases L; leaves are made at alg 1; N = honest notes -/
def DevT (ch : List (Blk W4 × List (Mt W4))) (Z : ℕ → Ut) : Prop := let b := cs 0; let o := (I0 h).o; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
  let X := (range ch.length).flatMap fun t => (Z t).map (t, ·.1); let f := cs1 (I := I0 h) F (fun t => (cs t).r) b.d; let g := cs2 (I := I0 h) F
  ∃ B ⊆ liftS (I := I0 h) F ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧ ∀ B' R N ms KL (I : List (Enr W4)) (L : List (DevicePress.Rel R)), B ⊆ B' → Tg B' → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ ∧ Small ρ.c) → (∀ e ∈ I, e.Ok o A KL) →
    (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) → let V := fun y => ∃ t < ch.length, ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X g (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o)
      (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ (B' ++ (finC o b.d I L ++ relC F b.d (bodies (ch.map (·.1))) J N L)) ++ [])) X f
      (Screened o b.P (H0 cs) b.d (Kept F A J ch ms) V J ch N L ∧ More F.boxed A b.d KL 1 V J ch N I L))
variable {h A}
attribute [local irreducible] OrBreak WitClean Screened Hon.Safe Own Ver in
theorem SafeT.dev {Fr ch Z s} (w : SafeT h Fr ch Z) (f : Fr) (fr : LedgerRules.Safe.Fresh ch) (ok : A.ok = true) (ti : TiedBase (fam h QuadByteHash.p12).boxed A (cs 0).d 1)
    (c : ChainS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch (ch.map (mb (I0 h).o)) s) : DevT h A ch Z := w.2.imp fun _ w => ⟨w.1, w.2.1, fun B' R N ms KL I L x y la u io nt =>
  (w.2.2 (B' ++ (finC (I0 h).o (cs 0).d I L ++ relC (fam h QuadByteHash.p12) (cs 0).d (bodies (ch.map (·.1))) _ N L)) ⟨[], []⟩ (fun _ q => mem_append_left _ (x q))
    (Tg_app.2 ⟨y, Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC LedgerRules.Safe.noteC cmC; tg⟩, Tg_app.2 ⟨Hon.tg (scQuad (dials h)) _ _, Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩⟩)
    ⟨nofun, nofun⟩ fun _ => f).imp (·.imp fun w => dev_words (la ok) ti
      (fun ρ m => have ⟨⟨a, b, d, e, i, j⟩, n⟩ := u ρ m; ⟨⟨a, b, fun B v z => ⟨(ti B (i v)).2.2 _ (z.trans d).symm, (ti B (i v)).2.1⟩, e, i, j⟩, n⟩) io nt
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ (mem_append_right _ q))))) (by omega) c fr
      (wit_imp (fun _ ⟨_, _, _, _, _, _, r, e, _, s⟩ p a b => (s p a b).imp fun _ v => ⟨r.length, e.length_le, v⟩) w.1))⟩
end
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap cbLn : ℕ} {L : Lim}
theorem tied_rows {au body} (k : tabOk b l = true) (o : rowsOk b l ex m cap au cbLn body = true) : TiedBase (fam (tab_el k) QuadByteHash.p12).boxed (tableOf b l ex m cap) (cfg b l 0).d 1 := fun B v => by
  have z := (rows_tab o).2; simp only [Table.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq] at z
  have z := (z.2.1.1.1.1 B v _ (brAt_mem 0)).1.1.1.1.1
  exact ⟨z.1, z.2, fun t e => (own_row k o t B v e.symm).1.trans (next_el (tab_el k) t).2.2.1.symm⟩
/-- the premise up of join_end -/
theorem up_rows (k : tabOk b l = true) : ∀ B ∈ (tableOf b l ex m cap).rows, ∃ Q, B.par = upP (cfg b l 0).P Q := forall_mem_map.2 fun x v => by
  have n : ∀ y ∈ b :: l, b.2.1.c.next y.2.1.c = true := fun y u => by have := all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 y u; simp only [Bool.and_eq_true] at this; exact this.1.1.1
  rw [cfg0 k]; exact ⟨_, (next_el (cs := fun | 0 => b.2.1.c | _ + 1 => x.2.1.c) (fun | 0 => n _ (.head _) | _ + 1 => n _ v) 1).2.2.1.symm⟩
attribute [local irreducible] NestKS SafeT DevT TiedBase mixRows rowsOk GivesKS okKS ckK tabOk UnitsS in
/-- End, from bytes to the device: span_mixS, then Screened and More (dev_words) on the table of tested rows; LaneSafe is the premise of joined, lane_end -/
theorem span_device (o : mixRows b l g ex m cap cbLn L = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ckK ptr pa bl r.cap r.m (g r.pin).isSome q = true) →
      let End := fun (Fr : Prop) ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsS (n r) (As r)) (fun Y => SafeT h Fr ch (Y ∘ idx l) ∧ (Fr → DevT h (tableOf b l ex m cap) ch (Y ∘ idx l))) (range (l.length + 1)) fun _ => []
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
    refine ⟨y.2.2, fun Fr fr => nestKS (U := fun r => (rw b l r).c.UnitsS (n r) ((A.filter (idx l ·.1 = r)).map (·.2))) (S := (· ∈ range (l.length + 1))) (fun r Φ => z r _ _ _ _ Φ (forall_mem_map.2 fun x m => ?_)) (fun Y v => (fun w => ⟨w, fun f => w.dev f (fr f) (rows_tab ro).2 (tied_rows k ro) y.2.1.toO.split.1⟩) <| floorX (Z := Y ∘ idx l) (tab_el k) u
      (As := fun t => (A.filter fun x : ℕ × Ask => idx l x.1 = idx l t).map fun x : ℕ × Ask => x.2) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t _ => v (idx l t) (mem_range.2 (Nat.lt_succ_of_le countP_le_length))) fr) _ _ fun _ => .inl⟩
    obtain ⟨w, v⟩ := mem_filter.1 m; obtain rfl := of_decide_eq_true v; exact ck _ _ (y.1 x w).1
  exact ⟨fun _ _ _ _ _ u => (e _ _ _ _ _ u).2 _ id, fun _ _ _ _ _ _ _ _ u Sh Bx s => have z := e _ _ _ _ _ u
    (span_lane (tab_el k) br_ok (net_run _ _ _ z.1) Sh Bx s).imp fun v => ⟨v.2, z.2 _ fun _ => v.1⟩⟩
#print axioms span_device
end CompiledCircuits.Cfg
