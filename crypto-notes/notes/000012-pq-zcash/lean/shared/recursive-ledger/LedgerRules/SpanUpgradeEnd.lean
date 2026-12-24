import LedgerRules.SpanSignatures
import LedgerRules.SpanImageUnits
import LedgerRules.ToyLaneNet
/-! The end across upgrades: each height has a row (dials, image, pin, cap); bytes > tops of the row's image > leaves > hidden child > ledger on words, for the whole chain. No joined probability. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
variable (cs : ℕ → Cfg)
/-- the slot of the chain, and the rules by height -/
abbrev H0 : Hist := (cs 0).dial.h (cs 0).P
def schC : Sched := fun t => let Q := upP (cs 0).P (cs t).dial.par; (Q, upH (H0 cs) ((cs t).dial.h Q))
variable {cs} (h : ∀ t, (cs 0).next (cs t) = true)
abbrev I0 : Inst := (cs 0).instQ (next_el h 0).2.1 (cs 0).chid QuadByteHash.p12
include h in
/-- the block on a chain of length t is checked under the dials of cs t -/
theorem schC_at (t) : (cs 0).P.re (schC cs t).1 = (cs t).P ∧ (schC cs t).2 = upH (cs 0).Hs (cs t).Hs := by
  have e := (next_el h t).2.2; exact ⟨e.1, by rw [e.2.1, (next_el h 0).2.2.2.1, schC, e.1]⟩
/-- and under the row's own slot, but for two fields that the node does not read -/
theorem schC_own (t) : let G := (cs t).dial.h (upP (cs 0).P (cs t).dial.par); (H0 cs).re (schC cs t).2 = { G with start := (H0 cs).start, store := (H0 cs).store } := rfl
/-- the units of each height below n -/
def tall (Z : ℕ → Us) (n : ℕ) : List (ℕ × Un W4 × List Asg) := (range n).flatMap fun t => (Z t).map (t, ·)
/-- the units witness the chain (WitClean: the ledger theorems), and for all honest holdings and runs no event on words; or the finder returns a break of TurboSHAKE128 or BLAKE3 from the chain, B' and two units. B = native calls of the lifts. The listed history calls have 21 lanes (WfQuad). V t = a signature beside a unit of height t passes the verifier of that height's row; Own ties each spend to V of its block. Fr = what the lane still owes (Fresh ch, or True). -/
def SafeS (Fr : Prop) (ch : List (Blk W4 × List (Mt W4))) (Z : ℕ → Us) : Prop := let b := cs 0; let o := (I0 h).o; let F := fam h QuadByteHash.p12; let J := b.P.x ch.length + 2
  let W := tall Z ch.length; let X : List (Ub W4) := W.map fun w => .inl (w.1, w.2.1)
  ((∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = (cs r.length).P.branch) ∧ (∀ c ∈ clear2 F ch, WfQuad c.1 c.2) ∧ ∀ x ∈ X, ∀ c ∈ cl2 F x, WfQuad c.1 c.2) ∧ ∃ B ⊆ liftS (I := I0 h) F ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok b.d F → (NC o.H (zero o) B' → Fr) →
    let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B' ++ hon.calls b.d F J); let D := C ++ X.flatMap (cl1 b.d F); let V := fun t y => ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y; let Ver := fun y => ∃ t < ch.length, V t y
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X (cl1 b.d F)
      (WitClean F (SgT o b.P ch D fun t => SgQ o b.d 1 (V t) D) ch D (clear2 F ch ++ X.flatMap (cl2 F)) ∧ hon.Safe o b.P (H0 cs) b.d Ver J ch ∧ Own o b.P (H0 cs) ch hon V J))
theorem mem_tall {Z n w} : w ∈ tall Z n ↔ w.1 < n ∧ w.2 ∈ Z w.1 := by
  simp only [tall, mem_flatMap, mem_range, mem_map]; exact ⟨by rintro ⟨_, x, _, y, rfl⟩; exact ⟨x, y⟩, fun ⟨x, y⟩ => ⟨_, x, _, y, rfl⟩⟩
attribute [local irreducible] UOk Ans AllTrue HasTop tall in
theorem tall_ok {n} {Z : ℕ → Us} {As : ℕ → List Ask} (u : ∀ t < n, (cs t).Units (next_el h t).2.1 (As t) (Z t)) : let W := tall Z n; let X : List (Ub W4) := W.map fun w => .inl (w.1, w.2.1)
    (AllTrue (fam h QuadByteHash.p12) (fun y => ∃ w ∈ W, ∃ σ ∈ w.2.2, (cs w.1).Ver σ y) X ∧ ∀ w ∈ W, AllTrue (fam h QuadByteHash.p12) (fun y => ∃ u ∈ [w], ∃ σ ∈ u.2.2, (cs u.1).Ver σ y) [.inl (w.1, w.2.1)]) ∧ ∀ t < n, ∀ q ∈ As t, HasTop (I0 h) (fun _ y => Ans (I0 h).o X (fun _ => {}) t (decW y)) q.1 := by
  have c : ∀ {t v y}, UOk ((cs t).instQ (next_el h t).2.1 (cs t).chid QuadByteHash.p12) (cs t).P (cs t).Hs (cs t).Au (cs t).G true y v.1 v.2 →
    At (U := ℕ × Un W4 × List Asg) h QuadByteHash.p12 Prod.fst (·.2.1) (·.2.2) (fun _ => {}) (t, v) y := fun a => by unfold At; dsimp only; exact a
  have d : ∀ w ∈ tall Z n, ∃ y, At (U := ℕ × Un W4 × List Asg) h QuadByteHash.p12 Prod.fst (·.2.1) (·.2.2) (fun _ => {}) w y := fun (t, v) m => ((u t (mem_tall.1 m).1).1 v (mem_tall.1 m).2).imp fun _ => c
  have z := units h d
  refine ⟨⟨z.1, fun w m => (units h (W := [w]) (forall_mem_singleton.2 (d w m))).1⟩, fun t l q m => (((u t l).2 q m).mono fun _ y ⟨v, a, k⟩ => z.2 (t, v) (mem_tall.2 ⟨l, a⟩) _ (c k)).ops ?_⟩
  have e := (next_el h t).2.2.2.2.2
  show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e.2.1, e.1]
attribute [local irreducible] UOk Ans HasTop tall Units Hon.Safe OrBreak Cover2 Own WitClean in
/-- The floor under a schedule, with lifts -/
theorem floorS {L Lb Ck ls ch s A} {Z : ℕ → Us} {As : ℕ → List Ask} (a : AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s A) (i : ∀ q ∈ A, q.2 ∈ As q.1)
    (u : ∀ t < ch.length, (cs t).Units (next_el h t).2.1 (As t) (Z t)) {Fr} (fr : Fr → Fresh ch) : SafeS h Fr ch Z := by
  have ⟨a1, a2, _⟩ := AccS.node (I := I0 h) (F := fam h QuadByteHash.p12) a
  have ⟨⟨tr, t1⟩, an⟩ := tall_ok h u
  have a3 := a2.mono (d := fun t => HasTop (I0 h) _) fun t q ⟨e, m⟩ => an t (a1 _ m).2 _ (i _ m)
  obtain ⟨B, b1, b2, b3⟩ := a3.coverT (a := (cs 0).d)
  refine ⟨⟨a3.branch, filesQuad (dials h) a3.toO, rowsWf (dials h) tr⟩, B, b1, b2, fun B' hon x y z f => (nodeQuad (dials h) tr (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, y⟩, Hon.tg (scQuad (dials h)) _ _⟩) a3.toO fun nc =>
    ⟨fr (f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q))))), b3 _ _ (fun t => SgQ _ _ 1 (fun y => ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y) _) (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_right _ (x q))))
      (fun _ q => mem_append_right _ (mem_append_left _ (mem_append_left _ q))) nc fun _ v m => ?_⟩).imp (·.imp (safe_own z (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega)))⟩
  obtain ⟨⟨t, _, sg⟩, mw, ⟨⟩⟩ := mem_map.1 m
  obtain ⟨l, r, s⟩ := t1 _ mw _ _ (.head _) v (.head _)
  refine ⟨Option.isSome_of_eq_some r, fun p w e1 e2 => ?_⟩
  obtain ⟨_, _⟩ := v; cases e1; cases e2
  exact (true_quorum ⟨nc, (I0 h).num, (fam h QuadByteHash.p12).ok t⟩ ((dials h).each t).2 r (fun y n => have ⟨_, e, k⟩ := s y n; by cases mem_singleton.1 e; exact ⟨_, (mem_tall.1 mw).2, k⟩) fun _ q =>
    mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_flatMap.2 ⟨_, .head _, q⟩)⟩)).2 _ _ rfl rfl
open LedgerRules.ChainCircuits.TransparentLane in
/-- the built lane discharges Fresh for the whole chain (q.branch is free: the lane's own table) -/
theorem span_lane {E ln ls ch} {q : TransparentLane.Cf W4 E} {z} (g : LaneTies q (shaH ln)) : let o := (I0 h).o; let P := (cs 0).P; LaneRun o P (laneBuilt o q) ls ch z → ∀ Sh Bx, Sm Bx →
    let BL := laneB o q Sh Bx (lblks o P ls ch); OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (Fresh ch ∧ LaneSafe o P q (q.lim BL) Sh ls ch z) :=
  fun l Sh _ b => lane_break g (ok_P _ (next_el h 0).1).on Sh b l
end
variable {σ τ ρ : Type} (adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF))
variable (τ ρ) in
/-- a row of the branch table (c, pin, cap), its image m, and untrusted advice -/
structure Rw where
  c : Cfg
  pin : TowerProofs.Rows.D
  cap : ℕ
  m : ByteArray
  d : AdTop
  μ : HiddenVerifierText.Map
  g : Prog × Lay
  aL : ℕ → AdL τ ρ
  row : ℕ → ℕ
def Rw.ok (r : Rw τ ρ) : Bool := r.c.imageGraded r.m r.d r.μ r.g (adv r.m).1 (adv r.m).2 r.aL r.row r.pin
variable (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (bl : LedgerRules.Bytes → LedgerRules.Bytes)
/-- the stamp check of a row: one closed top on its image; bl = the blob behind the evidence slot -/
def ckM (cap : ℕ) (m : ByteArray) (q : Ask) : Bool := closedTop cap (topClosed (opn m) ((opn m).pre ptr pa)) (q.1, bl q.2)
variable {adv} in
/-- four logs of row r that hold the calls behind the stamps A and are good: the units decoded from them give Ψ -/
def Rw.Down (r : Rw τ ρ) (n : r.c.ts = 1) (i : (famA τ ρ adv).ι) (A : List Ask) (Ψ : Us → Prop) : Prop := Down3 i ptr pa (fun q => cutT (opn r.m) (q.1, bl q.2)) A (r.c.Down4 n r.m r.d Ψ)
variable {adv ptr pa bl}
theorem Rw.Down.mono {r : Rw τ ρ} {n} {i : (famA τ ρ adv).ι} {A Ψ Ψ'} (k : ∀ Z, Ψ Z → Ψ' Z) (h : r.Down ptr pa bl n i A Ψ) : r.Down ptr pa bl n i A Ψ' := fun DG a b => (h DG a b).imp fun _ x => ⟨x.1, x.2.1,
  fun DH a b => (x.2.2 DH a b).imp fun _ x => ⟨x.1, fun DK a b c => (x.2 DK a b c).imp fun _ x => ⟨x.1, x.2.1, fun D a b => (x.2.2 D a b).imp fun _ x => x.imp fun _ x => ⟨x.1, x.2.1, k _ x.2.2⟩⟩⟩⟩
variable {ι : Type} [DecidableEq ι] {R : ι → Rw τ ρ} (n : ∀ r, (R r).c.ts = 1) (i : ι → (famA τ ρ adv).ι) (As : ι → List Ask) (Ψ : (ι → Us) → Prop)
variable (ptr pa bl) in
/-- row after row -/
def Nest : List ι → (ι → Us) → Prop
  | [], Y => Ψ Y
  | r :: l, Y => (R r).Down ptr pa bl (n r) (i r) (As r) fun Z => (R r).c.Units (n r) (As r) Z ∧ Nest l (Function.update Y r Z)
variable {n i As Ψ} in
theorem nest (k : ∀ r, (R r).Down ptr pa bl (n r) (i r) (As r) ((R r).c.Units (n r) (As r))) {S : ι → Prop} (f : ∀ Y, (∀ r, S r → (R r).c.Units (n r) (As r) (Y r)) → Ψ Y) :
    ∀ l Y, (∀ r, S r → r ∈ l ∨ (R r).c.Units (n r) (As r) (Y r)) → Nest ptr pa bl n i As Ψ l Y
  | [], Y, g => f Y fun r s => (g r s).resolve_left nofun
  | r :: l, Y, g => (k r).mono fun Z u => ⟨u, nest k f l _ fun x s => if e : x = r then .inr (by subst e; rwa [Function.update_self]) else
      (g x s).imp (fun m => (mem_cons.1 m).resolve_left e) fun v => by rwa [Function.update_of_ne e]⟩
omit n i As Ψ
attribute [local irreducible] Down3 Down4 Units SafeS RareSteps imageBase opn Im.pre DownM cids tie setB topClosed in
/-- End. at' t = the row of the block on a chain of length t (any function); rs = any list that holds the rows in use. -/
theorem span_end (o : ∀ r, (R r).ok adv = true) (at' : ℕ → ι) (h : ∀ t, (R (at' 0)).c.next (R (at' t)).c = true) : let cs := fun t => (R (at' t)).c
    (∀ x Q, TowerProofs.GSeal.ideal.Rare (¬ DownM τ ρ adv x ·) ∅ Q (Q * (1 / 2 ^ (128 + x)) + Q ^ 2 / 2 ^ 257)) ∧ ∃ (n : ∀ r, (R r).c.ts = 1) (i : ι → (famA τ ρ adv).ι),
    (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ (i r).1 = (R r).m ∧ (R r).c.RareSteps (n r) (i r) (R r).d) ∧
    ∀ ptr pa bl L Lb ls ch s A, AccS (I0 (cs := cs) h) (cs 0).P (H0 cs) (schC cs) L Lb (fun t => ckM ptr pa bl (R (at' t)).cap (R (at' t)).m) ls ch s A → LaneRun (I0 (cs := cs) h).o (cs 0).P Lb ls ch s.2 ∧
      ∀ Fr : Prop, (Fr → Fresh ch) → ∀ rs : List ι, (∀ t < ch.length, at' t ∈ rs) → Nest ptr pa bl n i (fun r => (A.filter (at' ·.1 = r)).map (·.2)) (fun Y => SafeS (cs := cs) h Fr ch (Y ∘ at')) rs fun _ => [] := by
  intro cs
  have n := fun r => (partsCheck (Bool.and_eq_true_iff.1 (o r)).2).1
  choose p i e q k using fun r => image_asks (n := n r) (o r)
  refine ⟨(FinGraded (τ := τ) (ρ := ρ) (adv := adv)).2.1, n, i, fun r => ⟨p r, e r, q r⟩, fun ptr pa bl L Lb ls ch s A a => ?_⟩
  have z := AccS.node (I := I0 (cs := cs) h) (F := fam (cs := cs) h QuadByteHash.p12) a
  refine ⟨z.2.2, fun Fr fr rs m => nest (S := (· ∈ rs)) (fun r => k r _ _ _ _ (forall_mem_map.2 fun y u => ?_)) (fun Y u => floorS (cs := cs) h a
    (As := fun t => (A.filter (at' ·.1 = at' t)).map (·.2)) (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩)) (fun t l => u _ (m t l)) fr) _ _ fun _ => .inl⟩
  obtain ⟨w, v⟩ := mem_filter.1 u; obtain rfl := of_decide_eq_true v
  exact closed_stamp _ (y.2.1, bl y.2.2) (z.1 y w).1
omit [DecidableEq ι] in
/-- a table that table? accepts gives the premise h, whatever rows the heights take -/
theorem span_table {t l} (g : table? t = some l) (m : ∀ r, ∃ x ∈ l, x.2 = (R r).c) (a : ι) (u : [(R a).c.ts, (R a).c.two] = [1, 0]) (r : (R a).c.r ≠ 0) (b : ι) : (R a).c.next (R b).c = true := by
  obtain ⟨x, mx, ex⟩ := m a; obtain ⟨y, my, ey⟩ := m b; rw [← ex] at u r ⊢; exact ey ▸ table_next g mx my u r
omit [DecidableEq ι] in
attribute [local irreducible] imageBase cids tie setB opn in
/-- separate tests, each with its own advice, have one advice function -/
theorem span_adv [Nonempty ι] (a : ι → ListProofImage.Ad σ × (ℕ → AdF)) (o : ∀ r, (R r).ok (fun _ => a r) = true) (j : ∀ r s, (R r).pin = (R s).pin → a r = a s) : ∃ adv : _ → ListProofImage.Ad σ × _, ∀ r, adv (R r).m = a r :=
  have p := fun r => (image_asks (adv := fun _ => a r) (n := (partsCheck (Bool.and_eq_true_iff.1 (o r)).2).1) (o r)).1
  ⟨fun m => a (Function.invFun (R · |>.m) m), fun r => j _ r (by rw [← p, ← p]; exact congrArg _ (Function.invFun_eq (f := (R · |>.m)) ⟨r, rfl⟩))⟩
#print axioms span_adv
#print axioms span_lane
#print axioms floorS
#print axioms span_end
#print axioms span_table
end CompiledCircuits.Cfg
