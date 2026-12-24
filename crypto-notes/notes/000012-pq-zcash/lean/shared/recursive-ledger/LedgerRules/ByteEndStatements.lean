import LedgerRules.ClosedEndStatements
import LedgerRules.QuadCallCollisions
import LedgerRules.SafeEndStatement
/-! The end statements on bytes: what the finder returns is a collision on distinct inputs, or a preimage of 0, of BLAKE3 or of the file hash. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
section
variable {I : Inst} {P : Par} {Hs : Hist} {U β : Type} (Au : Auth) (G : Stm) (ch : List (Blk W4 × List (Mt W4))) (two : Bool) (hP : P.Ok) (N : Slot I.o P Hs) (un : U → Un W4) (sg : U → List (Nat → K))
  (aC : Rows W4 → List (Call W4)) (Sg : List U → List (Call W4) → W4 × W4 → Prop) (net : UInt64) (chid : W4) (G2 : β → W4) (enc : Call W4 → β) (B0 : List (Call W4)) (Ws : List U)
/-- the history's clear calls; all other clear calls; those of a unit -/
def hisC : List (Call W4) := N.fileC (viewsM I.o P (ch.map (mb I.o)))
variable (I P Hs) in
def pubC : List (Call W4) := clear (o := I.o) (P := P) (Hs := Hs) (fun _ => (P, Hs)) (fun _ _ => []) ch ++ stmtC (o := I.o) (fun _ => P) (fun _ => { two }) ch ++ B0
def unC (w : U) : List (Call W4) := (un w).calls N.sc.core ++ aC (rowsU (un w))
/-- Q, or the finder, on clear calls and at most two units, breaks G2 (history calls, inputs enc) or BLAKE3 (all others: tag block and words) -/
def Brk (Q : Prop) : Prop := OrBreak G2 enc I.o.H (zero I.o) (hisC ch N) Ws (fun w => (un w).slotC N.sc) (OrBreak ByteBridge.hash (b3in net chid) I.o.H (zero I.o) (pubC I P Hs ch two B0) Ws (unC N un aC) Q)
def WitsB : Prop := (∀ w ∈ Ws, ∃ y, UOk I P Hs Au G two y (un w) (sg w)) ∧ ∀ B, B0 ⊆ B → Tg B → (NC I.o.H (zero I.o) B → Fresh ch) → let D := pubC I P Hs ch two B ++ Ws.flatMap (unC N un aC)
  Brk ch two N un aC net chid G2 enc B Ws (WitClean (.const Au N hP) (Sg Ws D) ch D (hisC ch N ++ Ws.flatMap fun w => (un w).slotC N.sc))
variable {Au G ch two hP N un sg aC Sg net chid G2 enc B0 Ws}
theorem Wits.bytes {dom} (h : Wits Au G ch two hP N un sg aC Sg B0 Ws) (ro : LedgerRules.Safe.Reads I.o net chid G2 enc dom) (tg : N.sc.core.Tg) (ta : ∀ rs, Tg (aC rs))
    (d1 : ∀ a ∈ N.fileC (viewsM I.o P (ch.map (mb I.o))), dom a) (d2 : ∀ y, (R I.o P Hs Au y.1 y.2).isSome → ∀ a ∈ slotC N.sc y, dom a) :
    WitsB Au G ch two hP N un sg aC Sg net chid G2 enc B0 Ws :=
  ⟨h.1, fun B b t fr => ((h.2 B b fr).imp fun r => r.b3 ro.b3 (Tg_app.2 ⟨Tg_app.2 ⟨clear_tg (fun _ _ => Tg_nil) _, stmtC_tg _ _ _⟩, t⟩) fun _ _ => Tg_app.2 ⟨Un.tg tg _, ta _⟩).enc dom ro.g ro.inj d1 fun w m => by
    obtain ⟨y, k⟩ := h.1 w m; generalize un w = e at k
    cases e; exacts [forall_mem_flatMap.2 fun x u => d2 x (k.2.2 x u).1, d2 _ k.2.2.1.1]⟩
end
namespace Cfg
variable {c : Cfg} {I : Inst} (F : c.Fit I) (h : c.ok = true)
theorem move_eq {P : Par} {A B : Hist} (e : A = B) (N : LedgerRules.ChainCircuits.Sound I.o P B) : (move e N).nfC = N.nfC ∧ (move e N).chkC = N.chkC ∧ (move e N).fileC = N.fileC := by subst e; exact ⟨rfl, rfl, rfl⟩
theorem hist_eq : let N := hist F h; (N.nfC = fun k j => [(LedgerRules.ChainCircuits.DomainTagNumber.nf, [k, zero I.o, (val I.o).n j])]) ∧ (N.chkC = fun _ _ _ r => if c.dQuad = 0 then gapC I.o r else rowsC I.o c.dQuad (r.drop (c.m + c.P.C))) ∧
    N.fileC = fun v => if c.dQuad = 0 then (range (c.P.x v.length + 1)).flatMap fun x => filesC I.o c.P (filesAt c.P (c.two == 1) v x) else filesCQuad I.o (c.two == 1) (setOf c.P (c.two == 1) v) (c.P.x v.length) := by
  unfold hist; split <;> exact move_eq (A := c.Hs) _ _
theorem slot_tg : (slot F h).sc.core.Tg := by
  have a : ∀ r q, Tg (VirtSlotLock.aC I.o r q) := fun _ _ => by unfold VirtSlotLock.aC VirtSlotLock.lockC; tg
  refine ⟨fun k j => ?_, fun _ _ => a _ _, fun _ _ _ => Tg_app.2 ⟨a _ _, ?_⟩, fun _ _ _ _ => Tg_nil⟩
  · show Tg ((hist F h).nfC k j); rw [(hist_eq F h).1]; exact Tg_pair Tg_nil
  · unfold VirtSlotLock.lfC VirtSlotLock.wC; tg
variable {F h} in
theorem slot_dom {dom : Call W4 → Prop} (k : ∀ x l w, (LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au (.v x) (.v l w)).isSome → ∀ a ∈ if c.dQuad = 0 then gapC I.o w.hist else rowsC I.o c.dQuad (w.hist.drop (c.m + c.P.C)), dom a)
    (y) (r : (LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au y.1 y.2).isSome) : ∀ a ∈ slotC (slot F h).sc y, dom a := by
  unfold slotC; split; swap; exact nofun
  rw [show (slot F h).sc.chkC = _ from (hist_eq F h).2.1]; exact k _ _ _ r
theorem rows_tg (rs) : Tg (rowsQ I.o c.d 1 rs) := by cases rs <;> unfold rowsQ <;> [exact Tg_nil; (unfold LedgerRules.Safe.rowC; tg)]
variable {U β : Type} {Ln : Lane W4} (ch : List (Blk W4 × List (Mt W4))) {s : St W4 (c.Hs.S W4)} (two : Bool) (un : U → Un W4) (sg : U → List Asg) (B : List (Call W4)) (W : List U)
def EndB (G2 : β → W4) (enc : Call W4 → β) : Prop := ∃ Ws ⊆ W, WitsB c.Au c.G ch two (c.ok_P h) (slot F h) un sg (rowsQ I.o c.d 1) (c.Mem I sg) c.nt c.chid G2 enc B Ws
/-- On words. hon = honest notes with their policies, and device runs: Hon.Safe, a signature being one decoded from Ws that verifies -/
def EndW (G2 : β → W4) (enc : Call W4 → β) : Prop := ∃ Ws ⊆ W, (∀ w ∈ Ws, ∃ y, UOk I c.P c.Hs c.Au c.G two y (un w) (sg w)) ∧ ∀ B' (hon : Hon W4), let M := Fam.const c.Au (slot F h) (c.ok_P h); let J := c.P.x ch.length + 2
  B ⊆ B' → Tg B' → (NC I.o.H (zero I.o) B' → Fresh ch) → hon.Ok c.d M → Brk ch two (slot F h) un (rowsQ I.o c.d 1) c.nt c.chid G2 enc (B' ++ hon.calls c.d M J) Ws
    (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ Ws, ∃ σ ∈ sg w, c.Ver σ y) J ch)
variable {h ch two un sg B W}
theorem EndB.words (r : c.r ≠ 0) {G2 : β → W4} {enc} (z : EndB F h ch two un sg B W G2 enc) : EndW F h ch two un sg B W G2 enc := z.imp fun Ws z => ⟨z.1, z.2.1, fun B' hon a b d e =>
  (z.2.2 _ (fun _ q => mem_append_left _ (a q)) (Tg_app.2 ⟨b, Hon.tg (fun _ => slot_tg F h) _ hon⟩) fun n => d (n.mono (subset_append_left ..))).imp_left (.imp_left fun w =>
    Hon.safe e (Hon.words e (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) (by rwa [Mem, if_neg r] at w)))⟩
/-- all tags BLAKE3 -/
theorem End.b3 {t} (z : End (fitPlain t) ch h two un sg B W) : EndB (fitPlain t) h ch two un sg B W ByteBridge.hash (b3in c.nt c.chid) := by
  refine z.imp fun _ z => ⟨z.1, z.2.bytes (dom := (·.1 < 2 ^ 64)) ⟨(instB _ _).num, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ x y e => have := input_inj x y (congrArg _ e); Prod.ext this.2.2.2.1 this.2.2.2.2⟩ (slot_tg ..) rows_tg ?_ (slot_dom fun _ _ _ _ => ?_)⟩
  · rw [show (slot (fitPlain t) h).fileC = _ from (hist_eq (fitPlain t) h).2.2]; dsimp only; split
    · simp only [filesC, oneC, rootCalls, tag, forall_mem_flatMap, forall_mem_append, forall_mem_map]; simp [LedgerRules.ChainCircuits.DomainTagNumber.gap, LedgerRules.ChainCircuits.DomainTagNumber.hn]
    · simp only [filesCQuad, treeCQuad, LedgerRules.ChainCircuits.linkC, tagQuad, forall_mem_flatMap, forall_mem_cons, forall_mem_map]; exact fun _ _ => ⟨by decide, fun _ _ _ _ => by split <;> decide⟩
  · split
    · simp only [gapC, LedgerRules.ChainCircuits.rowC, climbCalls, tag, forall_mem_flatMap, forall_mem_cons, forall_mem_map]; simp [LedgerRules.ChainCircuits.DomainTagNumber.gap, LedgerRules.ChainCircuits.DomainTagNumber.hn]
    · simp only [rowsC, rowCQuad, LedgerRules.ChainCircuits.linkC, tagQuad, forall_mem_flatMap, forall_mem_cons, forall_mem_map]; exact fun _ _ => ⟨by decide, fun _ _ => by split <;> decide⟩
/-- the 21 rate lanes of a file call -/
def lanes (pk : W4) (a : Call W4) : List UInt64 := (range 21).map ((lanesQuad pk a.1 a.2).getD · 0)
theorem lanes_eq {pk} {a : Call W4} (w : WfQuad a.1 a.2) : lanes pk a = lanesQuad pk a.1 a.2 := by obtain ⟨_, _⟩ := a; cases w <;> rfl
/-- file tags on Kp -/
theorem End.kp {t pk Kp} (z : End (fitInst t h pk Kp) ch h two un sg B W) (n : NodeO (c.instQ t pk Kp).o c.P c.Hs (fun _ => (c.P, c.Hs)) Ln ch s) :
    EndB (fitInst t h pk Kp) h ch two un sg B W Kp (lanes pk) := by
  have o := h; simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o; replace o := o.1.2.2.1.1.2.2 t
  refine z.imp fun _ z => ⟨z.1, z.2.bytes (dom := fun a => WfQuad a.1 a.2) ⟨opsQuad_num _ _ pk Kp, fun _ _ u => opsQuad_other _ _ _ _ (by unfold ledgerTag at u; omega) _, fun ⟨_, _⟩ w => ?_, fun _ _ x y q => ?_⟩ (slot_tg ..) rows_tg ?_ (slot_dom fun _ _ _ r => ?_)⟩
  · rw [lanes_eq w]; cases w <;> simp [instQ, opsQuadK]
  · rw [lanes_eq x, lanes_eq y] at q; exact have := lanesQuad_inj pk x y q; Prod.ext this.1 this.2
  · rw [show (slot (fitInst t h pk Kp) h).fileC = _ from (hist_eq (fitInst t h pk Kp) h).2.2]; simp only [o.1, ite_false]
    have p := (NodeO.split (F := .const box (slot (fitInst t h pk Kp) h) (c.ok_P h)) n).1.spec (Fam.sch_ok _) c.P c.Hs
    refine fun a m => calls_wf _ _ pk Kp (cv := true) (d := 0) (hr := .z) (ports := []) (rs := []) (c.ok_P h) ?_ rfl a (mem_append_left _ m)
    refine Nat.div_le_of_le_mul (le_trans ?_ ((Nat.pow_le_pow_right (by omega) o.2).trans_eq (Nat.pow_add ..)))
    have a : _ < 2 ^ c.P.dH := p.n ▸ p.room; exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans a.le)
  · rw [if_neg o.1]; rw [show c.Hs = _ from if_neg o.1] at r
    obtain ⟨_, -, r⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 r).choose_spec
    simp only [Option.ite_none_right_eq_some, V, hQuad, chkQuad, ok_app, Bool.and_eq_true] at r
    exact fun a m => calls_wf _ _ pk Kp (two := false) (files := fun _ => []) (c.ok_P h) (Nat.zero_le _) r.1.2.2.2 a m
open TowerProofs.SliceQuantum in
/-- On bare leaves: V with the hidden child, S; file hash TurboSHAKE128. Left as a hypothesis: Kids. -/
theorem main {τ ρ γ : Type} {v e : Bool → ByteArray} {a : Bool → AdF} {d : Bool → AdL τ ρ} {p p' L L' gh gs x x'} (o : ∀ b, okF (v b) (e b) (a b) (d b) = true) (r : c.r ≠ 0)
    (kv : c.checkP (e true) (a true).ex p L gh x = true) (ks : c.check .s (e false) (a false).ex p' L' gs x' = true) : ∃ (t : c.ts = 1) (h : c.ok = true), let I := c.instQ t c.chid QuadByteHash.p12
    ∀ (A : TowerProofs.OP _ _ γ) (Z : Finset TowerProofs.FamilyFormats.St) (g : TowerProofs.FamilyFormats.St → TowerProofs.FamilyFormats.St) (Q : ℕ), Z.card + Q ≤ 2 ^ 130 → (∀ π, (A.calls (pair π)).length ≤ Q) →
    (∀ b, ∀ z ∈ Z, TowerProofs.FamilyFormats.kind (leafOf (v b) (e b) (a b)).κ z = 0 ∨ 4 < TowerProofs.FamilyFormats.kind (leafOf (v b) (e b) (a b)).κ z) →
    PrP (fun π => ∀ z ∈ Z, π z = g z) (fun π => ¬ ∀ Ln ch s, (Led I c.P c.Hs Ln ch s true fun y => ∃ b ln, (leafOf (v b) (e b) (a b)).Row (seen A π) y ln) →
      ∃ W : List (Bool × Asg), W.length ≤ (items I c.P ch true).length ∧ (∀ w ∈ W, DecP A (okF_ok (o w.1)).2 Z π w.2) ∧ ∀ tb, c.Kids gh v e a W QuadByteHash.p12 tb →
        EndW (fitInst t h c.chid QuadByteHash.p12) h ch true (.inr ∘ unit2 c.P c.Au L' (unitP c.cut L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) (tb w)).rows)) (sigs gs ·.2) [] W QuadByteHash.p12 (lanes c.chid))
      ≤ 2 * TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (Z.card + Q) := by
  have k := kv; simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq] at k
  refine ⟨k.1.1.2.1, k.1.1.1.1, fun A Z g Q q0 hQ hZ => (PrP_mono fun _ => mt fun n Ln ch s z => ?_).trans (sound2 (fitInst k.1.1.2.1 k.1.1.1.1 c.chid QuadByteHash.p12) ks A Z g q0 hQ o hZ)⟩
  exact (n Ln ch s z).imp fun _ u => ⟨u.1, u.2.1, fun _ kid => ((u.2.2 _ (reads_p kv k.1.1.1.1 kid)).kp z.1).words _ r⟩
#print axioms main
#print axioms End.b3
#print axioms End.kp
end Cfg
end CompiledCircuits
