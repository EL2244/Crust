import LedgerRules.HiddenChildPort
import LedgerRules.ClosedConfiguration
import LedgerRules.LoadedFileRows
import LedgerRules.QuadSlotDuties
import LedgerRules.ChildInnerRows
import LedgerRules.SigComplete
import LedgerRules.SigBytesComplete
import LedgerRules.SigBytesCorrect
import LedgerRules.SigWordsComplete
import LedgerRules.VirtualSlotNatural
import LedgerRules.VirtualRowDuties
import TowerProofs.PlainFirstStep
/-! The closed end statements: what acceptance by okF and Cfg.check on one byte string gives.
    π = Keccak-f, uniform among the permutations equal to g on the set-up calls Z; A makes Q calls, honest ones included; BLAKE3 is real. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs.SliceQuantum
theorem au_nat (c : Cfg) : c.Au.Nat := by unfold Au; split; exacts [box_nat, quorum_nat _ _ _]
theorem vt_nat (c : Cfg) : c.P.vt.Nat := by show c.vt.Nat; unfold vt; split; exacts [empty_nat, virtLock_nat _ _]
theorem hs_nat (c : Cfg) : HN c.P c.Hs := ⟨by unfold Hs HsP; split; exacts [hGap_nat .., hQuad_nat ..], c.vt_nat⟩
/-- the byte instance that the node runs agrees with the tags of c -/
structure Fit (c : Cfg) (I : Inst) : Prop where
  cv : I.cv = c.cv
  ord : LedgerRules.Gap.Ord I.o.lt
  split : Split I.o c.P (c.ts == 1)
/-- all tags BLAKE3 -/
theorem fitPlain {c : Cfg} (h : c.ts ≠ 1) : c.Fit (instB c.nt c.chid) :=
  ⟨funext fun _ => (if_neg fun z => h z.1).symm, ⟨lt_irr c.nt c.chid, lt_tr c.nt c.chid, lt_tot c.nt c.chid⟩, beq_false_of_ne h ▸ split_plain _ _⟩
/-- file tags by any function Kp of the lanes (QuadByteHash.p12 = TurboSHAKE128), Nf split at its chaining value -/
def instQ (c : Cfg) (h : c.ts = 1) (pk : W4) (Kp : List UInt64 → W4) : Inst where
  o := opsQuadK c.nt c.chid pk Kp
  cv := c.cv
  num := opsQuad_num _ _ _ _
  real := have r := (instB c.nt c.chid).real
    ⟨r.de, r.ed, fun t xs s u => by
      have n : ¬ (c.ts = 1 ∧ 64 ≤ t ∧ t ≤ 68) := fun z => by
        simp only [std, cv, z, and_self, ite_true, Bool.and_eq_true, bne_iff_ne] at u; exact u.1 (if_neg u.2)
      have e : c.cv t = (instB c.nt c.chid).cv t := if_neg n
      rw [opsQuad_other _ _ _ _ (by omega), e]; exact r.H t xs s (by simpa only [std, e] using u),
    fun a _ => by
      have e : c.cv mid = encW (tagCv c.nt c.chid DomainTagNumber.nf) := by rw [cv, if_pos ⟨h, by decide, by decide⟩, if_pos rfl, cvK, if_neg (by decide)]
      have k : (opsQuadK c.nt c.chid pk Kp).H mid [decW a] = kaB c.nt c.chid (decW a) := by simp [opsQuadK, mid, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka]
      rw [k, e, kaB, ← r.de (ByteBridge.cmp ..), ByteBridge.cmp_eq, r.ed]; generalize encW (tagCv ..) = y; generalize realC = f; rfl, r.num, r.lt⟩
theorem fitInst {c : Cfg} (h : c.ts = 1) (k : c.ok = true) (pk Kp) : c.Fit (c.instQ h pk Kp) := ⟨rfl, opsQuad_ord .., (beq_iff_eq.2 h).symm ▸ opsQuad_split _ _ _ _ (c.ok_P k)⟩
variable {c : Cfg} {I : Inst} (F : c.Fit I)
theorem ok_lag (h : c.ok = true) : (c.two == 1) = true → c.P.lag = 0 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact fun e => h.1.2.2.1.2 (beq_iff_eq.1 e)
def move {P : Par} {A B : Hist} (e : A = B) (N : LedgerRules.ChainCircuits.Sound I.o P B) : LedgerRules.ChainCircuits.Sound I.o P A := e ▸ N
def hist (h : c.ok = true) : LedgerRules.ChainCircuits.Sound I.o c.P c.Hs := if z : c.dQuad = 0 then move (if_pos z) (hGap_sound I.o _ (c.ok_P h) _ F.ord I.num (ok_lag h))
  else move (if_neg z) (hQuad_sound I.o (c.ok_P h) (ok_lag h) _ _ _ F.ord I.num F.split)
def slot (h : c.ok = true) : Slot I.o c.P c.Hs :=
  have e : c.P.vt.on = true → c.P.vt = virtLock (.ofNat c.age) c.dv := by show c.vt.on = true → c.vt = _; unfold vt; split; exacts [nofun, fun _ => rfl]
  have t : ∀ {D y}, VirtSlotLock.VT I.o D y → VT I.o D y := fun ⟨t, x, a, b, d, _⟩ => ⟨t, d, x, a, b⟩
  ⟨hist F h, fun q r => VirtSlotLock.aC I.o r q, fun q x r => VirtSlotLock.vC I.o r q x, fun u _ _ => e u ▸ t VirtSlotLock.a_tag, fun u q x r => by
    rw [e u]; split; exact t VirtSlotLock.key_tag; exact (VirtSlotLock.g_tag (Bool.eq_false_iff.2 ‹_›)).imp t t⟩
variable {f : Ln} {c0 ex : ByteArray} {p p' : Prog} {L L' : Lay} {gs gv : List (Prog × Lay)} {gh : Prog × Lay} {x x' : Adv}
include F in
theorem parts (k : c.check f c0 ex p L gs x = true) : c.ok = true ∧ gs.length = (if f = .v then 0 else max c.r 1) ∧ (c.R f).checkG I.cv c.G ex 8192 p L gs = true ∧
    (c.R f).full I.cv c.G ex 8192 p (gs.map (·.1)) x = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at k; rw [F.cv]; exact ⟨k.1.1.1.1, k.1.1.2, k.1.2, k.2⟩
include F in
theorem partsP (k : c.checkP c0 ex p L gh x = true) : [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 16384] ∧ c.cut.R.checkL I.cv [c.H] ex 8192 p L [gh] = true ∧ c.cut.R.fullL I.cv ex 8192 p [(c.H, gh.1)] x = true := by
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq] at k; rw [F.cv]; exact ⟨k.1.1.2, k.1.2, k.2⟩
/-- the file that the prover loads has the rows of the table -/
theorem file_rows (k : c.check f c0 ex p L gs x = true) (w) : (glueC c0).Sat w ↔ ∀ r ∈ table (parse ex) 8192, r.Holds w :=
  loads_iff (by simp only [check, Bool.and_eq_true] at k; exact k.1.1.1.2.2) w
/-! The floors: assignments in clear, no oracle. -/
abbrev Asg := ℕ → TowerField.K
variable (c) in
/-- the variables σ show y = (key, message) at their port and pass the text G; for the tree signer the plain verifier accepts -/
def Ver (σ : Asg) (y : W4 × W4) : Prop := c.G.Met realC ((encW y.1).l ++ (encW y.2).l) σ ∧ if c.sc = 1 then let S := ByteSigSet.Set.of realC ByteSigSet.std; ByteSigSet.verify realC S (encW y.1) (encW y.2) (ByteSigSet.sigOf S realC σ) = true
  else if c.sc = 2 then ChainSigSet.verify realC c.Su (encW y.1) (encW y.2) (ChainSigSet.sigOf c.Su realC σ) = true
  else if c.sc = 3 then WordSigSet.verify realC c.Sb (encW y.1) (encW y.2) (WordSigSet.sigOf c.Sb realC σ) = true else True
theorem ver {sg y} (h : Signed c.G sg [y]) : ∃ σ ∈ sg, c.Ver σ y := (h y (.head _)).imp fun _ z => ⟨z.1, z.2, by
  have z := z.2; unfold G at z; split_ifs at z ⊢
  exacts [ByteSigSet.met_verify _ (by decide) z, ChainSigSet.met_verify _ (show 71 < 2 ^ 64 by decide) z, WordSigSet.met_verify _ (show 84 < 2 ^ 64 by decide) (show 77 ≤ 80 by decide) z]⟩
/-- a decoded signature names one key and one message -/
theorem Ver.one {σ y z} (a : c.Ver σ y) (b : c.Ver σ z) : y = z := by
  have e := a.1.2.symm.trans b.1.2; obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ := y; obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ := z
  simpa only [encW, Leaf.D.l, List.cons_append, List.nil_append, List.cons.injEq, UInt64.toBitVec_inj, Prod.mk.injEq, W4.mk.injEq, and_true, and_assoc] using e
variable {U : Type} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (c.Hs.S W4)}
variable (c I) in
/-- authority on x = (au, msg): au itself (r = 0), or max(1, t) members of each policy listed in D that opens au, have a decoded signature on msg -/
def Mem (sg : U → List Asg) (Ws : List U) (D : List (Call W4)) : W4 × W4 → Prop := let V := fun y => ∃ w ∈ Ws, ∃ σ ∈ sg w, c.Ver σ y; if c.r = 0 then V else SgQ I.o c.d 1 V D
theorem gives (h : c.ok = true) {sg : U → List Asg} : Gives I c.P c.Au c.G sg (rowsQ I.o c.d 1) (c.Mem I sg) := fun Ws D n w m rs a y z => by
  unfold Au at z; unfold Mem; split at z <;> simp only [*, ite_true, ite_false]
  · exact ⟨w, m, ver z.2.2⟩
  · simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun q b e => (z.quorum (c.ok_P (by simp only [ok, Bool.and_eq_true, decide_eq_true_eq]; exact h)) (by omega) n a q b e).imp fun _ t => ⟨w, m, ver t⟩
variable (ch) in
/-- some of the units W witness the chain -/
def End (h : c.ok = true) (two : Bool) (un : U → Un W4) (sg : U → List Asg) (B : List (Call W4)) (W : List U) : Prop :=
  ∃ Ws ⊆ W, Wits c.Au c.G ch two (c.ok_P h) (slot F h) un sg (rowsQ I.o c.d 1) (c.Mem I sg) B Ws
theorem floorLeaf {v e a W} (k : c.check .leaf e a.ex p L gs x = true) (z : Led I c.P c.Hs Ln ch s false fun y => ∃ w ∈ W, (leafOf v e a).Cell y w) :
    End F ch (parts F k).1 false (unit1 c.P c.Hs c.Au L) (sigs gs) [] W :=
  floor _ _ (gives (parts F k).1) (fun _ _ _ => unit1_ok (c.ok_P (parts F k).1) c.hs_nat c.au_nat (parts F k).2.2.1) z
variable {v e : Bool → ByteArray} {a : Bool → AdF} {W : List (Bool × Asg)} {uv : Asg → Fact W4 × Wit W4}
variable (c I v e a W uv) in
/-- uv reads the assignments of the V file in W -/
def Reads : Prop := ∀ w, (true, w) ∈ W → ∀ y, (leafOf (v true) (e true) (a true)).Cell (encW y) w → VOk I c.P c.Hs c.Au y (uv w)
include F in
theorem reads_v (k : c.check .v (e true) (a true).ex p L gv x = true) : c.Reads I v e a W (unitV c.P c.Hs L) := fun _ _ _ z => by
  obtain ⟨-, n, k, -⟩ := parts F k; obtain rfl := List.length_eq_zero_iff.1 n
  simp only [Rel.checkG, copies, Bool.and_eq_true, List.isEmpty_iff] at k; exact unitV_ok c.hs_nat (k.2 ▸ k.1) z
variable (c) in
/-- the child's table T under the statement words of its proof σ -/
def tab (Kp : List UInt64 → W4) (σ : Asg) (T : ℕ → ℕ → UInt64) : ChildWeights.Tab := ⟨16384, T, fun i => ⟨σ (193 + i)⟩, c.chid, Kp⟩
variable (c gh v e a W) in
/-- What the child's proof system owes, taken as a hypothesis: if w fills the V circuit and its proof σ passes the child's verifier text, the words being bits, the table tb w meets the relation ChildWeights -/
def Kids (Kp : List UInt64 → W4) (tb : Asg → ℕ → ℕ → UInt64) : Prop := ∀ w, (true, w) ∈ W → let σ := fun i => ev w (gh.2.var i)
  ∀ y q, (leafOf (v true) (e true) (a true)).Cell y w → c.H.Met realC q σ → (∀ j < 8, σ (204 + 6 * j) = 0 ∨ σ (204 + 6 * j) = 1) → (c.tab Kp σ (tb w)).Holds
theorem reads_p {h Kp tb} (k : c.checkP (e true) (a true).ex p L gh x = true) (o : c.ok = true) (kid : c.Kids gh v e a W Kp tb) :
    c.Reads (c.instQ h c.chid Kp) v e a W (unitP c.cut L fun w => (c.tab Kp (fun i => ev w (gh.2.var i)) (tb w)).rows) := fun w m y z => by
  obtain ⟨n, k, -⟩ := partsP (fitInst h o c.chid Kp) k
  simp only [List.cons.injEq, and_true] at n
  rw [show c.Hs = _ from if_neg (by omega)]
  refine unitP_ok (cutQuad_ok c.vt_nat) k (fun q t => ?_) z
  have u := kid w m _ _ z t; have t := t.2; generalize (fun i => ev w (gh.2.var i)) = σ at u t
  simp only [cutQuad, n, BEq.rfl]
  refine ⟨ChildWeights.rows_shape, ?_⟩
  rintro hr ports l rfl
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ : ∃ a b c d e f g h, ports = [a, b, c, d, e, f, g, h] := match ports, l with | [_, _, _, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, _, _, rfl⟩
  have b : ∀ {b : Bool} {z}, z = ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec → b = true → ((⟨z⟩ : UInt64) == 1) = true := by rintro _ _ rfl rfl; rfl
  replace t : (List.range 68).map (fun i => if i < 4 then σ (193 + i) else if (i - 4) % 8 < 6 then σ (193 + (6 + 6 * ((i - 4) / 8) + (i - 4) % 8)) else 0) = _ := t
  simp only [limbsW, wordsQuad, instQ, n2_quad, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, encW, Leaf.D.l, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceLT, Nat.reduceSub, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Nat.lt_irrefl] at t
  have d : ∀ b : Bool, ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 0 ∨ ((val (opsQuadK c.nt c.chid c.chid Kp)).bits [b]).toBitVec = 1 := fun | false => .inl rfl | true => .inr rfl
  replace u := u fun j l => by interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero, t] <;> exact d _
  have := ChildWeights.child_inner (o := opsQuadK c.nt c.chid c.chid Kp) (ports := [_, _, _, _, _, _, _, _]) (c.ok_P o) (opsQuad_wired ..) u (by
    simp only [List.zipIdx, List.forall_mem_cons, tab, ChildWeights.w4, ChildWeights.Tab.be, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, true_and, t, Nat.zero_add]
    exact ⟨⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, ⟨rfl, rfl, b rfl⟩, nofun⟩)
  rwa [show ChildWeights.w4 (c.tab Kp σ (tb w)).X 0 = hr by simp only [tab, ChildWeights.w4, Nat.reduceAdd, t]] at this
variable (ks : c.check .s (e false) (a false).ex p' L' gs x' = true) (r : c.Reads I v e a W uv)
include r
theorem floorCell (z : Led I c.P c.Hs Ln ch s true fun y => ∃ w ∈ W, (leafOf (v w.1) (e w.1) (a w.1)).Cell y w.2) :
    End F ch (parts F ks).1 true (.inr ∘ unit2 c.P c.Au L' uv) (sigs gs ·.2) [] W :=
  floor _ _ (gives (parts F ks).1) (fun w m y t => unit2_ok (c.ok_P (parts F ks).1) c.au_nat (parts F ks).2.2.1 t fun b => by obtain ⟨_, w⟩ := w; cases b; exact r w m y t) z
theorem floorT {B} (z : LedT I c.P c.Hs Ln ch s B fun _ y => ∃ w ∈ W, (leafOf (v w.1) (e w.1) (a w.1)).Cell y w.2) :
    End F ch (parts F ks).1 true (.inr ∘ unit2 c.P c.Au L' uv) (sigs gs ·.2) B W :=
  CompiledCircuits.floorT _ _ (gives (parts F ks).1) (fun w m y t => unit2_ok (c.ok_P (parts F ks).1) c.au_nat (parts F ks).2.2.1 t fun b => by obtain ⟨_, w⟩ := w; cases b; exact r w m y t) z
omit r
theorem PrP_mono {C E F : Pm → Prop} (h : ∀ π, E π → F π) : PrP C E ≤ PrP C F := by
  classical exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun π m => by simp only [Finset.mem_filter] at m ⊢; exact ⟨m.1, m.2.1, h π m.2.2⟩)) (Nat.cast_nonneg _)
variable {τ ρ β : Type} (A : TowerProofs.OP (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.St) β) (Z : Finset TowerProofs.FamilyFormats.St) (g : TowerProofs.FamilyFormats.St → TowerProofs.FamilyFormats.St) {Q : ℕ} (q0 : Z.card + Q ≤ 2 ^ 130) (hQ : ∀ π, (A.calls (pair π)).length ≤ Q)
include q0 hQ
/-- One leaf, sound: each chain that passes the native rules and whose items have leaves on calls that A has seen is witnessed by decoded assignments. -/
theorem sound {v e a} {d : AdL τ ρ} (h : okF v e a d = true) (k : c.check .leaf e a.ex p L gs x = true) (hZ : ∀ z ∈ Z, TowerProofs.FamilyFormats.kind (leafOf v e a).κ z = 0 ∨ 4 < TowerProofs.FamilyFormats.kind (leafOf v e a).κ z) :
    PrP (fun π => ∀ z ∈ Z, π z = g z) (fun π => ¬ ∀ Ln ch s, (Led I c.P c.Hs Ln ch s false fun y => ∃ ln, (leafOf v e a).Row (seen A π) y ln) → ∃ W, W.length ≤ (items I c.P ch false).length ∧
      (∀ w ∈ W, DecP A (okF_ok h).2 Z π w) ∧ End F ch (parts F k).1 false (unit1 c.P c.Hs c.Au L) (sigs gs) [] W) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (Z.card + Q) :=
  (PrP_mono fun _ => mt fun n _ _ _ z => (z.mono fun y ⟨ln, r⟩ => n y ln r).list.imp fun _ t => ⟨t.1, t.2.1, floorLeaf F k t.2.2⟩).trans (step0P A _ Z hZ g q0 hQ)
/-- Two lanes (true = V, false = S), sound for each reading of the V file: reads_v (history in V), reads_p (hidden child, given Kids). An item may come with a leaf of either format. -/
theorem sound2 {d : Bool → AdL τ ρ} (h : ∀ b, okF (v b) (e b) (a b) (d b) = true) (hZ : ∀ b, ∀ z ∈ Z, TowerProofs.FamilyFormats.kind (leafOf (v b) (e b) (a b)).κ z = 0 ∨ 4 < TowerProofs.FamilyFormats.kind (leafOf (v b) (e b) (a b)).κ z) :
    PrP (fun π => ∀ z ∈ Z, π z = g z) (fun π => ¬ ∀ Ln ch s, (Led I c.P c.Hs Ln ch s true fun y => ∃ b ln, (leafOf (v b) (e b) (a b)).Row (seen A π) y ln) → ∃ W : List (Bool × Asg), W.length ≤ (items I c.P ch true).length ∧
      (∀ w ∈ W, DecP A (okF_ok (h w.1)).2 Z π w.2) ∧ ∀ uv, c.Reads I v e a W uv → End F ch (parts F ks).1 true (.inr ∘ unit2 c.P c.Au L' uv) (sigs gs ·.2) [] W) ≤ 2 * TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (Z.card + Q) := by
  refine (PrP_mono fun π m => not_and_or.1 (mt (fun u _ ch s z => ?_) m)).trans ((PrP_or ..).trans ((add_le_add (step0P A (okF_ok (h false)).2 Z (hZ _) g q0 hQ) (step0P A (okF_ok (h true)).2 Z (hZ _) g q0 hQ)).trans_eq (two_mul _).symm))
  exact (z.mono (b := fun y => ∃ w : Bool × Asg, DecP A (okF_ok (h w.1)).2 Z π w.2 ∧ (leafOf (v w.1) (e w.1) (a w.1)).Cell y w.2)
    fun y ⟨b, ln, r⟩ => have ⟨w, t⟩ := (Bool.forall_bool (p := fun b => KnowP A (okF_ok (h b)).2 Z π)).2 u b y ln r; ⟨(b, w), t⟩).list.imp fun _ t => ⟨t.1, t.2.1, fun _ r => floorCell F ks r t.2.2⟩
omit q0 hQ
theorem ports_len {k m} {rs : List (Row W4 UInt64 Bool)} (s : rs.map Row.shape = c.Au.shape) : (c.Au.ports (val I.o) k m rs).length = max c.r 1 := by
  have := congrArg List.length s; unfold Au at this ⊢
  split at this <;> simp only [*, ite_true, ite_false] <;> simp [box, quorum, ports] at this ⊢; omega
include F
/-- COMPLETE: true facts, with signatures that pass G, fill the file (glue rows, the four plane layers of every block, the item); Fills.cell gives Lf.Cell. -/
theorem complete (k : c.check .leaf c0 ex p L gs x = true) (i : LeafIn W4 UInt64 Bool) (s : i.shape c.P c.Hs c.Au = true) (t : c.P.ok (i.cks (val I.o) c.P c.Hs c.Au) = true)
    (m : ∀ y ∈ i.ports (val I.o) c.P c.Au, ∃ σ, c.G.Met realC ((encW y.1).l ++ (encW y.2).l) σ) (id X) : ∃ w, Fills ex 8192 id (encW (i.item (val I.o))) X w :=
  leaf_fills c.hs_nat c.au_nat (parts F k).2.2.2 i s t ⟨by rw [List.length_map, (parts F k).2.1]; exact (ports_len (beq_iff_eq.1 (Bool.and_eq_true_iff.1 s).2)).symm, m⟩ id X
theorem complete_v (k : c.check .v c0 ex p L gs x = true) {y u} (r : LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au (.v y) (.v [] u) = some []) (id X) : ∃ w, Fills ex 8192 id (encW (itemV (val I.o) y)) X w := by
  obtain ⟨-, n, -, k⟩ := parts F k; obtain rfl := List.length_eq_zero_iff.1 n; exact v_fills c.hs_nat k r id X
theorem complete_s (k : c.check .s c0 ex p L gs x = true) {y u l} (r : LedgerRules.ChainCircuits.R I.o c.P c.Hs c.Au (.s y) (.s u) = some l) (m : ∀ y ∈ l, ∃ σ, c.G.Met realC ((encW y.1).l ++ (encW y.2).l) σ) (id X) :
    ∃ w, Fills ex 8192 id (encW (itemS (val I.o) y)) X w := by
  refine s_fills c.au_nat (parts F k).2.2.2 r rfl ⟨?_, m⟩ id X
  rw [R_s] at r; split at r; swap; cases r
  rename_i z; cases r; rw [List.length_map, (parts F k).2.1]; exact (ports_len (beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 z).1).2)).symm
theorem complete_p (k : c.checkP c0 ex p L gh x = true) (i : VIn W4 UInt64 Bool) (s : i.shape c.P c.cut.out = true) (t : c.P.ok (V (val I.o) c.P c.cut.out i.1 i.2) = true)
    {σ} (m : c.H.Met realC (limbsW (c.cut.port (val I.o) i)) σ) (id X) : ∃ w, Fills ex 8192 id (encW (itemV (val I.o) i.1)) X w := p_fills (cutQuad_ok c.vt_nat) (partsP F k).2.2 i s t m id X
omit F
/-- what the device of the tree signer with sc = 2 returns passes G -/
theorem signed (e : c.sc = 2) {m sd pa op g} (h : ChainSigSet.signOf realC c.Su m sd pa op = some g) : ∃ σ, c.G.Met realC ((ChainSigSet.keyOf realC c.Su sd pa).l ++ m.l) σ :=
  have o : c.Su.Ok := ⟨nofun, show 64 ≤ 64 by decide, show 8 * 23 ≤ 192 by decide⟩
  ⟨_, by rw [G, if_neg (by omega), if_pos e]; exact ChainSigSet.verify_met _ (ChainSigSet.signOf_ok o h).1 (ChainSigSet.signOf_ok o h).2⟩
#print axioms Ver.one
#print axioms signed
#print axioms sound
#print axioms sound2
#print axioms reads_v
#print axioms reads_p
#print axioms floorT
#print axioms fitPlain
#print axioms fitInst
#print axioms complete_p
#print axioms complete
#print axioms complete_v
#print axioms complete_s
end CompiledCircuits.Cfg
