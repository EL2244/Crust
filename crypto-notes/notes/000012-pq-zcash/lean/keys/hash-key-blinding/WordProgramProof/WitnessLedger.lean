import WordProgramProof.LinkedCellRefinement
import WordProgramProof.AccountFactSoundness
import WordProgramProof.LedgerInterfaceWords
import LedgerRules.LiftingBackEnds
/-! THE ROW PROFILE ON WITNESSES: L, r rows and the SHA3 wire of each cell => the ledger on words, or a break of SHA3-256, of the file hash or of BLAKE3 (three lists, never compared across), with the forgery event read on the member's own ask. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam TowerProofs.SlotPrograms
open CompiledCircuits (pairs)
variable (net : UInt64) (chid : W4)
/-- BLAKE3's chaining value after tag 202's block and the blocks l -/
def cvOf (l : List (W4 × W4)) : W4 := chn TowerProofs.SlotPrograms.step (tagCv net chid Tbl) (pairs l)
/-- the same string, closed by one zero word: an input of the plain hash -/
def blC (l : List (W4 × W4)) : Call W4 := (Tbl, pairs l ++ [.z])
def tkOf (a : W4 × W4) : W4 := hashT net chid Ttk [a.1, a.2]
def tkC (a : W4 × W4) : Call W4 := (Ttk, [a.1, a.2])
/-- b: whether the txid stands in c_0; n: the number that names the dial in SHA3's first word. All that follows holds for every dial; images take `free`. -/
class DialE where
  b : Bool
  n : UInt64
section
variable [δ : DialE]
def shaL (a : Call W4) : List TowerField.K := ((tagBlock net chid δ.n Ts).flatMap fun x => (encW x).l) ++ a.2.flatMap fun x => (encW x).l
def H3 (t : Nat) (xs : List W4) : W4 := decW (sha (shaL net chid (t, xs)))
variable (o : Ops W4)
def hd0 (x : SPub W4 U) : List (W4 × W4) := x.head (val o) (if δ.b then x.m else .z)
def sC (x : SPub W4 U) : Call W4 := (Ts, [cvOf net chid (hd0 o x), x.m])
/-- THE S WORD of a cell -/
def sOf (x : SPub W4 U) : W4 := H3 net chid Ts (sC net chid o x).2
end
variable {net chid} {o : Ops W4}
attribute [local irreducible] ByteBridge.cmp in
theorem chunk_chn : ∀ (l : List (W4 × W4)) k, ByteBridge.chunk 0 10 0 k (pairs l ++ [.z]) = ByteBridge.cmp 0 (ByteBridge.lf 32 10) (chn TowerProofs.SlotPrograms.step k (pairs l)) .z .z
  | [], _ | [_], _ => rfl
  | a :: b :: l, k => chunk_chn (b :: l) (TowerProofs.SlotPrograms.step k a.1 a.2)
theorem chn_app (m : List W4) : ∀ (l : List (W4 × W4)) k, chn TowerProofs.SlotPrograms.step k (pairs l ++ m) = chn TowerProofs.SlotPrograms.step (chn TowerProofs.SlotPrograms.step k (pairs l)) m
  | [], _ => rfl
  | a :: l, k => chn_app m l (TowerProofs.SlotPrograms.step k a.1 a.2)
theorem prs_inj : ∀ {l m : List (W4 × W4)}, pairs l = pairs m → l = m
  | [], [], _ => rfl
  | _ :: _, _ :: _, e => have e := cons.inj e; have f := cons.inj e.2; congr (congrArg _ (Prod.ext e.1 f.1)) (prs_inj f.2)
theorem prs_len : ∀ l : List (W4 × W4), (pairs l).length = 2 * l.length
  | [] => rfl
  | _ :: l => congrArg (· + 2) (prs_len l)
/-- THE CHAIN LEMMA: equal chaining values give equal values of the plain hash on the closed strings -/
theorem cv_hash {l m} (a : l.length ≤ 14) (b : m.length ≤ 14) (e : cvOf net chid l = cvOf net chid m) : hashT net chid Tbl (blC l).2 = hashT net chid Tbl (blC m).2 := by
  rw [blC, blC, hashT_short _ _ (by simp) (by simp [prs_len]; omega), hashT_short _ _ (by simp) (by simp [prs_len]; omega), chunk_chn, chunk_chn]; exact congrArg (ByteBridge.cmp _ _ · _ _) e
theorem rowRel {c c' a al} : RowRel (tagCv net chid Ttk) c c' a.1 a.2 al ↔ c' = TowerProofs.SlotPrograms.step c al (tkOf net chid a) := by rw [tkOf, hashT_short _ _ (by simp) (by simp)]; rfl
/-- a cell x of the chain with what was extracted for its word: L's input, chain words, txid hint, (ask, al) of each row -/
structure EU where
  x : SPub W4 U
  i : OIn W4 U Bool
  c : Nat → W4
  tx : W4
  a : Nat → (W4 × W4) × W4
/-- max(1, t) distinct places of p have Q on their word tk -/
def MetE (p : Quo W4) (Q : W4 → Prop) : Prop := ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ Q k.2
theorem MetE.imp {p Q Q'} (h : MetE p Q) (g : ∀ k, Q k → Q' k) : MetE p Q' := let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, g _ x.2⟩⟩
variable [δ : DialE]
namespace EU
variable (net chid o) (P : Par) (r d : Nat) (u : EU)
/-- a true unit -/
structure Ok : Prop where
  sh : Tr.oin.map unit u.i = OIn.blank P r d
  ck : P.ok (u.i.cksE (val o) P d) = true
  lk : u.c r = cvOf net chid (u.i.blocks (val o))
  rw : ∀ n < r, u.c (n + 1) = TowerProofs.SlotPrograms.step (u.c n) (u.a n).2 (tkOf net chid (u.a n).1)
  s : sOf net chid o u.x = H3 net chid Ts [u.c 0, u.tx]
def mix : List (W4 × W4) := hd0 o u.x ++ (range r).map fun n => ((u.a n).2, tkOf net chid (u.a n).1)
def rows : List (Ro W4) → List (Call W4)
  | hd :: l => (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) 1 (.ofNat d) 0 :: hd.ws) :: rowCE o l
  | [] => []
/-- inputs of BLAKE3: 2 C + 11 + r (d + 2) -/
def calls : List (Call W4) := callsE o P u.x u.i.2.1 ++ (rows o d u.i.2.2 ++ (blC (u.i.blocks (val o)) :: blC (u.mix net chid o r) :: blC (hd0 o u.x) :: (range r).map fun n => tkC (u.a n).1))
/-- inputs of SHA3-256 -/
def sha : List (Call W4) := [sC net chid o u.x, (Ts, [u.c 0, u.tx])]
def Met (D : List (Call W4)) (au : W4) : Prop := ∀ p : Quo W4, polQ o d 1 p ⊆ D → p.au o d = au → MetE p fun k => ∃ n < r, tkOf net chid (u.a n).1 = k
theorem tg : Tg (u.calls net chid o P r d) := by
  refine Tg_app.2 ⟨by unfold callsE oaC rkC; tg, Tg_app.2 ⟨?_, by unfold blC tkC; tg⟩⟩
  unfold rows; split
  · unfold rowCE; tg
  · tg
end EU
variable {P : Par} {Hs : Hist} {r d : Nat} {D D3 : List (Call W4)} (b3 : ∀ t xs, ledgerTag t → o.H t xs = hashT net chid t xs) (c : Cx o P D) (c3 : NC (H3 net chid) .z D3)
section
include b3 c
theorem cv_inj {l m} (a : l.length ≤ 14) (b : m.length ≤ 14) (x : blC l ∈ D) (y : blC m ∈ D) (e : cvOf net chid l = cvOf net chid m) : l = m :=
  prs_inj (append_cancel_right (c.nc.args x y ((b3 _ _ (by decide)).trans ((cv_hash a b e).trans (b3 _ _ (by decide)).symm))).2)
theorem tk_inj {a b} (x : tkC a ∈ D) (y : tkC b ∈ D) (e : tkOf net chid a = tkOf net chid b) : a = b :=
  have := c.two x y ((b3 _ _ (by decide)).trans (e.trans (b3 _ _ (by decide)).symm)); Prod.ext this.1 this.2
include c3
theorem s_inj {x y} (a : sC net chid o x ∈ D3) (b : sC net chid o y ∈ D3) (p : blC (hd0 o x) ∈ D) (q : blC (hd0 o y) ∈ D) (e : sOf net chid o x = sOf net chid o y) : x = y := by
  have e := cons.inj (c3.args a b e).2; have f := cv_inj b3 c (by simp [hd0, SPub.head]) (by simp [hd0, SPub.head]) p q e.1
  simp only [hd0, SPub.head, cons.injEq, Prod.mk.injEq, and_true] at e f
  cases x; cases y; exact (SPub.mk.injEq ..).mpr ⟨f.1.1, c.num.n f.2.1, e.2, f.2.2⟩
/-- ONE CELL: L is about this cell (if b, this txid), and at a head the rows hold the keys of max(1, t) members -/
theorem EU.Ok.ok {u : EU} (h : u.Ok net chid o P r d) (rl : r ≤ 12) (k : u.calls net chid o P r d ⊆ D) (k3 : u.sha net chid o ⊆ D3) :
    EOk o P (fun au _ => u.Met net chid o r d D au) D u.x u.i.2.1 ∧ u.i.1.m = if δ.b then u.x.m else .z := by
  obtain ⟨x, ⟨y, w, rs⟩, ch, tx, a⟩ := u
  obtain ⟨sh, ck, lk, rw, s⟩ := h; dsimp only at ck lk rw s
  simp only [EU.calls, EU.sha, append_subset, cons_subset] at k k3
  have sh : (y.map unit, w.map unit, rs.map (Row.map unit)) = OIn.blank P r d := sh
  have sr := congrArg (·.2.2.map Row.shape) sh
  simp [OIn.blank, Function.comp_def, Row.shape, Row.map, Row.blank, blankP, mapP] at sr
  have c0 := (cons.inj (c3.args k3.1 k3.2.1 s).2).1
  have cn : ∀ n ≤ r, ch n = cvOf net chid (EU.mix net chid o n ⟨x, (y, w, rs), ch, tx, a⟩) := fun n => by
    induction n with
    | zero => exact fun _ => c0.symm
    | succ n ih => intro l; rw [rw n l, ih (by omega), EU.mix, EU.mix, range_succ, map_append, ← append_assoc, cvOf, cvOf, pairs, pairs, flatMap_append (ys := map _ [n])]; exact (chn_app [(a n).2, tkOf net chid (a n).1] _ _).symm
  obtain _ | ⟨hd, l⟩ := rs; · cases sr
  have ln : l.length = r := by simpa [ordShape] using congrArg length sr
  have e := cv_inj b3 c (by simp [OIn.blocks, SPub.head]; omega) (by simp [EU.mix, hd0, SPub.head]; omega) k.2.2.1 k.2.2.2.1 (lk.symm.trans (cn r (Nat.le_refl _)))
  simp only [OIn.blocks, EU.mix, hd0, SPub.head, cons_append, nil_append, cons.injEq, Prod.mk.injEq, tail_cons] at e
  simp only [OIn.cksE, ok_app, Bool.and_eq_true] at ck
  refine ⟨⟨?_, fun g p pc au => ?_, k.1⟩, e.1.2⟩
  · have l1 : w.blinds.length = P.C := by simpa [LW.map, OIn.blank] using congrArg (·.2.1.blinds.length) sh
    have l2 : w.blindsP.length = P.C := by simpa [LW.map, OIn.blank] using congrArg (·.2.1.blindsP.length) sh
    simpa [okL, l1, l2, Lcore, ← e.1.1, ← c.num.n e.2.1.1, ← e.2.1.2] using ck.1.1
  have mt := ck.2
  simp only [polQ, cons_subset, append_subset] at pc g au
  rw [g, ← au] at mt
  obtain ⟨n, n1, n2, t, u, f⟩ := e_sound c.num c.nc (by omega) sr (fun y m => by simpa [c.ok.on] using all_eq_true.1 mt y m) pc.1 pc.2.1
    (fun _ q => pc.2.2 (mem_map_of_mem q)) (k.2.1 (.head _)) fun _ m => k.2.1 (.tail _ m)
  have ln : ((l.take n).map fun y => AppendTrees.idx y.path).length = n := by simp; omega
  refine ⟨_, u, length_pos_iff.1 (ln.symm ▸ n2), ln.symm ▸ t, forall_mem_map.2 fun y m => (f y m).imp fun _ z => ⟨z.1, ?_⟩⟩
  obtain ⟨j, q, v⟩ := mem_map.1 (e.2.2 ▸ mem_map_of_mem (mem_of_mem_take m))
  exact ⟨j, mem_range.1 q, (congrArg Prod.snd v).trans z.2⟩
end
variable (F : Fam o P Hs)
/-- extracted units, with the height whose rules they meet: a V fact, or a cell's S -/
abbrev UE := Nat × (Fact W4 × Wit W4 ⊕ EU)
variable (net chid r d) in
def ce1 (x : UE) : List (Call W4) := x.2.elim (laneC (F.N x.1).sc.core) (·.calls net chid o (F.at' x.1) r d)
def ce2 (x : UE) : List (Call W4) := x.2.elim (slotC (F.N x.1).sc) fun _ => []
variable (net chid o) in
def ce3 (x : UE) : List (Call W4) := x.2.elim (fun _ => []) (·.sha net chid o)
variable (net chid r d) in
def TrueE (x : UE) : Prop := x.2.elim (fun y => (∃ v, y.1 = .v v) ∧ (R o (F.at' x.1) (upH Hs (F.h x.1)) box y.1 y.2).isSome) (·.Ok net chid o (F.at' x.1) r d)
/-- what extraction from the proofs must supply, typed by lane: each cell has its S unit, and a V unit at its anchor or below it by lifts with calls in B -/
def BuiltE (X : List UE) (B : List (Call W4)) (ch : List (Blk W4 × List (Mt W4))) : Prop := ∀ l s, l :: s <:+ ch → ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, let t := s.length
  (∃ u, (t, .inr u) ∈ X ∧ u.x = y.1.spub o (F.at' t) k) ∧ Lifted o (F.at' t) B (fun z => ∃ v, (t, .inl v) ∈ X ∧ v.1.item o = z.1) y.1 y.2.2 k
variable (r) in
/-- a row of the unit of cell z has the witness a -/
def RowOn (X : List UE) (z : SPub W4 U) (a : W4 × W4) : Prop := ∃ t u, (t, .inr u) ∈ X ∧ u.x = z ∧ ∃ n < r, (u.a n).1 = a
variable (d) in
/-- as = the asks of honest devices; a run is keyed by its tk -/
def Hon.callsE (J : Nat) (h : Hon W4) (as : List (W4 × W4)) : List (Call W4) := h.calls d F J ++ (as.map tkC ++ h.runs.map fun r => blC (hd0 o (cellQ o P r.2.2)))
variable (net chid o P Hs) in
/-- No event on words; and under each shown nullifier max(1, t) places have a row on the word of ONE cell of the txid whose witness opens the member's tk (it IS the
    member's ask, if listed), each from a run of that device that agrees and lists the note, or on a word that the device never signed (lost or forged). -/
def Hon.SafeE (h : Hon W4) (as : List (W4 × W4)) (Row : SPub W4 U → W4 × W4 → Prop) (J : Nat) (ch : List (Blk W4 × List (Mt W4))) : Prop :=
  Words o P Hs (fun _ => True) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → ∃ z : SPub W4 U, z.m = b.m o P ∧
    MetE x.2 fun k => (∃ a, Row z a ∧ tkOf net chid a = k ∧ ∀ a' ∈ as, tkOf net chid a' = k → a' = a) ∧
      ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨
        ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → sOf net chid o (cellQ o P r.2.2) ≠ sOf net chid o z)
variable {β : Type} (G : β → W4) (enc : Call W4 → β) (X : List UE) (B : List (Call W4)) (ch : List (Blk W4 × List (Mt W4)))
variable (net chid r d) in
/-- the units witness the chain (the ledger theorems) and SafeE holds, or the finder, on clear calls and at most two units, breaks SHA3-256, G (history) or BLAKE3 on distinct inputs -/
def EndE (hon : Hon W4) (as : List (W4 × W4)) : Prop := let J := P.x ch.length + 2; let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ hon.callsE d F J as)
  OrBreak (fun l => decW (sha l)) (shaL net chid) (H3 net chid) .z (hon.runs.map fun r => sC net chid o (cellQ o P r.2.2)) X (ce3 net chid o)
    (OrBreak G enc o.H (zero o) (clear2 F ch) X (ce2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (ce1 net chid r d F)
      ((∃ Sg, WitClean F.boxed Sg ch (C ++ X.flatMap (ce1 net chid r d F)) (clear2 F ch ++ X.flatMap (ce2 F))) ∧ hon.SafeE net chid o P Hs as (RowOn r X) J ch)))
variable {F G enc X B ch}
theorem shaL_inj {a b : Call W4} (x : a.1 = Ts ∧ a.2.length = 2) (y : b.1 = Ts ∧ b.2.length = 2) (e : shaL net chid a = shaL net chid b) : a = b := by
  obtain ⟨_, _ | ⟨⟨_, _, _, _⟩, _ | ⟨⟨_, _, _, _⟩, _ | _⟩⟩⟩ := a <;> cases x.2; obtain ⟨_, _ | ⟨⟨_, _, _, _⟩, _ | ⟨⟨_, _, _, _⟩, _ | _⟩⟩⟩ := b <;> cases y.2
  cases x.1; cases y.1; simpa [shaL, encW, Leaf.D.l, UInt64.toBitVec_inj, and_assoc] using e
/-- THE WHOLE STATEMENT, at the node; any schedule. BuiltE (each cell has its witnesses) and Fresh (transparent identifiers are not reused) are hypotheses. -/
theorem main_E {dom Ln s hon as} (hP : P.Ok) (ro : Reads o net chid G enc dom) (rl : r ≤ 12) (tg : ∀ t, (F.N t).sc.core.Tg) (hB : Tg B) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ ce2 F x, dom a)
    (h : NodeO o P Hs F.sch Ln ch s) (tr : ∀ x ∈ X, TrueE net chid r d F x) (bt : BuiltE F X B ch) (fr : NC o.H (zero o) B → Fresh ch) (ho : hon.Ok d F) : EndE net chid r d F G enc X B ch hon as := by
  unfold EndE; intro J; dsimp only
  refine OrBad.enc (orBad fun c3 => ?_) (fun a => a.1 = Ts ∧ a.2.length = 2) (fun _ _ => rfl) (fun _ _ => shaL_inj) (forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩)
    (by rintro ⟨_, _ | _⟩ - _ m; cases m; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨rfl, rfl⟩)
  generalize eC : stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ hon.callsE d F J as = C
  obtain ⟨D, eD⟩ : ∃ D, clear1 F ch ++ C ++ X.flatMap (ce1 net chid r d F) = D := ⟨_, rfl⟩
  have sC : C ⊆ D := fun _ q => eD ▸ mem_append_left _ (mem_append_right _ q)
  have sX : ∀ x ∈ X, ce1 net chid r d F x ⊆ D := fun x m _ q => eD ▸ mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)
  have s3 : ∀ t u, (t, .inr u) ∈ X → u.sha net chid o ⊆ (hon.runs.map fun r => Safe.sC net chid o (cellQ o P r.2.2)) ++ X.flatMap (ce3 net chid o) := fun t u m _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)
  rw [← eC, Hon.callsE] at sC; simp only [append_subset] at sC
  refine (node_break (F := F.boxed) (B := C) (Sg := ViaE o P (fun au z => ∃ t u, (t, .inr u) ∈ X ∧ u.x = z ∧ u.Met net chid o r d D au) D) hP ro
    (eC ▸ Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Tg_app.2 ⟨Hon.tg tg _ _, by unfold tkC blC; tg⟩⟩) (fun x _ => ?_) d1 d2 h fun nc => ?_).imp (·.imp fun w => ⟨⟨_, w⟩, ?_⟩)
  · obtain ⟨t, _ | _⟩ := x; exacts [Tg_app.2 ⟨factC_tg _, witC_tg (tg t) _⟩, EU.tg _ _ _ _ _ _ _]
  · replace nc : NC o.H (zero o) D := eD ▸ nc
    have c : Cx o P D := ⟨nc, ro.num, hP⟩
    refine ⟨fr (nc.mono sC.1.2), fun l s e y my f mf => ?_⟩
    show ∃ w, _ ∧ _ ⊆ clear1 F ch ++ C ++ _ ∧ _; rw [eD]
    have c' := cx (F := F) c s.length
    obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
    simp only [c'.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨a, ls, u, lc, ic, ⟨g, w⟩, m, q⟩ := (bt l s e y my k (mem_range.1 mk)).2
      obtain ⟨⟨_, ⟨⟩⟩, t1⟩ := tr _ m; have t3 := append_subset.1 (sX _ m); obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
      cases lane_cover (b := y.1) (a := a) (f := .v (y.1.vpub o _ a k)) c' t3.1 (cons_subset.2 ⟨sC.1.1 (stmtC_sub e (mem_append_left _ (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨_, mem_flatMap.2 ⟨y, mq, mf⟩, .head _⟩⟩⟩))),
        cons_subset.2 ⟨sC.1.2 ic, nil_subset _⟩⟩) q nofun (mem_flatMap.2 ⟨k, mk, by simp [c'.ok.on]⟩)
      cases w with
      | v l0 w =>
        refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_, fun _ z => mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)⟩
        · simp only [R] at t1 ⊢; rw [show (y.1.vpub o _ y.2.2 k).anc = y.2.2 from rfl, unlift_app u]; exact t1
        · simp only [witC, liftC, flatMap_append, mem_append] at m
          rcases m with (m | m) | m
          exacts [sC.1.2 (lc m), t3.2 (mem_append_left _ m), t3.2 (mem_append_right _ m)]
      | _ => cases t1
    · obtain ⟨w, a, b⟩ := boxE (Hs := upH Hs (F.h s.length)) (Sw := fun au z => ∃ t u, (t, .inr u) ∈ X ∧ u.x = z ∧ u.Met net chid o r d D au) c' (b := y.1.toHd) (fun j n => by
        obtain ⟨u, m, q⟩ := (bt l s e y my j n).1
        have := (EU.Ok.ok ro.b3 c' c3 (tr _ m) rl (sX _ m) (s3 _ _ m)).1
        rw [← q]; exact ⟨_, this.1, fun g => ⟨_, u, m, rfl, this.2.1 g⟩, this.2.2⟩) (mem_range.1 mk)
      exact ⟨_, ⟨a.1, fun x s p q => (a.2 x s p q).up c⟩, b, nil_subset _⟩
  obtain ⟨_, w⟩ := w
  change WitS _ _ (clear1 F ch ++ C ++ _) _ at w; rw [eD] at w
  have c : Cx o P D := w.1
  have n := fun x m => append_subset.1 fun _ q => sC.2.1 (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  have v := w.wordsE (J := J) (Hn := hon.notes.map (·.1)) (Lg := hon.runs.map (·.2)) (forall_mem_map.2 fun x m => by exact ⟨(ho.1 x m).1, (n x m).1⟩) (forall_mem_map.2 fun r m => by
    obtain ⟨_, _, _, _, s, e⟩ := ho.2 r m
    have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => sC.2.1 (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
    exact ⟨by rwa [e] at this, sign_some (F.ok _) s⟩) (by omega)
  refine ⟨v.1, fun x m l b mb g mg e => ?_⟩
  obtain ⟨_, p, ⟨t, u, mu, rfl, s⟩, q⟩ := v.2 _ (mem_map_of_mem m) l b mb g mg e
  have k := sX _ mu; simp only [ce1, Sum.elim_inr, EU.calls, append_subset, cons_subset] at k
  refine ⟨_, p, (s _ (n x m).2 (ho.1 x m).2).imp fun _ ⟨j, lj, ej⟩ => ⟨⟨_, ⟨t, u, mu, rfl, j, lj, rfl⟩, ej, fun a ma ea =>
    tk_inj ro.b3 c (sC.2.2.1 (mem_map_of_mem ma)) (k.2.2.2.2.2 (mem_map_of_mem (mem_range.2 lj))) (ea.trans ej.symm)⟩, Classical.or_iff_not_imp_left.2 fun no z mz kz tz ez => no ⟨z, mz, kz, q _ (mem_map_of_mem mz) tz
    (s_inj ro.b3 c c3 (mem_append_left _ (mem_map_of_mem mz)) (s3 _ _ mu (.head _)) (sC.2.2.2 (mem_map_of_mem mz)) k.2.2.2.2.1 ez)⟩⟩⟩
/-- the dial of the images -/
instance free : DialE := ⟨false, 0⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.cv_hash
#print axioms LedgerRules.Safe.EU.Ok.ok
#print axioms LedgerRules.Safe.main_E
