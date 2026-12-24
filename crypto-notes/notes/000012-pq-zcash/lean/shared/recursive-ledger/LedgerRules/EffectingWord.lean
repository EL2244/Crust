import LedgerRules.LanePort
/-! The cc dial: one effecting word cc a cell. The c words end the signed field memo, so codec, txid, wtxid, header and
    the device's request keep their form; memo parsers take whole entries and ignore the tail. The port also gets (g, cc) a cell. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.DG := 205
section
variable {W : Type} (o : Ops W) (P : Par)
def Hd.cc (h : Hd W) : List W := h.memo.drop (h.memo.length - h.As.length)
def Hd.rest (h : Hd W) : Hd W := { h with memo := h.memo.take (h.memo.length - h.As.length) }
def Hd.full (h : Hd W) : Bool := P.off (.slot 79) || h.As.length ≤ h.memo.length
/-- Build: after the cells are closed -/
def Hd.put (h : Hd W) (cc : List W) : Hd W := { h with memo := h.memo ++ cc }
/-- g: the S item with no txid -/
def itemG (x : SPub W U) : W := o.H DomainTagNumber.DG [x.A, zero o, (val o).n x.k, x.Ap]
def Hd.side (h : Hd W) : List (W × W) := h.cc.zipIdx.map fun y => (itemG o (h.spub o P y.2), y.1)
def Pack.side (p : Pack W) : List (W × W) := p.flatMap (·.1.side o P)
theorem put_get {h : Hd W} {cc} (l : cc.length = h.As.length) : (h.put cc).cc = cc ∧ (h.put cc).rest = h ∧ (h.put cc).full P = true := by
  simp [Hd.put, Hd.cc, Hd.rest, Hd.full, ← l]
theorem get_put (h : Hd W) : h.rest.put h.cc = h := by simp [Hd.put, Hd.cc, Hd.rest]
theorem side_len {h : Hd W} (on : P.off (.slot 79) = false) (f : h.full P = true) : (h.side o P).length = h.As.length := by
  simp [Hd.full, on] at f; simp [Hd.side, Hd.cc]; omega
/-- a new memo, payout or expiry moves no (g, cc) -/
theorem side_free {h h' : Hd W} (a : h.As = h'.As) (c : h.cc = h'.cc) : h.side o P = h'.side o P := by
  simp only [Hd.side, itemG, Hd.spub, Hd.prev, a, c]
end
variable (P : Par) (o : Ops W4) (Hs : Hist) (L : Lim) (Lb : LaneB W4) (Ck : List W4 → List (W4 × W4) → Bytes → Bool)
/-- the port, read off the same bytes: a stamp is named by its evidence -/
def portB (x : Bytes) (st : List W4) (ev : Bytes) : Bool := ((blkC P).parse x).any fun y => y.1.any (·.ev == ev) && y.1.all fun w =>
  w.ev != ev || w.txs.all (·.full P) && Ck st (w.txs.flatMap (·.side o P)) ev
/-- The node with the cc dial: checkNode, so its theorems apply -/
def checkNodeB (s : St W4 (Hs.S W4) × Lb.S) (hd : (W4 × W4) × W4) (lb x : Bytes) := checkNode P o Hs L Lb (portB P o Ck x) s hd lb x
theorem portB_iff {x ms st ev} {l : List (Pack W4 × Bytes)} (k : (blkC P).parse x = some (l.map fun y => wire y.1 y.2, ms)) : portB P o Ck x st ev = true ↔
    (∃ y ∈ l, y.2 = ev) ∧ ∀ y ∈ l, y.2 = ev → (∀ b ∈ y.1, b.1.full P = true) ∧ Ck st (y.1.side o P) ev = true := by
  simp only [portB, k, Option.any_some, wire, List.all_map, List.all_eq_true, List.any_map, List.any_eq_true, beq_iff_eq, Function.comp_def,
    Pack.side, List.flatMap_map, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ← Decidable.imp_iff_not_or]
/-- the port passes only what Ck passes on the words of a stamp of x with this evidence -/
theorem portB_sound {x st ev} (h : portB P o Ck x st ev = true) :
    ∃ y ∈ (blkC P).parse x, ∃ w ∈ y.1, w.ev = ev ∧ Ck st (w.txs.flatMap (·.side o P)) ev = true := by
  obtain ⟨y, p, h⟩ := (Option.any_eq_true ..).1 h; obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨w, m, e⟩ := List.any_eq_true.1 a
  have := List.all_eq_true.1 b w m; simp only [bne, e, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this; exact ⟨y, p, w, m, beq_iff_eq.1 e, this.2⟩
/-- accepted: every body holds its words, every stamp passes with its own items and its own (g, cc) -/
theorem checkNodeB_inv {s hd lb x y} (h : checkNodeB P o Hs L Lb Ck s hd lb x = .ok y) : ∃ l, x = printBlk P l y.2.2 ∧ y.2.1 = l.map (·.1) ∧
    ∀ z ∈ l, (∀ b ∈ z.1, b.1.full P = true) ∧ Ck (z.1.stmt o P L) (z.1.side o P) z.2 = true := by
  have h := (checkNode_inv _ _ _ _ _ h).1
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  next ws _ a _ l c _ _ _ _ e =>
  have g := (Prod.mk.inj (Except.ok.inj h)).2
  refine ⟨l, by rw [← g, printBlk, ← mapM_res c, (Codec.enc_parse _ a).2], by rw [← g], fun z m => ?_⟩
  exact ((portB_iff P o Ck (mapM_res c ▸ a)).1 (List.all_eq_true.1 e z m)).2 z m rfl
/-- honest stamps pass the port if no two share their evidence -/
theorem portB_print {l : List (Pack W4 × Bytes)} {ms} (k : (blkC P).ok (l.map fun y => wire y.1 y.2, ms)) (u : ∀ y ∈ l, ∀ z ∈ l, y.2 = z.2 → y = z)
    (c : ∀ z ∈ l, (∀ b ∈ z.1, b.1.full P = true) ∧ Ck (z.1.stmt o P L) (z.1.side o P) z.2 = true) :
    ∀ z ∈ l, portB P o Ck (printBlk P l ms) (z.1.stmt o P L) z.2 = true :=
  fun z m => (portB_iff P o Ck (Codec.parse_enc _ k)).2 ⟨⟨z, m, rfl⟩, fun y n e => u y n z m e ▸ c z m⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.checkNodeB_inv
#print axioms LedgerRules.ChainCircuits.portB_print
