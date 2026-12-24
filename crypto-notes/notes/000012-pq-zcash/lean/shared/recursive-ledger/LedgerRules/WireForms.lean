import LedgerRules.RecursiveNode
import LedgerRules.ByteHash
import LedgerRules.LiveCodec
/-! Wire forms of the design: body, stamp, block, state. Round trip and canonical bytes come with the codecs. -/
namespace LedgerRules.ChainCircuits
open Codec
section
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- items that a stamp attests: one leaf a cell, or one a fact (two lanes) -/
def Body.items (b : Body W) (anc : W) : List W :=
  (List.range b.As.length).map fun k => item (val o) (b.vpub o P anc k) (.ofNat k) (b.m o P)
def Pack.items (p : Pack W) : List W := p.flatMap fun y => y.1.items o P y.2.2
def Fact.item : Fact W → W | .v x => itemV (val o) x | .s x => itemS (val o) x | .d .. => zero o
abbrev DomainTagNumber.sd := 57
abbrev DomainTagNumber.wh := 58
abbrev DomainTagNumber.wc := 59
abbrev DomainTagNumber.wt := 60
abbrev DomainTagNumber.wb := 61
abbrev DomainTagNumber.wtx := 63
/-- cell words: one hash a cell, of its chunk of pair words; wtxid, the fingerprint of one form of a body, takes sd: digest of its stamp (0 if stripped) -/
def Body.cellW (b : Body W) : List W := (chunks P.C b.As.length b.pairs).map fun l => o.H DomainTagNumber.wc (l.flatMap fun g => [g.1, g.2])
def Body.wtxIn (b : Body W) (sd : W) : List W := [(val o).n2 b.x b.fee, b.cmF, sd, b.m o P, tree o DomainTagNumber.wt (b.cellW o P)]
def wtxid (b : Body W) (sd : W) : W := o.H DomainTagNumber.wtx (b.wtxIn o P sd)
/-- the header's tree: wtxids, then the rest (stamps, mints), with both counts and the count of tree leaves -/
def blkTop (nw nm nl : Nat) (r : W) : W := o.H DomainTagNumber.wh [(val o).pk (.ofNat nw) (.ofNat nm) (.ofNat nl) 0, r]
def blkRoot (ws ms : List W) (nl : Nat) : W := blkTop o ws.length ms.length nl (tree o DomainTagNumber.wb (ws ++ ms))
def blkPath (ws ms : List W) (i : Nat) : Path W Bool := pathOf o DomainTagNumber.wb (2 * (ws ++ ms).length - 1).log2 (ws ++ ms) i
/-- x is a wtxid under r -/
def blkHas (r : W) (nw nm nl : Nat) (x : W) (p : Path W Bool) : Bool :=
  p.length == (2 * (nw + nm) - 1).log2 && ofBits (p.map (·.1)) < nw && blkTop o nw nm nl ((val o).climb DomainTagNumber.wb x p) == r
/-- inputs hashed by root -/
def rootIn (t : Nat) : Nat → List W → List (List W)
  | d + 1, x :: l => let a := (x :: l).take (2 ^ d); let b := (x :: l).drop (2 ^ d)
    [root o t d a, root o t d b] :: rootIn t d a ++ rootIn t d b
  | _, _ => []
def Clash (t : Nat) (u v : List (List W)) : Prop := ∃ a ∈ u, ∃ b ∈ v, a ≠ b ∧ o.H t a = o.H t b
theorem wroot_bind (t d) : ∀ x y : List W, x.length = y.length → x.length ≤ 2 ^ d → root o t d x = root o t d y →
    x = y ∨ Clash o t (rootIn o t d x) (rootIn o t d y) := by
  induction d with
  | zero => intro x y l h e; match x, y, l, h with
    | [], [], _, _ => exact .inl rfl
    | [_], [_], _, _ => exact .inl (congrArg (· :: []) e)
  | succ d ih => intro x y l h e; match x, y, l with
    | [], [], _ => exact .inl rfl
    | a :: x, b :: y, l =>
      by_cases q : [root o t d ((a :: x).take (2 ^ d)), root o t d ((a :: x).drop (2 ^ d))] =
        [root o t d ((b :: y).take (2 ^ d)), root o t d ((b :: y).drop (2 ^ d))]
      · simp only [List.cons.injEq, and_true] at q
        rcases ih _ _ (by simp only [List.length_take, l]) (by simp only [List.length_take]; omega) q.1 with u | ⟨c, m, k, n, z⟩
        · rcases ih _ _ (by simp only [List.length_drop, l]) (by simp only [List.length_drop]; omega) q.2 with v | ⟨c, m, k, n, z⟩
          · exact .inl (by rw [← List.take_append_drop (2 ^ d) (a :: x), u, v, List.take_append_drop])
          · exact .inr ⟨c, List.mem_append_right _ m, k, List.mem_append_right _ n, z⟩
        · exact .inr ⟨c, List.mem_append_left _ (.tail _ m), k, List.mem_append_left _ (.tail _ n), z⟩
      · exact .inr ⟨_, .head _, _, .head _, q, e⟩
/-- trees on lists of one length are equal only on equal lists, or two of their calls collide -/
theorem wtree_bind (t) (x y : List W) (l : x.length = y.length) (e : tree o t x = tree o t y) :
    x = y ∨ Clash o t (rootIn o t (2 * x.length - 1).log2 x) (rootIn o t (2 * x.length - 1).log2 y) :=
  wroot_bind o t _ x y l (by have := @Nat.lt_log2_self (2 * x.length - 1); omega) (by unfold tree at e; rw [e, l])
/-- a wtxid fixes index and fee word, cmF, stamp digest, txid and (for one cell count) the cell words, or two of its hash calls collide -/
theorem wtxid_bind {b b' : Body W} {s s'} (l : b.As.length = b'.As.length) (e : wtxid o P b s = wtxid o P b' s') :
    ((val o).n2 b.x b.fee = (val o).n2 b'.x b'.fee ∧ b.cmF = b'.cmF ∧ s = s' ∧ b.m o P = b'.m o P ∧ b.cellW o P = b'.cellW o P) ∨
    Clash o DomainTagNumber.wtx [b.wtxIn o P s] [b'.wtxIn o P s'] ∨ ∃ d, Clash o DomainTagNumber.wt (rootIn o DomainTagNumber.wt d (b.cellW o P)) (rootIn o DomainTagNumber.wt d (b'.cellW o P)) := by
  have c : ∀ n (u : List (W × W)), (chunks P.C n u).length = n := fun n => by induction n <;> simp_all [chunks]
  by_cases q : b.wtxIn o P s = b'.wtxIn o P s'
  · simp only [Body.wtxIn, List.cons.injEq, and_true] at q
    exact (wtree_bind o _ _ _ (by simp only [Body.cellW, List.length_map, c, l]) q.2.2.2.2).elim
      (fun u => .inl ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, u⟩) fun u => .inr (.inr ⟨_, u⟩)
  · exact .inr (.inl ⟨_, .head _, _, .head _, q, e⟩)
/-- branch dials of the node: bytes a block beside evidence, evidence bytes a block, two lanes or one leaf -/
structure Lim where
  body : Nat := 2 ^ 21
  ev : Nat := 2 ^ 21
  two : Bool := true
def Pack.stmt (L : Lim) (p : Pack W) : List W := if L.two then (p.facts o P).map (Fact.item o) else p.items o P
/-- One order: bodies of a stamp by strictly rising txid, stamps by their first txid. -/
def rises : List W → Bool | a :: b :: l => o.lt a b && rises (b :: l) | _ => true
def Pack.ids (p : Pack W) : List W := p.map (·.1.m o P)
def Blk.sorted (b : Blk W) : Bool := P.off (.slot 1) || (b.all (rises o <| ·.ids o P) && rises o (b.filterMap (·.ids o P |>.head?)))
def Pack.sort (p : Pack W) : Pack W := p.mergeSort fun a b => !o.lt (b.1.m o P) (a.1.m o P)
def sortBy (f : α → Pack W) (l : List α) : List α := let k (a : α) := ((f a).ids o P).headD (zero o); l.mergeSort fun a b => !o.lt (k b) (k a)
def Lim.fits (L : Lim) (n : Nat) (l : List (Pack W × Bytes)) : Bool := let e := (l.map (·.2.length)).sum; n - e ≤ L.body && e ≤ L.ev
end

/-! u64 on machine words (compiled code only; proved equal). -/
def encU : Nat → U → Bytes | 0, _ => [] | k + 1, x => x.toUInt8 :: encU k (x / 256)
def decU : Bytes → Option (U × Bytes)
  | a :: b :: c :: d :: e :: f :: g :: h :: r => some (a.toUInt64 + 256 * (b.toUInt64 + 256 * (c.toUInt64 + 256 * (d.toUInt64 +
      256 * (e.toUInt64 + 256 * (f.toUInt64 + 256 * (g.toUInt64 + 256 * h.toUInt64)))))), r)
  | _ => none
theorem encU_eq : u64.enc = encU 8 := by
  have : ∀ k (x : U), toLE k x.toNat = encU k x := fun k => by
    induction k with
    | zero => intro; rfl
    | succ k ih => intro x; rw [toLE, encU, ← ih]; congr 1; exact UInt8.toNat_inj.1 (by simp)
  funext x; rw [← this]; simp [u64, le, Codec.map, rep, byte]
theorem decU_eq : u64.dec = decU := by
  funext s
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, r⟩⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [u64, le, Codec.map, rep, byte, decN, decU, ofLE, UInt64.ofNat_add, UInt64.ofNat_mul]
def u64F : Codec U := ⟨encU 8, decU, u64.ok, encU_eq ▸ decU_eq ▸ u64.rt, encU_eq ▸ decU_eq ▸ u64.can⟩
@[csimp] theorem u64_fast : @u64 = @u64F := by simp only [u64F, ← encU_eq, ← decU_eq]

def const (a : α) : Codec α where
  enc _ := []
  dec s := some (a, s)
  ok b := b = a
  rt _ _ h := by cases h; rfl
  can _ _ _ h := by cases h; exact ⟨rfl, rfl⟩
/-- a 64-bit number in k bytes -/
def uk (k : Nat) (h : k ≤ 8 := by decide) : Codec U := (le k).map .ofNat (·.toNat) fun n g => by
  have := Nat.lt_of_lt_of_le (le_ok.1 g) (Nat.pow_le_pow_right (by decide) h); simp; omega
theorem uk_ok {k h x} : (uk k h).ok x ↔ x.toNat < 256 ^ k := ⟨fun g => le_ok.1 g.1, fun g => ⟨le_ok.2 g, by simp⟩⟩
def w4 : Codec W4 := (u64.prod (u64.prod (u64.prod u64))).map (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun x => (x.a, x.b, x.c, x.d)) fun _ _ => rfl
theorem w4_ok (x) : w4.ok x := ⟨⟨u64_ok _, u64_ok _, u64_ok _, u64_ok _⟩, rfl⟩
/-- present and not z, or absent -/
def opt [DecidableEq α] (z : α) (c : Codec α) : Bool → Codec α | true => c.guard (· != z) | false => const z
theorem opt_ok [DecidableEq α] {z : α} {c b x} : (opt z c b).ok x ↔ b = (x != z) ∧ (x = z ∨ c.ok x) := by
  cases b <;> by_cases e : x = z <;> simp [opt, const, Codec.guard, e]
def flags : Codec (Bool × Bool × Bool) := ((le 1).guard (· < 8)).map (fun n => (n % 2 == 1, n / 2 % 2 == 1, n / 4 == 1))
  (fun p => p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.toNat)
  fun n h => match n, (of_decide_eq_true h.2 : n < 8) with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem flags_ok (p) : flags.ok p := by
  obtain ⟨a, b, c⟩ := p; cases a <;> cases b <;> cases c <;> exact ⟨⟨le_ok.2 (by decide), rfl⟩, rfl⟩

variable (P : Par)
/-- signed part: n (2), flags (1), vbal (8), branch (4), [till (4)], [coin (32)], [lane (32)], cells, memo (2 + words) -/
def hdC : Codec (Hd W4) :=
  (((uk 2).prod flags).dep fun h => u64.prod ((uk 4).prod ((opt 0 (uk 4) h.2.1).prod ((opt 0 (le 32) h.2.2.1).prod
    ((opt .z w4 h.2.2.2).prod ((rep (P.cells h.1.toNat) w4).prod (list 2 w4))))))).map
  (fun p => ⟨p.1.1, p.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩)
  (fun h => ((h.n, h.till != 0, decide (h.coin ≠ 0), h.lane != .z), h.vbal, h.branch, h.till, h.coin, h.lane, h.As, h.memo))
  fun ⟨⟨_, f, g, k⟩, _, _, t, c, l, _⟩ h => by
    have a : f = (t != 0) := (opt_ok.1 h.2.2.2.1).1
    have b : g = decide (c ≠ 0) := (opt_ok.1 h.2.2.2.2.1).1.trans (by by_cases e : c = 0 <;> simp [e])
    have d : k = (l != .z) := (opt_ok.1 h.2.2.2.2.2.1).1
    clear h; subst a b d; rfl
/-- then the unsigned part: index (3), pairs, fee (8), cmF -/
def bodyC : Codec (Body W4) :=
  ((hdC P).dep fun h => (uk 3).prod ((rep h.n.toNat (w4.prod w4)).prod (u64.prod w4))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun b => (b.toHd, b.x, b.pairs, b.fee, b.cmF)) fun _ _ => rfl
def Body.wf (b : Body W4) : Prop := b.n.toNat < 2 ^ 16 ∧ b.branch.toNat < 2 ^ 32 ∧ b.till.toNat < 2 ^ 32 ∧ b.x.toNat < 2 ^ 24 ∧
  b.memo.length < 2 ^ 16 ∧ b.As.length = P.cells b.n.toNat ∧ b.pairs.length = b.n.toNat ∧ b.coin < 2 ^ 256
theorem bodyC_ok {b} : (bodyC P).ok b ↔ b.wf P :=
  ⟨fun ⟨⟨⟨⟨⟨a, _⟩, _, c, d, k, _, e, f⟩, _⟩, g, h, _⟩, _⟩ => ⟨uk_ok.1 a, uk_ok.1 c,
      (opt_ok.1 d).2.elim (fun z => by rw [show b.till = 0 from z]; decide) uk_ok.1, uk_ok.1 g, (list_ok.1 f).1, e.1, h.1,
      (opt_ok.1 k).2.elim (fun z => by rw [show b.coin = 0 from z]; decide) le_ok.1⟩,
   fun ⟨a, c, d, g, f, e, h, k⟩ => ⟨⟨⟨⟨⟨uk_ok.2 a, flags_ok _⟩, u64_ok _, uk_ok.2 c, opt_ok.2 ⟨rfl, .inr (uk_ok.2 d)⟩,
      opt_ok.2 ⟨by by_cases z : b.coin = 0 <;> simp [z], .inr (le_ok.2 k)⟩, opt_ok.2 ⟨rfl, .inr (w4_ok _)⟩,
      ⟨e, fun _ _ => w4_ok _⟩, list_ok.2 ⟨f, fun _ _ => w4_ok _⟩⟩, rfl⟩, uk_ok.2 g,
      ⟨h, fun _ _ => ⟨w4_ok _, w4_ok _⟩⟩, u64_ok _, w4_ok _⟩, rfl⟩⟩

/-- bytes of an anchor's chain length -/
def Par.aw : Nat := (P.dH + 7) / 8
def same (l : List Nat) : Bool := l == .replicate l.length (l.headD 0)
/-- c offsets: one for all if they are equal, else one a body -/
def offC (c : Nat) : Codec (List Nat) :=
  ((bool.dep fun one => rep (if one then 1 else c) (le P.aw)).guard fun p => 0 < c && (p.1 || !same p.2)).map
  (fun p => if p.1 then .replicate c (p.2.headD 0) else p.2) (fun l => if same l then (true, [l.headD 0]) else (false, l))
  fun ⟨b, l⟩ h => by
    have a := h.1.2.1; have g := h.2
    cases b
    · simp_all
    · obtain _ | c := c; · simp at g
      match l, a with | [x], _ => simp [same, List.replicate_succ]
theorem offC_ok {c l} : (offC P c).ok l ↔ 0 < c ∧ l.length = c ∧ ∀ r ∈ l, r < 256 ^ P.aw := by
  have lk : ∀ n, (le P.aw).ok n ↔ n < 256 ^ P.aw := fun _ => le_ok
  by_cases e : same l = true
  · have q : l = .replicate l.length (l.headD 0) := by simpa [same] using e
    simp only [offC, Codec.map, Codec.guard, Codec.dep, rep, e, ite_true, bool_ok, lk]
    generalize l.headD 0 = x at q; generalize l.length = n at q; subst q
    cases c <;> cases n <;> simp <;> omega
  · simp only [offC, Codec.map, Codec.guard, Codec.dep, rep, e, bool_ok, lk]; simp [e]; grind
/-- A stamp with its bodies on the wire. The node does not read ev. -/
structure WPack where
  txs : List (Body W4)
  off : List Nat
  ev : Bytes
def packC : Codec WPack := ((list 4 (bodyC P)).dep fun l => (offC P l.length).prod (list 4 byte)).map
  (fun p => ⟨p.1, p.2.1, p.2.2⟩) (fun w => (w.txs, w.off, w.ev)) fun _ _ => rfl
abbrev Mint := Nat × W4 × U
def mintC : Codec Mint := (le 32).prod (w4.prod u64)
/-- stamps with their bodies, then mints (id, k, v) -/
def blkC : Codec (List WPack × List Mint) := (list 2 (packC P)).prod (list 4 mintC)
theorem packC_ok {w} : (packC P).ok w ↔ (w.txs.length < 2 ^ 32 ∧ ∀ b ∈ w.txs, b.wf P) ∧
    (0 < w.txs.length ∧ w.off.length = w.txs.length ∧ ∀ r ∈ w.off, r < 256 ^ P.aw) ∧ w.ev.length < 2 ^ 32 :=
  ⟨fun ⟨⟨a, b, c⟩, _⟩ => ⟨⟨(list_ok.1 a).1, fun _ m => (bodyC_ok P).1 ((list_ok.1 a).2 _ m)⟩, (offC_ok P).1 b, (list_ok.1 c).1⟩,
   fun ⟨a, b, c⟩ => ⟨⟨list_ok.2 ⟨a.1, fun _ m => (bodyC_ok P).2 (a.2 _ m)⟩, (offC_ok P).2 b, list_ok.2 ⟨c, fun _ _ => trivial⟩⟩, rfl⟩⟩
theorem blkC_ok {l} {ms : List Mint} : (blkC P).ok (l, ms) ↔ (l.length < 2 ^ 16 ∧ ∀ w ∈ l, (packC P).ok w) ∧ ms.length < 2 ^ 32 ∧ ∀ m ∈ ms, m.1 < 2 ^ 256 :=
  ⟨fun ⟨a, b⟩ => ⟨list_ok.1 a, (list_ok.1 b).1, fun m h => le_ok.1 ((list_ok.1 b).2 m h).1⟩,
   fun ⟨a, b, c⟩ => ⟨list_ok.2 a, list_ok.2 ⟨b, fun m h => ⟨le_ok.2 (c m h), w4_ok _, u64_ok _⟩⟩⟩⟩
def wire (p : Pack W4) (ev : Bytes) : WPack := ⟨p.map (·.1), p.map (·.2.1), ev⟩
/-- anchor words come from the state -/
def res (as : List (Nat × W4)) : List (Body W4) → List Nat → Option (Pack W4)
  | b :: t, r :: u => (as.lookup r).bind fun a => (res as t u).map ((b, r, a) :: ·)
  | [], [] => some []
  | _, _ => none
theorem res_wire {as p ev} (h : ∀ y ∈ p, as.lookup y.2.1 = some y.2.2) :
    res as (wire p ev).txs (wire p ev).off = some p := by
  induction p with
  | nil => rfl
  | cons y t ih =>
    have a := h y (.head _); have := ih fun z m => h z (.tail _ m)
    simp only [wire] at this; simp [wire, res, a, this]
theorem wire_res {as t u p ev} (h : res as t u = some p) : wire p ev = ⟨t, u, ev⟩ := by
  fun_induction res as t u generalizing p with
  | case1 b t r u ih =>
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih e; simp_all [wire]
  | case2 => cases h; rfl
  | case3 => cases h

inductive Rej | parse | anchor | size | rule (c : Ck) | proof | header | sorted deriving DecidableEq, Repr
def Rej.form (fits : Bool) : Rej := if fits then .sorted else .size
variable (o : Ops W4) (Hs : Hist) (L : Lim) (Ln : Lane W4)
/-- The whole node: pool state, lane state and bytes. Check is the back end's port: items and evidence. -/
def checkBytes (Check : List W4 → Bytes → Bool) (s : St W4 (Hs.S W4) × Ln.S) (x : Bytes) :
    Except Rej ((St W4 (Hs.S W4) × Ln.S) × Blk W4 × List Mint) :=
  match (blkC P).parse x with
  | none => .error .parse
  | some (ws, ms) => match ws.mapM fun w => (res s.1.ancs w.txs w.off).map (·, w.ev) with
    | none => .error .anchor
    | some l => if L.fits x.length l && Blk.sorted o P (l.map (·.1)) then (match applyL o P Hs Ln s (l.map (·.1)) ms with
      | .error c => .error (.rule c)
      | .ok s' => if l.all fun y => Check (y.1.stmt o P L) y.2 then .ok (s', l.map (·.1), ms) else .error .proof)
      else .error (.form (L.fits x.length l))
def printBlk (l : List (Pack W4 × Bytes)) (ms : List Mint := []) : Bytes := (blkC P).enc (l.map fun y => wire y.1 y.2, ms)
theorem mapM_res {as ws} {l : List (Pack W4 × Bytes)} (h : ws.mapM (fun w : WPack => (res as w.txs w.off).map (·, w.ev)) = some l) :
    ws = l.map fun y => wire y.1 y.2 := by
  induction ws generalizing l with
  | nil => cases h; rfl
  | cons w t ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, b, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p, c, rfl⟩ := Option.map_eq_some_iff.1 a
    cases h; rw [List.map_cons, wire_res c, ← ih b]
/-- accepted bytes are the one encoding of a block that applyL accepts and whose stamps pass -/
theorem checkBytes_sound {Check s x s' b ms} (h : checkBytes P o Hs L Ln Check s x = .ok (s', b, ms)) : ∃ l, x = printBlk P l ms ∧
    b = l.map (·.1) ∧ applyL o P Hs Ln s b ms = .ok s' ∧ (∀ y ∈ l, Check (y.1.stmt o P L) y.2 = true) ∧ L.fits x.length l ∧ b.sorted o P := by
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h
  · next ws _ a _ l c z _ _ d e =>
    cases h; exact ⟨l, by rw [printBlk, ← mapM_res c, (enc_parse _ a).2], rfl, d, by simpa using e, by simpa using z⟩
  · cases h
theorem checkBytes_print {Check ms} {s s' : St W4 (Hs.S W4) × Ln.S} {l : List (Pack W4 × Bytes)} (k : (blkC P).ok (l.map fun y => wire y.1 y.2, ms))
    (a : ∀ p ∈ l, ∀ y ∈ p.1, s.1.ancs.lookup y.2.1 = some y.2.2)
    (h : applyL o P Hs Ln s (l.map (·.1)) ms = .ok s') (c : ∀ y ∈ l, Check (y.1.stmt o P L) y.2 = true)
    (z : L.fits (printBlk P l ms).length l) (r : Blk.sorted o P (l.map (·.1))) :
    checkBytes P o Hs L Ln Check s (printBlk P l ms) = .ok (s', l.map (·.1), ms) := by
  have m : (l.map fun y => wire y.1 y.2).mapM (fun w : WPack => (res s.1.ancs w.txs w.off).map (·, w.ev)) = some l := by
    clear k h c z r
    induction l with
    | nil => rfl
    | cons y t ih => rw [List.map_cons, List.mapM_cons, res_wire (a y (.head _)), ih fun p m => a p (.tail _ m)]; rfl
  rw [printBlk] at z
  simp only [checkBytes, printBlk, parse_enc _ k, m, z, r, Bool.and_self, h, List.all_eq_true.2 c, ite_true]

theorem sorted_one (y : Body W4 × Nat × W4) : Blk.sorted o P [[y]] := by simp [Blk.sorted, Pack.ids, rises]
theorem sort_perm (p : Pack W4) : (p.sort o P).Perm p := List.mergeSort_perm ..

/-! State. -/
def optC (c : Codec α) : Codec (Option α) := ((list 1 c).guard (·.length ≤ 1)).map (·.head?) (·.toList)
  fun l h => match l, (of_decide_eq_true h.2 : l.length ≤ 1) with | [], _ | [_], _ => rfl
def frC : Codec (Fr W4) := list 1 (optC w4)
def winC : Codec (Win W4) := ((list 5 w4).prod ((list 5 w4).prod ((list 5 w4).prod (frC.prod frC)))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun s => (s.s0, s.s1, s.s2, s.shut, s.cur)) fun _ _ => rfl
def stC (c : Codec X) : Codec (St W4 X) := ((le 8).prod (frC.prod (frC.prod ((list 8 ((le 8).prod w4)).prod (c.prod (list 1 w4)))))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩) (fun s => (s.n, s.fr, s.spf, s.ancs, s.hs, s.last)) fun _ _ => rfl
theorem frC_ok {f} : frC.ok f ↔ f.length < 256 := list_ok.trans ⟨(·.1), fun h => ⟨h, fun a _ => by
  cases a <;> exact ⟨⟨list_ok.2 ⟨by simp, fun _ _ => w4_ok _⟩, rfl⟩, rfl⟩⟩⟩
def grp : Nat → Bytes → List W4
  | 0, _ => [] | k + 1, s => .ofNat (ofLE (s.take 32)) :: grp k (s.drop 32)
/-- a byte string as words: its length, then 32 bytes a word -/
def toWords (s : Bytes) : List W4 := .ofNat s.length :: grp ((s.length + 31) / 32) s
theorem grp_inj {k s t} (l : s.length = t.length) (m : s.length ≤ 32 * k) (h : grp k s = grp k t) : s = t := by
  induction k generalizing s t with
  | zero => rw [List.eq_nil_of_length_eq_zero (l := s) (by omega), List.eq_nil_of_length_eq_zero (l := t) (by omega)]
  | succ k ih =>
    have b : ∀ s : Bytes, ofLE (s.take 32) < 2 ^ 256 := fun s => Nat.lt_of_lt_of_le (ofLE_lt _)
      (Nat.pow_le_pow_right (n := 256) (j := 32) (by decide) (by simp; omega))
    have e := congrArg W4.toNat (List.cons.inj h).1
    rw [W4.toNat_ofNat (b s), W4.toNat_ofNat (b t)] at e
    rw [← s.take_append_drop 32, ← t.take_append_drop 32, ih (by simp [l]) (by simp; omega) (List.cons.inj h).2,
      ← toLE_ofLE (s.take 32), e, show (s.take 32).length = (t.take 32).length by simp [l], toLE_ofLE]
theorem toWords_inj {s t} (a : s.length < 2 ^ 256) (b : t.length < 2 ^ 256) (h : toWords s = toWords t) : s = t := by
  have e := congrArg W4.toNat (List.cons.inj h).1
  rw [W4.toNat_ofNat a, W4.toNat_ofNat b] at e
  exact grp_inj e (k := (s.length + 31) / 32) (by omega) (by have := (List.cons.inj h).2; rwa [← e] at this)
abbrev DomainTagNumber.st := 62
/-- digest of a stamp: count, anchors, evidence -/
def stampW (y : Pack W4 × Bytes) : W4 := o.H DomainTagNumber.sd (o.num y.1.length :: toWords ((offC P y.1.length).enc (y.1.map (·.2.1)) ++ y.2))
/-- mined bodies take sd = 0 -/
def wtxids (l : List (Pack W4 × Bytes)) : List W4 := l.flatMap (·.1.map (wtxid o P ·.1 .z))
def blkRest (l : List (Pack W4 × Bytes)) (ms : List Mint) : List W4 := l.map (stampW P o) ++ ms.map (mintCm o)
/-- what the header commits: the new anchor and the block's tree (wtxids, stamps, mints); no state hash -/
def header (s' : St W4 X) (l : List (Pack W4 × Bytes)) (ms : List Mint) : W4 × W4 :=
  ((s'.ancs.head?.map (·.2)).getD .z, blkRoot o (wtxids P o l) (blkRest P o l ms) ((Blk.leaves (l.map (·.1))).length + ms.length))
def evs (x : Bytes) : List Bytes := (((blkC P).parse x).map (·.1.map (·.ev))).getD []
/-- The node with the header's two words. -/
def checkBlock (Check : List W4 → Bytes → Bool) (s : St W4 (Hs.S W4) × Ln.S) (hd : W4 × W4) (x : Bytes) :
    Except Rej ((St W4 (Hs.S W4) × Ln.S) × Blk W4 × List Mint) := (checkBytes P o Hs L Ln Check s x).bind fun r =>
  if header P o r.1.1 (r.2.1.zip (evs P x)) r.2.2 = hd then .ok r else .error .header
theorem checkBlock_ok {Check s hd x r} : checkBlock P o Hs L Ln Check s hd x = .ok r ↔
    checkBytes P o Hs L Ln Check s x = .ok r ∧ header P o r.1.1 (r.2.1.zip (evs P x)) r.2.2 = hd := by
  unfold checkBlock; cases checkBytes P o Hs L Ln Check s x <;> simp [Except.bind]
  constructor
  · intro h; split at h <;> cases h; exact ⟨rfl, ‹_›⟩
  · rintro ⟨rfl, h⟩; simp [h]
def stHash (c : Codec X) (s : St W4 X) : W4 := o.H DomainTagNumber.st (toWords ((stC c).enc s))
theorem winC_ok {s} : winC.ok s ↔ s.s0.length < 2 ^ 40 ∧ s.s1.length < 2 ^ 40 ∧ s.s2.length < 2 ^ 40 ∧ s.shut.length < 256 ∧ s.cur.length < 256 :=
  ⟨fun ⟨⟨a, b, c, d, e⟩, _⟩ => ⟨(list_ok.1 a).1, (list_ok.1 b).1, (list_ok.1 c).1, frC_ok.1 d, frC_ok.1 e⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨⟨list_ok.2 ⟨a, fun _ _ => w4_ok _⟩, list_ok.2 ⟨b, fun _ _ => w4_ok _⟩, list_ok.2 ⟨c, fun _ _ => w4_ok _⟩,
     frC_ok.2 d, frC_ok.2 e⟩, rfl⟩⟩
theorem stC_ok {c : Codec X} {s} : (stC c).ok s ↔ s.n < 2 ^ 64 ∧ s.fr.length < 256 ∧ s.spf.length < 256 ∧
    (s.ancs.length < 2 ^ 64 ∧ ∀ y ∈ s.ancs, y.1 < 2 ^ 64) ∧ c.ok s.hs ∧ s.last.length < 256 :=
  ⟨fun ⟨⟨a, b, d, e, f⟩, _⟩ => ⟨le_ok.1 a, frC_ok.1 b, frC_ok.1 d, ⟨(list_ok.1 e).1, fun y m => le_ok.1 ((list_ok.1 e).2 y m).1⟩, f.1, (list_ok.1 f.2).1⟩,
   fun ⟨a, b, d, e, f⟩ => ⟨⟨le_ok.2 a, frC_ok.2 b, frC_ok.2 d, list_ok.2 ⟨e.1, fun y m => ⟨le_ok.2 (e.2 y m), w4_ok _⟩⟩, f.1, list_ok.2 ⟨f.2, fun _ _ => w4_ok _⟩⟩, rfl⟩⟩
/-- the input of stHash fixes the object -/
theorem wordsB_inj (c : Codec α) {a b} (ha : c.ok a) (hb : c.ok b) (la : (c.enc a).length < 2 ^ 256) (lb : (c.enc b).length < 2 ^ 256)
    (h : toWords (c.enc a) = toWords (c.enc b)) : a = b :=
  (c.enc_inj (r := []) (s := []) ha hb (by rw [toWords_inj la lb h])).1
/-- chain id: digest of the fixed dials (not branch, C, maxN, L, lag, capacities) -/
def Par.chid (net : U) : W4 := ByteBridge.hash (tagBlock net .z 2 0 ++
  [⟨P.pid, .ofNat P.lgE, .ofNat P.dI, .ofNat P.dH⟩, ⟨P.MAX, 0, 0, 0⟩])
/-- the BYTES that are hashed fix net, chain id, mode, role and words -/
theorem input_inj {n n' p p' m m' t t' xs ys} (a : t < 2 ^ 64) (b : t' < 2 ^ 64)
    (h : (tagBlock n p m t ++ xs).flatMap w4.enc = (tagBlock n' p' m' t' ++ ys).flatMap w4.enc) :
    n = n' ∧ p = p' ∧ m = m' ∧ t = t' ∧ xs = ys := by
  have inj : ∀ u v : List W4, u.flatMap w4.enc = v.flatMap w4.enc → u = v := by
    intro u; induction u with
    | nil => intro v h; cases v; rfl; cases h
    | cons x u ih => intro v h; cases v with
      | nil => cases h
      | cons y v => have := w4.enc_inj (w4_ok x) (w4_ok y) h; rw [this.1, ih _ this.2]
  exact tag_inj a b (inj _ _ h)
theorem size_body (b : Body W4) : ((bodyC P).enc b).length =
    32 * b.As.length + 64 * b.pairs.length + 48 + 12 + 32 * b.memo.length + 4 * (b.till != 0).toNat +
    32 * (decide (b.coin ≠ 0)).toNat + 32 * (b.lane != .z).toNat := by
  have w : ∀ x, (w4.enc x).length = 32 := fun x => by simp [w4, u64, Codec.map, Codec.prod, Codec.dep, size_le]
  have r : ∀ l : List W4, (l.flatMap w4.enc).length = 32 * l.length := fun l => by
    induction l <;> simp_all [List.flatMap_cons]; omega
  have q : ∀ l : List (W4 × W4), (l.flatMap fun p => w4.enc p.1 ++ w4.enc p.2).length = 64 * l.length := fun l => by
    induction l <;> simp_all [List.flatMap_cons]; omega
  simp only [bodyC, hdC, uk, flags, u64, list, Codec.map, Codec.prod, Codec.dep, Codec.guard, rep, List.length_append, size_le, w, r, q]
  cases b.till != 0 <;> cases decide (b.coin ≠ 0) <;> cases b.lane != .z <;> simp [opt, const, Codec.guard, size_le, w] <;> omega
end LedgerRules.ChainCircuits
