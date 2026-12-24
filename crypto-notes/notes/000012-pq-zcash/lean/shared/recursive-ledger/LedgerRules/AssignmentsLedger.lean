import LedgerRules.EndStatementsRows
import LedgerRules.SafeBytes
import LedgerRules.LiftingBackEnds
import LedgerRules.QuorumAuthority
/-! ASSIGNMENTS => LEDGER, no oracle. The whole node (pool, mints, lane); units decoded from assignments give Wits. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam TowerProofs.SliceQuantum List
variable {I : Inst} {P : Par} {Hs : Hist} {Au : Auth} {G : Stm} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)} {two : Bool}
/-- the policy rows of a unit -/
def rowsU : Un W4 → Rows W4 | .inl e => e.i.auth | .inr (_, .s u) => u.auth | _ => []
variable (I P Au G) in
/-- the rows rs meet the policy of x = (au, msg), and the signatures that they name are in sg and pass G -/
def Sig1 (rs : Rows W4) (sg : List (Nat → K)) (x : W4 × W4) : Prop := rs.map Row.shape = Au.shape ∧ P.ok (Au.met (val I.o) x.1 x.2 rs) = true ∧ Signed G sg (Au.ports (val I.o) x.1 x.2 rs)
variable (I P Hs Au G two) in
/-- e has item y and true facts, on its own rows and the signatures sg -/
def UOk (y : W4) (e : Un W4) (sg : List (Nat → K)) : Prop := e.Ok I.o P Hs (Sig1 I P Au G (rowsU e) sg) Au two y
theorem UOk.ok {y e sg S} (h : UOk I P Hs Au G two y e sg) (k : ∀ x, Sig1 I P Au G (rowsU e) sg x → S x) : e.Ok I.o P Hs S Au two y := by
  have m : ∀ {z}, True1 I.o P Hs Au _ z → True1 I.o P Hs Au S z := fun t => ⟨t.1, fun _ _ a b => k _ (t.2 _ _ a b)⟩
  cases e; exacts [⟨h.1, h.2.1, fun _ z => m (h.2.2 _ z)⟩, ⟨h.1, h.2.1, m h.2.2.1, h.2.2.2⟩]
theorem true_s (on : P.off .sSig = false) {sg x u l} (b : R I.o P Hs Au (.s x) (.s u) = some l) (c : Signed G sg l) : True1 I.o P Hs Au (Sig1 I P Au G u.auth sg) (.s x, .s u) := by
  refine ⟨Option.isSome_of_eq_some b, ?_⟩
  rintro _ _ ⟨⟩ ⟨⟩
  rw [R_s, on] at b; split at b; swap; cases b
  rename_i k; simp only [SIn.shape, S, ok_app, Bool.and_eq_true, beq_iff_eq] at k; cases b
  exact ⟨k.1.2, k.2.2, c⟩
/-- t of n: for each policy with calls in D that opens au, max(1, t) distinct places hold keys with a signature in sg -/
theorem Sig1.quorum (hP : P.Ok) {r d D rs sg x} (rl : r < 2 ^ 64) (c : NC I.o.H (zero I.o) D) (a : rowsQ I.o d 1 rs ⊆ D)
    (h : Sig1 I P (quorum r d) G rs sg x) : SgQ I.o d 1 (Signed G sg [·]) D x := fun q b e => by
  obtain _ | ⟨hd, l⟩ := rs; cases h.1
  simp only [rowsQ, polQ, cons_subset, append_subset] at a b
  refine (quorum_sound (msg := x.2) I.num c rl h.1 ?_ b.1 b.2.1 (fun _ m => b.2.2 (mem_map_of_mem m)) a.1 a.2).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun i m => (z.2.2.2 i m).imp fun _ y => ⟨y.1, forall_mem_singleton.2 (h.2.2 _ y.2)⟩⟩
  simpa only [allOk, Par.ok, hP.on, Bool.false_or, all_eq_true, e] using h.2.1
variable (I P two ch) in
/-- the items of all stamps: one a cell, or one a fact (two lanes) -/
def items : List W4 := ch.flatMap (·.1.flatMap (·.stmt I.o P { two }))
variable (I P Hs Ln two ch s) in
/-- the chain passes the native rules, and every item has evidence e -/
def Led (e : Leaf.Dg → Prop) : Prop := NodeO I.o P Hs (fun _ => (P, Hs)) Ln ch s ∧ ∀ y ∈ items I P ch two, e (encW y)
variable (I P Hs Ln ch s) in
/-- two lanes with lifts: the V item may stand at a lower anchor, reached by lift rows with calls in B -/
def LedT (B : List (Call W4)) (e : Bool → Leaf.Dg → Prop) : Prop := NodeO I.o P Hs (fun _ => (P, Hs)) Ln ch s ∧
  ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, Lifted I.o P B (fun z => e true (encW z.1) ∧ e false (encW z.2)) y.1 y.2.2 k
theorem Led.mono {a b} (i : ∀ y, a y → b y) (h : Led I P Hs Ln ch s two a) : Led I P Hs Ln ch s two b := ⟨h.1, fun _ x => i _ (h.2 _ x)⟩
theorem LedT.mono {B a b} (i : ∀ j y, a j y → b j y) (h : LedT I P Hs Ln ch s B a) : LedT I P Hs Ln ch s B b :=
  ⟨h.1, fun _ x _ y _ z => have ⟨_, _, c, d, e, f⟩ := h.2 _ x _ y _ z; ⟨_, _, c, d, e, i _ _ f.1, i _ _ f.2⟩⟩
variable (hP : P.Ok) (N : Slot I.o P Hs)
include hP N in
/-- the node on bytes; Knows = what a stamp that passes Check means -/
theorem led_bytes {M : Lim} {Check xs} {e : Leaf.Dg → Prop} (a : AcceptedO I.o P Hs (fun _ => (P, Hs)) (fun _ => M) Ln Check xs ch s)
    (k : Knows I.o (fun _ => P) (fun _ => M) Check xs ch fun _ y => e (encW y)) : Led I P Hs Ln ch s M.two e :=
  have h := AcceptedO.node (F := .const box N hP) a k
  ⟨h.1, by simp only [items, forall_mem_flatMap]; exact fun l m => have ⟨u, r, z⟩ := append_of_mem m; h.2 l r ⟨u, z.symm⟩⟩
variable {U : Type} (un : U → Un W4) (sg : U → List (Nat → K)) (aC : Rows W4 → List (Call W4)) (Sg : List U → List (Call W4) → W4 × W4 → Prop)
variable (Au G two ch) in
/-- The units Ws are true and witness the chain, with Sg for each (au, msg); or the finder returns a collision or a preimage of 0, among the history's calls
    or among all others. B = any further calls (they may carry the lane's duty Fresh); aC = calls of the policy rows. -/
def Wits (B0 : List (Call W4)) (Ws : List U) : Prop := (∀ w ∈ Ws, ∃ y, UOk I P Hs Au G two y (un w) (sg w)) ∧ ∀ B, B0 ⊆ B → (NC I.o.H (zero I.o) B → Fresh ch) →
  let C2 := N.fileC (viewsM I.o P (ch.map (mb I.o))); let f2 := fun w => (un w).slotC N.sc; let f := fun w => (un w).calls N.sc.core ++ aC (rowsU (un w))
  let C := clear (o := I.o) (P := P) (Hs := Hs) (fun _ => (P, Hs)) (fun _ _ => []) ch ++ stmtC (o := I.o) (fun _ => P) (fun _ => { two }) ch ++ B
  OrBad I.o.H (zero I.o) C2 Ws f2 (OrBad I.o.H (zero I.o) C Ws f (WitClean (.const Au N hP) (Sg Ws (C ++ Ws.flatMap f)) ch (C ++ Ws.flatMap f) (C2 ++ Ws.flatMap f2)))
variable (I P Au G) in
/-- Sg follows from the rows and signatures of a unit when nothing collides -/
def Gives : Prop := ∀ Ws D, NC I.o.H (zero I.o) D → ∀ w ∈ Ws, ∀ rs, aC rs ⊆ D → ∀ x, Sig1 I P Au G rs (sg w) x → Sg Ws D x
variable {un sg aC Sg} (hs : Gives I P Au G sg aC Sg) {W : List U} {E : U → Leaf.Dg → Prop}
include hs
theorem wits {B0} (h : NodeO I.o P Hs (fun _ => (P, Hs)) Ln ch s) (ok : ∀ w ∈ W, ∀ y, E w (encW y) → UOk I P Hs Au G two y (un w) (sg w))
    (cv : ∀ (M : Slot I.o P Hs) D S (X : List U), Cx I.o P D → B0 ⊆ D → (∀ w ∈ X, (un w).calls M.sc ⊆ D ∧ ∃ y, (un w).Ok I.o P Hs S Au two y) →
      (∀ y, (∃ w ∈ W, E w (encW y)) → ∃ w ∈ X, (un w).Ok I.o P Hs S Au two y) → ∀ l ∈ ch, (if two then factsC I.o P [l.1] else itemsC I.o P [l.1]) ⊆ D →
      ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts I.o P y.2.2, ∃ w, True1 I.o P Hs Au S (f, w) ∧ witC M.sc (f, w) ⊆ D) : ∃ Ws ⊆ W, Wits Au G ch two hP N un sg aC Sg B0 Ws := by
  classical
  have g : ∀ w, w ∈ W.filter (fun w => ∃ y, E w (encW y)) ↔ w ∈ W ∧ ∃ y, E w (encW y) := fun _ => by simp
  generalize W.filter _ = X at g
  refine ⟨X, fun w m => ((g w).1 m).1, fun w m => ((g w).1 m).2.imp (ok w ((g w).1 m).1), fun B b fr => ?_⟩
  intro C2 f2 f C
  refine orBad fun n => orBad fun nc => ⟨n, witO (F := .const Au (N.split _ n) hP) ⟨nc, I.num, hP⟩ h (fr (nc.mono fun _ a => mem_append_left _ (mem_append_right _ a)))
    (clear_sub (fun _ a => mem_append_left _ (mem_append_left _ (mem_append_left _ a))) fun _ _ _ a => ?_) fun l r e => ?_⟩
  · exact nomatch (file_split (N := N) (nc2 := n) (subset_append_left ..)).subst (motive := (_ ∈ ·)) a
  have u : ∀ w ∈ X, f w ⊆ C ++ X.flatMap f := fun w m _ a => mem_append_right _ (mem_flatMap.2 ⟨w, m, a⟩)
  have k : ∀ w ∈ X, ∀ y, E w (encW y) → (un w).Ok I.o P Hs (Sg X (C ++ X.flatMap f)) Au two y :=
    fun w m y a => (ok w ((g w).1 m).1 y a).ok (hs _ _ nc w m _ (append_subset.1 (u w m)).2)
  refine cv (N.split _ n) _ _ X ⟨nc, I.num, hP⟩ (fun _ a => mem_append_left _ (mem_append_right _ (b a))) (fun w m => ⟨?_, ((g w).1 m).2.imp (k w m)⟩)
    (fun y ⟨w, m, a⟩ => have m := (g w).2 ⟨m, y, a⟩; ⟨w, m, k w m y a⟩) l (e.subset (.head _))
    fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ (stmtC_sub e (mem_append_left _ a))))
  rw [Un.split fun _ q => mem_append_right _ (mem_flatMap.2 ⟨w, m, q⟩)]; exact (append_subset.1 (u w m)).1
/-- If every item of the chain has an assignment in W that decodes to a true unit, then some of these units witness the chain, or the finder returns a collision or a preimage of 0 (Wits). -/
theorem floor (ok : ∀ w ∈ W, ∀ y, E w (encW y) → UOk I P Hs Au G two y (un w) (sg w)) (h : Led I P Hs Ln ch s two fun y => ∃ w ∈ W, E w y) :
    ∃ Ws ⊆ W, Wits Au G ch two hP N un sg aC Sg [] Ws :=
  wits hP N hs h.1 ok fun _ _ _ _ c _ a b l m d => un_cover (L := { two }) c d fun q u y v =>
    have ⟨w, x, z⟩ := b y (h.2 y (mem_flatMap.2 ⟨l, m, mem_flatMap.2 ⟨q, u, v⟩⟩)); ⟨_, z, (a w x).1⟩
/-- The same when a V item may stand at a lower anchor, reached by lifts. -/
theorem floorT {rd : U → Fact W4 × Wit W4} {B} (ok : ∀ w ∈ W, ∀ y, E w (encW y) → UOk I P Hs Au G true y (.inr (rd w)) (sg w)) (h : LedT I P Hs Ln ch s B fun _ y => ∃ w ∈ W, E w y) :
    ∃ Ws ⊆ W, Wits Au G ch true hP N (.inr ∘ rd) sg aC Sg B Ws :=
  wits hP N hs h.1 ok fun _ _ _ X c sb a b l m d y u f v =>
    have i : ∀ y, (∃ w ∈ W, E w (encW y)) → y ∈ (X.map rd).map (·.1.item I.o) := fun y z => have ⟨_, x, z⟩ := b y z; mem_map.2 ⟨_, mem_map_of_mem x, z.2.1⟩
    lift_tab (X := X.map rd) c (forall_mem_map.2 fun w x => have ⟨p, _, z⟩ := a w x; ⟨z.2.2.1, z.2.2.2, p⟩)
      (fun k z => have ⟨_, _, x1, x2, x3, x4⟩ := h.2 l m y u k z; ⟨_, _, x1, List.Subset.trans x2 sb, sb x3, i _ x4.1, i _ x4.2⟩) v
      fun _ q => have ⟨p, mp, mq⟩ := mem_flatten.1 u; d (mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mem_flatMap.2 ⟨y, mq, v⟩, q⟩⟩⟩)
omit hs
theorem pick {α β} {Q : α → β → Prop} : ∀ l : List α, (∀ x ∈ l, ∃ y, Q x y) → ∃ m : List β, m.length ≤ l.length ∧ (∀ y ∈ m, ∃ x, Q x y) ∧ ∀ x ∈ l, ∃ y ∈ m, Q x y
  | [], _ => ⟨[], le_rfl, nofun, nofun⟩
  | x :: l, k => have ⟨y, q⟩ := k x (.head _); have ⟨m, a, b, c⟩ := pick l fun z u => k z (.tail _ u)
    ⟨y :: m, Nat.succ_le_succ a, forall_mem_cons.2 ⟨⟨x, q⟩, b⟩, forall_mem_cons.2 ⟨⟨y, .head _, q⟩, fun z u => (c z u).imp fun _ e => ⟨.tail _ e.1, e.2⟩⟩⟩
/-- one decoded unit an item -/
theorem Led.list {D : U → Prop} (h : Led I P Hs Ln ch s two fun y => ∃ w, D w ∧ E w y) : ∃ W : List U, W.length ≤ (items I P ch two).length ∧ (∀ w ∈ W, D w) ∧ Led I P Hs Ln ch s two fun y => ∃ w ∈ W, E w y :=
  (pick _ h.2).imp fun _ z => ⟨z.1, fun w m => have ⟨_, t⟩ := z.2.1 w m; t.1, h.1, fun y m => (z.2.2 y m).imp fun _ t => ⟨t.1, t.2.2⟩⟩
#print axioms led_bytes
#print axioms floor
#print axioms floorT
#print axioms Sig1.quorum
end CompiledCircuits
