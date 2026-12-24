import Twins.UnfoldingFromBudget
/-! # The four twins: binding by id (hashed, committed), memo by (id, rank, last state). Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
variable {T : Ty}
/-- a committed record: table, pieces of the first root, columns with their paths from the top -/
structure CRec (T : Ty) where
  (W : T.W) (caps : List T.G) (cols : List ((ℕ × List Bool) × T.Col × List (T.G × T.G)))
abbrev Rcd (T : Ty) := T.Rec ⊕ CRec T
abbrev Tag (T : Ty) := T.Id × ℕ × T.G
/-- com: the id binds by its first root; an: number of that step (0 if hashed); rank, last state and that
step's message as a link shows them; the list Λ₀; 'the columns encode the table'; 's′ is true' -/
structure Com (T : Ty) where
  (com : T.Id → Prop) (an : T.Id → ℕ) (tag : T.Pt → ℕ × T.G) (am : T.Pt → T.M)
  (cand : T.Id → T.M → Orc T → List T.W) (code : T.Id → T.M → T.W → List ((ℕ × List Bool) × T.Col) → Prop)
  (sp : T.Id → T.Pt → T.W → Prop)
def Com.key (b : Com T) (l : Link T) : Tag T := (l.id, b.tag l.xi)
namespace Sys
variable (S : Sys T) (b : Com T)
def gw (i : T.Id) : Rcd T → T.Rec | .inl R => R | .inr x => S.Lam i x.W
def down (d : T.PD) (c : T.Col) : List Bool → List (T.G × T.G) → T.G → P T Unit
  | [], _, g => (S.ask (S.ks (.inl d)) (.leaf d c)).bind fun v => (test (S.dg v = g)).bind .ret
  | _ :: _, [], _ => .fail
  | x :: bs, s :: ss, g => (S.ask (S.ks (.inl d)) (.node d bs.length s.1 s.2)).bind fun v =>
      (test (S.dg v = g)).bind fun _ => down d c bs ss (if x then s.2 else s.1)
def col (d : T.PD) (n : ℕ) (m : T.M) (caps : List T.G) (y : (ℕ × List Bool) × T.Col × List (T.G × T.G)) : P T Unit :=
  (S.ask (S.ks (.inl d)) (.root d caps)).bind fun v =>
    (test (S.rt d n m = some (S.dg v) ∧ y.1.2.length = S.ht d n)).bind fun _ =>
      match caps[y.1.1]? with | some g => S.down d y.2.1 y.1.2 y.2.2 g | none => .fail
/-- the record fits -/
def fit (l : Link T) : Rcd T → P T Unit
  | .inl R => (S.ask none (.rcd l.id R)).bind fun v => (test (S.dg v = l.lam ∧ l.v0 = S.ev R l.xi ∧ ¬ b.com l.id)).bind .ret
  | .inr x => (test (b.com l.id ∧ b.code l.id (b.am l.xi) x.W (x.cols.map fun y => (y.1, y.2.1)) ∧ b.sp l.id l.xi x.W)).bind
      fun _ => each (S.col (S.dom l.id (b.tag l.xi).1) (b.an l.id) (b.am l.xi) x.caps) x.cols
/-- Visits in order. A: tags not yet expanded; the run returns those left. -/
def visitBoth (Rs : Link T → Option (Rcd T)) (A : Finset (Tag T)) : List (Link T) → P T (Finset (Tag T))
  | [] => .ret A
  | l :: ls => match Rs l with
    | none => .fail
    | some x => (S.fit b l x).bind fun _ =>
      if _h : b.key l ∈ A then (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs l.id (S.gw l.id x))).bind
        fun _ => visitBoth Rs (A.erase (b.key l)) (S.links l.id (S.gw l.id x) ++ ls)
      else visitBoth Rs A ls
termination_by ls => (A.card, ls.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _h)
  · exact Prod.Lex.right _ (by simp)
/-- **TV**: Check, then visits; records are named by link; M is the memo of earlier accepting runs. -/
def TVBoth (M : Finset (Tag T)) (u : Node T) (Rs : Log (Link T) (Rcd T)) : P T (Finset (Tag T)) :=
  let A := (Rs.map fun p => b.key p.1).toFinset \ M
  (S.ver S.reg u).bind fun o => (test (S.True' u o.2)).bind fun _ =>
    (S.visitBoth b (get Rs) A [S.link u o.2]).bind fun A' => .ret (M ∪ A \ A')
inductive MemoBoth (B : T.C → Option T.V) : Finset (Tag T) → Prop
  | nil : MemoBoth B ∅
  | run {M u Rs M'} : MemoBoth B M → run B (S.TVBoth b M u Rs) = some M' → MemoBoth B M'
  | union {M M'} : MemoBoth B M → MemoBoth B M' → MemoBoth B (M ∪ M')
def AccBoth (D : L T) (u : Node T) : Prop := ∃ M Rs M', S.MemoBoth b (get D) M ∧ run (get D) (S.TVBoth b M u Rs) = some M'
/-- the candidates of a step that is an anchor -/
def cands (f : Look T) : Ent T → List (T.Id × T.Rec)
  | .step (.inl d) n p m => match chn f (.inl d) (fun _ _ _ => ()) n p with
    | some t => let i := (S.st ((t.map (·.1)).getLastD m)).1.id
      if b.com i ∧ n = b.an i then (b.cand i m (S.sideP f d n p m).2).map fun W => (i, S.Lam i W) else []
    | none => []
  | _ => []
/-- for each candidate of the new cell z, the first pair whose cell is outside D -/
def fresh (D : L T) (z : T.C) : List (T.C × T.Tst) := (((S.parse z).map (S.cands b (S.find D))).getD []).filterMap
  fun x => (S.pairs x.1 x.2).find? fun q => get D q.1 = none
def regd : L T → List (T.C × T.Tst)
  | [] => []
  | p :: D => S.fresh b D p.1 ++ regd D
/-- for step anchors: the cell of such a pair is called, and the pair is true -/
def AnchorPair (D : L T) (c : T.C) (v : T.V) : Prop := ∃ q ∈ S.fresh b D c ++ S.regd b D, q.1 = c ∧ S.ok q.2 v
def EvBoth (D : L T) (c : T.C) (v : T.V) : Prop := S.Ev D c v ∨ S.AnchorPair b D c v
/-- the oracle proof accepts the transcript t at s, with true claims and no bad coin -/
def Pass (s : Stm T) (lam : T.G) (t : Tr T (AP T)) (v0 : T.F) (h : T.H) : Prop :=
  t.length = S.len s.id + 1 ∧ t.getLast?.map (fun r => S.st r.1) = some (s, lam) ∧
  S.dec s.id (clear t) ((S.qs s.id (clear t)).map fun q => ((nth t q.1).map (·.2.1.2 q.2)).getD S.col0) v0 h ∧
  (∀ c ∈ S.claims s.id (clear t) h, S.tru c) ∧ NoBad (S.bad (S.dom s.id s.rk)) t
/-- the base premises; soundness for hashed ids and for committed ids; what links show -/
structure SoundBoth : Prop extends S.Base where
  norec : ∀ i R, ∀ q ∈ S.pairs i R, S.enc none (.rcd i R) ≠ some q.1
  an : ∀ i, b.an i ≤ S.len i ∧ (¬ b.com i → b.an i = 0)
  HHashed : ∀ s lam R t v0 h, ¬ b.com s.id → S.Pass s lam t v0 h → t.getLast?.bind (·.2.1.1) = some R →
    v0 = S.ev R (S.xi s.id (clear t)) → S.valid s (S.Ext t) ∧ S.Lam s.id (S.Ext t) = R
  HCommitted : ∀ s lam t v0 h, b.com s.id → S.Pass s lam t v0 h → ∀ r ∈ nth t (b.an s.id), S.valid s (S.Ext t) ∧
    (∃ W ∈ b.cand s.id r.1 r.2.1.2, S.Lam s.id W = S.Lam s.id (S.Ext t)) ∧
    ∀ W ∈ b.cand s.id r.1 r.2.1.2, b.sp s.id (S.xi s.id (clear t)) W → S.Lam s.id W = S.Lam s.id (S.Ext t)
  code : ∀ i m W l U, b.code i m W l → (∀ y ∈ l, U y.1 = y.2) → W ∈ b.cand i m U
  tag : ∀ i (t : Ct T), ∀ x ∈ t.head?, ∀ y ∈ t.getLast?, b.tag (S.xi i t) = ((S.st y.1).1.rk, S.dg x.2)
  am : ∀ i (t : Ct T), b.com i → ∀ x ∈ nth t (b.an i), b.am (S.xi i t) = x.1
/-- z is the logged cell of step j of the proof of u -/
def At (D : L T) (u : Node T) (j : ℕ) (z : T.C) : Prop := ∃ m ms, m :: ms <:+ u.ms ∧ ms.length = j ∧ (get D z).isSome ∧
  ∃ o ∈ run (get D) (S.chain (S.ks (.inl (S.dom u.id u.rk))) (.inl (S.dom u.id u.rk)) ms),
    S.cell (.step (.inl (S.dom u.id u.rk)) j o.1 m) = some z
/-- what the theorem says of one node; z is its step 1 (hashed) or the step with its first root -/
structure FineBoth (D : L T) (u : Node T) (W : T.W) (z : T.C) : Prop where
  tab : S.tab D u = some W
  anc : S.At D u (b.an u.id) z
  acc : ∃ o ∈ run (get D) (S.ver S.reg u), S.True' u o.2
  valid : ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc), S.valid ⟨u.id, u.rk, x⟩ W ∧
    ∃ out, S.Holds (get (older D z)) ⟨u.id, u.rk, x⟩ (S.Lam u.id W) (S.frame u.id W) out
  gates : ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ v ∈ get (older D z) q.1, S.ok q.2 v ∧ ¬ S.trap q.1 v
  words : (S.frame u.id W).root = u.root ∧
    (S.leaf u.id = false → (S.frame u.id W).key = S.reg ∧ (S.frame u.id W).acc = u.acc)
  app : run (get (older D z)) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root
inductive UnfBoth (D : L T) : Node T → Prop
  | mk {u W z} : S.FineBoth b D u W z → (∀ c ∈ (S.frame u.id W).kids, UnfBoth D c) → UnfBoth D u
/-- No verifier of lists: X is any set of objects, loops allowed, whose tables have true, logged pairs
(hashed ids: and a logged record with true v0) and children in X. -/
def Shown (D : L T) (X : Node T → Prop) : Prop := ∀ u, X u → ∀ o ∈ run (get D) (S.ver S.reg u), ∀ W ∈ S.tab D u,
  (¬ b.com u.id → S.Hashed (get D) u.id (S.Lam u.id W) u.lam ∧ u.v0 = S.ev (S.Lam u.id W) (S.xi u.id o.2)) ∧
  S.Opened (get D) u.id (S.Lam u.id W) ∧ ∀ c ∈ (S.frame u.id W).kids, X c
/-- Check accepts u on logged calls, and the log shows the calls of all tables below -/
def AccC (D : L T) (u : Node T) : Prop := (∃ o, S.Semi D u o) ∧ ∃ X, S.Shown b D X ∧ X u
/-- The conclusion of the unfolding theorem. Nodes are entries of last steps. -/
def AlwaysBoth (acc : L T → Node T → Prop) (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E →
  (∀ u, acc D u → S.UnfBoth b D u ∧ ∀ a, Relation.ReflTransGen (S.Child D) u a → (∃! z, S.At D a (S.len a.id) z) ∧
    (∀ c y z, S.Child D a c → S.At D c (S.len c.id) y → S.At D a (S.len a.id) z → (get (older D z) y).isSome) ∧
    (∀ a' o z, run (get D) (S.ver S.reg a') = some o → S.At D a (S.len a.id) z → S.At D a' (S.len a'.id) z →
      S.tab D a' = S.tab D a) ∧
    ∀ D', D <:+ D' → D' <:+ E → S.tab D' a = S.tab D a) ∧
  ∀ Z : Finset T.C, (∀ z ∈ Z, ∃ a, S.At D a (S.len a.id) z) → Z.card ≤ S.size D
end Sys
/-- all parties, with one validator that keeps its memo -/
inductive WorldMemo (T : Ty)
  | stop | call (c : T.C) (k : T.V → WorldMemo T) | check (u : Node T) (Rs : Log (Link T) (Rcd T)) (k : Bool → WorldMemo T)
def WorldMemo.prog (S : Sys T) (b : Com T) : WorldMemo T → Finset (Tag T) → Prog T.C T.V Unit
  | .stop, _ => .ret ()
  | .call c k, M => .call c fun v => (k v).prog S b M
  | .check u Rs k, M => (S.TVBoth b M u Rs).try.bind fun r => (k r.isSome).prog S b (r.getD M)
def WorldMemo.Bound : WorldMemo T → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .call _ k, q, n => 0 < q ∧ ∀ v, (k v).Bound (q - 1) n
  | .check _ _ k, q, n => 0 < n ∧ ∀ x, (k x).Bound q (n - 1)
end LazyTwins
