import Twins.LazyOracle
/-! # The twin: entries, names, readings, verifiers, events, hypotheses. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
/-- cells, values, digests, registry keys, ids, proof and fold domains, step messages, columns, roots,
accumulators, records, pad words, pads, field, points, hints (v1, v2), claims, tables, output tests -/
structure Ty where
  (C V G Key Id PD FD M Col Root Acc Rec Y Pad F Pt H Cl W Tst : Type)
variable {T : Ty}

/-- What a class cell holds. Steps are numbered from 0; node d i has height i + 1. -/
inductive Ent (T : Ty)
  | step (d : T.PD ⊕ T.FD) (n : ℕ) (prev : T.G) (m : T.M)
  | root (d : T.PD) (ps : List T.G)
  | node (d : T.PD) (i : ℕ) (l r : T.G)
  | leaf (d : T.PD) (c : T.Col)
  | hdr (id : T.Id) (rk : ℕ) (key : T.Key) (root : T.Root) (acc : T.Acc)
  | rcd (id : T.Id) (R : T.Rec)
  | fc (y : T.Y)
  | fp (π : T.Pad)
inductive Cls (T : Ty)
  | step (d : T.PD ⊕ T.FD) (n : ℕ) | root (d : T.PD) | node (d : T.PD) (i : ℕ) | hdr | rcd | fc | fp | app | free
def Ent.cls : Ent T → Cls T
  | .step d n _ _ => .step d n | .root d _ => .root d | .node d i _ _ => .node d (i + 1)
  | .leaf d _ => .node d 0 | .hdr .. => .hdr | .rcd .. => .rcd | .fc _ => .fc | .fp _ => .fp
/-- the domain whose derived key the entry is hashed under; none: a constant key -/
def Ent.dom : Ent T → Option (T.PD ⊕ T.FD)
  | .step d .. => some d | .root d _ => some (.inl d) | .node d .. => some (.inl d)
  | .leaf d _ => some (.inl d) | _ => none
abbrev Name (T : Ty) := Cls T × T.G
abbrev Look (T : Ty) := Name T → Option (Ent T × T.V)
/-- an oracle: piece of the root, then path bits -/
abbrev Orc (T : Ty) := ℕ × List Bool → T.Col
/-- rounds, newest first: message, what is read under its names, value of the step's cell -/
abbrev Tr (T : Ty) (A : Type) := List (T.M × A × T.V)
abbrev Ct (T : Ty) := List (T.M × T.V)
def clear {A} (t : Tr T A) : Ct T := t.map fun r => (r.1, r.2.2)
/-- the round with n older rounds -/
def nth {α} : List α → ℕ → Option α
  | [], _ => none
  | a :: l, n => if l.length = n then some a else nth l n
/-- public words: a header digest, or the root itself in a leaf format -/
structure Stm (T : Ty) where (id : T.Id) (rk : ℕ) (x : T.G ⊕ T.Root)
/-- an object with its proof (messages, root pieces, openings), record digest and hints -/
structure Node (T : Ty) where
  (id : T.Id) (rk : ℕ) (root : T.Root) (acc : T.Acc) (lam : T.G) (v0 : T.F) (h : T.H)
  (ms : List T.M) (caps : ℕ → List T.G) (ops : ℕ × ℕ × List Bool → T.Col × List T.G)
/-- the words that a table holds for its frame -/
structure Frame (T : Ty) where
  (key : T.Key) (root : T.Root) (acc : T.Acc) (kids : List (Node T)) (ms : List T.M) (y : T.Y) (π : T.Pad)
structure Link (T : Ty) where (id : T.Id) (lam : T.G) (xi : T.Pt) (v0 : T.F)
abbrev AP (T : Ty) := Option T.Rec × Orc T
abbrev Kid (T : Ty) := T.Id × T.Acc × Ct T
abbrev AF (T : Ty) := List (Option (Kid T)) × Option T.Pad

/-- The data of a twin system, after set-up. -/
structure Sys (T : Ty) where
  (dg : T.V → T.G) (zero : T.G) (col0 : T.Col) (reg : T.Key)
  /-- the call that derives a domain's key (none: a constant), and the values under reg -/
  (kdf : T.Key → T.PD ⊕ T.FD → Option T.C) (ks : T.PD ⊕ T.FD → Option T.V)
  /-- the cell of an entry under a key; none: out of format -/
  (enc : Option T.V → Ent T → Option T.C)
  (dom : T.Id → ℕ → T.PD) (fdom : T.Id → ℕ → T.FD) (leaf : T.Id → Bool) (len : T.Id → ℕ)
  /-- windows of messages: statement and record digest; root and its height; children completed by a
  fold step (given the message before); pad digest; the name of the pad; hints -/
  (st : T.M → Stm T × T.G) (rt : T.PD → ℕ → T.M → Option T.G) (ht : T.PD → ℕ → ℕ)
  (kn : T.FD → ℕ → Option T.M → T.M → List (T.Id × ℕ × T.G)) (pd : T.FD → ℕ → T.M → Option T.G)
  (mix : T.M → T.Y → T.G) (fh : T.FD → List T.M → List T.H)
  /-- the oracle proof: queries, decision, point of the record term, claims, bad sets, extractor -/
  (qs : T.Id → Ct T → List (ℕ × ℕ × List Bool)) (dec : T.Id → Ct T → List T.Col → T.F → T.H → Prop)
  (xi : T.Id → Ct T → T.Pt) (ev : T.Rec → T.Pt → T.F) (claims : T.Id → Ct T → T.H → List T.Cl)
  (bad : T.PD → Tr T (AP T) → T.M → AP T → T.V → Prop) (Ext : Tr T (AP T) → T.W)
  /-- the fold -/
  (accCl : T.Id → T.Acc → T.Cl) (tru : T.Cl → Prop)
  (fdec : T.Id → List T.Cl → Option T.Pad → Ct T → T.Acc → Prop)
  (fbad : T.FD → Tr T (AF T) → T.M → AF T → T.V → Prop)
  /-- circuits and records -/
  (valid : Stm T → T.W → Prop) (Lam : T.Id → T.W → T.Rec) (frame : T.Id → T.W → Frame T)
  (pairs : T.Id → T.Rec → List (T.C × T.Tst)) (ok : T.Tst → T.V → Prop) (links : T.Id → T.Rec → List (Link T))
  (allow : T.Id → List T.Id → Prop) (app : T.Id → T.W → List T.Root → Prog T.C T.V T.Root)
  /-- trapdoor calls with value tau; ledger cells; set-up calls for constants in circuits -/
  (trap : T.C → T.V → Prop) (isApp : T.C → Prop) (cst : Log T.C T.V)

namespace Sys
variable (S : Sys T)
abbrev P (T : Ty) := Prog T.C T.V
abbrev L (T : Ty) := Log T.C T.V
/-! ## Classes, names, readings -/
def cell (e : Ent T) : Option T.C := S.enc (e.dom.bind S.ks) e
def parse (c : T.C) : Option (Ent T) := if h : ∃ e, S.cell e = some c then some h.choose else none
def cls (c : T.C) : Cls T := ((S.parse c).map Ent.cls).getD (if S.isApp c then .app else .free)
/-- the number of entries in classes -/
def size (D : L T) : ℕ := D.countP fun p => S.cls p.1 ≠ .free
def find : L T → Look T
  | [], _ => none
  | (c, v) :: D, n => if (S.cls c, S.dg v) = n then (S.parse c).map (·, v) else find D n
def cap (f : Look T) (d : T.PD) (r : T.G) : List T.G :=
  match f (.root d, r) with | some (.root _ ps, _) => ps | _ => []
def pm (f : Look T) (d : T.PD ⊕ T.FD) : ℕ → T.G → Option T.M
  | 0, _ => none
  | n + 1, p => match f (.step d n, p) with | some (.step _ _ _ m, _) => some m | _ => none
def padName (f : Look T) (m : T.M) (g : T.G) : Option T.G :=
  match f (.fc, g) with | some (.fc y, _) => some (S.mix m y) | _ => none
/-- The names of an entry. The pieces of a root count only through a step that names the root. -/
def Arm (f : Look T) : Ent T → Name T → Prop
  | .step d n p m, x => (∃ k, n = k + 1 ∧ x = (.step d k, p)) ∨ match d with
    | .inl d => (n = 0 ∧ (x = (.rcd, (S.st m).2) ∨ ∃ h, (S.st m).1.x = .inl h ∧ x = (.hdr, h))) ∨
        ∃ r ∈ S.rt d n m, x = (.root d, r) ∨ ∃ g ∈ cap f d r, x = (.node d (S.ht d n), g)
    | .inr d => (∃ k ∈ S.kn d n (pm f (.inr d) n p) m, x = (.step (.inl (S.dom k.1 k.2.1)) (S.len k.1), k.2.2)) ∨
        ∃ g ∈ S.pd d n m, x = (.fc, g) ∨ ∃ a ∈ S.padName f m g, x = (.fp, a)
  | .node d i l r, x => x = (.node d i, l) ∨ x = (.node d i, r)
  | _, _ => False
def Armed (D : L T) (x : Name T) : Prop := ∃ p ∈ D, ∃ e ∈ S.parse p.1, S.Arm (S.find D) e x
/-- descend from a digest of height bits.length; a missing leaf is 0 -/
def tree (f : Look T) (d : T.PD) : List Bool → T.G → T.Col
  | [], g => match f (.node d 0, g) with | some (.leaf _ c, _) => c | _ => S.col0
  | b :: bs, g => match f (.node d (bs.length + 1), g) with
    | some (.node _ _ l r, _) => tree f d bs (if b then r else l) | _ => S.col0
/-- the n steps that end in the digest g, each with its side reading -/
def chn {A} (f : Look T) (d : T.PD ⊕ T.FD) (side : ℕ → T.G → T.M → A) : ℕ → T.G → Option (Tr T A)
  | 0, _ => some []
  | n + 1, g => match f (.step d n, g) with
    | some (.step _ _ p m, v) => (chn f d side n p).map ((m, side n p m, v) :: ·) | _ => none
def sideP (f : Look T) (d : T.PD) (n : ℕ) (_ : T.G) (m : T.M) : AP T :=
  (if n = 0 then match f (.rcd, (S.st m).2) with
      | some (.rcd i R, _) => if i = (S.st m).1.id then some R else none | _ => none else none,
   fun x => if x.2.length = S.ht d n then
      (((S.rt d n m).bind fun r => (cap f d r)[x.1]?).map (S.tree f d x.2)).getD S.col0 else S.col0)
def sideH (f : Look T) (n : ℕ) (_ : T.G) (m : T.M) : Option T.Acc :=
  if n = 0 then match (S.st m).1.x with
    | .inl h => (match f (.hdr, h) with | some (.hdr _ _ _ _ a, _) => some a | _ => none) | .inr _ => none
  else none
def kidRd (f : Look T) (k : T.Id × ℕ × T.G) : Option (Kid T) :=
  (chn f (.inl (S.dom k.1 k.2.1)) (S.sideH f) (S.len k.1 + 1) k.2.2).bind fun t =>
    (t.getLast?.bind (·.2.1)).map fun a => (k.1, a, clear t)
def sideF (f : Look T) (d : T.FD) (n : ℕ) (p : T.G) (m : T.M) : AF T :=
  ((S.kn d n (pm f (.inr d) n p) m).map (S.kidRd f), ((S.pd d n m).bind (S.padName f m)).bind fun a =>
    match f (.fp, a) with | some (.fp π, _) => some π | _ => none)
/-- the reading of a step is defined and the coins v are bad -/
def Bad (f : Look T) : Ent T → T.V → Prop
  | .step (.inl d) n p m, v => ∃ t ∈ chn f (.inl d) (S.sideP f d) n p, S.bad d t m (S.sideP f d n p m) v
  | .step (.inr d) n p m, v => ∃ t ∈ chn f (.inr d) (S.sideF f d) n p, S.fbad d t m (S.sideF f d n p m) v
  | _, _ => False
/-! ## Events at the first call of c, on the older log D, with answer v -/
def Clash (D : L T) (c : T.C) (v : T.V) : Prop := (∃ p ∈ D, S.cls c ≠ .free ∧ S.cls p.1 = S.cls c ∧ S.dg p.2 = S.dg v) ∨
  S.Armed D (S.cls c, S.dg v) ∨ (S.cls c = .app ∧ S.dg v = S.zero)
def BadCoin (D : L T) (c : T.C) (v : T.V) : Prop := ∃ e ∈ S.parse c, S.Bad (S.find D) e v
/-- the first listed pair whose cell was uncalled when the record cell z was called -/
def late (D : L T) (z : T.C) : Option (T.C × T.Tst) := match S.parse z with
  | some (.rcd i R) => (S.pairs i R).find? fun q => get (older D z) q.1 = none | _ => none
def LatePair (D : L T) (c : T.C) (v : T.V) : Prop := ∃ p ∈ D, ∃ t, S.late D p.1 = some (c, t) ∧ S.ok t v
def Ev (D : L T) (c : T.C) (v : T.V) : Prop := S.Clash D c v ∨ S.BadCoin D c v ∨ S.LatePair D c v ∨ S.trap c v
/-! ## Verifiers -/
def ask (k : Option T.V) (e : Ent T) : P T T.V := match S.enc k e with | some c => .call c .ret | none => .fail
def key (κ : T.Key) (d : T.PD ⊕ T.FD) : P T (Option T.V) :=
  match S.kdf κ d with | some c => .call c fun v => .ret (some v) | none => .ret none
def stm (κ : T.Key) (i : T.Id) (rk : ℕ) (r : T.Root) (a : T.Acc) : P T (T.G ⊕ T.Root) :=
  if S.leaf i then .ret (.inr r) else (S.ask none (.hdr i rk κ r a)).bind fun v => .ret (.inl (S.dg v))
def chain (k : Option T.V) (d : T.PD ⊕ T.FD) : List T.M → P T (T.G × Ct T)
  | [] => .ret (S.zero, [])
  | m :: ms => (chain k d ms).bind fun o => (S.ask k (.step d ms.length o.1 m)).bind fun v =>
      .ret (S.dg v, (m, v) :: o.2)
def path (k : Option T.V) (d : T.PD) (c : T.Col) : List Bool → List T.G → P T T.V
  | [], _ => S.ask k (.leaf d c)
  | _ :: _, [] => .fail
  | b :: bs, s :: ss => (path k d c bs ss).bind fun v =>
      S.ask k (.node d bs.length (if b then s else S.dg v) (if b then S.dg v else s))
def opn (k : Option T.V) (d : T.PD) (u : Node T) (q : ℕ × ℕ × List Bool) : P T Unit :=
  (S.ask k (.root d (u.caps q.1))).bind fun r => (S.path k d (u.ops q).1 q.2.2 (u.ops q).2).bind fun v =>
    test ((nth u.ms q.1).bind (S.rt d q.1) = some (S.dg r) ∧ (u.caps q.1)[q.2.1]? = some (S.dg v) ∧
      q.2.2.length = S.ht d q.1)
/-- the native verifier up to v0, v1, v2, header included; returns last digest and clear transcript -/
def ver (κ : T.Key) (u : Node T) : P T (T.G × Ct T) :=
  let d := S.dom u.id u.rk
  (S.key κ (.inl d)).bind fun k => (S.stm κ u.id u.rk u.root u.acc).bind fun x =>
  (test (u.ms.length = S.len u.id + 1 ∧ u.ms.getLast?.map S.st = some (⟨u.id, u.rk, x⟩, u.lam))).bind fun _ =>
  (S.chain k (.inl d) u.ms).bind fun o => (each (S.opn k d u) (S.qs u.id o.2)).bind fun _ =>
  (test (S.dec u.id o.2 ((S.qs u.id o.2).map fun q => (u.ops q).1) u.v0 u.h)).bind fun _ => .ret o
def named (d : T.FD) : List T.M → List (T.Id × ℕ × T.G)
  | [] => []
  | m :: ms => named d ms ++ S.kn d ms.length ms.head? m
def pads (d : T.FD) (y : T.Y) (π : T.Pad) : List T.M → P T (Option T.Pad)
  | [] => .ret none
  | m :: ms => match S.pd d ms.length m with
    | none => pads d y π ms
    | some g => (S.ask none (.fc y)).bind fun v => (S.ask none (.fp π)).bind fun w =>
        (test (S.dg v = g ∧ S.dg w = S.mix m y)).bind fun _ => .ret (some π)
/-- for each child in turn its accumulator, then its claims -/
def fcl (ks : List (Kid T)) (hs : List T.H) : List T.Cl :=
  (ks.zip hs).flatMap fun k => S.accCl k.1.1 k.1.2.1 :: S.claims k.1.1 k.1.2.2 k.2
/-- the fold verifier on children ks whose verifiers returned out -/
def fold (i : T.Id) (rk : ℕ) (w : Frame T) (ks : List (Node T)) (out : Node T → T.G × Ct T) : P T Unit :=
  let d := S.fdom i rk
  (S.key w.key (.inr d)).bind fun k => (S.chain k (.inr d) w.ms).bind fun o => (S.pads d w.y w.π w.ms).bind fun π =>
  test (S.named d w.ms = ks.map (fun c => (c.id, c.rk, (out c).1)) ∧ S.fh d w.ms = ks.map (·.h) ∧
    S.fdec i (S.fcl (ks.map fun c => (c.id, c.acc, (out c).2)) (ks.map (·.h))) π o.2 w.acc)
def link (u : Node T) (t : Ct T) : Link T := ⟨u.id, u.lam, S.xi u.id t, u.v0⟩
/-- Test links in order; open each record once (A: the digests not yet opened). -/
def visit (Rs : T.G → Option T.Rec) (A : Finset T.G) : List (Link T) → P T Unit
  | [] => .ret ()
  | l :: ls => match Rs l.lam with
    | none => .fail
    | some R => (S.ask none (.rcd l.id R)).bind fun v => (test (S.dg v = l.lam ∧ l.v0 = S.ev R l.xi)).bind fun _ =>
      if _h : l.lam ∈ A then (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs l.id R)).bind fun _ =>
        visit Rs (A.erase l.lam) (S.links l.id R ++ ls)
      else visit Rs A ls
termination_by ls => (A.card, ls.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _h)
  · exact Prod.Lex.right _ (by simp)
def True' (u : Node T) (t : Ct T) : Prop :=
  (∀ c ∈ S.claims u.id t u.h, S.tru c) ∧ (S.leaf u.id = false → S.tru (S.accCl u.id u.acc))
/-- **The twin verifier** on an object and a finite set of records, indexed by digest. -/
def TV (u : Node T) (Rs : Log T.G T.Rec) : P T Unit :=
  (S.ver S.reg u).bind fun o => (test (S.True' u o.2)).bind fun _ =>
    S.visit (get Rs) (Rs.map (·.1)).toFinset [S.link u o.2]
/-! ## Hypotheses -/
def NoBad {A} (bad : Tr T A → T.M → A → T.V → Prop) : Tr T A → Prop
  | [] => True
  | r :: t => ¬ bad t r.1 r.2.1 r.2.2 ∧ NoBad bad t
def kidsOf : Tr T (AF T) → List (Option (Kid T))
  | [] => []
  | r :: t => kidsOf t ++ r.2.1.1
/-- side readings sit where the format has windows -/
def Fits (d : T.FD) : Tr T (AF T) → Prop
  | [] => True
  | r :: t => r.2.1.1.length = (S.kn d t.length (t.head?.map (·.1)) r.1).length ∧
      (S.pd d t.length r.1 = none → r.2.1.2 = none) ∧ Fits d t
/-- O on the listed cells only -/
def on (O : T.C → T.V) (l : List (T.C × T.Tst)) (c : T.C) : Option T.V :=
  if ∃ q ∈ l, q.1 = c then some (O c) else none
/-- What a table with frame w says when the calls are answered by B. -/
structure Holds (B : T.C → Option T.V) (s : Stm T) (R : T.Rec) (w : Frame T) (out : Node T → T.G × Ct T) : Prop where
  head : run B (S.stm w.key s.id s.rk w.root w.acc) = some s.x
  leaf : S.leaf s.id = true → w.kids = []
  allow : S.allow s.id (w.kids.map (·.id))
  kid : ∀ c ∈ w.kids, c.rk ≤ s.rk ∧ run B (S.ver w.key c) = some (out c)
  links : S.links s.id R = w.kids.map fun c => S.link c (out c).2
  fold : let ks := w.kids.filter fun c => !S.leaf c.id; ks ≠ [] → run B (S.fold s.id s.rk w ks out) = some ()
/-- leaf formats make no matrix claim -/
structure Base : Prop where
  noclaim : ∀ i t h, S.leaf i = true → S.claims i t h = []
  HGates : ∀ (O : T.C → T.V) s W, (∀ p ∈ S.cst, O p.1 = p.2) → S.valid s W →
    (∀ q ∈ S.pairs s.id (S.Lam s.id W), S.ok q.2 (O q.1)) →
    (∃ out, S.Holds (on O (S.pairs s.id (S.Lam s.id W))) s (S.Lam s.id W) (S.frame s.id W) out) ∧
    (run (on O (S.pairs s.id (S.Lam s.id W))) (S.app s.id W ((S.frame s.id W).kids.map (·.root))) =
      some (S.frame s.id W).root ∨ ∃ q ∈ S.pairs s.id (S.Lam s.id W), S.trap q.1 (O q.1))
  HFold : ∀ i rk t (ks : List (Kid T)) a, S.Fits (S.fdom i rk) t → kidsOf t = ks.map some →
       S.fdec i (S.fcl ks (S.fh (S.fdom i rk) (t.map (·.1)))) (t.findSome? (·.2.1.2)) (clear t) a →
       S.tru (S.accCl i a) → NoBad (S.fbad (S.fdom i rk)) t → ∀ c ∈ S.fcl ks (S.fh (S.fdom i rk) (t.map (·.1))), S.tru c
/-- no gate reaches the mode rec -/
structure Sound : Prop extends S.Base where
  norec : ∀ i R, ∀ q ∈ S.pairs i R, S.enc none (.rcd i R) ≠ some q.1
  HProof : ∀ s lam R t v0 h, t.length = S.len s.id + 1 → t.getLast?.map (fun r => (S.st r.1, r.2.1.1)) = some ((s, lam), some R) →
    S.dec s.id (clear t) ((S.qs s.id (clear t)).map fun q => ((nth t q.1).map (·.2.1.2 q.2)).getD S.col0) v0 h →
    v0 = S.ev R (S.xi s.id (clear t)) → (∀ c ∈ S.claims s.id (clear t) h, S.tru c) →
    NoBad (S.bad (S.dom s.id s.rk)) t → S.valid s (S.Ext t) ∧ S.Lam s.id (S.Ext t) = R
/-- cells of distinct entries differ, and the log holds the keys derived from reg and the constants -/
structure Keys (D : L T) : Prop where
  inj : ∀ e e' c, S.cell e = some c → S.cell e' = some c → e = e'
  key : ∀ d, run (get D) (S.key S.reg d) = some (S.ks d)
  cst : S.cst ⊆ D
/-- Q bounds the entries in classes up to the first event that shows -/
def Spent {α} (P : P T α) (D₀ : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D₀ r E → ∀ D, D <:+ E → Free S.Ev D.tail → S.size D ≤ Q
/-! ## The unfolding -/
/-- the table of a node, read from the log alone -/
def tab (D : L T) (u : Node T) : Option T.W := (run (get D) (S.ver S.reg u)).bind fun o =>
  (chn (S.find D) (.inl (S.dom u.id u.rk)) (S.sideP (S.find D) (S.dom u.id u.rk)) (S.len u.id + 1) o.1).map S.Ext
/-- its step-1 cell -/
def one (u : Node T) : Option T.C := u.ms.getLast?.bind fun m => S.cell (.step (.inl (S.dom u.id u.rk)) 0 S.zero m)
/-- u has the table W and step-1 cell z in D, and all that the theorem says of one node -/
structure Fine (D : L T) (u : Node T) (W : T.W) (z : T.C) : Prop where
  tab : S.tab D u = some W
  one : S.one u = some z ∧ (get D z).isSome
  acc : ∃ o ∈ run (get D) (S.ver S.reg u), S.True' u o.2 ∧ u.v0 = S.ev (S.Lam u.id W) (S.xi u.id o.2)
  valid : ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc), S.valid ⟨u.id, u.rk, x⟩ W ∧
    ∃ out, S.Holds (get (older D z)) ⟨u.id, u.rk, x⟩ (S.Lam u.id W) (S.frame u.id W) out
  gates : ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ v ∈ get (older D z) q.1, S.ok q.2 v ∧ ¬ S.trap q.1 v
  words : (S.frame u.id W).root = u.root ∧
    (S.leaf u.id = false → (S.frame u.id W).key = S.reg ∧ (S.frame u.id W).acc = u.acc)
  app : run (get (older D z)) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root
/-- u unfolds: an inductive predicate, so a finite tree -/
inductive Unf (D : L T) : Node T → Prop
  | mk {u W z} : S.Fine D u W z → (∀ c ∈ (S.frame u.id W).kids, Unf D c) → Unf D u
/-- c sits in a slot of the table of u -/
def Child (D : L T) (u c : Node T) : Prop := ∃ W ∈ S.tab D u, c ∈ (S.frame u.id W).kids
/-- the time of step 1 -/
def time (D : L T) (u : Node T) : ℕ := ((S.one u).map fun z => (older D z).length).getD 0
/-- The end of the unfolding theorem for u at the moment D of a run with final log E; s: least number of steps. -/
structure Unfolds (s : ℕ) (E D : L T) (u : Node T) : Prop where
  unf : S.Unf D u
  acyclic : ∀ a, Relation.ReflTransGen (S.Child D) u a → ∀ c, S.Child D a c → S.time D c < S.time D a
  count : ∀ Z : Finset T.C, (∀ z ∈ Z, ∃ a, Relation.ReflTransGen (S.Child D) u a ∧ S.one a = some z) →
    Z.card * s ≤ S.size D
  fixed : ∀ a, Relation.ReflTransGen (S.Child D) u a → ∀ D', D <:+ D' → D' <:+ E → S.tab D' a = S.tab D a
end Sys
/-- All parties: own calls, and runs of the twin verifier. -/
inductive World (T : Ty)
  | stop | call (c : T.C) (k : T.V → World T) | check (u : Node T) (Rs : Log T.G T.Rec) (k : Bool → World T)
def World.prog (S : Sys T) : World T → Prog T.C T.V Unit
  | .stop => .ret ()
  | .call c k => .call c fun v => (k v).prog S
  | .check u Rs k => (S.TV u Rs).try.bind fun r => (k r.isSome).prog S
/-- at most q own calls and n runs -/
def World.Bound : World T → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .call _ k, q, n => 0 < q ∧ ∀ v, (k v).Bound (q - 1) n
  | .check _ _ k, q, n => 0 < n ∧ ∀ b, (k b).Bound q (n - 1)
end LazyTwins
