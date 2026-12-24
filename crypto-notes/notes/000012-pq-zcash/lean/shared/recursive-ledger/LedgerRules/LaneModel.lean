import Batteries.Data.List.Perm
/-! The lane model and its theorems: supply, authority, ids, runs, liveness, port and seam. -/
/-! The open lane, executable. No proof system appears: the pool side of a transaction
is three free integers (up, dn, fee) and a free word ctx.
h is a partial hash: total on bytes, or a finite table (the log of a run). -/
namespace Lane

structure Out (W : Type) where
  kind : Nat      -- 0 open, else a mint of that format
  v : Nat
  d : W
  w : W
  deriving DecidableEq, Repr

structure Par (W E : Type) where
  h : Nat → List W → Option W
  num : Nat → W
  vf : Nat → Nat → W → W → E → Bool -- height (the branch lists algs), alg, key, message, evidence
  isLock : Nat → Bool
  wait : Nat                        -- blocks that an open coinbase output waits
  sub : Nat → Nat                   -- subsidy
  must : Nat → List (Out W)         -- payees that the issuance rules fix
  D : Nat

structure Ent (W : Type) where
  id : W
  v : Nat
  d : W
  w : W
  ht : Nat
  cb : Bool
  deriving DecidableEq, Repr

/-- One policy of an address: th keys under the root kr, from height abs on. -/
structure Leaf (W : Type) where
  th : Nat
  kr : W
  abs : Nat

abbrev Path (W : Type) := List (Bool × W)   -- from the root down
structure Tri (W E : Type) where
  path : Path W
  alg : Nat
  key : W
  ev : E
structure In (W E : Type) where              -- id is effect data, the rest is witness
  id : W
  t : W
  leaf : Leaf W
  path : Path W
  tris : List (Tri W E)
structure Tx (W E : Type) where
  vin : Nat
  ins : List (In W E)
  outs : List (Out W)
  up : Nat        -- vbal = up - dn
  dn : Nat
  fee : Nat       -- unsigned
  exp : Nat
  ctx : W         -- branch, memo digest and the recursive design's m
structure St (W : Type) where
  U : List (Ent W)
  B : Nat         -- the pool counter
  fees : Nat
  seen : List (W × Nat)
  ht : Nat
  mints : List (Out W)
/-- after the genesis block (height 0) -/
abbrev St.empty {W : Type} : St W := ⟨[], 0, 0, [], 1, []⟩

def tO := 1
def tLf := 2
def tLn := 3
def tKy := 4
def tKn := 5
def tOut := 6
def tL := 7
def tX := 8
def tMu := 9
def tId := 10
def tMsg := 11

variable {W E : Type} [DecidableEq W] (P : Par W E)

def climb (tag : Nat) (x : W) : Path W → Option W
  | [] => some x
  | (b, s) :: r => (climb tag x r).bind fun y => P.h tag (if b then [s, y] else [y, s])

def leafWords (l : Leaf W) : List W :=
  [P.num l.th, l.kr, P.num l.abs]

def hOut (o : Out W) : Option W := P.h tOut [P.num o.kind, P.num o.v, o.d, o.w]
def hAll {α : Type} (f : α → Option W) : List α → Option (List W)
  | [] => some []
  | a :: r => (f a).bind fun x => (hAll f r).bind fun xs => some (x :: xs)

/-- The effects that mu names. -/
structure Eff (W : Type) where
  vin : Nat
  ids : List W
  outs : List (Out W)
  up : Nat
  dn : Nat
  exp : Nat
  ctx : W
def Tx.eff (x : Tx W E) : Eff W :=
  ⟨x.vin, x.ins.map (·.id), x.outs, x.up, x.dn, x.exp, x.ctx⟩

/-- What a device needs: the id list only as its digest a. -/
def muOf (vin : Nat) (a : W) (outs : List (Out W)) (up dn exp : Nat) (ctx : W) : Option W :=
  (hAll (hOut P) outs).bind fun os => (P.h tL os).bind fun b =>
  (P.h tX [P.num vin, a, b]).bind fun x =>
  P.h tMu [P.num up, P.num dn, P.num exp, ctx, x]
def hMu (e : Eff W) : Option W :=
  (P.h tL e.ids).bind fun a => muOf P e.vin a e.outs e.up e.dn e.exp e.ctx

def take (id : W) : List (Ent W) → Option (Ent W × List (Ent W))
  | [] => none
  | e :: r => if e.id = id then some (e, r) else (take id r).bind fun p => some (p.1, e :: p.2)

def bits (p : Path W) : List Bool := p.map (·.1)
def triOk (y : Nat) (kr msg : W) (q : Tri W E) : Bool :=
  ((P.h tKy [P.num q.alg, q.key]).bind fun k => climb P tKn k q.path) = some kr && P.vf y q.alg q.key msg q.ev

/-- The input opens a leaf of the entry's policy. -/
def opens (y : Nat) (mu : W) (e : Ent W) (i : In W E) : Bool :=
  match (P.h tLf (leafWords P i.leaf)).bind fun l => climb P tLn l i.path with
  | none => false
  | some rho => match (P.h tLf (leafWords P i.leaf)).bind fun l => P.h tMsg [mu, l] with
    | none => false
    | some msg => P.h tO [rho, i.t] = some e.w && i.leaf.abs ≤ y
        && (e.cb → e.ht + P.wait ≤ y) && i.tris.length = i.leaf.th && (i.tris.map fun q => bits q.path).Nodup
        && i.tris.all (triOk P y i.leaf.kr msg)
def keyOk (y : Nat) (mu : W) (e : Ent W) (i : In W E) : Bool :=
  opens P y mu e i && i.tris.any fun q => !P.isLock q.alg

/-- Consume inputs in order; give the entries taken and what is left. -/
def spend {α : Type} (idOf : α → W) (ok : Ent W → α → Bool) :
    List α → List (Ent W) → Option (List (Ent W) × List (Ent W))
  | [], U => some ([], U)
  | a :: r, U => (take (idOf a) U).bind fun p =>
      if ok p.1 a then (spend idOf ok r p.2).bind fun q => some (p.1 :: q.1, q.2) else none

def subOk (b v : Nat) : Option Nat := if v ≤ b then some (b - v) else none

/-- Files the outputs into the state. -/
def file (mu : W) (cb : Bool) : Nat → List (Out W) → St W → Option (St W)
  | _, [], s => some s
  | j, o :: r, s =>
    if o.v = 0 then none else
    match o.kind with
    | 0 => (P.h tId [mu, P.num j]).bind fun id =>
        if id ∈ s.U.map (·.id) then none
        else file mu cb (j + 1) r { s with U := ⟨id, o.v, o.d, o.w, s.ht, cb⟩ :: s.U }
    | _ + 1 => file mu cb (j + 1) r { s with B := s.B + o.v, mints := o :: s.mints }

def vE (l : List (Ent W)) : Nat := (l.map (·.v)).sum
def vO (l : List (Out W)) : Nat := (l.map (·.v)).sum

/-- Outputs but no input: it could be posted again, so mu is kept until its expiry. -/
def Eff.bare (e : Eff W) : Bool := e.ids.isEmpty && !e.outs.isEmpty

def apply (s : St W) (x : Tx W E) : Option (St W) :=
  (hMu P x.eff).bind fun mu =>
  (spend (·.id) (keyOk P s.ht mu) x.ins s.U).bind fun a =>
  (subOk (s.B + x.dn) (x.up + x.fee)).bind fun B =>
  if (x.eff.bare → (mu, x.exp) ∉ s.seen ∧ x.exp ≠ 0 ∧ x.exp ≤ s.ht + P.D) ∧ (x.exp = 0 ∨ s.ht ≤ x.exp) ∧ vE a.1 = x.vin ∧ vO x.outs + x.dn ≤ x.vin + x.up then
    file P mu false 0 x.outs
      { s with U := a.2, B := B, seen := if x.eff.bare then (mu, x.exp) :: s.seen else s.seen,
               fees := s.fees + (x.vin + x.up - (vO x.outs + x.dn)) + x.fee }
  else none

/-- The coinbase closes the block. -/
def close (s : St W) (outs : List (Out W)) (ctx : W) : Option (St W) :=
  (hMu P ⟨0, [], outs, 0, 0, s.ht, ctx⟩).bind fun mu =>
  if (mu, s.ht) ∉ s.seen ∧ vO outs = P.sub s.ht + s.fees ∧ (P.must s.ht).isPrefixOf outs then
    (file P mu true 0 outs { s with fees := 0 }).bind fun s' =>
      some { s' with seen := s'.seen.filter (s'.ht < ·.2), ht := s'.ht + 1 }
  else none

inductive Item (W E : Type) where
  | tx (x : Tx W E) | cb (outs : List (Out W)) (ctx : W)
def step (s : St W) : Item W E → Option (St W)
  | .tx x => apply P s x
  | .cb o c => close P s o c
def run : St W → List (Item W E) → Option (St W)
  | s, [] => some s
  | s, i :: r => (step P s i).bind fun s' => run s' r

/-! Honest side: policies as trees, the press. -/
inductive Tree (α : Type) where
  | leaf (a : α) | node (l r : Tree α)
def Tree.get {α : Type} : Tree α → List Bool → Option α
  | .leaf a, [] => some a
  | .node l r, b :: p => if b then r.get p else l.get p
  | _, _ => none
def root {α : Type} (tag : Nat) (f : α → Option W) : Tree α → Option W
  | .leaf a => f a
  | .node l r => (root tag f l).bind fun x => (root tag f r).bind fun y => P.h tag [x, y]
structure HLeaf (W : Type) where
  th : Nat
  keys : Tree (Nat × W)
  abs : Nat
def keyRoot (t : Tree (Nat × W)) : Option W := root P tKn (fun k => P.h tKy [P.num k.1, k.2]) t
def leafHash (l : HLeaf W) : Option W :=
  (keyRoot P l.keys).bind fun kr => P.h tLf (leafWords P ⟨l.th, kr, l.abs⟩)
def polRoot (t : Tree (HLeaf W)) : Option W := root P tLn (leafHash P) t

/-- A press: the request holds no input. own = outputs the device recomputes. Gives (in, kept, named) and the message. -/
structure Req (W : Type) where
  vin : Nat
  a : W
  outs : List (Out W)
  up : Nat
  dn : Nat
  exp : Nat
  ctx : W
def press (own : Out W → Bool) (lam : W) (r : Req W) : Option ((Nat × Nat × List (Out W)) × W) :=
  (muOf P r.vin r.a r.outs r.up r.dn r.exp r.ctx).bind fun mu => (P.h tMsg [mu, lam]).bind fun msg =>
    some ((r.vin, vO (r.outs.filter own), r.outs.filter fun o => !own o), msg)

end Lane
/-! Supply (no assumption on h or vf) and loss. -/
namespace Lane
variable {W E : Type} [DecidableEq W] (P : Par W E)

def total (s : St W) : Nat := vE s.U + s.B + s.fees
/-- value of entries with property q -/
def vQ (q : Ent W → Bool) (l : List (Ent W)) : Nat := vE (l.filter q)

omit [DecidableEq W] in
theorem vQ_cons (q : Ent W → Bool) (e : Ent W) (l) : vQ q (e :: l) = (if q e then e.v else 0) + vQ q l := by
  unfold vQ vE; by_cases h : q e <;> simp [h]
omit [DecidableEq W] in
theorem vQ_true (l : List (Ent W)) : vQ (fun _ => true) l = vE l := by
  unfold vQ; rw [List.filter_eq_self.mpr (by simp)]
omit [DecidableEq W] in
theorem vQ_le (q : Ent W → Bool) (l : List (Ent W)) : vQ q l ≤ vE l := by
  induction l with
  | nil => simp [vQ]
  | cons e r ih => rw [vQ_cons]; unfold vE at *; simp only [List.map_cons, List.sum_cons]; split <;> omega

theorem take_vQ (q) {id : W} {U : List (Ent W)} {p} (h : take id U = some p) :
    vQ q U = vQ q (p.1 :: p.2) := by
  induction U generalizing p with
  | nil => simp [take] at h
  | cons e r ih =>
    unfold take at h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p', h1, h2⟩ := h
      cases h2
      have := ih h1
      simp only [vQ_cons] at *; omega

theorem spend_vQ {α} (q) {idOf : α → W} {ok} {l : List α} {U r} (h : spend idOf ok l U = some r) :
    vQ q U = vQ q r.1 + vQ q r.2 := by
  induction l generalizing U r with
  | nil => simp [spend] at h; cases h; simp [vQ, vE]
  | cons a t ih =>
    simp only [spend, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    split at h2
    · simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨r', h3, h4⟩ := h2
      cases h4
      have := ih h3; have := take_vQ q h1
      simp only [vQ_cons] at *; omega
    · cases h2

theorem subOk_eq {b v b'} (h : subOk b v = some b') : b' + v = b := by
  unfold subOk at h; split at h <;> cases h; omega

/-- An entry read as an open output (kind 0). An owner's worth: its entries and the mints made to it. -/
def asOut (e : Ent W) : Out W := ⟨0, e.v, e.d, e.w⟩
/-- own: which addresses are the owner's. -/
def mine (own : Out W → Bool) (e : Ent W) : Bool := own (asOut e)
def worth (own : Out W → Bool) (s : St W) : Nat := vQ (mine own) s.U + vO (s.mints.filter own)

theorem file_spec (own : Out W → Bool) {mu cb j l s s'} (h : file P mu cb j l s = some s') :
    total s' = total s + vO l ∧ worth own s' = worth own s + vO (l.filter own) ∧
    s'.ht = s.ht ∧ s'.seen = s.seen ∧ s'.fees = s.fees := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; simp [vO]
  | cons o r ih =>
    unfold file at h
    split at h
    · cases h
    · split at h
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨id, _, h2⟩ := h
        split at h2
        · cases h2
        · obtain ⟨a, b, c⟩ := ih h2
          have ho : asOut (⟨id, o.v, o.d, o.w, s.ht, cb⟩ : Ent W) = o := by cases o; simp_all [asOut]
          refine ⟨?_, ?_, c⟩
          · simp only [total, vE, vO, List.map_cons, List.sum_cons] at *; omega
          · simp only [worth, vQ_cons, mine, ho] at b ⊢
            by_cases hq : own o <;> simp [hq, vO] at b ⊢ <;> omega
      · · obtain ⟨a, b, c⟩ := ih h
          refine ⟨?_, ?_, c⟩
          · simp only [total, vO, List.map_cons, List.sum_cons] at *; omega
          · simp only [worth] at b ⊢
            by_cases hq : own o <;> simp [hq, vO] at b ⊢ <;> omega

theorem apply_total {s s' x} (h : apply P s x = some s') : total s' = total s ∧ s'.ht = s.ht := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, a, ha, B, hB, h⟩ := h
  split at h
  · rename_i hc
    obtain ⟨t, _, hh, _⟩ := file_spec P (fun _ => true) h
    have := spend_vQ (fun _ => true) ha; have := subOk_eq hB
    simp only [vQ_true, total] at *
    exact ⟨by omega, hh⟩
  · cases h

theorem close_total {s s' o c} (h : close P s o c = some s') :
    total s' = total s + P.sub s.ht ∧ s'.ht = s.ht + 1 := by
  simp only [close, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    cases h2
    obtain ⟨t, _, hh, _⟩ := file_spec P (fun _ => true) h1
    simp only [total] at *
    exact ⟨by omega, by omega⟩
  · cases h

def issued (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => P.sub a + issued (a + 1) n

/-- Entries + pool counter + open fees grow by the subsidy alone, whatever the pool side claims. -/
theorem supply {s s' l} (h : run P s l = some s') :
    ∃ n, s'.ht = s.ht + n ∧ total s' = total s + issued P s.ht n := by
  induction l generalizing s with
  | nil => simp [run] at h; subst h; exact ⟨0, rfl, rfl⟩
  | cons i r ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨n, a, b⟩ := ih h2
    cases i with
    | tx x => obtain ⟨c, d⟩ := apply_total P h1; exact ⟨n, by omega, by rw [b, c, d]⟩
    | cb o c =>
      obtain ⟨c, d⟩ := close_total P h1
      exact ⟨n + 1, by omega, by rw [b, c, d]; simp only [issued]; omega⟩

/-- LOSS, ledger half. For any owner predicate: the fall is at most vin - kept. -/
theorem loss (own : Out W → Bool) {s s' x} (h : apply P s x = some s') :
    ∃ mu a, hMu P x.eff = some mu ∧ spend (·.id) (keyOk P s.ht mu) x.ins s.U = some a ∧
      vQ (mine own) a.1 ≤ x.vin ∧
      worth own s + vO (x.outs.filter own)
        = worth own s' + vQ (mine own) a.1 := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, hm, a, ha, B, hB, h⟩ := h
  split at h
  · rename_i hc
    obtain ⟨_, t, _⟩ := file_spec P own h
    have := spend_vQ (mine own) ha
    have := vQ_le (mine own) a.1
    refine ⟨mu, a, hm, ha, by omega, ?_⟩
    simp only [worth] at *
    omega
  · cases h
end Lane
/-! Authority (mu fixes effects) and loss, device half. Hypothesis: no collision in the table h. -/
namespace Lane
variable {W E : Type} [DecidableEq W] (P : Par W E)

structure NoCol : Prop where
  h : ∀ {t xs t' ys a}, P.h t xs = some a → P.h t' ys = some a → t = t' ∧ xs = ys
  num : ∀ {a b}, P.num a = P.num b → a = b
variable {P}

omit [DecidableEq W] in
theorem climb_root (N : NoCol P) {α} {tag tl : Nat} (ne : tl ≠ tag) {f : α → Option W}
    (hf : ∀ a w, f a = some w → ∃ xs, P.h tl xs = some w) {x ys} (hx : P.h tl ys = some x)
    {p : Path W} {t : Tree α} {r} (hc : climb P tag x p = some r) (hr : root P tag f t = some r) :
    ∃ a, t.get (bits p) = some a ∧ f a = some x := by
  induction p generalizing t r with
  | nil =>
    simp [climb] at hc; subst hc
    cases t with
    | leaf a => exact ⟨a, rfl, hr⟩
    | node l q =>
      simp only [root, Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, h⟩ := hr
      exact absurd (N.h hx h).1 ne
  | cons bs p ih =>
    obtain ⟨b, s⟩ := bs
    simp only [climb, Option.bind_eq_some_iff] at hc
    obtain ⟨y, hy, hc⟩ := hc
    cases t with
    | leaf a => obtain ⟨xs, h⟩ := hf a r hr; exact absurd (N.h h hc).1 ne
    | node l q =>
      simp only [root, Option.bind_eq_some_iff] at hr
      obtain ⟨u, hu, v, hv, h⟩ := hr
      have := (N.h hc h).2
      cases b with
      | true => simp at this; obtain ⟨_, h2⟩ := this; subst h2; simpa [bits, Tree.get] using ih hy hv
      | false => simp at this; obtain ⟨h1, _⟩ := this; subst h1; simpa [bits, Tree.get] using ih hy hu

omit [DecidableEq W] in
theorem leafWords_inj (N : NoCol P) {a b : Leaf W} (h : leafWords P a = leafWords P b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp [leafWords] at h
  obtain ⟨h1, h2, h3⟩ := h; simp [N.num h1, h2, N.num h3]

/-- What an accepted input proves about an honest address. -/
structure Via (P : Par W E) (pol : Tree (HLeaf W)) (y : Nat) (msg : W) (e : Ent W) (i : In W E) (l : HLeaf W) : Prop where
  mem : pol.get (bits i.path) = some l
  time : l.abs ≤ y ∧ (e.cb → e.ht + P.wait ≤ y)
  len : i.tris.length = l.th
  nd : (i.tris.map fun q => bits q.path).Nodup
  keys : ∀ q ∈ i.tris, l.keys.get (bits q.path) = some (q.alg, q.key) ∧ P.vf y q.alg q.key msg q.ev

theorem opens_via (N : NoCol P) {pol rho t0 y mu} {e : Ent W} {i : In W E}
    (hp : polRoot P pol = some rho) (hw : P.h tO [rho, t0] = some e.w) (h : opens P y mu e i) :
    i.t = t0 ∧ ∃ l msg, (∃ lam, leafHash P l = some lam ∧ P.h tMsg [mu, lam] = some msg) ∧ Via P pol y msg e i l := by
  unfold opens at h
  split at h
  · cases h
  · rename_i rho' h1
    split at h
    · cases h
    · rename_i msg hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ho, t1⟩, t3⟩, hl⟩, hn⟩, ha⟩ := h
      have := (N.h ho hw).2
      simp at this; obtain ⟨e1, e2⟩ := this; subst e1
      simp only [Option.bind_eq_some_iff] at h1
      obtain ⟨x, hx, hc⟩ := h1
      obtain ⟨l, g, fl⟩ := climb_root N (tl := tLf) (by decide) (by
        intro a w h; simp only [leafHash, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; exact ⟨_, h⟩) hx hc hp
      have fl0 := fl
      simp only [hx, Option.bind_some] at hm
      simp only [leafHash, Option.bind_eq_some_iff] at fl
      obtain ⟨kr, hk, fl⟩ := fl
      have el := leafWords_inj N (N.h hx fl).2
      refine ⟨e2, l, msg, ⟨x, fl0, hm⟩, g, ?_, by rw [hl, el], hn, ?_⟩
      · rw [el] at t1; exact ⟨t1, t3⟩
      · intro q hq
        have := ha q hq
        simp only [triOk, Bool.and_eq_true, decide_eq_true_eq, Option.bind_eq_some_iff] at this
        obtain ⟨⟨k, k1, k2⟩, v⟩ := this
        rw [el] at k2
        obtain ⟨a, g2, f2⟩ := climb_root N (tl := tKy) (by decide) (by intro a w h; exact ⟨_, h⟩) k1 k2 hk
        have := (N.h k1 f2).2
        simp at this
        refine ⟨?_, v⟩
        rw [g2]; obtain ⟨a1, a2⟩ := a; simp at this ⊢; exact ⟨(N.num this.1).symm, this.2.symm⟩

omit [DecidableEq W] in
/-- Fewer than th positions are bad (leaked keys, opened locks): a good member's evidence on msg is there. -/
theorem quorum {pol y msg} {e : Ent W} {i : In W E} {l} (V : Via P pol y msg e i l) (bad : List (List Bool))
    (hb : bad.length < l.th) : ∃ q ∈ i.tris, bits q.path ∉ bad ∧
      l.keys.get (bits q.path) = some (q.alg, q.key) ∧ P.vf y q.alg q.key msg q.ev := by
  apply Classical.byContradiction; intro hn
  have sub : (i.tris.map fun q => bits q.path) ⊆ bad := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    apply Classical.byContradiction; intro h
    exact hn ⟨q, hq, h, V.keys q hq⟩
  have := (List.subperm_of_subset V.nd sub).length_le
  have := V.len
  simp at *; omega

theorem take_mem {id : W} {U : List (Ent W)} {p} (h : take id U = some p) :
    p.1.id = id ∧ (p.1 :: p.2).Perm U := by
  induction U generalizing p with
  | nil => simp [take] at h
  | cons e r ih =>
    unfold take at h
    split at h
    · cases h; exact ⟨‹_›, .refl _⟩
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨p', h1, h2⟩ := h
      cases h2
      exact ⟨(ih h1).1, (List.Perm.swap _ _ _).trans ((ih h1).2.cons _)⟩

theorem spend_spec {α} {idOf : α → W} {ok} {l : List α} {U r} (h : spend idOf ok l U = some r) :
    (r.1 ++ r.2).Perm U ∧ r.1.map (·.id) = l.map idOf ∧ ∀ e ∈ r.1, ∃ a ∈ l, idOf a = e.id ∧ ok e a := by
  induction l generalizing U r with
  | nil => simp [spend] at h; cases h; simp
  | cons a t ih =>
    simp only [spend, Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    split at h2
    · rename_i hok
      simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨r', h3, h4⟩ := h2
      cases h4
      obtain ⟨a1, a2, a3⟩ := ih h3; obtain ⟨b1, b2⟩ := take_mem h1
      refine ⟨(a1.cons _).trans b2, by simp [a2, b1], ?_⟩
      intro e he
      cases he with
      | head => exact ⟨a, by simp, b1.symm, hok⟩
      | tail _ he => obtain ⟨c, c1, c2⟩ := a3 e he; exact ⟨c, by simp [c1], c2⟩
    · cases h2

theorem file_keeps {mu cb j l s s'} (h : file P mu cb j l s = some s') :
    (∀ e ∈ s.U, e ∈ s'.U) ∧ (∀ o ∈ s.mints, o ∈ s'.mints) ∧
    ∀ o ∈ l, o ∈ s'.mints ∨ ∃ e ∈ s'.U, asOut e = o := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; simp
  | cons o r ih =>
    unfold file at h
    split at h
    · cases h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨id, _, h2⟩ := h
        split at h2
        · cases h2
        · obtain ⟨a, b, c⟩ := ih h2
          refine ⟨fun e he => a e (by simp [he]), b, ?_⟩
          intro o' ho'
          cases ho' with
          | head => exact .inr ⟨_, a _ (List.mem_cons_self ..), by cases o; simp_all [asOut]⟩
          | tail _ h' => exact c _ h'
      · · obtain ⟨a, b, c⟩ := ih h
          refine ⟨a, fun e he => b e (by simp [he]), ?_⟩
          intro o' ho'
          cases ho' with
          | head => exact .inl (b _ (List.mem_cons_self ..))
          | tail _ h' => exact c _ h'

/-- AUTHORITY. An entry at an honest address stays, or leaves through a leaf of its policy, with its tweak shown:
the leaf is met on (mu, leaf), by one signature at least, with the id in the signed list. -/
theorem authority (N : NoCol P) {s s' x} (h : apply P s x = some s') {e} (he : e ∈ s.U) {pol rho t0}
    (hp : polRoot P pol = some rho) (hw : P.h tO [rho, t0] = some e.w) :
    e ∈ s'.U ∨ ∃ mu msg i l, hMu P x.eff = some mu ∧ (∃ lam, leafHash P l = some lam ∧ P.h tMsg [mu, lam] = some msg) ∧ i.id = e.id ∧ i.t = t0 ∧
      Via P pol s.ht msg e i l ∧ i ∈ x.ins ∧ ∃ q ∈ i.tris, (!P.isLock q.alg) = true := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, hm, a, ha, B, hB, h⟩ := h
  split at h
  · obtain ⟨k1, _, _⟩ := file_keeps h
    obtain ⟨p1, _, q1⟩ := spend_spec ha
    rcases List.mem_append.mp (p1.symm.subset he) with m | m
    · obtain ⟨i, i1, i2, ok⟩ := q1 e m
      simp only [keyOk, Bool.and_eq_true, List.any_eq_true] at ok
      obtain ⟨et, l, msg, g1, V⟩ := opens_via N hp hw ok.1
      exact .inr ⟨mu, msg, i, l, hm, g1, i2, et, V, i1, ok.2⟩
    · exact .inl (k1 e m)
  · cases h

omit [DecidableEq W] in
theorem hAll_inj {α} {f : α → Option W} (hf : ∀ a b w, f a = some w → f b = some w → a = b) {a b : List α} {r}
    (h1 : hAll f a = some r) (h2 : hAll f b = some r) : a = b := by
  induction a generalizing b r with
  | nil => cases b with
    | nil => rfl
    | cons y t =>
      simp only [hAll, Option.bind_eq_some_iff] at h1 h2
      obtain ⟨_, _, _, _, h⟩ := h2; cases h1; cases h
  | cons x t ih =>
    simp only [hAll, Option.bind_eq_some_iff] at h1
    obtain ⟨u, hu, us, hus, h⟩ := h1; cases h
    cases b with
    | nil => simp [hAll] at h2
    | cons y t' =>
      simp only [hAll, Option.bind_eq_some_iff] at h2
      obtain ⟨v, hv, vs, hvs, h⟩ := h2; cases h
      rw [hf _ _ _ hu hv, ih hus hvs]
omit [DecidableEq W] in
theorem hOut_inj (N : NoCol P) (a b : Out W) (w) (h1 : hOut P a = some w) (h2 : hOut P b = some w) : a = b := by
  have := (N.h h1 h2).2; cases a; cases b; simp at this ⊢
  exact ⟨N.num this.1, N.num this.2.1, this.2.2⟩
omit [DecidableEq W] in
theorem muOf_inj (N : NoCol P) {v a o u d e x v' a' o' u' d' e' x' mu}
    (h1 : muOf P v a o u d e x = some mu) (h2 : muOf P v' a' o' u' d' e' x' = some mu) :
    v = v' ∧ a = a' ∧ o = o' ∧ u = u' ∧ d = d' ∧ e = e' ∧ x = x' := by
  simp only [muOf, Option.bind_eq_some_iff] at h1 h2
  obtain ⟨os, k1, b, k2, z, k3, k4⟩ := h1; obtain ⟨os', l1, b', l2, z', l3, l4⟩ := h2
  have := (N.h k4 l4).2; simp at this
  obtain ⟨e1, e2, e3, e4, e5⟩ := this; subst e5
  have := (N.h k3 l3).2; simp at this
  obtain ⟨f1, f2, f3⟩ := this; subst f3
  have := (N.h k2 l2).2; subst this
  exact ⟨N.num f1, f2, hAll_inj (hOut_inj N) k1 l1, N.num e1, N.num e2, N.num e3, e4⟩
omit [DecidableEq W] in
/-- Non-malleability: mu fixes every effect (all but the unsigned fee and the witness). -/
theorem mu_inj (N : NoCol P) {a b : Eff W} {mu} (h1 : hMu P a = some mu) (h2 : hMu P b = some mu) : a = b := by
  simp only [hMu, Option.bind_eq_some_iff] at h1 h2
  obtain ⟨u, k1, k2⟩ := h1; obtain ⟨u', l1, l2⟩ := h2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := muOf_inj N k2 l2
  subst e2
  have := (N.h k1 l1).2
  cases a; cases b; simp_all

omit [DecidableEq W] in
theorem vO_mono {p q : Out W → Bool} (h : ∀ o, p o → q o) (l : List (Out W)) : vO (l.filter p) ≤ vO (l.filter q) := by
  induction l with
  | nil => simp
  | cons o r ih =>
    by_cases hp : p o
    · simp [hp, h o hp, vO] at ih ⊢; omega
    · by_cases hq : q o <;> simp [hp, hq, vO] at ih ⊢ <;> omega

theorem none_taken {q : Ent W → Bool} {α} {idOf : α → W} {ok} {l : List α} {U r} (h : spend idOf ok l U = some r)
    (n : ∀ e ∈ U, q e → e.id ∉ l.map idOf) : vQ q r.1 = 0 := by
  obtain ⟨p, _, q2⟩ := spend_spec h
  have : r.1.filter q = [] := by
    apply List.filter_eq_nil_iff.mpr; intro e he ho
    obtain ⟨i, i1, i2, _⟩ := q2 e he
    exact n e (p.subset (List.mem_append_left _ he)) ho (List.mem_map.mpr ⟨i, i1, i2⟩)
  simp [vQ, this, vE]

/-- LOSS, device half. If any press, on any request of the host, released the message of an accepted transaction, then for every set
of holdings own that contains what the press kept, worth falls by at most the (in - kept) shown; the rest was shown. -/
theorem press_loss (N : NoCol P) (own kp : Out W → Bool) (sub : ∀ o, kp o → own o)
    {s s' x rho r scr msg mu} (h : apply P s x = some s')
    (hp : press P kp rho r = some (scr, msg)) (hm : hMu P x.eff = some mu) {rho'} (hg : P.h tMsg [mu, rho'] = some msg) :
    rho' = rho ∧ worth own s + scr.2.1 ≤ worth own s' + scr.1 ∧ scr.2.2 = x.outs.filter fun o => !kp o := by
  simp only [press, Option.bind_eq_some_iff] at hp
  obtain ⟨mu1, p1, msg1, p2, p3⟩ := hp
  cases p3
  have := (N.h p2 hg).2; simp at this; obtain ⟨e1, e2⟩ := this; subst e1
  obtain ⟨mu2, a, g1, g2, g3, g4⟩ := loss P own h
  simp only [hMu, Option.bind_eq_some_iff] at hm
  obtain ⟨_, _, k4⟩ := hm
  obtain ⟨f1, _, f3, _⟩ := muOf_inj N p1 k4
  have := vO_mono sub x.outs
  simp only [Tx.eff] at f1 f3
  refine ⟨e2.symm, ?_, by simp [f3]⟩
  simp only [f1, f3]; omega

/-- A holder none of whose entries is an input gains exactly the outputs addressed to it (payees are paid in full, with multiplicity). -/
theorem paid (own : Out W → Bool) {s s' x} (h : apply P s x = some s')
    (n : ∀ e ∈ s.U, mine own e → e.id ∉ x.eff.ids) :
    worth own s' = worth own s + vO (x.outs.filter own) := by
  obtain ⟨mu, a, _, g2, _, g4⟩ := loss P own h
  have z := none_taken (q := mine own) g2 n
  omega
end Lane
/-! No id is filed twice, and one effect a press, with the pool side free. -/
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}

def Orig (P : Par W E) (ht : Nat) (seen : List (W × Nat)) (gone : List W) (id : W) : Prop :=
  ∃ mu j e, P.h tId [mu, P.num j] = some id ∧ hMu P e = some mu ∧
    ((∃ i ∈ e.ids, i ∈ gone) ∨ (e.bare ∧ (e.exp < ht ∨ (mu, e.exp) ∈ seen)))

structure Inv (P : Par W E) (s : St W) (gone : List W) : Prop where
  nd : (s.U.map (·.id)).Nodup
  dis : ∀ id ∈ s.U.map (·.id), id ∉ gone
  org : ∀ id, id ∈ gone ∨ id ∈ s.U.map (·.id) → Orig P s.ht s.seen gone id

omit [DecidableEq W] in
theorem Orig.mono {ht seen gone id seen' gone'} (h : Orig P ht seen gone id) (h1 : seen ⊆ seen') (h2 : gone ⊆ gone') :
    Orig P ht seen' gone' id := by
  rcases h with ⟨mu, j, e, a, b, ⟨i, d, f⟩ | ⟨c, d | d⟩⟩
  · exact ⟨mu, j, e, a, b, .inl ⟨i, d, h2 f⟩⟩
  · exact ⟨mu, j, e, a, b, .inr ⟨c, .inl d⟩⟩
  · exact ⟨mu, j, e, a, b, .inr ⟨c, .inr (h1 d)⟩⟩

theorem file_ids {mu cb j l s s'} (h : file P mu cb j l s = some s') (nd : (s.U.map (·.id)).Nodup) :
    (s'.U.map (·.id)).Nodup ∧ ∀ id ∈ s'.U.map (·.id), id ∈ s.U.map (·.id) ∨
      (l.any (·.kind = 0) ∧ ∃ k, P.h tId [mu, P.num k] = some id) := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; exact ⟨nd, fun _ h => .inl h⟩
  | cons o r ih =>
    unfold file at h
    split at h
    · cases h
    · split at h
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨id, h1, h2⟩ := h
        split at h2
        · cases h2
        · rename_i hn
          obtain ⟨a, b⟩ := ih h2 (List.nodup_cons.mpr ⟨hn, nd⟩)
          refine ⟨a, fun x hx => ?_⟩
          rcases b x hx with c | c
          · rcases List.mem_cons.mp c with c | c
            · exact .inr ⟨by simp [hk], j, c ▸ h1⟩
            · exact .inl c
          · exact .inr ⟨by simp [hk], c.2⟩
      · obtain ⟨a, b⟩ := ih h nd
        refine ⟨a, fun x hx => (b x hx).imp_right fun c => ⟨?_, c.2⟩⟩
        rw [List.any_cons, c.1, Bool.or_true]

omit [DecidableEq W] in
/-- A new id has never been filed. -/
theorem fresh (N : NoCol P) {s : St W} {gone} (I : Inv P s gone) {e mu k id} (hm : hMu P e = some mu)
    (hs : e.bare → (mu, e.exp) ∉ s.seen ∧ s.ht ≤ e.exp) (hi : ∀ i ∈ e.ids, i ∈ s.U.map (·.id))
    (h : P.h tId [mu, P.num k] = some id) : ¬ (id ∈ gone ∨ id ∈ s.U.map (·.id)) := by
  intro hx
  rcases I.org id hx with ⟨mu', j, e', a, c, b⟩
  · have := (N.h a h).2; simp at this
    obtain ⟨e1, _⟩ := this; subst e1
    rw [mu_inj N c hm] at b
    rcases b with ⟨i, d, f⟩ | ⟨b, c | d⟩
    · exact I.dis i (hi i d) f
    · have := (hs b).2; omega
    · exact (hs b).1 d

theorem apply_inputs {s s' x} (h : apply P s x = some s') : ∀ i ∈ x.eff.ids, i ∈ s.U.map (·.id) := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, a, ha, _⟩ := h
  obtain ⟨p1, m1, _⟩ := spend_spec ha
  intro i hi
  simp only [Tx.eff] at hi
  rw [← m1] at hi; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  exact List.mem_map_of_mem (p1.subset (List.mem_append_left _ he))

theorem apply_inv (N : NoCol P) {s s' x gone} (I : Inv P s gone) (h : apply P s x = some s') :
    Inv P s' (x.eff.ids ++ gone) := by
  have hi := apply_inputs h
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, hm, a, ha, B, _, h⟩ := h
  split at h
  · rename_i hc
    obtain ⟨p1, m1, _⟩ := spend_spec ha
    have pm : (x.eff.ids ++ a.2.map (·.id)).Perm (s.U.map (·.id)) := by
      rw [show x.eff.ids = a.1.map (·.id) from m1.symm, ← List.map_append]
      exact p1.map _
    have nd := List.nodup_append.mp (pm.symm.nodup I.nd)
    obtain ⟨f1, f2⟩ := file_ids h nd.2.1
    obtain ⟨_, _, g1, g2, _⟩ := file_spec P (fun _ => true) h
    have sub : ∀ id ∈ a.2.map (·.id), id ∈ s.U.map (·.id) := fun id h => pm.subset (List.mem_append_right _ h)
    have hs : x.eff.bare → (mu, x.eff.exp) ∉ s.seen ∧ s.ht ≤ x.eff.exp := fun hb =>
      ⟨(hc.1 hb).1, by have := (hc.1 hb).2.1; have := hc.2.1; simp only [Tx.eff]; omega⟩
    refine ⟨f1, ?_, ?_⟩
    · intro id hid hg
      rcases f2 id hid with c | ⟨_, k, c⟩
      · rcases List.mem_append.mp hg with d | d
        · exact nd.2.2 id d id c rfl
        · exact I.dis id (sub id c) d
      · apply fresh N I hm hs hi c
        rcases List.mem_append.mp hg with d | d
        · exact .inr (hi id d)
        · exact .inl d
    · intro id hid
      rw [g1, g2]
      have old : id ∈ gone ∨ id ∈ s.U.map (·.id) →
          Orig P s.ht (if x.eff.bare then (mu, x.exp) :: s.seen else s.seen) (x.eff.ids ++ gone) id :=
        fun h => (I.org id h).mono (by split <;> simp) (List.subset_append_right ..)
      rcases hid with d | d
      · rcases List.mem_append.mp d with d | d
        · exact old (.inr (hi id d))
        · exact old (.inl d)
      · rcases f2 id d with c | ⟨an, k, c⟩
        · exact old (.inr (sub id c))
        · refine ⟨mu, k, _, c, hm, ?_⟩
          by_cases hne : x.eff.ids = []
          · have hb : x.eff.bare := by
              simp only [Eff.bare, hne, List.isEmpty_nil, Bool.true_and]
              cases ho : x.outs <;> simp_all [Tx.eff]
            exact .inr ⟨hb, .inr (by simp only [hb, ite_true]; exact List.mem_cons_self ..)⟩
          · obtain ⟨i, hi'⟩ := List.exists_mem_of_ne_nil _ hne
            exact .inl ⟨i, hi', List.mem_append_left _ hi'⟩
  · cases h

theorem close_inv (N : NoCol P) {s s' o c gone} (I : Inv P s gone) (h : close P s o c = some s') : Inv P s' gone := by
  simp only [close, Option.bind_eq_some_iff] at h
  obtain ⟨mu, hm, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    cases h2
    obtain ⟨f1, f2⟩ := file_ids h1 I.nd
    obtain ⟨_, _, g1, g2, _⟩ := file_spec P (fun _ => true) h1
    simp only at g1 g2
    refine ⟨f1, ?_, ?_⟩
    · intro id hid hg
      rcases f2 id hid with d | ⟨_, k, d⟩
      · exact I.dis id d hg
      · exact fresh N I hm (fun _ => ⟨hc.1, Nat.le_refl _⟩) nofun d (.inl hg)
    · intro id hid
      have old : id ∈ gone ∨ id ∈ s.U.map (·.id) →
          Orig P (s1.ht + 1) (s1.seen.filter (s1.ht < ·.2)) gone id := by
        intro h
        rcases I.org id h with ⟨mu, j, e, a, b, c | ⟨c, d⟩⟩
        · exact ⟨mu, j, e, a, b, .inl c⟩
        · refine ⟨mu, j, e, a, b, .inr ⟨c, ?_⟩⟩
          by_cases hl : e.exp < s1.ht + 1
          · exact .inl hl
          · rcases d with d | d
            · omega
            · exact .inr (List.mem_filter.mpr ⟨g2 ▸ d, by simp; omega⟩)
      rcases hid with d | d
      · exact old (.inl d)
      · rcases f2 id d with c | ⟨an, k, c⟩
        · exact old (.inr c)
        · exact ⟨mu, k, _, c, hm, .inr ⟨by cases o <;> simp_all [Eff.bare], .inl (by simp; omega)⟩⟩
  · cases h

theorem run_inv (N : NoCol P) {s s' l gone} (I : Inv P s gone) (h : run P s l = some s') :
    ∃ gone', gone ⊆ gone' ∧ Inv P s' gone' := by
  induction l generalizing s gone with
  | nil => simp [run] at h; subst h; exact ⟨gone, fun _ h => h, I⟩
  | cons i r ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    cases i with
    | tx x =>
      obtain ⟨g, a, b⟩ := ih (apply_inv N I h1) h2
      exact ⟨g, fun _ h => a (List.mem_append_right _ h), b⟩
    | cb o c => exact ih (close_inv N I h1) h2

omit [DecidableEq W] in
/-- The empty state starts the invariant. -/
theorem inv0 : Inv P .empty [] := ⟨.nil, nofun, fun _ h => h.elim nofun nofun⟩

/-- Once consumed, an id is refused for ever: a retry that shares an input cannot pay twice. -/
theorem spent_once (N : NoCol P) {s0 l1 s x s1 l2 s2 x' i} (I : Inv P s0 []) (h0 : run P s0 l1 = some s)
    (h1 : apply P s x = some s1) (h2 : run P s1 l2 = some s2) (hi : i ∈ x.eff.ids) (hi' : i ∈ x'.eff.ids) :
    apply P s2 x' = none := by
  obtain ⟨g, _, I1⟩ := run_inv N I h0
  obtain ⟨g', a, I2⟩ := run_inv N (apply_inv N I1 h1) h2
  cases h : apply P s2 x' with
  | none => rfl
  | some s3 => exact absurd (a (List.mem_append_left _ hi)) (I2.dis i (apply_inputs h i hi'))

/-- One effect a press: if the first transaction has inputs, a second transaction with the same mu is refused. -/
theorem one_effect (N : NoCol P) {s0 l1 s x s1 l2 s2 x' mu} (I : Inv P s0 []) (h0 : run P s0 l1 = some s)
    (h1 : apply P s x = some s1) (h2 : run P s1 l2 = some s2) (ne : x.eff.ids ≠ [])
    (m : hMu P x.eff = some mu) (m' : hMu P x'.eff = some mu) : apply P s2 x' = none := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ne
  exact spent_once N I h0 h1 h2 hi (mu_inj N m m' ▸ hi)

def Item.eff (y : Nat) : Item W E → Eff W
  | .tx x => x.eff
  | .cb o c => ⟨0, [], o, 0, 0, y, c⟩
def Dead (s : St W) (mu : W) (exp : Nat) : Prop := exp < s.ht ∨ (mu, exp) ∈ s.seen

theorem step_dead {s s' it} (h : step P s it = some s') :
    (∀ mu exp, Dead s mu exp → Dead s' mu exp) ∧ ∀ mu, hMu P (it.eff s.ht) = some mu → (it.eff s.ht).bare →
      ¬ Dead s mu (it.eff s.ht).exp ∧ Dead s' mu (it.eff s.ht).exp := by
  cases it with
  | tx x =>
    simp only [step, apply, Option.bind_eq_some_iff] at h
    obtain ⟨mu, hm, a, _, B, _, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨_, _, g1, g2, _⟩ := file_spec P (fun _ => true) h
      simp only at g1 g2
      refine ⟨fun m e d => ?_, fun m hm' hb => ?_⟩
      · unfold Dead at *; rw [g1, g2]; exact d.imp_right fun d => by split <;> simp [d]
      · have : m = mu := Option.some.inj (hm'.symm.trans hm)
        subst this
        have hb' : x.eff.bare := hb
        have k := hc.1 hb'; have k2 := hc.2.1
        refine ⟨fun d => ?_, .inr ?_⟩
        · rcases d with d | d
          · have d' : x.exp < s.ht := d
            omega
          · exact k.1 d
        · rw [g2]; simp only [hb', ite_true]; exact List.mem_cons_self ..
    · cases h
  | cb o c =>
    simp only [step, close, Option.bind_eq_some_iff] at h
    obtain ⟨mu, hm, h⟩ := h
    split at h
    · rename_i hc
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h2⟩ := h
      cases h2
      obtain ⟨_, _, g1, g2, _⟩ := file_spec P (fun _ => true) h1
      simp only at g1 g2
      refine ⟨fun m e d => ?_, fun m hm' _ => ?_⟩
      · by_cases hl : e < s1.ht + 1
        · exact .inl hl
        · rcases d with d | d
          · omega
          · exact .inr (List.mem_filter.mpr ⟨g2 ▸ d, by simp; omega⟩)
      · have : m = mu := Option.some.inj (hm'.symm.trans hm)
        subst this
        exact ⟨fun d => d.elim (Nat.lt_irrefl _) hc.1, .inl (by simp [Item.eff, g1])⟩
    · cases h

/-- An item with outputs and no input runs once. With one_effect: no mu files outputs twice, so no mint id H(mu, j) recurs. -/
theorem bare_once (N : NoCol P) {s it s1 l s2 it' mu} (h1 : step P s it = some s1) (h2 : run P s1 l = some s2)
    (b : (it.eff s.ht).bare) (m : hMu P (it.eff s.ht) = some mu) (m' : hMu P (it'.eff s2.ht) = some mu) :
    step P s2 it' = none := by
  have d := ((step_dead h1).2 mu m b).2
  have d2 : Dead s2 mu (it.eff s.ht).exp := by
    clear h1
    induction l generalizing s1 with
    | nil => simp [run] at h2; exact h2 ▸ d
    | cons i r ih =>
      simp only [run, Option.bind_eq_some_iff] at h2
      obtain ⟨s3, a, c⟩ := h2
      exact ih c ((step_dead a).1 _ _ d)
  have e := mu_inj N m m'
  cases h : step P s2 it' with
  | none => rfl
  | some s3 => exact absurd (e ▸ d2) ((step_dead h).2 mu m' (e ▸ b)).1

/-- The coinbase consumes nothing. -/
theorem close_keeps {s s' o c} (h : close P s o c = some s') : ∀ e ∈ s.U, e ∈ s'.U := by
  simp only [close, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    cases h2
    exact (file_keeps h1).1
  · cases h
end Lane
/-! Holdings and payments over a whole run: all that an account received is still there, less vin for each press, each used once. -/
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}

theorem apply_nodup {s s' x gone} (I : Inv P s gone) (h : apply P s x = some s') : x.eff.ids.Nodup := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, a, ha, _⟩ := h
  obtain ⟨p1, m1, _⟩ := spend_spec ha
  have pm : (x.eff.ids ++ a.2.map (·.id)).Perm (s.U.map (·.id)) := by
    rw [show x.eff.ids = a.1.map (·.id) from m1.symm, ← List.map_append]
    exact p1.map _
  exact (List.nodup_append.mp (pm.symm.nodup I.nd)).1

omit [DecidableEq W] in
theorem root_inj (N : NoCol P) {α} {tag tl : Nat} (ne : tl ≠ tag) {f : α → Option W}
    (hf : ∀ a w, f a = some w → ∃ xs, P.h tl xs = some w) (inj : ∀ a b w, f a = some w → f b = some w → a = b)
    {t t' : Tree α} {r} (h : root P tag f t = some r) (h' : root P tag f t' = some r) : t = t' := by
  induction t generalizing t' r with
  | leaf a => cases t' with
    | leaf b => rw [inj a b r h h']
    | node l q =>
      simp only [root, Option.bind_eq_some_iff] at h'
      obtain ⟨_, _, _, _, k⟩ := h'; obtain ⟨_, g⟩ := hf a r h; exact absurd (N.h g k).1 ne
  | node l q il iq =>
    simp only [root, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, k⟩ := h
    cases t' with
    | leaf b => obtain ⟨_, g⟩ := hf b r h'; exact absurd (N.h g k).1 ne
    | node l' q' =>
      simp only [root, Option.bind_eq_some_iff] at h'
      obtain ⟨u', hu', v', hv', k'⟩ := h'
      have := (N.h k k').2; simp at this; obtain ⟨e1, e2⟩ := this; subst e1 e2
      rw [il hu hu', iq hv hv']
omit [DecidableEq W] in
/-- The signed leaf word fixes the whole leaf. -/
theorem leafHash_inj (N : NoCol P) {l l' : HLeaf W} {x} (h : leafHash P l = some x) (h' : leafHash P l' = some x) : l = l' := by
  simp only [leafHash, Option.bind_eq_some_iff] at h h'
  obtain ⟨k, a, b⟩ := h; obtain ⟨k', a', b'⟩ := h'
  have := leafWords_inj N (N.h b b').2
  simp at this; obtain ⟨e1, e2, e3⟩ := this; subst e2
  have := root_inj N (tl := tKy) (by decide) (fun _ _ h => ⟨_, h⟩) (fun a b w g g' => by
    have := (N.h g g').2; simp at this; exact Prod.ext (N.num this.1) this.2) a a'
  cases l; cases l'; simp_all

/-- An account with any number of trees. Good = keys of unleaked members, Mine = its leaves. -/
def Acct (P : Par W E) (Good : Nat × W → Prop) (Mine : HLeaf W → Prop) (own : Out W → Bool) : Prop :=
  ∀ o, own o → ∃ pol rho t, polRoot P pol = some rho ∧ P.h tO [rho, t] = some o.w ∧
    ∀ p l, pol.get p = some l → Mine l ∧ ∃ bad : List (List Bool), bad.length < l.th ∧
      ∀ q k, l.keys.get q = some k → q ∉ bad → Good k

abbrev Ans (W : Type) := (Nat × Nat × List (Out W)) × W
/-- A press on a text of the HOST's choice: it signs the leaf l and keeps kp, both read from that text. If l is truly a leaf of the account, the text keeps own addresses only. Or it keeps own addresses only, by a firmware constant. -/
def Pressed (P : Par W E) (Mine : HLeaf W → Prop) (own : Out W → Bool) (a : Ans W) : Prop :=
  ∃ lam kp r, press P kp lam r = some a ∧
    ((∀ o, kp o → own o) ∨ ∃ l, leafHash P l = some lam ∧ (Mine l → ∀ o, kp o → own o))
/-- No forgery in the run: evidence under a good key on a transaction's message came from a press. -/
def NoForge (P : Par W E) (Good : Nat × W → Prop) (log : List (Ans W)) (l : List (Item W E)) : Prop :=
  ∀ x, .tx x ∈ l → ∀ mu lam msg, hMu P x.eff = some mu → P.h tMsg [mu, lam] = some msg →
    ∀ i ∈ x.ins, ∀ q ∈ i.tris, ∀ alg, Good (alg, q.key) → ∀ y, P.vf y alg q.key msg q.ev → ∃ a ∈ log, a.2 = msg

def recv (own : Out W → Bool) : List (Item W E) → Nat
  | [] => 0
  | .tx x :: r => vO (x.outs.filter own) + recv own r
  | .cb o _ :: r => vO (o.filter own) + recv own r

theorem holdings (N : NoCol P) {Good Mine own} (A : Acct P Good Mine own) {log : List (Ans W)}
    (hl : ∀ a ∈ log, Pressed P Mine own a) {l s s' gone} (I : Inv P s gone) (F : NoForge P Good log l)
    (h : run P s l = some s') :
    ∃ used : List (Ans W), used ⊆ log ∧ (used.map (·.2)).Nodup ∧
      worth own s + recv own l ≤ worth own s' + (used.map (·.1.1)).sum ∧
      (used.map (·.1.2.1)).sum ≤ recv own l ∧
      ∀ a ∈ used, ∃ mu e, (∃ lam, P.h tMsg [mu, lam] = some a.2) ∧ hMu P e = some mu ∧ ∃ i ∈ e.ids, i ∉ gone := by
  induction l generalizing s gone with
  | nil => simp [run] at h; subst h; exact ⟨[], by simp, by simp, by simp [recv], by simp, by simp⟩
  | cons it r ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have F' : NoForge P Good log r := fun x hx => F x (List.mem_cons_of_mem _ hx)
    cases it with
    | cb o c =>
      obtain ⟨u, a, b, d, e, f⟩ := ih (close_inv N I h1) F' h2
      refine ⟨u, a, b, ?_, by simp only [recv]; omega, f⟩
      simp only [step, close, Option.bind_eq_some_iff] at h1
      obtain ⟨mu, _, h1⟩ := h1
      split at h1
      · simp only [Option.bind_eq_some_iff] at h1
        obtain ⟨s2, g1, g2⟩ := h1
        cases g2
        obtain ⟨_, t, _⟩ := file_spec P own g1
        simp only [worth, recv] at *; omega
      · cases h1
    | tx x =>
      have I1 := apply_inv N I h1
      obtain ⟨u, a, b, d, e, f⟩ := ih I1 F' h2
      have f' : ∀ a ∈ u, ∃ mu e, (∃ lam, P.h tMsg [mu, lam] = some a.2) ∧ hMu P e = some mu ∧ ∃ i ∈ e.ids, i ∉ gone :=
        fun a ha => let ⟨mu, e, g1, g2, i, g3, g4⟩ := f a ha
          ⟨mu, e, g1, g2, i, g3, fun hg => g4 (List.mem_append_right _ hg)⟩
      have key : ∀ en ∈ s.U, mine own en → en.id ∈ x.eff.ids →
          ∃ mu, ∃ a ∈ log, hMu P x.eff = some mu ∧
            ∃ lam, (∃ lf, Mine lf ∧ leafHash P lf = some lam) ∧
              P.h tMsg [mu, lam] = some a.2 := by
        intro en he ho hi
        have stay : en ∉ s1.U := fun k => I1.dis _ (List.mem_map_of_mem k) (List.mem_append_left _ hi)
        obtain ⟨pol, rho, t, hr, ht, quo⟩ := A (asOut en) ho
        rcases authority N h1 he hr ht with k | ⟨mu, msg, i, lf, g1, ⟨lam, g0, g2⟩, _, _, V, k, _⟩
        · exact absurd k stay
        · obtain ⟨mn, bad, hb, gd⟩ := quo _ _ V.mem
          obtain ⟨q, q1, q2, q3, q4⟩ := quorum V bad hb
          obtain ⟨a, a1, a2⟩ := F x (List.mem_cons_self ..) mu lam msg g1 g2 i k q q1 _ (gd _ _ q3 q2) _ q4
          exact ⟨mu, a, a1, g1, lam, ⟨lf, mn, g0⟩, a2 ▸ g2⟩
      by_cases hc : ∃ en ∈ s.U, mine own en ∧ en.id ∈ x.eff.ids
      · obtain ⟨en, he, ho, hi⟩ := hc
        obtain ⟨mu, an, a1, g1, lam, ⟨lf, mn, g0⟩, g2⟩ := key en he ho hi
        obtain ⟨lam', kp, rq, hp, sb⟩ := hl an a1
        obtain ⟨mu2, a', _, k2, k3, k4⟩ := loss P own h1
        have hv : an.1.1 = x.vin ∧ an.1.2.1 = vO (x.outs.filter kp) ∧ lam' = lam := by
          simp only [press, Option.bind_eq_some_iff] at hp
          obtain ⟨mu1, p1, msg1, p2, p3⟩ := hp
          cases p3
          have := (N.h p2 g2).2; simp at this; obtain ⟨e1, e2⟩ := this; subst e1
          simp only [hMu, Option.bind_eq_some_iff] at g1
          obtain ⟨_, _, k⟩ := g1
          obtain ⟨f1, _, f3, _⟩ := muOf_inj N p1 k
          simp only [Tx.eff] at f1 f3
          exact ⟨f1, by simp [f3], e2⟩
        have sub : ∀ o, kp o → own o := by
          rcases sb with sb | ⟨lf', g0', sb⟩
          · exact sb
          · rw [hv.2.2] at g0'
            exact sb (leafHash_inj N g0 g0' ▸ mn)
        have := vO_mono sub x.outs
        refine ⟨an :: u, by simp [a1, a], ?_, ?_, ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, b⟩
          obtain ⟨c, c1, c2⟩ := List.mem_map.mp hm
          obtain ⟨mu', e', ⟨_, j1⟩, j2, i, j3, j4⟩ := f c c1
          have c3 : c.2 = an.2 := c2
          rw [c3] at j1
          have := (N.h j1 g2).2; simp at this; obtain ⟨e1, _⟩ := this; subst e1
          rw [mu_inj N j2 g1] at j3
          exact j4 (List.mem_append_left _ j3)
        · simp only [recv, List.map_cons, List.sum_cons]; omega
        · simp only [recv, List.map_cons, List.sum_cons]; omega
        · intro c hc
          cases hc with
          | head => exact ⟨mu, _, ⟨lam, g2⟩, g1, en.id, hi, I.dis _ (List.mem_map_of_mem he)⟩
          | tail _ hc => exact f' c hc
      · have := paid own h1 fun e he ho hi => hc ⟨e, he, ho, hi⟩
        exact ⟨u, a, b, by simp only [recv]; omega, by simp only [recv]; omega, f'⟩
end Lane
/-! Liveness: honest openings pass, and nothing but a spend of an input or expiry blocks a lane payment. -/
set_option linter.deprecated false
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}

/-- Siblings along a position. -/
def sibs (P : Par W E) {α} (tag : Nat) (f : α → Option W) : Tree α → List Bool → Option (Path W)
  | .leaf _, [] => some []
  | .node l r, b :: p => (root P tag f (if b then l else r)).bind fun s =>
      (if b then sibs P tag f r p else sibs P tag f l p).bind fun q => some ((b, s) :: q)
  | _, _ => none

omit [DecidableEq W] in
/-- Whoever holds the tree can open any position. -/
theorem open_complete {α} {tag} {f : α → Option W} {t : Tree α} {r p a} (hr : root P tag f t = some r)
    (hg : t.get p = some a) : ∃ x q, f a = some x ∧ sibs P tag f t p = some q ∧ bits q = p ∧ climb P tag x q = some r := by
  induction t generalizing r p with
  | leaf b => cases p with
    | nil => simp [Tree.get] at hg; subst hg; exact ⟨r, [], hr, rfl, rfl, rfl⟩
    | cons _ _ => simp [Tree.get] at hg
  | node l s il is => cases p with
    | nil => simp [Tree.get] at hg
    | cons b p =>
      simp only [root, Option.bind_eq_some_iff] at hr
      obtain ⟨u, hu, v, hv, h⟩ := hr
      cases b with
      | true =>
        obtain ⟨x, q, a1, a2, a3, a4⟩ := is hv (by simpa [Tree.get] using hg)
        exact ⟨x, (true, u) :: q, a1, by simp [sibs, hu, a2], by simp [bits] at a3 ⊢; exact a3, by simp [climb, a4, h]⟩
      | false =>
        obtain ⟨x, q, a1, a2, a3, a4⟩ := il hu (by simpa [Tree.get] using hg)
        exact ⟨x, (false, v) :: q, a1, by simp [sibs, hv, a2], by simp [bits] at a3 ⊢; exact a3, by simp [climb, a4, h]⟩

theorem take_of_mem {U : List (Ent W)} {e} (nd : (U.map (·.id)).Nodup) (he : e ∈ U) :
    ∃ r, take e.id U = some (e, r) := by
  induction U with
  | nil => cases he
  | cons a t ih =>
    have nd' := List.nodup_cons.mp nd
    unfold take
    cases he with
    | head => simp
    | tail _ h =>
      have : a.id ≠ e.id := fun c => nd'.1 (List.mem_map.mpr ⟨e, h, c.symm⟩)
      obtain ⟨r, hr⟩ := ih nd'.2 h
      simp [this, hr]

theorem spend_ok {α} {idOf : α → W} {ok} {l : List α} {U : List (Ent W)} (nd : (U.map (·.id)).Nodup)
    (nl : (l.map idOf).Nodup) (g : α → Ent W) (h : ∀ a ∈ l, g a ∈ U ∧ (g a).id = idOf a ∧ ok (g a) a) :
    ∃ r, spend idOf ok l U = some (l.map g, r) := by
  induction l generalizing U with
  | nil => exact ⟨U, rfl⟩
  | cons a t ih =>
    obtain ⟨h1, h2, h3⟩ := h a (List.mem_cons_self ..)
    obtain ⟨r, hr⟩ := take_of_mem nd h1
    have pm := (take_mem hr).2
    have nl' := List.nodup_cons.mp nl
    obtain ⟨r', hr'⟩ := ih (U := r) (List.nodup_cons.mp ((pm.map (·.id)).symm.nodup nd)).2 nl'.2 fun b hb => by
      obtain ⟨k1, k2, k3⟩ := h b (List.mem_cons_of_mem _ hb)
      refine ⟨?_, k2, k3⟩
      rcases List.mem_cons.mp (pm.symm.subset k1) with c | c
      · exact absurd (List.mem_map.mpr ⟨b, hb, by rw [← k2, c, h2]⟩) nl'.1
      · exact c
    exact ⟨r', by simp [spend, ← h2, hr, h3, hr']⟩

theorem file_ok (N : NoCol P) {mu cb j} {l : List (Out W)} {s : St W} (pos : ∀ o ∈ l, o.v ≠ 0)
    (tot : ∀ k, j ≤ k → k < j + l.length → ∃ id, P.h tId [mu, P.num k] = some id)
    (fr : ∀ k id, j ≤ k → P.h tId [mu, P.num k] = some id → id ∉ s.U.map (·.id)) : ∃ s', file P mu cb j l s = some s' := by
  induction l generalizing j s with
  | nil => exact ⟨s, rfl⟩
  | cons o r ih =>
    have pos' : ∀ o ∈ r, o.v ≠ 0 := fun o h => pos o (List.mem_cons_of_mem _ h)
    have tot' : ∀ k, j + 1 ≤ k → k < j + 1 + r.length → ∃ id, P.h tId [mu, P.num k] = some id :=
      fun k a b => tot k (by omega) (by simp; omega)
    unfold file
    rw [if_neg (pos o (List.mem_cons_self ..))]
    split
    · obtain ⟨id, hid⟩ := tot j (Nat.le_refl _) (by simp)
      simp only [hid, Option.bind_some]
      rw [if_neg (fr j id (Nat.le_refl _) hid)]
      refine ih pos' tot' fun k id' a b c => ?_
      rcases List.mem_cons.mp c with c | c
      · have c' : id' = id := c
        subst c'
        have := (N.h b hid).2; simp at this; have := N.num this; omega
      · exact fr k id' (by omega) b c
    · exact ih pos' tot' fun k id' a b => fr k id' (by omega) b

/-- In any reachable state, a lane payment is valid once its inputs are unspent and
pass their own check, the sums fit and it has not expired. -/
theorem no_roadblock (N : NoCol P) {s : St W} {gone} (I : Inv P s gone) {x : Tx W E} {mu} (hm : hMu P x.eff = some mu)
    (g : In W E → Ent W) (ne : x.ins ≠ []) (np : x.up = 0 ∧ x.dn = 0 ∧ x.fee = 0)
    (nl : (x.ins.map (·.id)).Nodup) (hi : ∀ i ∈ x.ins, g i ∈ s.U ∧ (g i).id = i.id ∧ keyOk P s.ht mu (g i) i)
    (sum : vE (x.ins.map g) = x.vin ∧ vO x.outs ≤ x.vin) (ex : x.exp = 0 ∨ s.ht ≤ x.exp) (pos : ∀ o ∈ x.outs, o.v ≠ 0)
    (tot : ∀ k, k < x.outs.length → ∃ id, P.h tId [mu, P.num k] = some id) :
    ∃ s', apply P s x = some s' := by
  obtain ⟨r, hr⟩ := spend_ok I.nd nl g hi
  have nb : x.eff.bare = false := by
    cases hx : x.ins with
    | nil => exact absurd hx ne
    | cons _ _ => simp [Eff.bare, Tx.eff, hx]
  have hin : ∀ i ∈ x.eff.ids, i ∈ s.U.map (·.id) := by
    intro i h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨g b, (hi b hb).1, (hi b hb).2.1⟩
  simp only [apply, hm, hr, np.1, np.2.1, np.2.2, subOk, Nat.zero_le, if_true, Option.bind_some, nb, Nat.add_zero]
  rw [if_pos ⟨by simp, ex, sum.1, sum.2⟩]
  refine file_ok N pos (fun k _ b => tot k (by omega)) fun k id _ h hU => ?_
  refine fresh N I hm (by simp [nb]) hin h (.inr ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hU
  exact List.mem_map_of_mem ((spend_spec hr).1.subset (List.mem_append_right _ he))
end Lane
/-! What the recursive design's lane port owes: single use of every input id, funding, and the cap of the pool (CAP). -/
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}

def allIn : List (Item W E) → List W
  | [] => []
  | .tx x :: r => x.eff.ids ++ allIn r
  | .cb _ _ :: r => allIn r

theorem inputs_nodup (N : NoCol P) {s s' l gone} (I : Inv P s gone) (h : run P s l = some s') :
    (allIn l).Nodup ∧ ∀ i ∈ allIn l, i ∉ gone := by
  induction l generalizing s gone with
  | nil => simp [allIn]
  | cons it r ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    cases it with
    | cb o c => exact ih (close_inv N I h1) h2
    | tx x =>
      obtain ⟨a, b⟩ := ih (apply_inv N I h1) h2
      refine ⟨List.nodup_append.mpr ⟨apply_nodup I h1, a, fun i hi j hj e => b j hj (List.mem_append_left _ (e ▸ hi))⟩, fun i hi => ?_⟩
      rcases List.mem_append.mp hi with c | c
      · exact I.dis i (apply_inputs h1 i c)
      · exact fun g => b i c (List.mem_append_right _ g)

def minted : List (Out W) → Nat
  | [] => 0
  | o :: r => (if o.kind ≠ 0 then o.v else 0) + minted r

theorem file_get {mu cb j l s s'} (h : file P mu cb j l s = some s') :
    s'.B = s.B + minted l := by
  induction l generalizing j s with
  | nil => simp [file] at h; subst h; simp [minted]
  | cons o r ih =>
    unfold file at h
    split at h
    · cases h
    · split at h
      · rename_i hk
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨id, _, h2⟩ := h
        split at h2
        · cases h2
        · have := ih h2
          simp only [minted, hk] at this ⊢; simpa using this
      · rename_i k hk
        have a := ih h
        simp only [minted, hk] at a ⊢
        rw [a]; simp; omega

/-- Public flow (in, out) of the pool along a list of items. -/
def flow : List (Item W E) → Nat × Nat
  | [] => (0, 0)
  | .tx x :: r => (x.dn + minted x.outs + (flow r).1, x.up + x.fee + (flow r).2)
  | .cb o _ :: r => (minted o + (flow r).1, (flow r).2)

/-- CAP, no hypothesis: payments out and fees of the pool never exceed what it held and took in. -/
theorem cap {s s' l} (h : run P s l = some s') :
    s'.B + (flow l).2 = s.B + (flow l).1 := by
  induction l generalizing s with
  | nil => simp [run] at h; subst h; simp [flow]
  | cons it r ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have i := ih h2
    cases it with
    | tx x =>
      simp only [step, apply, Option.bind_eq_some_iff] at h1
      obtain ⟨mu, _, a, _, B, g1, g⟩ := h1
      split at g
      · have := file_get g; have := subOk_eq g1
        simp only [flow] at *; omega
      · cases g
    | cb o c =>
      simp only [step, close, Option.bind_eq_some_iff] at h1
      obtain ⟨mu, _, g⟩ := h1
      split at g
      · simp only [Option.bind_eq_some_iff] at g
        obtain ⟨s2, g1, g2⟩ := g
        cases g2
        have := file_get g1
        simp only [flow] at *; omega
      · cases g

/-- Funding: what enters the pool by a bundle is paid by entries that left U. -/
theorem funded {s s' x} (h : apply P s x = some s') : x.dn + vO x.outs ≤ x.vin + x.up ∧ x.vin ≤ vE s.U := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨mu, _, a, ha, B, _, g⟩ := h
  split at g
  · rename_i hc
    have := spend_vQ (fun _ => true) ha
    simp only [vQ_true] at this; omega
  · cases g
end Lane
/-! The seam to the recursive design's head: its id word must be coin x; mints are named by the signed section. -/
namespace Lane
variable {W E : Type} [DecidableEq W] {P : Par W E}
def coin (x : Tx W E) : Option W := x.ins.head?.map (·.id)
def coins : List (Item W E) → List W
  | [] => []
  | .tx x :: r => (coin x).toList ++ coins r
  | .cb _ _ :: r => coins r
omit [DecidableEq W] in
theorem coins_sub (l : List (Item W E)) : (coins l).Sublist (allIn l) := by
  induction l with
  | nil => exact .slnil
  | cons i r ih => cases i with
    | cb _ _ => exact ih
    | tx x =>
      refine List.Sublist.append ?_ ih
      show (coin x).toList.Sublist (x.ins.map (·.id))
      unfold coin; cases x.ins <;> simp
/-- No two heads carry one id; a head with no id has vin = 0 (coin_none). -/
theorem coins_once (N : NoCol P) {s s' l gone} (I : Inv P s gone) (h : run P s l = some s') : (coins l).Nodup :=
  (inputs_nodup N I h).1.sublist (coins_sub l)
theorem coin_none {s s' x} (h : apply P s x = some s') (c : coin x = none) : x.vin = 0 := by
  have e : x.ins = [] := by simpa [coin] using c
  simp only [apply, e, spend, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, a, ha, _, _, g⟩ := h
  cases ha; split at g
  · rename_i k; exact k.2.2.1.symm
  · cases g
theorem file_mints {mu cb j l s s'} (h : file P mu cb j l s = some s') : s'.mints = (l.filter (·.kind ≠ 0)).reverse ++ s.mints := by
  induction l generalizing j s with
  | nil => simp [file] at h; simp [h]
  | cons o r ih =>
    unfold file at h
    split at h
    · cases h
    · split at h <;> rename_i hk
      · obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h
        split at h2
        · cases h2
        · rw [ih h2]; simp [hk]
      · rw [ih h]; simp [hk]
/-- The mints listed are the section's, no more and no less. -/
theorem apply_mints {s s' x} (h : apply P s x = some s') : s'.mints = (x.outs.filter (·.kind ≠ 0)).reverse ++ s.mints := by
  simp only [apply, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, g⟩ := h
  split at g
  · have := file_mints g; exact this
  · cases g
omit [DecidableEq W] in
/-- An id binds its output: (kind, v, d, w). -/
theorem id_binds (N : NoCol P) {a b : Eff W} {mu mu' j j' id} (h : hMu P a = some mu) (h' : hMu P b = some mu')
    (g : P.h tId [mu, P.num j] = some id) (g' : P.h tId [mu', P.num j'] = some id) : a.outs[j]? = b.outs[j']? := by
  have := (N.h g g').2; simp at this
  obtain ⟨e, f⟩ := this; subst e; rw [mu_inj N h h', N.num f]
end Lane
