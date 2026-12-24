import GyreHelped.Links.Witness.Relay.Steps
import GyreHelped.Links.Witness.Relay.Trace
import GyreHelped.Links.Witness.PlayLike
/-! # The relay on real links follows the stages of a batch or a key generation

At each stage the processes on real links stand where the helpers of the record stand and have read the streams of the table. So they
send what the stage names, each test of MACs passes on the MACs that were sent, and each reads the coin that the relay read
(`Row.follows`). -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open GyreHelped.Engine.Witness (Crew Desk Seats Fix Off ptsOf opens_ptsOf polysOf_ptsOf proc_dealt proc_taken lanesOf_ofFn)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S k : ℕ} {α β γ : Type}

/-- The counts of the record fit its view. -/
def Tidy (D : Desk p k) : Prop := D.gs.length = takesIn D.V ∧ D.gs.length ≤ D.cs.length ∧ D.cs.length = dealsIn D.V
theorem Tidy.counted {D : Desk p k} (h : Tidy D) (Cw : Crew p L k) (w j) : Engine.Counted (Cw.proc w D j) :=
  ⟨by simpa [Crew.proc] using h.1, by simpa [Crew.proc] using h.1, by simpa [Crew.proc, ← h.1] using h.2.1,
    by simpa [Crew.proc, ← h.1] using h.2.1, fun _ => ⟨by simpa [Crew.proc] using h.2.2, h.2.2⟩⟩
theorem Tidy.next {D : Desk p k} (h : Tidy D) {e : Input k} (h1 : e ≠ .taken) (h2 : e ≠ .dealt) (l) : Tidy { D.next e with last := l } := by
  cases e <;> first | exact (h1 rfl).elim | exact (h2 rfl).elim | simpa [Tidy, Desk.next, Engine.takesIn_snoc, dealsIn_snoc] using h

/-- All that stays fixed along a batch or a key generation on real links: the table, the links and the game's parameters; the crew of the
ideal game; the name of the batch, if any, and its digests; where the state holds the processes, the text of an echo and what a dealing
sends; the public key that a pass names, if any; and what the steps keep and make. -/
structure Row (p : Setup) (L : Layer.LockField) (κ : Capsule Key) (S k : ℕ) (α : Type) where
  (C : Choice p L κ S) (σ : Fin S) (r : Run p) (rid : Digest) (B : Wires p L κ) (cap : ℕ) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
  (Cw : Crew p L k) (F : Seats Cw α) (w : Engine.Witness.Own p L) (O : Fix p L) (name : Option Digest) (node : Digest → Input k → Node p) (d₀ : Digest)
  (get : State p L → List (Proc p L k)) (text : Option Digest → Digest → Text p)
  (sent : Fin p.M → Proc p L k → Proc p L k → Deal.Count → List (List Fq)) (pub : α → Option (Rho × Vec 6 Fq))
  (Keeps : State p L → State p L → Prop) (Born : State p L → Prop) (Last : Engine.Proc p k → Fin p.M → Sent p → Prop)
namespace Row
variable (X : Row p L κ S k α)
abbrev ω : Table p L := X.C.table X.σ X.r X.rid
abbrev pid (j : Fin p.M) : PId := X.F.mk' (X.F.idx j)
abbrev dg (V : List (Input k)) : Digest := X.C.chain X.node X.d₀ V
abbrev spot (D : Desk p k) (j : Fin p.M) : Plan k Fq α := nodeAt X.F X.w X.ω D j
abbrev move (n : ℕ) (st : Step p) (s : State p L) := step X.C X.cap X.H X.E X.sl (.step (X.F.mk' n) st) (s, X.B)
/-- The name of the key after an echo. -/
def named (kid : Option Digest) (d : Digest) : Plan k Fq α → Option Digest
  | .pass a => ((X.pub a).map fun pk => X.C.digest (.kid X.r d pk)).or kid
  | _ => kid
/-- The process `x` stands where helper `j` of the record stands. -/
structure Like (D : Desk p k) (kid : Option Digest) (j : Fin p.M) (x : Proc p L k) : Prop where
  alike : Alike X.ω X.Cw.dealing (X.Cw.proc X.w D j) x
  rid : x.rid = X.name
  kid : x.kid = kid
  dg : x.dg = X.dg D.V
  own : x.rid = none → x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = X.ω.key x.core.run i) ∧
    ∀ a, x.core.party = .inl a → x.blind = X.ω.blind x.core.run a
/-- One step sets process `n` and keeps the rest. -/
def To (s : State p L) (n : ℕ) (y : Proc p L k) (s' : State p L) : Prop := X.get s' = (X.get s).set n y ∧ X.Keeps s s'
/-- Steps of the helpers keep the rest. -/
def On (s s' : State p L) : Prop := X.Keeps s s' ∧ ∀ n, (∀ j, X.F.idx j ≠ n) → (X.get s')[n]? = (X.get s)[n]?
/-- What the steps of a process do. -/
structure Ok : Prop where
  ok : p.Ok
  good : p.Ch = ∅ ∧ p.Cs = ∅
  meets : X.C.Meets X.σ X.r
  tied : ∀ j, X.C.Tied X.σ X.r X.B (.inl j)
  base : ∀ j, (X.Cw.base j).party = .inl j ∧ (X.Cw.base j).run = X.r
  deal : X.name = none ∧ X.Cw.dealing = .inr () ∨ X.name = some X.rid ∧ X.Cw.dealing.isLeft
  inj : Injective X.F.idx
  refl : ∀ s, X.Keeps s s
  trans : ∀ s s' s'', X.Keeps s s' → X.Keeps s' s'' → X.Keeps s s''
  born : ∀ s s', X.Keeps s s' → X.Born s → X.Born s'
  coin : ∀ V t, Off (X.C.plain (.coin (X.dg V) t)) → X.O (.coin (X.Cw.coinIn (Input.hashed V) t)) = X.C.plain (.coin (X.dg V) t)
  plain : ∀ s n x D kid j st, (X.get s)[n]? = some x → X.Like D kid j x → Tidy D → st ≠ .echo →
    (st = .send → ∀ v f, X.spot D j ≠ .sealed v f) → ∀ o y, exec (op X.C) (stepProc (fun _ => True) (X.F.mk' n) j X.node (X.text kid x.dg)
      (X.sent j x) [] (X.spot D j) st x) X.B = ((o, y), X.B) → ∃ s', X.move n st s = (o, s', X.B) ∧ X.To s n y s'
  dealt : ∀ x D kid j c, X.Like D kid j x → X.sent j x (Proc.read X.ω X.Cw.dealing x true) c = dealtBy X.F X.w X.ω D c j
  echo : ∀ s n x D kid j c, (X.get s)[n]? = some x → X.Like D kid j x → Tidy D → X.spot D j = .echo c → ∃ o s', X.move n .echo s = (o, s', X.B) ∧
    X.To s n { x with kid := X.named kid x.dg c, made := D.V.length :: x.made } s' ∧
    o.1 = X.F.echoOut (X.w.tab X.ω (.inl j)) (X.Cw.proc X.w D j) ∧
    (∀ b, o.2 (.inl b) = macsOf X.C X.σ X.r j (X.text (X.named kid x.dg c) x.dg) (.inl b)) ∧ X.Last (X.Cw.proc X.w D j) j o
  send : ∀ s n x D kid j v f, (X.get s)[n]? = some x → X.Like D kid j x → Tidy D → X.spot D j = .sealed v f → X.name = none ∧ ∃ s',
    X.move n .send s = (([v.map (·.1)], macsOf X.C X.σ X.r j (.sealed X.r x.dg (v.map (·.1)))), s', X.B) ∧
    X.To s n { x with made := D.V.length :: x.made } s' ∧ X.Born s'
/-- The helpers' processes meet `P`. -/
def All (s : State p L) (P : Fin p.M → Proc p L k → Prop) : Prop := ∀ j, ∃ x, (X.get s)[X.F.idx j]? = some x ∧ P j x
/-- The relay's record and the processes follow the record of the stage. -/
structure Sync (D : Desk p k) (R : Ledger p) (kid : Option Digest) (s : State p L) : Prop where
  tidy : Tidy D
  mail : R.mail = D.mail
  dg : R.dg = X.dg D.V
  procs : X.All s (X.Like D kid)
  born : (∃ ps, Input.sealed ps ∈ D.V) → X.Born s
  last : ∀ W, D.V = W ++ [.echoed] → R.before = X.dg W ∧ ∀ j, (R.last j).1 = X.F.echoOut (X.w.tab X.ω (.inl j)) (X.Cw.proc X.w { D with V := W } j) ∧
    X.Last (X.Cw.proc X.w { D with V := W } j) j (R.last j) ∧
    ∀ a, X.spot { D with V := W } j = .echo (.pass a) → ∀ pk ∈ X.pub a, kid = some (X.C.digest (.kid X.r (X.dg W) pk))

variable {X} (hX : X.Ok) {D D' : Desk p k} {kid : Option Digest} {j : Fin p.M} {x : Proc p L k} {s s' s'' : State p L} {R : Ledger p}
theorem Like.core (h : X.Like D kid j x) : x.core.party = (X.Cw.base j).party ∧ x.core.run = (X.Cw.base j).run ∧ x.core.view = D.V ∧
    x.core.halted = false ∧ x.core.dealNamed.length = D.cs.length := by
  obtain ⟨dn, tn, e, h1, -⟩ := h.alike.core
  rw [e]; exact ⟨rfl, rfl, rfl, rfl, by simpa [Crew.proc] using h1⟩
theorem Like.made (h : X.Like D kid j x) (kid' m) : X.Like D kid' j { x with kid := kid', made := m } :=
  ⟨⟨h.alike.core, ⟨h.alike.streams.out, h.alike.streams.inn⟩⟩, h.rid, rfl, h.dg, h.own⟩
theorem took_dg (h : x.dg = X.dg D.V) (i) : (Proc.took X.C X.node x i).dg = X.dg (D.V ++ [i]) := by
  rw [dg, chain_snoc, ← dg, ← h]; cases i <;> rfl
theorem Like.next (h : X.Like D kid j x) (e l) : X.Like { D.next e with last := l } kid j (Proc.took X.C X.node x e) := by
  obtain ⟨dn, tn, c, h1, h2⟩ := h.alike.core
  exact ⟨⟨⟨dn, tn, by simp only [Proc.took, c]; rfl, h1, h2⟩, ⟨h.alike.streams.out, h.alike.streams.inn⟩⟩, h.rid, h.kid, took_dg h.dg e, h.own⟩
theorem Like.dealt (h : X.Like D kid j x) (c ys) : X.Like (X.Cw.dealt D c ys) kid j (Proc.took X.C X.node { Proc.read X.ω X.Cw.dealing x true with
    core := { (Proc.read X.ω X.Cw.dealing x true).core with counts := x.core.counts ++ [c] } } .dealt) := by
  obtain ⟨dn, tn, e, h1, h2⟩ := h.alike.core
  have t := read_true h.alike.streams true
  refine ⟨⟨⟨(Proc.read X.ω X.Cw.dealing x true).core.dealNamed, tn, ?_, ?_, ?_⟩, ⟨t.out, t.inn⟩⟩, h.rid, h.kid,
    took_dg (D := D) (by exact h.dg) _, fun q _ => ?_⟩
  · rw [proc_dealt]; simp only [Proc.took, Proc.read, if_true, e]; rfl
  · rw [proc_dealt]; simp [Proc.read, e, h1]
  · rw [proc_dealt]; exact h2
  replace q : x.rid = none := q
  by_cases c : x.core.dealNamed = []
  · simp only [Proc.took, Proc.read, q, c, if_true, and_self]
    exact ⟨fun i hi => by rw [show holderOf x.core.party = some i from hi]; rfl, fun a ha => by rw [ha]; rfl⟩
  · simpa only [Proc.took, Proc.read, c, if_true, and_false, if_false] using h.own q c
theorem Like.taken (h : X.Like D kid j x) : X.Like D.taken kid j (Proc.took X.C X.node { Proc.read X.ω X.Cw.dealing x false with
    core := { (Proc.read X.ω X.Cw.dealing x false).core with got := x.core.got ++ [fun a => D.mail a j] } } .taken) := by
  obtain ⟨dn, tn, e, h1, h2⟩ := h.alike.core
  have t := read_true h.alike.streams false
  refine ⟨⟨⟨dn, (Proc.read X.ω X.Cw.dealing x false).core.takeNamed, ?_, ?_, ?_⟩, ⟨t.out, t.inn⟩⟩, h.rid, h.kid,
    took_dg (D := D) (by exact h.dg) _, h.own⟩
  · rw [proc_taken]; simp only [Proc.took, Proc.read, Bool.false_eq_true, if_false, e]; rfl
  · rw [proc_taken]; exact h1
  · rw [proc_taken]; simp [Proc.read, e, h2]
include hX
theorem Ok.party (h : X.Like D kid j x) : x.core.party = .inl j := h.core.1.trans (hX.base j).1
theorem Ok.seated (h : X.Like D kid j x) : Seated X.C X.σ X.r X.rid X.Cw.dealing X.B x :=
  ⟨hX.meets, h.core.2.1.trans (hX.base j).2, hX.party h ▸ hX.tied j, h.rid ▸ hX.deal⟩
theorem Ok.held (h : X.Like D kid j x) (t : Tidy D) (i) :
    x.held D.V i = (X.Cw.proc X.w D j).held (X.w.tab X.ω (.inl j)) X.Cw.dealing D.V i := by
  obtain ⟨dn, tn, e, h1, h2⟩ := h.alike.core
  rw [Engine.Witness.Own.tab_honest (by simp [hX.good.1]), held_tie x none D.V i h.alike.streams (by simp [hX.party h]) (Witness.good hX.good _)
    (e ▸ counted_swap (t.counted ..) h1 h2) (by rw [h.core.2.2.1]), ← held_swap hX.good (X.Cw.proc X.w D j) (dn.map mask) (tn.map mask) none false]
  simp only [Proc.ideal, Proc.face, e]
theorem Ok.on_trans (h : X.On s s') (h' : X.On s' s'') : X.On s s'' :=
  ⟨hX.trans _ _ _ h.1 h'.1, fun n hn => (h'.2 n hn).trans (h.2 n hn)⟩

/-- One step of each helper, in turn. -/
theorem Ok.all {P Q : Fin p.M → Proc p L k → Prop} {A : Fin p.M → Sent p → Prop} {Z : Prop} {st : Fin p.M → Step p} (hs : X.All s P)
    (h : ∀ j s₁ x, (X.get s₁)[X.F.idx j]? = some x → P j x → ∃ o y s₂, X.move (X.F.idx j) (st j) s₁ = (o, s₂, X.B) ∧
      X.To s₁ (X.F.idx j) y s₂ ∧ Q j y ∧ A j o ∧ (Z → X.Born s₂)) :
    ∃ ys s', Runs X.C X.B X.cap X.H X.E X.sl (steps X.pid st) s ys s' ∧ X.On s s' ∧ X.All s' Q ∧ (∀ j, A j (ys j)) ∧ (Z → X.Born s') := by
  have := exec_loop (h := step X.C X.cap X.H X.E X.sl) (f := fun j => play (.step (X.pid j) (st j)))
    (fun m u => u.2 = X.B ∧ X.On s u.1 ∧ ∀ j : Fin p.M, m ≤ j.val → ∃ x, (X.get u.1)[X.F.idx j]? = some x ∧ P j x)
    (fun j o u => A j o ∧ (Z → X.Born u.1) ∧ ∃ y, (X.get u.1)[X.F.idx j]? = some y ∧ Q j y) (fun i ⟨s₁, B⟩ ⟨a0, a1, a2⟩ => by
      obtain rfl : B = X.B := a0
      obtain ⟨x, hx, hP⟩ := a2 i le_rfl
      obtain ⟨o, y, s₂, e, ⟨t1, t2⟩, q, a, z⟩ := h i s₁ x hx hP
      have other (n : ℕ) (hn : X.F.idx i ≠ n) : (X.get s₂)[n]? = (X.get s₁)[n]? := by rw [t1, List.getElem?_set_ne hn]
      rw [run_play, show step _ _ _ _ _ _ _ = _ from e]
      refine ⟨⟨rfl, hX.on_trans a1 ⟨t2, fun n hn => other n (hn i)⟩, fun j hj => ?_⟩,
        ⟨a, z, y, by rw [t1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], q⟩, fun j hj b ⟨c1, c2, c3⟩ =>
          ⟨c1, fun z => hX.born _ _ t2 (c2 z), by rw [other _ fun e => hj.ne' (hX.inj e)]; exact c3⟩⟩
      rw [other _ fun e => by have := hX.inj e; subst this; omega]
      exact a2 j (by omega)) (s := (s, X.B)) ⟨rfl, ⟨hX.refl s, fun _ _ => rfl⟩, fun j _ => hs j⟩
  obtain ⟨⟨a1, a2, -⟩, a3⟩ := this
  exact ⟨_, _, Prod.ext rfl (Prod.ext rfl a1), a2, fun j => (a3 j).2.2, fun j => (a3 j).1,
    (a3 ⟨0, by have := hX.ok.1.2.2.1; omega⟩).2.1⟩
/-- One plain step of each helper. -/
theorem Ok.plains {P Q : Fin p.M → Proc p L k → Prop} {out : Fin p.M → Sent p} {st : Fin p.M → Step p} (t : Tidy D) (hs : X.All s P)
    (hP : ∀ j x, P j x → X.Like D kid j x) (h1 : ∀ j, st j ≠ .echo) (h2 : ∀ j, st j = .send → ∀ v f, X.spot D j ≠ .sealed v f)
    (h : ∀ j x, P j x → ∃ y, exec (op X.C) (stepProc (fun _ => True) (X.pid j) j X.node (X.text kid x.dg) (X.sent j x) [] (X.spot D j)
      (st j) x) X.B = ((out j, y), X.B) ∧ Q j y) :
    ∃ s', Runs X.C X.B X.cap X.H X.E X.sl (steps X.pid st) s out s' ∧ X.On s s' ∧ X.All s' Q := by
  obtain ⟨ys, s', a, b, c, d, -⟩ := hX.all (Q := Q) (A := fun j o => o = out j) (Z := False) (st := st) hs fun j s₁ x hx a => by
    obtain ⟨y, e, q⟩ := h j x a
    obtain ⟨s₂, e', u⟩ := hX.plain s₁ _ x D kid j _ hx (hP j x a) t (h1 j) (h2 j) _ _ e
    exact ⟨_, y, s₂, e', u, q, rfl, False.elim⟩
  exact ⟨s', funext d ▸ a, b, c⟩
theorem Ok.sync (h : X.Sync D R kid s) (ho : X.On s s') {R' e} (hV : D'.V = D.V ++ [e]) (h1 : e ≠ .echoed) (t : Tidy D')
    (h2 : (∃ ps, e = .sealed ps) → X.Born s') (m : R'.mail = D'.mail) (d : R'.dg = X.dg D'.V) (a : X.All s' (X.Like D' kid)) :
    X.Sync D' R' kid s' := by
  refine ⟨t, m, d, a, fun ⟨ps, hps⟩ => ?_, fun W hW => (h1 (List.append_inj_right' (hV.symm.trans hW) rfl |> List.cons.inj).1).elim⟩
  rw [hV, List.mem_append, List.mem_singleton] at hps
  exact hps.elim (fun h' => hX.born _ _ ho.1 (h.born ⟨ps, h'⟩)) fun h' => h2 ⟨ps, h'.symm⟩

/-- **The relay on real links follows the stages**, if no coin that it reads falls on a node. -/
theorem Ok.follows {g : Fin p.M → β → α} (gs : β → γ) (hpub : ∀ i j b, X.pub (g i b) = X.pub (g j b)) {c b}
    (h : Trace X.F X.w X.ω X.O g c D b D') (hs : X.Sync D R kid s)
    (hN : Never X.C X.cap X.H X.E X.sl onNode (drive X.node X.pid X.Cw.hold (c.map (fun _ => ()) gs) R) (s, X.B)) :
    ∃ R' kid' s', Runs X.C X.B X.cap X.H X.E X.sl (drive X.node X.pid X.Cw.hold (c.map (fun _ => ()) gs) R) s (some (gs b), R') s' ∧
      X.On s s' ∧ X.Sync D' R' kid' s' ∧ ∀ j, X.spot D' j = .pass (g j b) := by
  have hash (x : Node p) (s) : Runs X.C X.B X.cap X.H X.E X.sl (hashOf x) s (X.C.digest x) s := rfl
  have snoc {D : Desk p k} {R : Ledger p} (e : R.dg = X.dg D.V) (i : Input k) (hi : ∀ r, i ≠ .coin r) :
      X.C.digest (X.node R.dg i) = X.dg (D.V ++ [i]) := by
    rw [dg, chain_snoc, ← dg, ← e]; cases i <;> first | rfl | exact (hi _ rfl).elim
  induction h generalizing R kid s with
  | pass h => exact ⟨R, kid, s, rfl, ⟨hX.refl s, fun _ _ => rfl⟩, hs, h⟩
  | @deal r n c D b D' hn _ ih =>
    simp only [Plan.map, drive] at hN ⊢
    obtain ⟨s₁, d₁, o₁, a₁⟩ := hX.plains (st := fun _ => .deal) (out := fun j => (dealtBy X.F X.w X.ω D ⟨r, n⟩ j, 0)) hs.tidy hs.procs
      (fun _ _ h => h) (by simp) (by simp) fun j x h => by
        obtain ⟨c', e⟩ := hn j
        exact ⟨_, by rw [show X.spot D j = _ from e, at_deal (hX.seated h) h.core.2.2.2.1, hX.dealt x D kid j _ h], h.dealt _ (dealtBy X.F X.w X.ω D ⟨r, n⟩)⟩
    obtain ⟨R', kid', s', d, o, a⟩ := ih (hX.sync hs o₁ rfl (by simp)
      (by simpa [Tidy, Crew.dealt, Engine.takesIn_snoc, dealsIn_snoc] using ⟨hs.tidy.1, by have := hs.tidy.2.1; omega, hs.tidy.2.2⟩)
      (by simp) rfl (snoc hs.dg _ (by simp)) a₁) ((hash ..).after (d₁.after hN))
    exact ⟨R', kid', s', d₁.bind ((hash ..).bind d), hX.on_trans o₁ o, a⟩
  | @take c D b D' lt hn _ ih =>
    simp only [Plan.map, drive, hs.mail] at hN ⊢
    obtain ⟨s₁, d₁, o₁, a₁⟩ := hX.plains (st := fun j => .take fun a => D.mail a j) (out := fun _ => ([], 0)) hs.tidy hs.procs
      (fun _ _ h => h) (by simp) (by simp) fun j x h => by
        obtain ⟨c', e⟩ := hn j
        exact ⟨_, by rw [show X.spot D j = _ from e, at_take (hX.seated h) h.core.2.2.2.1], h.taken⟩
    obtain ⟨R', kid', s', d, o, a⟩ := ih (hX.sync hs o₁ rfl (by simp)
      (by simpa [Tidy, Desk.taken, Engine.takesIn_snoc, dealsIn_snoc] using ⟨hs.tidy.1, lt, hs.tidy.2.2⟩)
      (by simp) rfl (snoc hs.dg _ (by simp)) a₁) ((hash ..).after (d₁.after hN))
    exact ⟨R', kid', s', d₁.bind ((hash ..).bind d), hX.on_trans o₁ o, a⟩
  | @echo c D b D' hn _ ih =>
    simp only [Plan.map, drive] at hN ⊢
    choose c' hc h₁ h₂ using hn
    obtain ⟨kid₁, hk⟩ : ∃ kid₁, ∀ j, X.named kid (X.dg D.V) (c' j) = kid₁ := by
      by_cases q : ∃ a, c = .pass a
      · obtain ⟨a, q⟩ := q
        exact ⟨_, fun j => by rw [h₁ j a q, named, hpub j ⟨0, by have := hX.ok.1.2.2.1; omega⟩]⟩
      · refine ⟨kid, fun j => ?_⟩
        have := h₂ j fun a e => q ⟨a, e⟩
        cases e : c' j <;> first | rfl | exact (this _ e).elim
    obtain ⟨ys, s₁, d₁, o₁, a₁, b₁, -⟩ := hX.all (st := fun _ => .echo) (Z := False)
      (Q := fun j y => X.Like D kid₁ j y ∧ D.V.length ∈ y.made) (A := fun j o => o.1 = X.F.echoOut (X.w.tab X.ω (.inl j)) (X.Cw.proc X.w D j) ∧
        (∀ b, o.2 (.inl b) = macsOf X.C X.σ X.r j (X.text kid₁ (X.dg D.V)) (.inl b)) ∧ X.Last (X.Cw.proc X.w D j) j o) hs.procs
      fun j s₁ x hx h => by
        obtain ⟨o, s₂, e, u, q⟩ := hX.echo s₁ _ x D kid j _ hx h hs.tidy (hc j)
        rw [h.dg, hk] at u q
        exact ⟨o, _, s₂, e, u, ⟨h.dg ▸ h.made .., List.mem_cons_self⟩, q, False.elim⟩
    obtain ⟨s₂, d₂, o₂, a₂⟩ := hX.plains (st := fun j => .pass fun b => (ys b).2 (.inl j)) (out := fun _ => ([], 0)) hs.tidy a₁
      (fun _ _ h => h.1) (by simp) (by simp) fun j x h => ⟨_, by
        rw [show X.spot D j = _ from hc j, at_pass (hX.seated h.1) (hX.party h.1) h.1.core.2.2.2.1 (h.1.core.2.2.1 ▸ h.2) fun b hb => by
          rw [(b₁ b).2.1, h.1.dg]; exact if_pos ⟨rfl, fun q => hb (Sum.inl.inj q).symm⟩],
        h.1.next _ fun j => X.F.echoOut (X.w.tab X.ω (.inl j)) (X.Cw.proc X.w D j)⟩
    have ho := hX.on_trans o₁ o₂
    obtain ⟨R', kid', s', d, o, a⟩ := ih (R := { R with dg := X.C.digest (X.node R.dg .echoed), before := R.dg, last := ys })
      ⟨hs.tidy.next (by simp) (by simp) _, hs.mail, snoc hs.dg _ (by simp), a₂,
        fun ⟨ps, hps⟩ => hX.born _ _ ho.1 (hs.born ⟨ps, by simpa [Desk.next] using hps⟩), fun W hW => by
          obtain rfl : D.V = W := List.append_inj_left' hW rfl
          refine ⟨hs.dg, fun j => ⟨(b₁ j).1, (b₁ j).2.2, fun a e pk hpk => ?_⟩⟩
          rw [← hk j, show c' j = .pass a from Plan.echo.inj ((hc j).symm.trans e), named, Option.mem_def.1 hpk]
          rfl⟩ ((hash ..).after (d₂.after (d₁.after hN)))
    exact ⟨R', kid', s', d₁.bind (d₂.bind ((hash ..).bind d)), hX.on_trans ho o, a⟩
  | @coin t c D b D' hn _ ih =>
    obtain ⟨mail, _, before, last⟩ := R
    obtain rfl : _ = X.dg D.V := hs.dg
    simp only [Plan.map, drive] at hN ⊢
    have e := hX.coin D.V t (not_not.1 (of_decide_eq_false hN.1))
    have d₀ : Runs X.C X.B X.cap X.H X.E X.sl (play (.oracle (.coin (X.dg D.V) t))) s (X.C.plain (.coin (X.dg D.V) t)) s := rfl
    rw [e] at ih
    obtain ⟨s₁, d₁, o₁, a₁⟩ := hX.plains (st := fun _ => .toss) (out := fun _ => ([], 0)) hs.tidy hs.procs
      (fun _ _ h => h) (by simp) (by simp) fun j x h => by
        obtain ⟨c', e⟩ := hn j
        exact ⟨_, by rw [show X.spot D j = _ from e, at_toss h.core.2.2.2.1, h.dg], h.next _ D.last⟩
    obtain ⟨R', kid', s', d, o, a⟩ := ih (hX.sync hs o₁ rfl (by simp) (hs.tidy.next (by simp) (by simp) _) (by simp) hs.mail
      (show X.dg D.V = X.dg (D.V ++ [_]) by rw [dg, dg, chain_snoc]; rfl) a₁) (d₁.after (d₀.after hN))
    exact ⟨R', kid', s', d₀.bind (d₁.bind d), hX.on_trans o₁ o, a⟩
  | @list v c D b D' hv hn _ ih =>
    simp only [Plan.map, drive] at hN ⊢
    choose c' hc using hn
    obtain ⟨s₁, d₁, o₁, a₁⟩ := hX.plains (st := fun _ => .send) (out := fun j => ([ptsOf v j], 0)) hs.tidy hs.procs (fun _ _ h => h) (by simp)
      (fun j _ _ _ q => by cases (hc j).symm.trans q) fun j x h =>
        ⟨_, by rw [show X.spot D j = _ from hc j, at_list h.core.2.2.2.1, List.map_map]; rfl, h⟩
    obtain ⟨s₂, d₂, o₂, a₂⟩ := hX.plains (st := fun _ => .lists (ptsOf v)) (out := fun _ => ([], 0)) hs.tidy a₁ (fun _ _ h => h) (by simp)
      (by simp) fun j x h => ⟨_, by
        rw [show X.spot D j = _ from hc j, at_lists h.core.2.2.2.1 (opens_ptsOf hv j), List.length_map, polysOf_ptsOf hX.ok hv],
        h.next _ D.last⟩
    have ho := hX.on_trans o₁ o₂
    have hN' := d₂.after (d₁.after hN)
    refine (ih (R := { R with dg := X.C.digest (X.node R.dg (.listed (v.map (·.1)))) }) (hX.sync hs ho rfl (by simp)
      (hs.tidy.next (by simp) (by simp) _) (by simp) hs.mail (snoc hs.dg _ (by simp)) a₂) ?_).imp
      fun R' => .imp fun kid' => .imp fun s' h => ⟨d₁.bind (d₂.bind ?_), hX.on_trans ho h.2.1, h.2.2⟩
    all_goals simp only [List.headD_cons, List.length_map, polysOf_ptsOf hX.ok hv] at hN' ⊢
    exacts [(hash ..).after hN', (hash ..).bind h.1]
  | @sealed v c D b D' hv hn _ ih =>
    simp only [Plan.map, drive] at hN ⊢
    choose c' hc using hn
    have e (j : Fin p.M) : (v.map (Prod.map (evalAt (helperPt j)) id)).map (·.1) = ptsOf v j := by rw [List.map_map]; rfl
    obtain ⟨ys, s₁, d₁, o₁, a₁, b₁, z⟩ := hX.all (st := fun _ => .send) (Z := True)
      (Q := fun j y => X.Like D kid j y ∧ D.V.length ∈ y.made ∧ X.name = none)
      (A := fun j o => o = ([ptsOf v j], macsOf X.C X.σ X.r j (.sealed X.r (X.dg D.V) (ptsOf v j)))) hs.procs fun j s₁ x hx h => by
        obtain ⟨q, s₂, e', u, z⟩ := hX.send s₁ _ x D kid j _ _ hx h hs.tidy (hc j)
        exact ⟨_, _, s₂, e', u, ⟨h.kid ▸ h.made .., List.mem_cons_self, q⟩, by rw [e, h.dg], fun _ => z⟩
    obtain rfl := funext b₁
    obtain ⟨s₂, d₂, o₂, a₂⟩ := hX.plains (st := fun j => .sealed (ptsOf v) fun b => macsOf X.C X.σ X.r b (.sealed X.r (X.dg D.V) (ptsOf v b)) (.inl j))
      (out := fun _ => ([], 0)) hs.tidy a₁ (fun _ _ h => h.1) (by simp) (by simp) fun j x h => ⟨_, by
        rw [show X.spot D j = _ from hc j, at_sealed (hX.seated h.1) (hX.party h.1) h.1.core.2.2.2.1 (h.1.rid.trans h.2.2)
          (h.1.core.2.2.1 ▸ h.2.1) (opens_ptsOf hv j) fun b hb => by
            rw [h.1.dg]; exact if_pos ⟨rfl, fun q => hb (Sum.inl.inj q).symm⟩, List.length_map, polysOf_ptsOf hX.ok hv], h.1.next _ D.last⟩
    have ho := hX.on_trans o₁ o₂
    have hN' := d₂.after (d₁.after hN)
    refine (ih (R := { R with dg := X.C.digest (X.node R.dg (.sealed (v.map (·.1)))) }) (hX.sync hs ho rfl (by simp)
      (hs.tidy.next (by simp) (by simp) _) (fun _ => hX.born _ _ o₂.1 (z trivial)) hs.mail
      (snoc hs.dg _ (by simp)) a₂) ?_).imp fun R' => .imp fun kid' => .imp fun s' h => ⟨d₁.bind (d₂.bind ?_), hX.on_trans ho h.2.1, h.2.2⟩
    all_goals simp only [List.headD_cons, List.length_map, polysOf_ptsOf hX.ok hv] at hN' ⊢
    exacts [(hash ..).after hN', (hash ..).bind h.1]
  | @«show» v c o D b D' hn hlen e _ ih =>
    simp only [Plan.map, drive] at hN ⊢
    choose c' hc using hn
    obtain ⟨s₁, d₁, o₁, a₁⟩ := hX.plains (st := fun _ => .send)
      (out := fun j => (shownBy X.Cw X.w X.ω D (v.map (Show.map (evalAt (helperPt j)))) j, 0)) hs.tidy hs.procs (fun _ _ h => h) (by simp)
      (fun j _ _ _ q => by cases (hc j).symm.trans q) fun j x h =>
        ⟨_, by rw [show X.spot D j = _ from hc j, at_show h.core.2.2.2.1, h.core.2.2.1, hX.held h hs.tidy], h⟩
    obtain ⟨s₂, d₂, o₂, a₂⟩ := hX.plains (st := fun _ => .shown (o.map List.ofFn)) (out := fun _ => ([], 0)) hs.tidy a₁ (fun _ _ h => h)
      (by simp) (by simp) fun j x h => ⟨_, by
        rw [show X.spot D j = _ from hc j, at_shown h.core.2.2.2.1 (by simpa using hlen), lanesOf_ofFn], h.next _ D.last⟩
    have ho := hX.on_trans o₁ o₂
    have hN' := d₁.after hN
    refine (ih (R := { R with dg := X.C.digest (X.node R.dg (.shown o)) }) (hX.sync hs ho rfl (by simp)
      (hs.tidy.next (by simp) (by simp) _) (by simp) hs.mail (snoc hs.dg _ (by simp)) a₂) ?_).imp
      fun R' => .imp fun kid' => .imp fun s' h => ⟨d₁.bind ?_, hX.on_trans ho h.2.1, h.2.2⟩
    all_goals simp only [List.length_map, e] at hN' ⊢
    exacts [(hash ..).after (d₂.after hN'), d₂.bind ((hash ..).bind h.1)]
end Row
end GyreHelped.Links.Witness
