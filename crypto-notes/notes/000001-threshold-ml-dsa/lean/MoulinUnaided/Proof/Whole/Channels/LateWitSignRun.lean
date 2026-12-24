import MoulinUnaided.Proof.Whole.Channels.LateFullPost
import MoulinUnaided.Proof.Whole.Channels.LateWitSignBase
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredNetBase
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPath
open Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Later
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open MoulinUnaided.Whole.Pairwise.Path (walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G}

structure Plan (k : Kit G) where
  (t : Engine.Task (E G)) (name : Naming) (o : ℕ) (pv : Piece × Bits) (κ : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Block)
  (sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N)
namespace Plan
variable (p : Plan k)
abbrev seats : List (MoulinUnaided.Box.Party G) := MoulinUnaided.Whole.DigestLayer.parties p.t
abbrev all : Finset (MoulinUnaided.Box.Party G) := p.t.old ∪ p.t.new
def nm := MoulinUnaided.Whole.DigestLayer.named (stack k idle) p.t p.name
def rd : Sid := (p.nm, p.seats.map fun _ => 1)
def beg (j : MoulinUnaided.Box.Party G) : Started (E G) := ⟨j, p.t, p.nm, 1⟩
def hld (j : MoulinUnaided.Box.Party G) (cs : List (Common (E G))) : Hold (E G) (Item G) := ⟨decide (j ∈ p.t.old), (p.t, cs), p.rd, []⟩
def chn (cs : List (Common (E G))) := Hold.chain k.A (stack k idle) ⟨true, (p.t, cs), p.rd, []⟩
def label : (T G).L := if Reshares p.t then .inr p.nm else .inl p.nm.roster
abbrev len : ℕ := (stack k idle).len p.t
def sends (j : MoulinUnaided.Box.Party G) (cs : List (Common (E G))) (r : Halt G) : Option Echo := echoed (stack k idle) (p.beg j) (p.t, cs) (waits r)
def opens (j : MoulinUnaided.Box.Party G) (r : Halt G) : Option Echo := (waits r).filter (j ∈ ·.pieces p.t)
def said (j : MoulinUnaided.Box.Party G) (r : Halt G) : List ℕ := (p.opens j r).elim [] fun _ => MoulinUnaided.Whole.LatticeCommit.opening p.pv
abbrev lists (K : ComKeys (E G)) (i : MoulinUnaided.Box.Party G) : List ℕ := own p.t i (listing (K i) fun _ => p.pv)
def handle (cs : List (Common (E G))) (b : Common (E G)) : Piece :=
  if ¬ Reshares p.t then 0 else k.A.of (.rest (k.A.rest p.nm cs.length (valued p.t p.rd (cs = []) b)))
def read (cs : List (Common (E G))) (b : Common (E G)) : Common (E G) := { b with
  nonces := fun j => if cs = [] ∧ j ∈ p.seats then .inl (p.o + p.seats.idxOf j) else .inr 0
  body.vals := if cs = [] then MoulinUnaided.Whole.DigestLayer.digits (k.A.of (k.A.sid p.rd)) else b.body.vals
  handle := p.handle cs b }
def Handled (cs : List (Common (E G))) : Prop := Reshares p.t → ∀ r l, r :: l <:+ cs →
  r.handle = k.A.of (.rest (k.A.rest p.nm l.length (valued p.t p.rd (l = []) r)))
end Plan
variable (p : Plan k) (K : ComKeys (E G)) (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N) (X₀ X : Board k)
structure Base : Prop where
  ok : p.t.Ok
  honest : Disjoint p.all G.C
  cap : p.o + p.seats.length ≤ k.nb
  long : 2 < p.len
  key : (∀ a, k.K.key (dr.pk a)) ∧ ∀ s, k.K.ct (dr.table s).1
  sym : ∀ b ∈ p.all, ∀ a ∈ p.all, b ≠ a → p.κ b a = p.κ a b
  len : X₀.w.runs.length = p.o ∧ X₀.b.runs.length = p.o ∧ X₀.c.made.length = p.o
  other : ∀ a ∈ X₀.w.runs, a.dg.1 ≠ p.t
  leads : p.t.to.isSome → X₀.w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.coins
  passed : ∀ c ∈ X₀.w.passed, c < p.o
  coins : (∀ x ∈ X₀.c.kept, x.1.1 < p.o) ∧ ∀ x ∈ X₀.c.sent, x.1.2.2.1 ≠ p.t
  nonce : ∀ y ∈ X₀.b.runs, y.nonce ≠ 1
  clean : ¬ X₀.b.Lost k.A (stack k idle) ∧ X₀.b.listed = []
  fresh : (∀ a ∈ X₀.b.held, a.rid ≠ p.rd) ∧ (∀ g ∈ X₀.b.gates, g.rid ≠ p.rd) ∧ (∀ c, X₀.b.rid c ≠ some p.rd) ∧
    ∀ c, p.o ≤ c → X₀.b.rid c = none ∧ X₀.u.rid c = none
  out : X₀.u.out = [] ∧ X₀.v.lost = false
  rings : ∀ j, X₀.u.rings (.inl p.rd, j) = none
  names : ∀ no ∈ MoulinUnaided.Whole.DigestLayer.number p.t, ∀ j ∈ p.all, ∃ y ∈ X₀.b.names, y.2.1 = no ∧
    k.A.digest (y.2.2.chain k.A (stack k idle)) = p.name.1 ∧ (j ∈ p.t.old → y.1 = j)
  record : ∀ no ∈ (net k idle).record p.t, ∀ j ∈ p.t.old, (X₀.u.rings (.inr no, j)).isSome
  pairs : ∀ j ∈ p.all, ∀ i ∈ p.all.erase j, if MoulinUnaided.Whole.Pairwise.Keyed p.t j i then X₀.u.slot j i = some (p.sl j i) ∧
      p.κ j i = MoulinUnaided.Whole.Pairwise.paired (T := T G) k.K (k.A.through k.f) dr (p.sl j i) p.label (dr.table (p.sl i j)).1
    else ∃ no ∈ (net k idle).record p.t, X₀.u.key (.inr no) j i < X₀.v.keys.length ∧ X₀.v.key (X₀.u.key (.inr no) j i) = .inl (p.κ j i)
structure Mark (cs : List (Common (E G))) (j : MoulinUnaided.Box.Party G) (r : Halt G) : Prop where
  tag : ∀ e ∈ p.sends j cs r, At X.w e (p.t, cs) j (sentOf r).dealing
  com : ∀ e ∈ p.opens j r, X.c.sent.lookup (j, e, Digest.under (p.t, cs) e) = some (MoulinUnaided.Whole.LatticeCommit.opening p.pv)
  book : ∀ e ∈ p.sends j cs r, ⟨j, .inl e, p.hld j cs, p.said j r⟩ ∈ X.b.sent
structure Pos (cs : List (Common (E G))) (giv : Engine.Dealt) (j : MoulinUnaided.Box.Party G) (r : Halt G) (c : ℕ) : Prop where
  run : ∃ a, X.w.runs[p.o + c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (p.t, cs) ∧ a.rest = none ∧ a.given = giv
  rid : X.b.rid (p.o + c) = (if cs = [] then none else some p.rd) ∧ X.u.rid (p.o + c) = if cs = [] then none else some p.rd
  met : 2 ≤ cs.length → p.o + c ∈ X.b.met
  own : cs = [] → X.u.rings (.inl p.rd, j) = none ∧
    ∀ i, X.u.own (p.o + c) i = if MoulinUnaided.Whole.Pairwise.Keyed p.t j i then some (.inl (p.sl j i)) else none
  fresh : ∀ x ∈ X.c.sent, x.1.1 = j → x.1.2.2.1 = p.t → x.1.2.2.2.length ≤ cs.length
structure Glob (cs : List (Common (E G))) : Prop where
  len : X.w.runs.length = p.o + p.seats.length
  low : ∀ c < p.o, X.w.runs[c]? = X₀.w.runs[c]? ∧ X.b.rid c = X₀.b.rid c
  passed : X.w.passed = X₀.w.passed
  kept : ∀ x ∈ X.c.kept, p.o ≤ x.1.1 → x.2 = p.pv
  made : ∀ c j, p.seats[c]? = some j → X.c.made.lookup (p.o + c) = some (p.lists K j)
  runs : X.b.runs = X₀.b.runs ++ p.seats.map p.beg
  same : X.b.gates = X₀.b.gates ∧ X.b.names = X₀.b.names ∧ X.b.listed = []
  held : ∀ a ∈ X.b.held, a ∈ X₀.b.held ∨ ∃ j ∈ p.all, ∃ ds, ds <:+ cs ∧ a = p.hld j ds
  out : X.u.out = [] ∧ X.v.lost = false
  keys : ∀ c j, p.seats[c]? = some j → X.u.rid (p.o + c) ≠ none → MoulinUnaided.Whole.Pairwise.Holds X.u X.v p.rd j (· ∈ p.all.erase j) (p.κ j)
  store : X₀.v.keys <+: X.v.keys ∧ ∀ no j, X.u.rings (.inr no, j) = X₀.u.rings (.inr no, j)
  handled : p.Handled cs
structure Frame (X X' : Board k) (c : ℕ) (j : MoulinUnaided.Box.Party G) (n : ℕ) : Prop where
  runs : ∀ c' ≠ p.o + c, X'.w.runs[c']? = X.w.runs[c']? ∧ X'.b.rid c' = X.b.rid c' ∧ X'.u.rid c' = X.u.rid c' ∧ X'.u.own c' = X.u.own c'
  met : X.b.met ⊆ X'.b.met
  rings : ∀ i ≠ j, X'.u.rings (.inl p.rd, i) = X.u.rings (.inl p.rd, i)
  tags : ∀ e ds i σ, i ≠ j ∨ ds.length ≠ n → At X.w e (p.t, ds) i σ → At X'.w e (p.t, ds) i σ
  com : X'.c.sent = X.c.sent ∨ ∃ e d, d.2.length = n ∧ X'.c.sent = ((j, e, d), MoulinUnaided.Whole.LatticeCommit.opening p.pv) :: X.c.sent
  book : X.b.sent ⊆ X'.b.sent
variable {p K dr X₀ X} {X' : Board k} {cs ds : List (Common (E G))} {i j : MoulinUnaided.Box.Party G} {r : Halt G} {c c' : ℕ}
theorem under_len (d : Digest (E G)) (e : Echo) : (d.under e).2.length = d.2.length := by
  have a (t : Engine.Task (E G)) (l : List (Common (E G))) : (nearAll t l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  unfold Digest.under Digest.near; split
  · split; exacts [a _ _, rfl]
  · rfl
theorem Mark.keep (h : Mark p X ds i r) {n} (f : Frame p X X' c j n) (ne : i ≠ j ∨ ds.length ≠ n) : Mark p X' ds i r := by
  refine ⟨fun e he => f.tags _ _ _ _ ne (h.tag e he), fun e he => ?_, fun e he => f.book (h.book e he)⟩
  rcases f.com with e' | ⟨e', d, hd, e'⟩ <;> rw [e']
  · exact h.com e he
  · rw [List.lookup_cons, beq_false_of_ne fun x => ne.elim (· (congrArg (·.1) x))
      (· ((under_len (p.t, ds) e).symm.trans ((congrArg (·.2.2.2.length) x).trans hd)))]
    exact h.com e he
theorem Pos.keep {giv} (h : Pos p X ds giv i r c') {n} (f : Frame p X X' c j n) (hc : c' ≠ c) (ne : i ≠ j) : Pos p X' ds giv i r c' := by
  obtain ⟨a1, a2, a3, a4⟩ := f.runs (p.o + c') (by omega)
  refine ⟨a1 ▸ h.run, a2 ▸ a3 ▸ h.rid, fun l => f.met (h.met l), fun e => ?_, fun x hx e => ?_⟩
  · rw [f.rings i ne, a4]; exact h.own e
  · rcases f.com with e' | ⟨_, d, -, e'⟩ <;> rw [e'] at hx
    · exact h.fresh x hx e
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [absurd e.symm ne, h.fresh x hx e]
theorem seat_all (h : p.seats[c]? = some j) : j ∈ p.all := Enter.mem_seats.1 (List.mem_of_getElem? h)
theorem Plan.Handled.of (h : p.Handled cs) (s : ds <:+ cs) : p.Handled ds := fun t r l e => h t r l (e.trans s)
theorem Plan.Handled.cons (h : p.Handled cs) (b) : p.Handled (p.read cs b :: cs) := fun t r l e => by
  rcases List.suffix_cons_iff.1 e with e | e
  · cases e
    have : valued (It := Item G) p.t p.rd (cs = []) (p.read cs b) = valued p.t p.rd (cs = []) b := by
      by_cases c : cs = [] <;> simp [valued, Plan.read, c]
    rw [this]; exact if_neg (not_not.2 t)
  · exact h t r l e
theorem Glob.more (h : Glob p K X₀ X cs) (b) : Glob p K X₀ X (p.read cs b :: cs) :=
  { h with
    held := fun a ha => (h.held a ha).imp_right fun ⟨j, hj, ds, e, q⟩ => ⟨j, hj, ds, e.trans (List.suffix_cons _ _), q⟩
    handled := h.handled.cons b }
theorem hands (hj : j ∈ p.all) (ho : j ∉ p.t.old) : Reshares p.t := by
  obtain ⟨⟨_ | _ | _⟩, _⟩ := p
  · exact absurd ((mem_union.1 hj).elim id id) ho
  · exact absurd ((mem_union.1 hj).elim id nofun) ho
  · rfl
theorem hld_chain (h : p.Handled cs) (hj : j ∈ p.all) : (p.hld j cs).chain k.A (stack k idle) = p.chn cs := by
  by_cases ho : j ∈ p.t.old
  · rw [Plan.hld, decide_eq_true ho]; rfl
  · rw [Plan.hld, decide_eq_false ho]
    exact ((MoulinUnaided.Whole.DigestLayer.handed _ _ _ _ _ _ _ _ k.A (stack k idle)).1 (p.t, cs) (p.t, cs) p.rd (hands hj ho) rfl (h (hands hj ho))).symm
theorem nodup (B : Base p dr X₀) : ((X₀.b.runs ++ p.seats.map p.beg).map fun y => (y.seat, y.nonce)).Nodup := by
  rw [List.map_append, List.map_map]
  refine List.Nodup.append (by_contra fun h => B.clean.1 (.inl h))
    ((Enter.seats_nodup p.t).map fun _ _ e => congrArg Prod.fst e) fun x h1 h2 => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
  obtain ⟨j, -, e⟩ := List.mem_map.1 h2
  exact B.nonce y hy (congrArg Prod.snd e).symm
theorem Glob.write (B : Base p dr X₀) (h : Glob p K X₀ X cs) (hj : j ∈ p.seats) : X.b.write j 1 = .inl (p.o + p.seats.idxOf j) := by
  rw [Book.write, h.runs, List.findIdx?_append, List.findIdx?_eq_none_iff.2 fun y hy => by simp [B.nonce y hy],
    find_idx p.beg _ (fun x => by simp [Plan.beg]) hj, B.len.2.1]
  simp [add_comm]
theorem Glob.rewrite (B : Base p dr X₀) (h : Glob p K X₀ X ds) (b) :
    X.b.rewrite k.A (p.beg j) (p.t, cs) { b with handle := p.handle cs b } (fun _ => 1) = p.read cs b := by
  simp only [Book.rewrite, Plan.read, Plan.beg]
  congr 1
  · funext i
    by_cases e : i ∈ p.seats
    · simp only [Enter.mem_seats.1 e, e, and_true, h.write B e]
    · simp only [mt Enter.mem_seats.2 e, e, and_false, if_false]
  · unfold Plan.handle
    split_ifs <;> rfl
theorem Glob.sees (B : Base p dr X₀) (h : Glob p K X₀ X ds) (hc : p.seats[c]? = some j) {v : View (E G) (Item G)} {e}
    (hv : v.runs[p.o + c]? = some (j, (p.t, cs), e)) : X.b.sees v (p.o + c) = some (p.beg j, (p.t, cs), e) := by
  have : X.b.runs[p.o + c]? = some (p.beg j) := by
    rw [h.runs, List.getElem?_append_right (by rw [B.len.2.1]; omega), B.len.2.1, Nat.add_sub_cancel_left, List.getElem?_map, hc]; rfl
  simp [Book.sees, this, hv, Plan.beg, Option.filter]
theorem views : Views (W := W G) (side k.pk) view :=
  ⟨⟨_, rfl⟩, fun z => ⟨_, rfl, by
    have := up_zero (G := G)
    rw [neg_zero] at this
    simp [side, view, this, State.look]⟩⟩
theorem Base.lt (B : Base p dr X₀) (hc : p.seats[c]? = some j) : p.o + c < k.nb := by
  have := (List.getElem?_eq_some_iff.1 hc).1; have := B.cap; omega
theorem Base.free (B : Base p dr X₀) (hj : j ∈ p.all) : j ∉ G.C := disjoint_left.1 B.honest hj
theorem head_seat {h} (hh : (p.t.old.sort (· ≤ ·)).head? = some h) : p.seats[0]? = some h := by
  rw [← List.head?_eq_getElem?, Plan.seats, MoulinUnaided.Whole.DigestLayer.parties, List.head?_append, hh]; rfl

variable (K dr) (OK : (z : (W G).K.Z) → (W G).K.V z) (OG : Point (E G) → Val (E G)) (s : Crs (E G)) (z : (W G).K.σ) in
abbrev Go (X X' : Board k) : Prop := Steps (top OK OG k) (pack K dr s z X) (pack K dr s z X')
variable {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {z : (W G).K.σ}
theorem roll (I : ℕ → Board k → Prop) (step : ∀ c j X, p.seats[c]? = some j → I c X → ∃ X', Go K dr OK OG s z X X' ∧ I (c + 1) X')
    (h : I 0 X) : ∃ X', Go K dr OK OG s z X X' ∧ I p.seats.length X' := by
  have (n) (hn : n ≤ p.seats.length) : ∃ X', Go K dr OK OG s z X X' ∧ I n X' := by
    induction n with
    | zero => exact ⟨X, .refl, h⟩
    | succ n ih =>
      obtain ⟨X₁, a, b⟩ := ih (by omega)
      obtain ⟨X₂, a', b'⟩ := step n _ X₁ (List.getElem?_eq_getElem hn) b
      exact ⟨X₂, a.trans a', b'⟩
  exact this _ le_rfl
variable (p K X₀) in
structure Begun (X : Board k) (c : ℕ) : Prop where
  len : X.w.runs.length = p.o + c ∧ X.c.made.length = p.o + c
  low : ∀ c' < p.o, X.w.runs[c']? = X₀.w.runs[c']?
  same : X.w.passed = X₀.w.passed ∧ X.c.sent = X₀.c.sent ∧ X.v = X₀.v ∧ X.u.out = [] ∧ X.u.rid = X₀.u.rid ∧ X.u.rings = X₀.u.rings
  kept : ∀ x ∈ X.c.kept, p.o ≤ x.1.1 → x.2 = p.pv
  made : ∀ c' < c, ∀ j, p.seats[c']? = some j → X.c.made.lookup (p.o + c') = some (p.lists K j)
  book : X.b = { X₀.b with runs := X₀.b.runs ++ (p.seats.take c).map p.beg }
  used : ∀ c' ≥ c, ∀ j, p.seats[c']? = some j → ∀ i, X.u.used j i = X₀.u.used j i
theorem play_start (B : Base p dr X₀) (hc : p.seats[c]? = some j) (N : Begun p K X₀ X c)
    (h : Enter.Hops (crew (scene (ρ k) s p.t) j) r) (hr : r ≠ .inl none) :
    ∃ X', Go K dr OK OG s z X X' ∧ Begun p K X₀ X' (c + 1) ∧ Pos p X' [] 0 j r c ∧
      ∀ c' < c, X'.w.runs[p.o + c']? = X.w.runs[p.o + c']? ∧ X'.u.own (p.o + c') = X.u.own (p.o + c') := by
  have hj := seat_all hc
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨x, m⟩ := starts_at (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) (w := X.w) (z := z) B.ok
    (mem_sdiff.2 ⟨hj, B.free hj⟩) (N.len.1 ▸ B.lt hc) (fun e => by
      rw [honest, Enter.honest_old B.honest] at e
      refine ⟨(mem_sort _).1 (List.mem_of_mem_head? e), fun t => ?_⟩
      obtain rfl : c = 0 := by_contra fun h0 => Enter.seat_ne (head_seat e) hc h0 rfl
      rw [show X.w.runs = X₀.w.runs from List.ext_getElem? fun i => if hi : i < p.o then N.low i hi else by
        rw [List.getElem?_eq_none (by have := N.len.1; omega), List.getElem?_eq_none (by have := B.len.1; omega)]]
      exact B.leads t) h hr
  have bl : X.b.runs.length = p.o + c := by rw [N.book]; simp [lt.le, B.len.2.1]
  have d := below_at (A := k.A) (nb := k.nb) (b := X.b) (x := .start j p.t p.name) (a := ⟨p.o + c, j, p.t, .start⟩)
    (done := .started) (b' := { X.b with runs := X.b.runs ++ [p.beg j] }) views 1 (by rw [Book.aim, bl])
    (if_pos ⟨B.ok, mem_sdiff.2 ⟨hj, B.free hj⟩, bl ▸ B.lt hc, fun no hn => by rw [N.book]; exact B.names no hn j hj⟩)
    ((does (acts_start (OG := OG) (K := K) (u := X.c) (fun _ => p.pv) (B.free hj) (N.len.2 ▸ B.lt hc) m)).cmap _)
    (by rw [Book.note, if_pos (by simp [MoulinUnaided.Whole.BaseView.sees])]; rfl)
  obtain ⟨y, u', q, a1, a2, a3, a4, a5, a6⟩ := Path.starts_at (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K) (f := k.A.through k.f)
    (k := dr) (e := ⟨fun _ => [], fun _ => [], 0, 0, 0⟩) (u := X.u) (v := X.v) (sl := p.sl j) d (B.lt hc) (by simp [N.same.2.2.2.1])
    B.honest rfl rfl (fun no hn ho => N.same.2.2.2.2.2 ▸ B.record no hn j ho) fun i hi => ⟨B.key.1 _, by
      have := B.pairs j hj i (mem_erase.2 ⟨hi.1, hi.2.1⟩)
      rw [if_pos hi] at this
      rw [← this.1, Notes.slot, Notes.slot]
      simp only [N.used c le_rfl j hc i]⟩
  refine ⟨⟨u', _, _, _, X.v⟩, .single ⟨_, _, walk_keyed q⟩, ⟨by simp [N.len, add_assoc], fun c' l => ?_,
    ⟨N.same.1, N.same.2.1, N.same.2.2.1, a3.trans N.same.2.2.2.1, a2.trans N.same.2.2.2.2.1, a1.trans N.same.2.2.2.2.2⟩,
    fun x hx l => ?_, fun c' l i hi => ?_, ?_, fun c' l i hi i' => ?_⟩,
    ⟨⟨⟨j, (p.t, []), x, 0, none, 0, none, none⟩, by simp [← N.len.1], rfl, rfl, rfl, rfl⟩,
      ⟨by rw [N.book]; exact (B.fresh.2.2.2 _ (by omega)).1, a2 ▸ N.same.2.2.2.2.1 ▸ (B.fresh.2.2.2 _ (by omega)).2⟩, by simp,
      fun _ => ⟨a1 ▸ N.same.2.2.2.2.2 ▸ B.rings j, a6⟩, fun x hx _ e => absurd e (B.coins.2 x (N.same.2.1 ▸ hx))⟩,
    fun c' l => ⟨List.getElem?_append_left (by have := N.len.1; omega), a4 _ (by dsimp only; omega)⟩⟩
  · exact (List.getElem?_append_left (by have := N.len.1; omega)).trans (N.low c' l)
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx; rfl
    · exact N.kept x hx l
  · rw [N.len.1, List.lookup_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · rw [beq_false_of_ne (by omega)]; exact N.made c' l i hi
    · rw [beq_self_eq_true, Option.some.inj (hc.symm.trans hi)]
  · rw [N.book, List.take_add_one, hc]; simp
  · rw [a5 i i' (Enter.seat_ne hc hi (by omega))]; exact N.used c' (by omega) i hi i'
variable (p K X₀) in
structure Rest (cs : List (Common (E G))) (giv : MoulinUnaided.Box.Party G → Engine.Dealt) (r : MoulinUnaided.Box.Party G → Halt G) (X : Board k) : Prop where
  glob : Glob p K X₀ X cs
  seat : ∀ c j, p.seats[c]? = some j → Pos p X cs (giv j) j (r j) c ∧ Mark p X cs j (r j)
  first : cs ≠ [] → ∀ i ∈ p.all, cs.getLast?.elim [] (·.aux i) = p.lists K i
theorem play_starts (B : Base p dr X₀) {r : MoulinUnaided.Box.Party G → Halt G}
    (hr : ∀ j ∈ p.all, Enter.Hops (crew (scene (ρ k) s p.t) j) (r j) ∧ r j ≠ .inl none ∧ waits (r j) = none) :
    ∃ X, Go K dr OK OG s z X₀ X ∧ Rest p K X₀ [] (fun _ => 0) r X := by
  obtain ⟨X, g, N, q⟩ := roll (K := K) (dr := dr) (OK := OK) (OG := OG) (s := s) (z := z) (p := p) (X := X₀)
    (fun c X => Begun p K X₀ X c ∧ ∀ c' < c, ∀ j, p.seats[c']? = some j → Pos p X [] 0 j (r j) c') (fun c j X hc ⟨N, q⟩ => by
      obtain ⟨X', g, N', P, kp⟩ := play_start (K := K) (OK := OK) (OG := OG) (z := z) B hc N (hr j (seat_all hc)).1 (hr j (seat_all hc)).2.1
      refine ⟨X', g, N', fun c' l i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
      · have Q := q c' l i hi
        exact ⟨(kp c' l).1 ▸ Q.run, ⟨by rw [N'.book]; exact (B.fresh.2.2.2 _ (by omega)).1,
          N'.same.2.2.2.2.1 ▸ (B.fresh.2.2.2 _ (by omega)).2⟩, nofun,
          fun _ => ⟨N'.same.2.2.2.2.2 ▸ B.rings i, (kp c' l).2 ▸ (Q.own rfl).2⟩,
          fun x hx _ e => absurd e (B.coins.2 x (N'.same.2.1 ▸ hx))⟩
      · exact Option.some.inj (hc.symm.trans hi) ▸ P)
    ⟨⟨⟨B.len.1, B.len.2.2⟩, fun _ _ => rfl, ⟨rfl, rfl, rfl, B.out.1, rfl, rfl⟩, fun x hx l => absurd (B.coins.1 x hx) l.not_gt,
      nofun, by simp, fun _ _ _ _ _ => rfl⟩, nofun⟩
  refine ⟨X, g, ⟨N.len.1, fun c l => ⟨N.low c l, by rw [N.book]⟩, N.same.1, N.kept,
    fun c j hc => N.made c (List.getElem?_eq_some_iff.1 hc).1 j hc, by simp [N.book], by rw [N.book]; exact ⟨rfl, rfl, B.clean.2⟩,
    by rw [N.book]; exact fun _ => .inl, ⟨N.same.2.2.2.1, N.same.2.2.1 ▸ B.out.2⟩,
    fun c j _ h => absurd (N.same.2.2.2.2.1 ▸ (B.fresh.2.2.2 _ (by omega)).2) h,
    ⟨N.same.2.2.1 ▸ List.prefix_rfl, fun _ _ => by rw [N.same.2.2.2.2.2]⟩, fun _ _ _ e => by simp at e⟩,
    fun c j hc => ⟨q c (List.getElem?_eq_some_iff.1 hc).1 j hc, ?_⟩, fun h => absurd rfl h⟩
  have w := (hr j (seat_all hc)).2.2
  have := B.long
  have e : p.sends j [] (r j) = none := by
    rw [Plan.sends, echoed, if_neg (by show 0 ≠ p.len; omega), w]; rfl
  exact ⟨by simp [e], by simp [Plan.opens, w], by simp [e]⟩
end Moulin.Proof.Late.Wit.Later
