import MoulinUnaided.Proof.EngineWitness.MoreRound
import MoulinUnaided.Proof.Shared.FullBack
import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Committees.LinesNetBase
import MoulinUnaided.Proof.Whole.Committees.PathGateCom
import MoulinUnaided.Proof.Whole.Committees.PathGateRun
import MoulinUnaided.Proof.Whole.Committees.PathGateSpec
import MoulinUnaided.Proof.Whole.Committees.PathSeats
import MoulinUnaided.Proof.Whole.Flat.FullHost
import MoulinUnaided.Whole.Parts.OneLine
open Common Moulin.Proof.Late.Wit MoulinUnaided.Box MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Lines MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)
open MoulinUnaided.Whole.DigestLayer.Lines (wide)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown)
open Moulin.Proof.Late.Wit (At E task seatsOf T op Halt waits sends Others old_new mem_all find_idx place)
variable {G : Box.Setup}

structure Plan (G : Box.Setup) where
  (s : Places) (k : Kit G) (ρ : ℕ) (keys : List Bytes) (dr : OnHosts.Drawn k.N)
  (H : Box.Party G → Host k.N) (ct : Bytes) (blk : CrsLayer.Block)
variable (π : Plan G)
abbrev Plan.l (_ : Plan G) : Fin (0 + 1) := 0
abbrev Plan.τ : Unplaced.Tests := (true, Marking.Whole, Lines.Early π.s G)
abbrev Plan.A := π.k.A π.dr.pk
abbrev Plan.f := through π.k π.dr.pk
abbrev Plan.B := (Lines.world π.s π.k idle).B
abbrev Plan.K : ComKeys (E G) := π.blk.keys false
abbrev Plan.t : Moulin.Engine.Task (E G) := task π.ρ
abbrev Plan.hon : List (Box.Party G) := Engine.Witness.cast π.t
abbrev Plan.Crew := π.t.old \ G.C
def Plan.listed (i : Box.Party G) : Bytes := π.keys.getD (G.point i - 1) []
abbrev V (G : Box.Setup) := ProtocolLayer.bound (G := G) true idle
abbrev Slots := Box.Party G → Box.Party G → Fin π.k.N.cap
structure Board where
  (u : OnHosts.Notes π.k.N (T G)) (b : DigestLayer.Book (E G) (Item G)) (c : CrsLayer.Book (E G) (ComKeys (E G))) (w : World (E G))
  (v : OnHosts.Vault π.k.N (T G)) (born : List ℕ)
def began (j : Box.Party G) : Started (E G) := ⟨j, π.t, DigestLayer.named π.B π.t 0, 0⟩
def rid : Sid := (DigestLayer.named π.B π.t 0, (seatsOf (G := G) π.ρ).map fun _ => 0)
def hold (cs : List (Common (E G))) : Hold (E G) (Item G) := ⟨true, (π.t, cs), rid π, []⟩
abbrev chain (cs : List (Common (E G))) := (hold π cs).chain π.A π.B
def opened (r : Moulin.Proof.Late.Wit.Halt G) : List ℕ := if (waits r).isSome then op else []
variable (sl : Slots π)
def kx (j i : Box.Party G) : Pairwise.Block := keyAt (T := T G) π.k.K π.f (π.dr.sk (π.H j)) j i
  (if i ∈ G.C then π.k.K.enc (π.listed i) 0 else π.dr.table (π.H i, sl j i)) (.inl (rid π).1.roster)
  (if i ∈ G.C then π.ct else (π.dr.table (π.H j, sl i j)).1)
structure Told (cs : List (Common (E G))) (j : Box.Party G) (r : Moulin.Proof.Late.Wit.Halt G) (y : Said π.k) : Prop where
  body : body y = (sentOf r).body
  aux : aux y = if cs = [] then listing (π.K j) 0 else opened r
  first : cs = [] → nonce y = 0 ∧ ∀ i ∈ Others π.ρ j, i ∉ G.C → y.elim [] (·.2.ct i) = (π.dr.table (π.H i, sl j i)).1
  tags : ∀ e ∈ sends cs.length r, ∀ i ∈ Others π.ρ j,
    y.elim 0 (·.2.tags i) = π.f (kx π sl j i) (.echo ⟨.inl e, j, i, chain π cs, opened r⟩)
  seals : waits r = some .one → cs ≠ [] → ∀ i ∈ Others π.ρ j, i ∉ G.C →
    y.elim 0 (·.2.seals i) = (sentOf r).dealing (some i) + π.f (kx π sl j i) (.encryption (rid π) j i)
variable (X : Board π)
structure Mark (cs : List (Common (E G))) (j : Box.Party G) (r : Moulin.Proof.Late.Wit.Halt G) : Prop where
  tag : ∀ e ∈ sends cs.length r, At X.w e (π.t, cs) j (sentOf r).dealing
  com : ∀ e ∈ waits r, X.c.notes.sent.lookup (j, e, (π.t, cs)) = some op
  book : ∀ e ∈ sends cs.length r, ⟨j, .inl e, hold π cs, opened r⟩ ∈ X.b.sent
structure Pos (cs : List (Common (E G))) (giv : Moulin.Engine.Dealt) (j : Box.Party G) (r : Moulin.Proof.Late.Wit.Halt G) (c : ℕ) : Prop where
  run : ∃ a, X.w.runs[c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (π.t, cs) ∧ a.rest = none ∧ a.given = giv
  rid : X.b.rid c = (if cs = [] then none else some (rid π)) ∧ X.u.rid (wide π.l c) = if cs = [] then none else some (rid π)
  met : 2 ≤ cs.length → c ∈ X.b.met
  own : cs = [] → X.u.rings (.inl (Even.rid π), j) = none ∧ ∀ i ∈ Others π.ρ j,
    (i ∈ G.C → X.u.own (wide π.l c) i = some (.inr (π.k.K.enc (π.listed i) 0))) ∧ (i ∉ G.C → ∃ U,
      X.u.own (wide π.l c) i = some (.inl U) ∧ U.sender = j ∧ U.receiver = i ∧ U.slot = (π.H i, sl j i))
  fresh : ∀ x ∈ X.c.notes.sent, x.1.1 = j → x.1.2.2.2.length ≤ cs.length
  kept : ∀ e, cs.length < Moulin.Proof.Late.Wit.place e → ((c, LatticeCommit.number e), (0, 0)) ∈ X.c.notes.kept
structure Glob (cs : List (Common (E G))) : Prop where
  len : X.w.runs.length = π.hon.length
  passed : X.w.passed = []
  kept : ∀ x ∈ X.c.notes.kept, x.2 = (0, 0)
  made : ∀ c j, π.hon[c]? = some j → X.c.notes.made.lookup c = some (listing (π.K j) 0) ∧ X.c.rings.lookup c = some (ring π.blk)
  runs : X.b.runs = π.hon.map (began π)
  bare : X.b.gates = [] ∧ X.b.names = [] ∧ ∀ x ∈ X.b.listed, x.1 ∈ G.C
  held : ∀ a ∈ X.b.held, ∃ ds, ds <:+ cs ∧ a = hold π ds
  sent : ∀ y ∈ X.b.sent, ∃ ds, ds <:+ cs ∧ y.hold = hold π ds
  out : X.u.out = [] ∧ X.v.mark = (false, hosts π.dr.pk π.ρ π.keys)
  keys : ∀ c j, π.hon[c]? = some j → X.u.rid (wide π.l c) ≠ none →
    Path.Holds X.u X.v (rid π) j (· ∈ Others π.ρ j) (kx π sl j)
variable {π sl X} {X' : Board π} {cs ds : List (Common (E G))} {i j : Box.Party G} {r : Moulin.Proof.Late.Wit.Halt G} {c c' : ℕ}
theorem Glob.more (h : Glob π sl X cs) (b) : Glob π sl X (b :: cs) :=
  { h with
    held := fun a ha => (h.held a ha).imp fun _ e => ⟨e.1.trans (List.suffix_cons _ _), e.2⟩
    sent := fun a ha => (h.sent a ha).imp fun _ e => ⟨e.1.trans (List.suffix_cons _ _), e.2⟩ }
structure Frame (X X' : Board π) (c : ℕ) (j : Box.Party G) (n : ℕ) : Prop where
  runs : ∀ c' ≠ c, X'.w.runs[c']? = X.w.runs[c']? ∧ X'.b.rid c' = X.b.rid c' ∧ X'.u.rid (wide π.l c') = X.u.rid (wide π.l c') ∧
    X'.u.own (wide π.l c') = X.u.own (wide π.l c')
  met : X.b.met ⊆ X'.b.met
  rings : ∀ i ≠ j, X'.u.rings (.inl (rid π), i) = X.u.rings (.inl (rid π), i)
  tags : ∀ e ds i σ, i ≠ j ∨ ds.length ≠ n → At X.w e (π.t, ds) i σ → At X'.w e (π.t, ds) i σ
  com : X'.c.notes.sent = X.c.notes.sent ∨ ∃ e d, d.2.length = n ∧ X'.c.notes.sent = ((j, e, d), op) :: X.c.notes.sent
  book : X.b.sent ⊆ X'.b.sent
  kept : ∀ x ∈ X.c.notes.kept, x.1.1 ≠ c → x ∈ X'.c.notes.kept
theorem Mark.keep (h : Mark π X ds i r) {n} (f : Frame X X' c j n) (ne : i ≠ j ∨ ds.length ≠ n) : Mark π X' ds i r := by
  refine ⟨fun e he => f.tags _ _ _ _ ne (h.tag e he), fun e he => ?_, fun e he => f.book (h.book e he)⟩
  rcases f.com with e' | ⟨e', d, hd, e'⟩ <;> rw [e']
  · exact h.com e he
  · rw [List.lookup_cons, beq_false_of_ne fun x => ne.elim (· (congrArg (·.1) x)) (· ((congrArg (·.2.2.2.length) x).trans hd))]
    exact h.com e he
theorem Pos.keep {giv} (h : Pos π sl X ds giv i r c') {n} (f : Frame X X' c j n) (hc : c' ≠ c) (ne : i ≠ j) :
    Pos π sl X' ds giv i r c' := by
  obtain ⟨a1, a2, a3, a4⟩ := f.runs c' hc
  refine ⟨a1 ▸ h.run, a2 ▸ a3 ▸ h.rid, fun l => f.met (h.met l), fun e => ?_, fun x hx e => ?_, fun e l => f.kept _ (h.kept e l) hc⟩
  · rw [f.rings i ne, a4]; exact h.own e
  · rcases f.com with e' | ⟨_, d, -, e'⟩ <;> rw [e'] at hx
    · exact h.fresh x hx e
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [absurd e.symm ne, h.fresh x hx e]

theorem wide_ne (h : c' ≠ c) : wide π.l c' ≠ wide π.l c := fun e => h (by rw [← Lines.wide_div π.l c', e, Lines.wide_div])
theorem seat_hon (h : π.hon[c]? = some j) : j ∈ π.Crew := by
  have := More.mem_cast.1 (List.mem_of_getElem? h)
  rwa [old_new, union_self] at this
theorem seat_old (h : π.hon[c]? = some j) : j ∈ π.t.old := (mem_sdiff.1 (seat_hon h)).1
theorem free (hc : π.hon[c]? = some j) : j ∉ G.C := (mem_sdiff.1 (seat_hon hc)).2
theorem place_of (h : j ∈ π.Crew) : ∃ c : ℕ, π.hon[c]? = some j :=
  List.mem_iff_getElem?.1 (More.mem_cast.2 (by rwa [old_new, union_self]))
theorem chain_len : (chain π cs).2.length = cs.length := by
  have a (l : List (DigestLayer.Part (E G) (Item G) × Option Piece)) : (DigestLayer.links π.A π.B (rid π).1 π.t l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  have b (l : List (Common (E G))) : (before (It := Item G) π.t (rid π) true l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  exact (a _).trans (b cs)
theorem suffix_eq {es : List (Common (E G))} (h : ds <:+ cs) (h' : es <:+ cs) (e : chain π ds = chain π es) : ds = es :=
  (List.suffix_of_suffix_length_le h h' (chain_len.symm.trans ((congrArg (·.2.length) e).trans chain_len)).le).eq_of_length
    (chain_len.symm.trans ((congrArg (·.2.length) e).trans chain_len))

theorem Glob.clean (h : Glob π sl X cs) (g) : ¬ Book.Lost π.A π.B { X.b with gates := g } := by
  rintro (l | ⟨y, hy, l⟩ | ⟨a, ha, a', ha', e, l⟩ | ⟨y, l, -⟩)
  · refine l ?_
    show (X.b.runs.map _).Nodup
    rw [h.runs, List.map_map]
    exact (More.cast_nodup π.t).map fun _ _ e => congrArg Prod.fst e
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (h.runs ▸ hy : y ∈ π.hon.map (began π))
    exact (mem_sdiff.1 (More.mem_cast.1 hi)).2 (h.bare.2.2 _ l)
  · obtain ⟨ds, s, rfl⟩ := h.held a ha
    obtain ⟨es, s', rfl⟩ := h.held a' ha'
    obtain rfl := suffix_eq s s' e
    exact l ⟨by simp [hold], rfl⟩
  · exact absurd (h.bare.2.1 ▸ l : _ ∈ []) List.not_mem_nil
theorem Glob.write (h : Glob π sl X cs) (hj : j ∈ π.hon) : X.b.write j 0 = .inl (π.hon.idxOf j) := by
  rw [Book.write, h.runs, find_idx (began π) _ (fun x => by simp [began]) hj]; rfl
theorem Glob.other (h : Glob π sl X cs) (hj : j ∉ π.hon) : X.b.write j 0 = .inr (0 : Piece).val := by
  rw [Book.write, h.runs, List.findIdx?_eq_none_iff.2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_false fun q => hj (q.1 ▸ hi)]
  rfl
variable (π) in
def read (cs : List (Common (E G))) (b : Common (E G)) : Common (E G) := { b with
  nonces := fun j => if cs = [] ∧ j ∈ π.hon then .inl (π.hon.idxOf j) else .inr 0
  body.vals := if cs = [] then DigestLayer.digits (π.A.of (π.A.sid (rid π))) else b.body.vals
  handle := 0 }
theorem Glob.rewrite (h : Glob π sl X ds) (b) : X.b.rewrite π.A (began π j) (π.t, cs) b 0 = read π cs b := by
  simp only [Book.rewrite, read, began, show ¬ Reshares π.t from nofun, not_false_iff, if_true]
  congr 1
  funext i
  by_cases e : i ∈ π.hon
  · simp only [(mem_sdiff.1 (More.mem_cast.1 e)).1, e, and_true, Pi.zero_apply, h.write e]
  · simp only [e, and_false, if_false, Pi.zero_apply, h.other e, ZMod.val_zero, ite_self]
theorem Glob.sees (h : Glob π sl X ds) (hc : π.hon[c]? = some j) {v : View (E G) (Item G)} {e}
    (hv : v.runs[c]? = some (j, (π.t, cs), e)) : X.b.sees v c = some (began π j, (π.t, cs), e) := by
  simp [Book.sees, h.runs, hc, hv, began, Option.filter]
theorem looks_of {w : World (E G)} {a} (h : w.runs[c]? = some (landed a r)) : (looks w)[c]? = some (a.party, a.dg, waits r) := by
  rw [looks, List.getElem?_map, h]
  rcases r with _ | _ <;> rfl
theorem shown_of {w : World (E G)} {a} (h : w.runs[c]? = some (landed a r)) (e : a.dg = (π.t, cs)) :
    (Path.shown w)[c]? = some (a.party, (π.t, cs), waits r) := by rw [Path.shown, List.getElem?_map, looks_of h, e]; rfl

variable (π) in
def rows (born : List ℕ) (b : DigestLayer.Book (E G) (Item G)) (z : St ∅ (V G)) : (OneWorld.digests π.k (Lines.world π.s π.k idle)).σ :=
  (π.dr.pk, ⟨born, Function.update (Lines.start (Lines.one π.s π.k idle)) π.l (b, z)⟩)
theorem back_near (d : Digest (E G)) : d.back.near = Digest.near (π.t, ds) ↔ d.near = Digest.near (π.t, ds) := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d
  · rfl
  all_goals exact iff_of_false (fun e => nomatch congrArg (·.1.kind) e) fun e => nomatch congrArg (·.1.kind) e
theorem sealed_on {σ₀ σ Q : Type} {R : Q → Type} {B : Stack (E G) (Item G) Long (Vec 5 Fq) Long σ₀ R} (C)
    (U : Lines.Reach B σ) (b z d) : (DigestLayer.sight (I := Unit) C (Lines.on B U)).sealed (b, z) d i j =
    (b.sent.reverse.find? fun y => y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain C B = d).elim 0 fun y => U.sealed z y.hold.d i j := by
  simp only [DigestLayer.sight, Lines.chain_on]
theorem sealed_at {σ₀ Q α P : Type} {n} {R : Q → Type} {B : Stack (E G) (Item G) Long (Vec 5 Fq) Long σ₀ R} (C : P → _)
    {Λ : Lines.Many n R α} (U : ∀ x, Lines.Reach B (Λ.σ x)) (p born x y d) :
    (Lines.Stay.sight B C Λ U).sealed (p, ⟨born, Function.update (Lines.start Λ) x y⟩) d i j =
      (DigestLayer.sight (I := Unit) (C p) (Lines.on B (U x))).sealed y d i j := by
  refine (sum_eq_single x (fun x _ ne => ?_) fun q => absurd (mem_univ _) q).trans ?_
  · simp only [Function.update_of_ne ne]; rfl
  simp only [Function.update_self]
theorem Glob.sealed (h : Glob π sl X cs) (s : ds <:+ cs) (m : Mark π X ds i r) (hw : sends ds.length r = some .one) (z) :
    (OneWorld.seen π.k (Lines.world π.s π.k idle)).sealed (rows π X.born X.b (Path.st _ X.c X.w z)) (chain π ds) i j = (sentOf r).dealing (some j) := by
  refine (sealed_at (B := π.B) π.k.A (Lines.world π.s π.k idle).S _ _ π.l _ _).trans ?_
  refine (sealed_on (B := π.B) π.A ((Lines.world π.s π.k idle).S π.l) _ _ _).trans ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := X.b.sent.reverse) (p := fun y =>
    decide (y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain π.A π.B = chain π ds))).2
      ⟨_, List.mem_reverse.2 (m.book _ hw), decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
  obtain ⟨es, s', e⟩ := h.sent y (List.mem_reverse.1 (List.mem_of_find?_eq_some hy))
  have q := List.find?_some hy
  replace q := (of_decide_eq_true q).2.2
  rw [e] at q
  obtain rfl := suffix_eq s' s q
  obtain ⟨τ, -, a, b, -⟩ := m.tag _ hw
  rw [hy, Option.elim_some, e]
  show ((backed X.w).nearTag .one (π.t, es) i).elim 0 (·.dealing (some j)) = _
  simp only [nearTag_backed, back_near]
  exact (congrArg (fun o => Option.elim (Option.map _ o) 0 _) a).trans (congrFun b _)
theorem logged {m z e x} (h : ⟨i, e, hold π cs, x⟩ ∈ X.b.sent) :
    (OneWorld.seen π.k (Lines.world π.s π.k idle)).logged (m, rows π X.born X.b z) i e (chain π cs) x :=
  ⟨π.l, _, by simpa only [rows, Function.update_self] using h, rfl, rfl, congrFun (Lines.chain_on _ _) _, rfl⟩
end MoulinUnaided.Whole.Committees.Wit.Even
