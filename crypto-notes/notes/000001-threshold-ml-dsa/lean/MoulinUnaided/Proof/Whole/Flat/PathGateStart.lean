import MoulinUnaided.Proof.EngineWitness.MoreGate
import MoulinUnaided.Proof.Whole.Channels.LateWitStep
import MoulinUnaided.Proof.Whole.Flat.PathCom
import MoulinUnaided.Proof.Whole.Flat.PathGateBoard
import MoulinUnaided.Proof.Whole.Flat.WitSpec
open Common MoulinUnaided.Box MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.ProtocolView MoulinUnaided.Whole.ProtocolView.Path MoulinUnaided.Whole.ProtocolView.Path.Flat
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open _root_.Common (Two ofCoins right)
open _root_.Common (Nothing)
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf crew)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.DigestLayer.Lines (wide widen)
open MoulinUnaided.Whole.Pairwise.OnHosts.Path (high walk_keyed Beneath)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown)
open MoulinUnaided.Whole.ProtocolView.Path.Flat (Does does does_look acts_start)
open Moulin.Proof.Late.Wit (E task T Halt waits sends Others old_new mem_all keyed_iff place)

section
variable {Z Z₀ β : Type} {W : Z → Type} {W₀ : Z₀ → Type} (O₀ : (z : Z₀) → W₀ z) (O : (y : Empty ⊕ Z) → Two Nothing W y)
def outer : (y : Empty ⊕ Z₀ ⊕ Z) → Two Nothing (Two W₀ W) y | .inl e => e.elim | .inr (.inl z) => O₀ z | .inr (.inr z) => O (.inr z)
variable {O₀ O}
theorem walk_right {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {a} (h : Walk O p a) : Walk (outer O₀ O) (right p) a := by
  induction h with
  | ret a => exact .ret a
  | draw b hb _ ih => exact .draw b hb ih
  | @ask y k a _ ih => rcases y with e | y; exacts [e.elim, .ask ih]
end
theorem comp_walk {I I' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {Γ : Game I' R' β'}
    {O₀ O x y s s' f r s''} (e : L.host x s = f <$> call (Sum.inl y)) (a : Walk O (Γ.host y s') (r, s'')) :
    Under (outer O₀ O) (L.comp Γ).host (call x) (s, s') (f r).1 ((f r).2, s'') := by
  refine Under.call (Walk.map (a := (f r, s'')) _ ?_)
  show Walk _ ((L.host x s).serve _ _) _
  rw [e]; exact (walk_right a).bind (.ret _)

variable {G : Box.Setup} (π : Plan G) (OK : (z : (V G).Z) → (V G).V z) (OG : Point (E G) → Val (E G))
abbrev Plan.Φ := Lines.world π.s π.k idle
abbrev Plan.law := Parts.rules G π.k.nb
abbrev mid := Path.mid (V := V G) OK OG π.blk
abbrev top := OnHosts.Path.high (Λ := OneWorld.digests π.k π.Φ) (T G) (mid π OK OG)
abbrev Acting {β : Type} (p : ProtocolView.Below (ProtocolLayer.face G) β) :=
  Flat.Does (V := V G) π.τ (fun no => (recOf no).run) π.law OK OG π.blk p
variable {π}
def inner (z : (V G).σ) (X : Board π) : (OneWorld.linked π.k π.Φ).σ := (π.dr, X.u, π.dr.pk, rows π X.born X.b (Path.st _ X.c X.w z), X.v)
def pack (z : (V G).σ) (X : Board π) : (OneWorld.game π.k π.Φ).σ := ((π.dr.pk, [(π.ρ, π.keys)]), inner z X)
variable (π) in
abbrev Path {β : Type} := Under (β := β) (outer (W₀ := Nothing) (fun _ => ()) (top π OK OG)) (OneWorld.game π.k π.Φ).host
def Plays {β : Type} (z : (V G).σ) (p : Wit.Hub π.s π.k β) (X : Board π) (a : β) (X' : Board π) : Prop :=
  Path π OK OG p (pack z X) a (pack z X')
variable {OK OG} {z z' : (V G).σ} {X : Board π} {sl : Slots π} {c : ℕ} {i j : Box.Party G}
theorem passes {x e u t y t'} (h : (OneWorld.taking (β := Bool) π.k π.Φ).host (.act (.go (π.l, x) e)) u =
      (·, u) <$> call (Sum.inl (OnHosts.Up.go (B := OneWorld.net π.k π.Φ) (π.l, x) e)))
    (a : Walk (top π OK OG) ((OneWorld.linked π.k π.Φ).host (.go (π.l, x) e) t) (y, t')) : Path π OK OG (Wit.go x e) (u, t) y (u, t') :=
  comp_walk (L := OneWorld.taking π.k π.Φ) (Γ := OneWorld.linked π.k π.Φ) h a
theorem looks : Path.Looks (V := V G) OK (ProtocolLayer.side π.k.pk) := ⟨⟨_, rfl⟩, fun _ => ⟨_, .ret _⟩⟩
theorem below {x step d o done off b' uc w} (ha : ∀ v : View (E G) (Item G), v.runs = Path.shown X.w →
      X.b.aim π.A π.B v x = some ⟨c, j, π.t, step⟩)
    (hd : ∀ v : View (E G) (Item G), v.runs = Path.shown X.w → X.b.deed π.A π.B π.k.nb v off x = some d)
    (h : Acting π OK OG (π.B.act d) (Path.st _ X.c X.w z) o (Path.st _ uc w z'))
    (hn : ∀ v v' : View (E G) (Item G), v.runs = Path.shown X.w → v'.runs = Path.shown w → X.b.note π.A π.B v v' o 0 x = (done, b'))
    (ad : Lines.Stay.Admits π.B π.k.A (fun _ _ => some 0) (Lines.one π.s π.k idle) π.dr.pk (rows π X.born X.b (Path.st _ X.c X.w z)).2 π.l x) :
    Beneath (Λ := OneWorld.digests π.k π.Φ) (mid π OK OG) (OneWorld.net π.k π.Φ) (π.l, x) ⟨wide π.l c, j, π.t, step⟩ off π.dr.pk
      (rows π X.born X.b (Path.st _ X.c X.w z)) (o, b') (widen π.l done) π.dr.pk
      (rows π (Lines.Stay.births π.B X.born x done) b' (Path.st _ uc w z')) :=
  Lines.Stay.beneath (B := π.B) (A := π.k.A) (Λ := Lines.one π.s π.k idle) (O := mid π OK OG) (x := π.l)
    (Flat.does_look (τ := π.τ) looks) (Flat.does_look (τ := π.τ) looks) ha hd h hn ad

variable (π) in
structure Good : Prop where
  any : π.k.K.ct π.ct
  cap : #π.t.old ≤ π.k.nb ∧ #π.t.old ≤ π.k.N.cap ∧ #π.t.old ≤ 256
  key : ∀ i ∈ π.t.old, π.k.K.key (π.listed i)
  ct : ∀ x, π.k.K.ct (π.dr.table x).1 ∧ π.k.K.dec (π.dr.sk x.1) (π.dr.table x).1 = (π.dr.table x).2
  host : ∀ i ∈ π.Crew, hosts π.dr.pk π.ρ π.keys i = some (π.H i) ∧ π.dr.pk (π.H i) = π.listed i
  apart : ∀ i ∈ π.Crew, ∀ i' ∈ π.Crew, π.H i = π.H i' → i = i'
  early : Lines.Early π.s G π.ρ
  listed : Listed [(π.ρ, π.keys)] π.t (0, 0) π.listed
variable (g : Good π)
include g
theorem Good.sym {a b : Box.Party G} (hb : b ∈ π.Crew) (ha : a ∈ π.Crew) (ne : b ≠ a) : kx π sl b a = kx π sl a b := by
  have hb' : b ∉ G.C := (mem_sdiff.1 hb).2
  have ha' : a ∉ G.C := (mem_sdiff.1 ha).2
  rw [kx, kx, if_neg ha', if_neg ha', if_neg hb', if_neg hb']
  simp only [keyAt, (g.ct (π.H b, sl a b)).2, (g.ct (π.H a, sl b a)).2]
  have swap (x y) : ctx (G := E G) b a x y = ctx (G := E G) a b y x := by
    rcases lt_or_gt_of_ne ne with l | l
    · rw [ctx, ctx, if_pos l, if_neg l.not_gt]
    · rw [ctx, ctx, if_neg l.not_gt, if_pos l]
  rw [swap, add_comm]
omit g in
theorem few (hc : π.hon[c]? = some j) : c < #π.t.old := by
  refine (List.getElem?_eq_some_iff.1 hc).1.trans_le ?_
  rw [← List.toFinset_card_of_nodup (More.cast_nodup π.t)]
  exact card_le_card fun i hi => mem_all.1 (mem_sdiff.1 (More.mem_cast.1 (List.mem_toFinset.1 hi))).1
theorem Good.lt (hc : π.hon[c]? = some j) : c < π.k.nb := (few hc).trans_le g.cap.1
theorem Good.room (hc : π.hon[c]? = some j) : wide π.l c < (0 + 1) * π.k.nb := by
  have := Nat.mul_le_mul_left (0 + 1) (g.lt hc)
  have := π.l.2
  rw [wide, mul_comm c]
  rw [Nat.mul_succ] at *
  omega
theorem Good.small : #(π.t.old ∪ π.t.new) ≤ 256 := by rw [old_new, union_self]; exact g.cap.2.2
theorem Good.single {b} (h : i ∈ peers π.t j) (e : hosts π.dr.pk π.ρ π.keys i = some b) : i ∈ π.Crew ∧ π.H i = b :=
  have q : i ∈ π.Crew := by simpa only [old_new, union_self] using (mem_filter.1 h).1
  ⟨q, Option.some.inj ((g.host i q).1.symm.trans e)⟩
omit g in
theorem head_zero {h} (hh : (honest π.t.old).head? = some h) : π.hon[0]? = some h := More.cast_zero hh

structure Begun (X : Board π) (c : ℕ) : Prop where
  len : X.w.runs.length = c ∧ X.c.notes.made.length = c
  passed : X.w.passed = [] ∧ X.c.notes.sent = []
  kept : ∀ x ∈ X.c.notes.kept, x.2 = (0, 0)
  made : ∀ c' < c, ∀ j, π.hon[c']? = some j →
    X.c.notes.made.lookup c' = some (listing (π.K j) 0) ∧ X.c.rings.lookup c' = some (ring π.blk)
  book : X.b = { (DigestLayer.Book.empty : DigestLayer.Book (E G) (Item G)) with runs := (π.hon.take c).map (began π) }
  keys : X.u.out = [] ∧ X.v.mark = (false, hosts π.dr.pk π.ρ π.keys) ∧ (∀ c, X.u.rid c = none) ∧ ∀ w, X.u.rings w = none
  used : X.u.host = hosts π.dr.pk π.ρ π.keys ∧ ∀ b, X.u.used b ≤ c
  leads : c = 0 → X.c.leads = 0
variable (π) in
def opening : Given (E G) := ⟨π.listed, fun _ => [], 0, 0, 0⟩
attribute [local irreducible] listing in
theorem play_start (ht : π.t.Ok) (hR : 0 < G.coins) (hc : π.hon[c]? = some j) (B : Begun X c) {r}
    (h : Enter.Hops (crew (scene π.law (π.blk.str π.blk) π.t) j) r) (hr : r ≠ .inl none) (hw : waits r = none) :
    ∃ y X', Plays OK OG z (Wit.go (.start j π.t 0) (opening π)) X y X' ∧ Begun X' (c + 1) ∧
      (∃ σ, ∀ sl : Slots π, sl j = σ → Pos π sl X' [] 0 j r c ∧ Told π sl [] j r y) ∧ (∀ x ∈ X.c.notes.kept, x ∈ X'.c.notes.kept) ∧
      ∀ c' < c, X'.w.runs[c']? = X.w.runs[c']? ∧ X'.u.own (wide π.l c') = X.u.own (wide π.l c') := by
  have ho := seat_old hc
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have zero (e : (honest π.t.old).head? = some j) : c = 0 := by_contra fun h0 => More.cast_ne (head_zero e) hc h0 rfl
  obtain ⟨x, m⟩ := starts (K := V G) (O := OK) (ρ := π.law) (s := π.blk.str π.blk) (w := X.w) (z := z) ht (seat_hon hc)
    (B.len.1 ▸ g.lt hc) (fun e => ⟨List.eq_nil_of_length_eq_zero (B.len.1.trans (zero e)), hR⟩) h hr
  obtain ⟨uc, act, c1, c2⟩ := Flat.acts_start (τ := π.τ) (name := sidOf) (gate := fun no => (recOf no).run) (OG := OG) (u := X.c) 0
    (seat_hon hc) (B.len.2 ▸ g.lt hc) (fun e => B.leads (zero e) ▸ hR) (fun _ => g.early) m
  have bl : X.b.runs.length = c := by rw [B.book]; simp [lt.le]
  have d := below (OG := OG) (X := X) (off := 0) (x := .start j π.t 0) (c := c) (j := j) (step := .start) (d := .start j π.t)
    (done := .started) (b' := { X.b with runs := X.b.runs ++ [began π j] }) (fun _ _ => by rw [Book.aim, bl])
    (fun _ _ => if_pos ⟨ht, mem_sdiff.2 ⟨mem_all.2 ho, free hc⟩, bl ▸ g.lt hc, nofun⟩) ((Flat.does act).cmap _)
    (fun v v' e e' => by rw [Book.note, if_pos (by simp [e, e', Path.shown, ProtocolView.looks])]; rfl) rfl
  let σ (i : Box.Party G) : Fin π.k.N.cap := ⟨X.u.used (π.H i), ((B.used.2 _).trans_lt (few hc)).trans_le g.cap.2.1⟩
  have slot (i) (hi : Pairwise.Keyed π.t j i) (q : i ∉ G.C) : X.u.slot π.t j i = some ⟨(π.H i, σ i), j, i, free hc, q, hi.1.symm⟩ := by
    have hi' : i ∈ π.Crew := mem_sdiff.2 ⟨mem_all.1 hi.2.1, q⟩
    have none : #{i' ∈ peers π.t j | i' < i ∧ hosts π.dr.pk π.ρ π.keys i' = some (π.H i)} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun i' p ⟨l, e⟩ => l.ne (g.apart _ (g.single p e).1 _ hi' (g.single p e).2))
    simp only [OnHosts.Notes.slot, B.used.1, (g.host i hi').1, Option.bind_some, none, add_zero]
    exact dif_pos ⟨⟨free hc, q, hi.1.symm⟩, (σ i).2⟩
  obtain ⟨y, u', p, a1, a2, a3, a4, a5, a6⟩ := Path.meets (S := OneWorld.seen π.k π.Φ) (K := π.k.K) (f := π.f)
    (k := π.dr) (e := opening π) (u := X.u) (v := X.v) d (g.room hc) ⟨by simp [B.keys.1], g.small⟩ rfl rfl rfl rfl
    (by rw [B.used.1, (g.host j (seat_hon hc)).1]; rfl) fun i hi => by
      split
      · exact g.key i (mem_all.1 hi.2.1)
      · exact ⟨_, slot i hi ‹_›, (g.host i (mem_sdiff.2 ⟨mem_all.1 hi.2.1, ‹_›⟩)).2 ▸ g.key i (mem_all.1 hi.2.1)⟩
  have own (i) (hi : i ∈ Others π.ρ j) (q : i ∉ G.C) := (a6 i ((keyed_iff ho).2 hi)).2 q _ (slot i ((keyed_iff ho).2 hi) q)
  refine ⟨_, ⟨u', _, uc, _, X.v, _⟩, passes (if_pos g.listed) (walk_keyed p), ⟨by simp [c1, B.len], ⟨B.passed.1, c1 ▸ B.passed.2⟩,
    fun x hx => ?_, fun c' l i hi => ?_, ?_, ⟨a3.trans B.keys.1, B.keys.2.1, fun c => a2 ▸ B.keys.2.2.1 c, fun w => a1 ▸ B.keys.2.2.2 w⟩,
    ⟨a5.1.trans B.used.1, fun b => ?_⟩, nofun⟩, ⟨σ, fun sl e => ⟨⟨⟨⟨j, (π.t, []), x, 0, none, 0, none, none⟩, by simp [← B.len.1],
      rfl, rfl, rfl, rfl⟩, ⟨by rw [B.book]; rfl, a2 ▸ B.keys.2.2.1 _⟩, by simp, fun _ => ⟨a1 ▸ B.keys.2.2.2 _, fun i hi =>
      ⟨(a6 i ((keyed_iff ho).2 hi)).1, fun q => ⟨_, (own i hi q).1, rfl, rfl, e ▸ rfl⟩⟩⟩, by simp [c1, B.passed.2], fun n _ => ?_⟩,
    ⟨rfl, (if_pos rfl).symm, fun _ => ⟨by simp [nonce, began], fun i hi q => e ▸ (own i hi q).2⟩, by simp [sends, hw], by simp⟩⟩⟩,
    fun x hx => c1 ▸ List.mem_append_right _ hx, fun c' l => ⟨List.getElem?_append_left (B.len.1 ▸ l), a4 _ (wide_ne l.ne)⟩⟩
  · rcases List.mem_append.1 (c1 ▸ hx :) with hx | hx
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx; rfl
    · exact B.kept x hx
  · simp only [c1, c2, B.len.1, List.lookup_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · rw [beq_false_of_ne l.ne]; exact B.made c' l i hi
    · rw [beq_self_eq_true, Option.some.inj (hc.symm.trans hi)]; exact ⟨rfl, rfl⟩
  · rw [B.book, List.take_add_one, hc]; simp
  · rw [a5.2, B.used.1]
    exact Nat.add_le_add (B.used.2 b) (card_le_one.2 fun a ha a' ha' => have p := mem_filter.1 ha; have p' := mem_filter.1 ha'
      g.apart _ (g.single p.1 p.2).1 _ (g.single p'.1 p'.2).1 ((g.single p.1 p.2).2.trans (g.single p'.1 p'.2).2.symm))
  · simp only [c1, B.len.1]
    exact List.mem_append_left _ (List.mem_ofFn.2 ⟨_, rfl⟩)
end MoulinUnaided.Whole.Committees.Wit.Even
