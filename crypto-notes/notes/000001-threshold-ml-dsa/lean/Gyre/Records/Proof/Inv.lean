import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.Reader
/-! # The invariant of the parties' state, the signed texts and the values that honest code has read -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {τ : Type} {z : Seeds p.N π} (ρ : Reader z τ) (enc : Text p π → Bytes)

/-- The wire of dealer `i` to `l` carries the key `k`, on the link if `l` is honest. -/
def Carries (t : τ) (sid : Batch p π) (i l : Party p) (k : Key) (w : Wire p π) : Prop :=
  ρ.Val t (.kappa k sid i l) w.kappa ∧ (l ∉ p.C → w.spare = false ∧ ∃ K m : Key, secret z (sid.1.record.keys l) w.ct = some K ∧
    ρ.Val t (.mask false K w.ct sid i l w.kappa) m ∧ w.c = k + m)
/-- The record passed its check: each honest member has drawn the listed key for this purpose. -/
def Drawn.Covers (σ : Drawn p π) (u : Purpose p π) (R : Record p π) : Prop :=
  R.com.Ok ∧ 1 ≤ R.com.f ∧ Set.InjOn R.keys R.com.members ∧ ∀ l ∈ R.com.members, l ∉ p.C → (l, u, R.keys l) ∈ σ
/-- What holds of process `n`. -/
structure Fine (s : State p π) (t : τ) (n : ℕ) (x : Proc p π) : Prop where
  honest : x.party ∉ p.C
  small : n < p.procs
  idle : x.members = none → x.own = none ∧ x.script = none ∧ x.said = [] ∧ ∀ i, x.keys i = none
  dealt : ∀ M ∈ x.members, M.1 x.party = some n ∧ ∃ h ∈ x.own, ∀ l,
    ((M.1 l).isSome ∧ l ≠ x.party ↔ (h.wires l).isSome) ∧ ∀ w ∈ h.wires l, Carries ρ t (x.job, M.1) x.party l (x.out l) w
  objected : ∀ i ∈ x.objected, i ∈ p.C
  keys : ∀ M ∈ x.members, ∀ i ∉ p.C, ∀ k ∈ x.keys i, ∃ y ∈ s.dealer (x.job, M.1) i, k = y.2.out x.party
  script : ∀ V ∈ x.script, ∀ i ∈ V.D, (x.keys i).isSome ∨ i = x.party
  slot : s.seeds[x.slot.val]? = some (x.party, x.job.purpose, x.job.record.keys x.party)
  member : x.party ∈ x.job.com.members
  covers : s.seeds.Covers x.job.purpose x.job.record
  fresh : ∀ y ∈ x.job.fresh, s.seeds.Covers y.1 y.2
  holds : ∀ a ∈ x.job.name, (s.stored x.party a).isSome
  listed : ∀ M ∈ x.members, (∀ i, (M.1 i).isSome → i ∈ x.job.com.members) ∧ x.job.com.T ≤ (Finset.univ.filter fun i => (M.1 i).isSome).card ∧
    (Finset.univ.filter fun i => (M.1 i).isSome).card ≤ x.job.com.T + x.job.com.f
  dealers : ∀ M ∈ x.members, ∀ V ∈ x.script, ∀ i ∈ V.D, (M.1 i).isSome
/-- What holds of a stored share. Each step of its name has a link key of its own. -/
structure OnDisk (s : State p π) (x : Party p × Label p π × Vec 5 Fq) : Prop where
  honest : x.1 ∉ p.C
  member : x.1 ∈ x.2.1.record.com.members
  covers : s.seeds.Covers x.2.1.purpose x.2.1.record
  depth : ∀ d, 1 ≤ d → d ≤ x.2.1.depth → ∃ y ∈ s.seeds, (y.2.1.1.elim 0 Label.depth) + 1 = d
/-- A signed text has its source. -/
def Sourced (z : Seeds p.N π) (s : State p π) (i : Party p) : Text p π → Prop
  | .hello n job e => ∃ x ∈ s.procs[n]?, x.party = i ∧ x.job = job ∧ x.spare.1 = e
  | .head sid h => ∃ y ∈ s.dealer sid i, y.2.own = some h
  | .objection _ j => j ∈ p.C
  | .claim sid c => ∃ y ∈ s.dealer sid i, c ∈ y.2.said
  | .link u e => (i, u, e) ∈ s.seeds
  | .gift sid V a => ∃ y ∈ s.dealer sid i, .shares V [] ∈ y.2.said ∧ ∃ old R r, sid.1 = .reshare old R r ∧
      ∀ j ∈ R.com.members, j ∉ p.C → ∃ w ∈ a j, (secret z (R.keys j) w.1).isSome
structure Good (s : State p π) (t : τ) : Prop where
  procs : ∀ n x, s.procs[n]? = some x → Fine ρ s t n x
  signed : ∀ i m, ρ.Signed t i (enc m) → Sourced z s i m
  apart : z.Apart
  seeds : ∀ (b : ℕ) x, s.seeds[b]? = some x → x.1 ∉ p.C ∧ ∃ h : b < π.slots, (z.kem ⟨b, h⟩).1 = x.2.2 ∧ ⟨b, h⟩ ∈ (ρ.bk t).shown
  once : s.seeds.Pairwise fun x y => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1)
  disk : ∀ x ∈ s.disk, OnDisk s x
/-- Processes stay, with the parts that dealing has set, and the lists of drawn keys and of stored shares grow at their ends. -/
structure State.Later (s s' : State p π) : Prop where
  procs : ∀ (n : ℕ) (x : Proc p π), s.procs[n]? = some x → ∃ y : Proc p π, s'.procs[n]? = some y ∧ y.party = x.party ∧
    y.job = x.job ∧ y.spare = x.spare ∧ (∀ c ∈ x.said, c ∈ y.said) ∧
    (x.members.isSome → y.members = x.members ∧ y.out = x.out ∧ y.own = x.own)
  seeds : s.seeds <+: s'.seeds
  disk : s.disk <+: s'.disk
/-- What the check of a list gives: an encapsulation for each other listed member, which is a link if the member is honest. -/
structure Linked (z : Seeds p.N π) (x : Proc p π) (M : Members p) (links : Party p → Option (Bool × π.kem.CT × Key)) : Prop where
  each : ∀ l, ((M l).isSome ∧ l ≠ x.party ↔ (links l).isSome) ∧
    ∀ w ∈ links l, l ∉ p.C → w.1 = false ∧ secret z (x.job.record.keys l) w.2.1 = some w.2.2
  listed : (∀ i, (M i).isSome → i ∈ x.job.com.members) ∧ x.job.com.T ≤ (Finset.univ.filter fun i => (M i).isSome).card ∧
    (Finset.univ.filter fun i => (M i).isSome).card ≤ x.job.com.T + x.job.com.f

variable {ρ enc}
theorem State.dealer_iff {s : State p π} {sid i n x} : s.dealer sid i = some (n, x) ↔ sid.2 i = some n ∧ s.procs[n]? = some x ∧
    x.party = i ∧ x.job = sid.1 ∧ x.members.map (·.1) = some sid.2 := by
  simp only [State.dealer, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨m, h1, y, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨n, h1, x, ⟨h2, h3⟩, rfl, rfl⟩
theorem State.Later.dealer {s s' : State p π} (h : s.Later s') {sid i y} (hy : y ∈ s.dealer sid i) :
    ∃ y' ∈ s'.dealer sid i, y'.1 = y.1 ∧ y'.2.out = y.2.out ∧ y'.2.own = y.2.own ∧ ∀ c ∈ y.2.said, c ∈ y'.2.said := by
  obtain ⟨n, x⟩ := y
  obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hy
  obtain ⟨y, e, a, b, -, c, d⟩ := h.procs n x h2
  obtain ⟨d1, d2, d3⟩ := d (by cases hm : x.members <;> simp_all)
  exact ⟨(n, y), State.dealer_iff.2 ⟨h1, e, a ▸ h3, b ▸ h4, d1 ▸ h5⟩, rfl, d2, d3, c⟩
theorem stored_mem {s : State p π} {i a v} (h : s.stored i a = some v) : (i, a, v) ∈ s.disk := by
  obtain ⟨⟨j, b, w⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ : j = i ∧ b = a := by simpa using List.find?_some e
  exact List.mem_of_find?_eq_some e
theorem mem_stored {s : State p π} {i a v} (h : (i, a, v) ∈ s.disk) : (s.stored i a).isSome := by
  rw [State.stored, Option.isSome_map, List.find?_isSome]
  exact ⟨_, h, by simp⟩
theorem stored_prefix {s s' : State p π} (h : s.disk <+: s'.disk) {i a v} (e : s.stored i a = some v) : s'.stored i a = some v := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨w, e', rfl⟩ := Option.map_eq_some_iff.1 e
  rw [State.stored, ← hl, List.find?_append, e']; rfl
theorem State.Later.stored {s s' : State p π} (h : s.Later s') {i a v} (e : s.stored i a = some v) : s'.stored i a = some v :=
  stored_prefix h.disk e
theorem State.Later.holds {s s' : State p π} (h : s.Later s') {i a} (e : (s.stored i a).isSome) : (s'.stored i a).isSome := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 e
  rw [h.stored e]; rfl
theorem State.Later.slot {s s' : State p π} (h : s.Later s') {b : ℕ} {x} (e : s.seeds[b]? = some x) : s'.seeds[b]? = some x := by
  obtain ⟨l, hl⟩ := h.seeds
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem State.Later.trans {a b c : State p π} (h : a.Later b) (h' : b.Later c) : a.Later c := by
  refine ⟨fun n x hx => ?_, h.seeds.trans h'.seeds, h.disk.trans h'.disk⟩
  obtain ⟨y, a1, a2, a3, a4, a5, a6⟩ := h.procs n x hx
  obtain ⟨w, b1, b2, b3, b4, b5, b6⟩ := h'.procs n y a1
  refine ⟨w, b1, b2.trans a2, b3.trans a3, b4.trans a4, fun c hc => b5 c (a5 c hc), fun hm => ?_⟩
  obtain ⟨c1, c2, c3⟩ := a6 hm
  obtain ⟨d1, d2, d3⟩ := b6 (c1 ▸ hm)
  exact ⟨d1.trans c1, d2.trans c2, d3.trans c3⟩
theorem Drawn.Covers.mono {σ σ' : Drawn p π} (h : σ <+: σ') {u R} (c : σ.Covers u R) : σ'.Covers u R :=
  ⟨c.1, c.2.1, c.2.2.1, fun l a b => h.subset (c.2.2.2 l a b)⟩
theorem OnDisk.later {s s' : State p π} (h : s.Later s') {x} (e : OnDisk s x) : OnDisk s' x :=
  ⟨e.honest, e.member, e.covers.mono h.seeds, fun d a b => let ⟨y, c, f⟩ := e.depth d a b; ⟨y, h.seeds.subset c, f⟩⟩
theorem Sourced.later {s s' : State p π} (h : s.Later s') {i m} (e : Sourced z s i m) : Sourced z s' i m := by
  cases m with
  | hello n job k =>
    obtain ⟨x, h1, h2, h3, h4⟩ := e
    obtain ⟨y, e, a, b, c, -⟩ := h.procs n x h1
    exact ⟨y, e, a ▸ h2, b ▸ h3, c ▸ h4⟩
  | head sid k => obtain ⟨y, h1, h2⟩ := e; obtain ⟨y', a, -, -, b, -⟩ := h.dealer h1; exact ⟨y', a, b ▸ h2⟩
  | objection _ j => exact e
  | claim sid c => obtain ⟨y, h1, h2⟩ := e; obtain ⟨y', a, -, -, -, b⟩ := h.dealer h1; exact ⟨y', a, b c h2⟩
  | link u k => exact h.seeds.subset e
  | gift sid V a => obtain ⟨y, h1, h2, h3⟩ := e; obtain ⟨y', a, -, -, -, b⟩ := h.dealer h1; exact ⟨y', a, b _ h2, h3⟩
theorem Carries.le {t t' : τ} (h : ρ.Le t t') {sid i l k w} (c : Carries ρ t sid i l k w) : Carries ρ t' sid i l k w :=
  ⟨h.1 _ _ c.1, fun hl => let ⟨a, K, m, b, d, e⟩ := c.2 hl; ⟨a, K, m, b, h.1 _ _ d, e⟩⟩
theorem Fine.later {s s' : State p π} {t t' : τ} (h : s.Later s') (l : ρ.Le t t') {n x} (f : Fine ρ s t n x) : Fine ρ s' t' n x :=
  { f with
    dealt := fun M hM => let ⟨a, k, b, c⟩ := f.dealt M hM; ⟨a, k, b, fun j => ⟨(c j).1, fun w hw => ((c j).2 w hw).le l⟩⟩
    keys := fun M hM i hi k hk => by
      obtain ⟨y, a, b⟩ := f.keys M hM i hi k hk
      obtain ⟨y', c, -, d, -⟩ := h.dealer a
      exact ⟨y', c, d ▸ b⟩
    slot := h.slot f.slot
    covers := f.covers.mono h.seeds
    fresh := fun y hy => (f.fresh y hy).mono h.seeds
    holds := fun a ha => h.holds (f.holds a ha) }
theorem later_set {s s' : State p π} {n x y} (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y)
    (k : y.party = x.party ∧ y.job = x.job ∧ y.spare = x.spare ∧ (∀ c ∈ x.said, c ∈ y.said) ∧
      (x.members.isSome → y.members = x.members ∧ y.out = x.out ∧ y.own = x.own))
    (a : s.seeds <+: s'.seeds := by exact List.prefix_rfl) (b : s.disk <+: s'.disk := by exact List.prefix_rfl) : s.Later s' := by
  refine ⟨fun m w hw => ?_, a, b⟩
  by_cases h : n = m
  · subst h
    obtain rfl : x = w := by simpa [hx] using hw
    exact ⟨y, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], k⟩
  · exact ⟨w, by rw [e, List.getElem?_set_ne h, hw], rfl, rfl, rfl, fun _ h => h, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem later_same {s s' : State p π} (e : s'.procs = s.procs)
    (a : s.seeds <+: s'.seeds := by exact List.prefix_rfl) (b : s.disk <+: s'.disk := by exact List.prefix_rfl) : s.Later s' :=
  ⟨fun _ w hw => ⟨w, e ▸ hw, rfl, rfl, rfl, fun _ h => h, fun _ => ⟨rfl, rfl, rfl⟩⟩, a, b⟩
theorem State.Later.refl (s : State p π) : s.Later s := later_same rfl
/-- The invariant after a move that draws no link key. -/
theorem Good.next {s s' : State p π} {t t' : τ} (g : Good ρ enc s t) (l : ρ.Le t t') (later : s.Later s')
    (procs : ∀ m w, s'.procs[m]? = some w → s.procs[m]? = some w ∨ Fine ρ s' t' m w)
    (new : ∀ i m, ρ.Signed t' i (enc m) → ρ.Signed t i (enc m) ∨ Sourced z s' i m) (seeds : s'.seeds = s.seeds)
    (disk : ∀ x ∈ s'.disk, x ∈ s.disk ∨ OnDisk s' x) : Good ρ enc s' t' :=
  ⟨fun m w hw => (procs m w hw).elim (fun h => (g.procs m w h).later later l) id,
    fun i m h => (new i m h).elim (fun h => (g.signed i m h).later later) id, g.apart,
    fun b x hx => let ⟨a, h, c, d⟩ := g.seeds b x (seeds ▸ hx); ⟨a, h, c, l.shown _ d⟩, seeds ▸ g.once,
    fun x hx => (disk x hx).elim (fun h => (g.disk x h).later later) id⟩
/-- The invariant after one process has changed. -/
theorem Good.set {s s' : State p π} {t t' : τ} (g : Good ρ enc s t) (l : ρ.Le t t') {n x y} (hx : s.procs[n]? = some x)
    (e : s'.procs = s.procs.set n y) (later : s.Later s') (f : Fine ρ s' t' n y)
    (new : ∀ i m, ρ.Signed t' i (enc m) → ρ.Signed t i (enc m) ∨ Sourced z s' i m) (seeds : s'.seeds = s.seeds := by rfl)
    (disk : ∀ x ∈ s'.disk, x ∈ s.disk ∨ OnDisk s' x := by exact fun _ h => .inl h) : Good ρ enc s' t' := by
  refine g.next l later (fun m w hw => ?_) new seeds disk
  by_cases h : n = m
  · subst h
    rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hw
    cases hw; exact .inr f
  · rw [e, List.getElem?_set_ne h] at hw
    exact .inl hw
theorem Good.same {s s' : State p π} {t t' : τ} (g : Good ρ enc s t) (l : ρ.Le t t') (e : s'.procs = s.procs)
    (new : ∀ i m, ρ.Signed t' i (enc m) → ρ.Signed t i (enc m) ∨ Sourced z s' i m) (seeds : s'.seeds = s.seeds := by rfl)
    (disk : s'.disk = s.disk := by rfl) : Good ρ enc s' t' :=
  g.next l (later_same e (seeds ▸ List.prefix_rfl) (disk ▸ List.prefix_rfl)) (fun _ _ h => .inl (e ▸ h)) new seeds
    fun _ h => .inl (disk ▸ h)
/-- The invariant passes to another reader with the same book, if the wires of the dealers carry their keys there too. -/
theorem Good.across {τ' : Type} {ρ' : Reader z τ'} {s : State p π} {t t'} (g : Good ρ enc s t) (bk : ρ'.bk t' = ρ.bk t)
    (c : ∀ sid i, ∀ y ∈ s.dealer sid i, ∀ l w, Carries ρ t sid i l (y.2.out l) w → Carries ρ' t' sid i l (y.2.out l) w) :
    Good ρ' enc s t' := by
  refine ⟨fun n x hx => ?_, fun i m h => g.signed i m (by rwa [Reader.Signed, bk] at h), g.apart, bk ▸ g.seeds, g.once, g.disk⟩
  have f := g.procs n x hx
  refine { f with dealt := fun M hM => ?_ }
  obtain ⟨a, h, hh, r⟩ := f.dealt M hM
  exact ⟨a, h, hh, fun l => ⟨(r l).1, fun w hw =>
    c (x.job, M.1) x.party (n, x) (State.dealer_iff.2 ⟨a, hx, rfl, rfl, by rw [hM]; rfl⟩) l w ((r l).2 w hw)⟩⟩
/-- The invariant at the start. -/
theorem good_start (h : z.Apart) {t} (e : (ρ.bk t).signed = []) : Good ρ enc ⟨[], [], [], []⟩ t :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp [Reader.Signed, e] at h, h, fun _ _ h => by simp at h, .nil, fun _ h => by simp at h⟩

/-! ## Slots and links -/
theorem secret_slot (h : z.Apart) (b : Slot π) (ct) : secret z (z.kem b).1 ct = uniformKey True z b ct := by
  unfold secret
  cases e : (List.finRange π.slots).find? fun c => (z.kem c).1 = (z.kem b).1 with
  | none => simpa using List.find?_eq_none.1 e b (List.mem_finRange b)
  | some c => obtain rfl : c = b := h (by simpa using List.find?_some e); rfl
theorem secret_some {ek ct K} (h : secret z ek ct = some K) : ∃ b, (z.kem b).1 = ek ∧ uniformKey True z b ct = some K := by
  obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨b, by simpa using List.find?_some e, h⟩
theorem uniform_link (a : Tag π.seats) (b : Slot π) : (uniformKey True z b (z.link a b).1).isSome := by
  rw [uniformKey, Option.isSome_map, List.find?_isSome]
  exact ⟨a, List.mem_finRange _, by simp⟩
/-- What the ideal service gives for a link. -/
def linkOf (z : Seeds p.N π) (a : Tag π.seats) (b : Slot π) : π.kem.CT × Key :=
  ((z.link a b).1, (uniformKey True z b (z.link a b).1).getD (z.link a b).2)
theorem secret_linkOf (h : z.Apart) (a : Tag π.seats) (b : Slot π) :
    secret z (z.kem b).1 (linkOf z a b).1 = some (linkOf z a b).2 := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 (uniform_link (z := z) a b)
  simp only [secret_slot h, linkOf, hK, Option.getD_some]
theorem Reader.Runs.link {a : Tag π.seats} {b t r t'} (h : ρ.Runs (Records.use (.link a b)) t r t') :
    r = some (linkOf z a b) :=
  h.use (P := fun r => r.1 = _) (by simp only [service, serveWith]; rfl)
theorem Reader.Runs.decaps {b c K t r t'} (hK : uniformKey True z b c = some K) (h : ρ.Runs (Records.use (.decaps b c)) t r t') :
    r = K := h.use (P := fun r => r.1 = K) (by simp only [service, serveWith, hK]; rfl)
theorem Reader.Runs.key {b t r t'} (h : ρ.Runs (Records.use (.key b)) t r t') : r = (z.kem b).1 ∧ b ∈ (ρ.bk t').shown :=
  h.use (P := fun r => r.1 = _ ∧ b ∈ r.2.shown) (by simp only [service, serveWith]; exact ⟨rfl, .head _⟩)
theorem Label.purpose_ne (a : Label p π) : a.purpose.1 ≠ some a := by
  cases a with
  | born => exact nofun
  | moved old R r M V => exact fun e => by simpa [Label.depth] using congrArg Label.depth (Option.some.inj e)
/-- The encapsulation is a link to a drawn key with a fitting purpose, or else a wrap. -/
theorem linkTo_cases (σ : Drawn p π) (a : Slot π) (i u ek) :
    (∃ (g : Bool) (b : Slot π) (x : _), σ[b.val]? = some x ∧ x.2.2 = ek ∧ (if g then x.2.1.1.map Label.purpose = some u else x.2.1 = u) ∧
      linkTo σ a i u ek = linkAt u.2.2 i g b) ∨
    (∀ (b : Slot π) x, σ[b.val]? = some x → x.2.2 = ek → x.2.1 ≠ u ∧ x.2.1.1.map Label.purpose ≠ some u) ∧
      linkTo σ a i u ek = use (.wrap a ek) := by
  unfold linkTo
  split
  · next b h => obtain ⟨x, c, d, e⟩ := Drawn.slot_some h; exact .inl ⟨false, b, x, c, d, e, rfl⟩
  · next b _ h => obtain ⟨x, c, d, e⟩ := Drawn.slot_some h; exact .inl ⟨true, b, x, c, d, e, rfl⟩
  · next h h' => exact .inr ⟨fun b x c d => ⟨fun e => Drawn.slot_none h b c ⟨d, e⟩, fun e => Drawn.slot_none h' b c ⟨d, e⟩⟩, rfl⟩
namespace Good
variable {s : State p π} {t : τ} (g : Good ρ enc s t)
include g
theorem key {b : Slot π} {x} (h : s.seeds[b.val]? = some x) : (z.kem b).1 = x.2.2 := let ⟨_, _, e, _⟩ := g.seeds _ _ h; e
theorem drawer {x} (h : x ∈ s.seeds) : x.1 ∉ p.C := let ⟨b, e⟩ := List.getElem?_of_mem h; (g.seeds b x e).1
theorem slot_of {x} (h : x ∈ s.seeds) : ∃ b : Slot π, s.seeds[b.val]? = some x := by
  obtain ⟨b, e⟩ := List.getElem?_of_mem h
  obtain ⟨-, hb, -⟩ := g.seeds b x e
  exact ⟨⟨b, hb⟩, e⟩
/-- A key lies in one slot. -/
theorem slot_inj {a b : Slot π} {x y} (ha : s.seeds[a.val]? = some x) (hb : s.seeds[b.val]? = some y) (e : x.2.2 = y.2.2) :
    a = b ∧ x = y := by
  obtain rfl : a = b := g.apart ((g.key ha).trans (e.trans (g.key hb).symm))
  exact ⟨rfl, Option.some.inj (ha.symm.trans hb)⟩
theorem seed_inj {x y} (hx : x ∈ s.seeds) (hy : y ∈ s.seeds) (e : x.2.2 = y.2.2) : x = y :=
  let ⟨_, a⟩ := g.slot_of hx; let ⟨_, b⟩ := g.slot_of hy; (g.slot_inj a b e).2
theorem length_seeds : s.seeds.length ≤ π.slots := by
  by_contra h
  obtain ⟨-, hb, -⟩ := g.seeds π.slots _ (List.getElem?_eq_getElem (not_le.1 h))
  exact lt_irrefl _ hb
theorem depth_held {x} (h : OnDisk s x) : x.2.1.depth ≤ π.slots := by
  have sub : Finset.Icc 1 x.2.1.depth ⊆ (s.seeds.map fun y => (y.2.1.1.elim 0 Label.depth) + 1).toFinset := fun d hd => by
    obtain ⟨y, b, c⟩ := h.depth d (Finset.mem_Icc.1 hd).1 (Finset.mem_Icc.1 hd).2
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨y, b, c⟩)
  have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have := g.length_seeds
  simp only [Nat.card_Icc, List.length_map] at *
  omega
/-- A stored name has at most as many steps as there are slots. -/
theorem depth {i a} (h : (s.stored i a).isSome) : a.depth ≤ π.slots :=
  let ⟨_, h⟩ := Option.isSome_iff_exists.1 h; g.depth_held (g.disk _ (stored_mem h))
theorem secret_seed {b : Slot π} {x} (h : s.seeds[b.val]? = some x) (ct) : secret z x.2.2 ct = uniformKey True z b ct := by
  rw [← g.key h, secret_slot g.apart]
/-- A process opens with the key that its record lists for it. -/
theorem opens {n : ℕ} {x} (hx : s.procs[n]? = some x) (ct) :
    secret z (x.job.record.keys x.party) ct = uniformKey True z x.slot ct := g.secret_seed (g.procs n x hx).slot ct
/-- To a drawn key of the same purpose, the encapsulation is the link for dealings. -/
theorem linkTo_deal {b : Slot π} {l u ek} (h : s.seeds[b.val]? = some (l, u, ek)) (a i) :
    linkTo s.seeds a i u ek = linkAt u.2.2 i false b := by
  unfold linkTo
  cases e : s.seeds.slot fun x => x.2.2 = ek ∧ x.2.1 = u with
  | none => exact (Drawn.slot_none e b h ⟨rfl, rfl⟩).elim
  | some c => obtain ⟨x, c1, c2, -⟩ := Drawn.slot_some e; rw [(g.slot_inj c1 h c2).1]
/-- To a key drawn for a move of the sharing, the encapsulation is the link for gifts. -/
theorem linkTo_gift {b : Slot π} {l old w ek} (h : s.seeds[b.val]? = some (l, (some old, w), ek)) (a i) :
    linkTo s.seeds a i old.purpose ek = linkAt old.purpose.2.2 i true b := by
  rcases linkTo_cases s.seeds a i old.purpose ek with ⟨k, c, x, c1, c2, c3, e⟩ | ⟨n, -⟩
  · obtain ⟨rfl, rfl⟩ := g.slot_inj c1 h c2
    cases k with
    | true => exact e
    | false => exact (old.purpose_ne (congrArg Prod.fst (show (some old, w) = old.purpose from c3)).symm).elim
  · exact ((n b _ h rfl).2 rfl).elim
/-- For a drawn key with a fitting purpose, an encapsulation is a link with a uniform key. -/
theorem linkTo_runs {x} (hx : x ∈ s.seeds) {a i u} (hu : x.2.1 = u ∨ x.2.1.1.map Label.purpose = some u)
    {τ' : Type} {ρ' : Reader z τ'} {t₁ r t₂} (run : ρ'.Runs (linkTo s.seeds a i u x.2.2) t₁ r t₂) :
    ∀ e ∈ r, secret z x.2.2 e.1 = some e.2 := by
  rcases linkTo_cases s.seeds a i u x.2.2 with ⟨k, c, y, c1, c2, -, e⟩ | ⟨n, -⟩
  · rcases linkAt_cases u.2.2 i k c with e' | ⟨_, -, e'⟩ <;> rw [e, e'] at run
    · rw [run.pure.1]; nofun
    · rw [run.link, ← c2, ← g.key c1]
      rintro _ ⟨⟩; exact secret_linkOf g.apart _ c
  · obtain ⟨b, hb⟩ := g.slot_of hx
    exact (hu.elim (n b x hb rfl).1 (n b x hb rfl).2).elim
end Good

def unmaskAt (x : Proc p π) (sid : Batch p π) (i : Party p) (κ : Digest) (spare : Bool) (a : π.kem.CT × Key) : Code p π (Option Key) := do
  let K ← if spare then pure (π.opens x.spare.2 a.1) else use (.decaps x.slot a.1)
  let k : Key := a.2 - (← ask (.mask spare K a.1 sid i x.party κ))
  pure (if (← ask (.kappa k sid i x.party)) = κ then some k else none)
theorem unmask_eq (x : Proc p π) (sid i w a) : unmask x sid i w a = unmaskAt x sid i w.kappa
    (w.spare ∨ (i ∈ x.objected ∧ a.isSome)) (if i ∈ x.objected then a.getD (w.ct, w.c) else (w.ct, w.c)) := rfl
theorem unmask_link {x : Proc p π} {sid i w} (a) (ho : i ∉ x.objected) (hs : w.spare = false) :
    unmask x sid i w a = unmaskAt x sid i w.kappa false (w.ct, w.c) := by simp [unmask_eq, ho, hs]
/-- On an honest dealer's wire, an honest member unmasks the dealer's key. -/
theorem unmask_true {x : Proc p π} {sid i w a k t r t'} (hj : x.party ∉ p.C)
    (op : ∀ ct, secret z (sid.1.record.keys x.party) ct = uniformKey True z x.slot ct) (ho : i ∉ x.objected)
    (c : Carries ρ t sid i x.party k w) (h : ρ.Runs (unmask x sid i w a) t r t') : r = some k := by
  obtain ⟨hs, K, m, hK, hm, hc⟩ := c.2 hj
  rw [unmask_link a ho hs] at h
  simp only [unmaskAt, Bool.false_eq_true, if_false] at h
  obtain ⟨K', u, h1, h⟩ := h.bind
  obtain ⟨m', u', h2, h⟩ := h.bind
  obtain ⟨κ, u'', h3, h⟩ := h.bind
  obtain rfl : K' = K := h1.decaps (op _ ▸ hK)
  obtain rfl : m' = m := (h2.ask (x := .mask ..) trivial).2 _ (h1.le.1 _ _ hm)
  have e : w.c - m' = k := by rw [hc]; simp
  rw [e] at h3 h
  rw [(h3.ask (x := .kappa ..) trivial).2 _ ((h1.le.trans h2.le).1 _ _ c.1)] at h
  simpa using h.pure.1
end Gyre.Records
