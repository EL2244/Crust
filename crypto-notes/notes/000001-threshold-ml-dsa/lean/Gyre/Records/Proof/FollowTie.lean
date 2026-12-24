import Gyre.Records.Proof.FollowTools
/-! # How the invariant of Follows passes to a new state -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq} {enc : Text p π → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s u : Shadow p π} {t t₁ : Reshare.State p}

theorem count_mono (h : ∀ c ∈ t.said, c ∈ t₁.said) (a y) : t.count a y ≤ t₁.count a y :=
  card_le_card fun j hj => by
    have := (mem_filter.1 hj).2; exact mem_filter.2 ⟨mem_univ _, this.1, this.2.imp id (h _)⟩
theorem Mirrors.wider {n x a W} (m : Mirrors g ω s t n x a W) (w : Wider s u) (e : t₁.procs[n]? = t.procs[n]?)
    (i : u.items n = s.items n) (k : u.known n = s.known n) (o : n ∈ u.opened → n ∈ s.opened) (h : ∀ c ∈ t.said, c ∈ t₁.said) :
    Mirrors g ω u t₁ n x a W where
  task := w.task m.task
  proc := e ▸ m.proc
  fresh := m.fresh
  dealt := by rw [i, k]; exact m.dealt
  script V hV M hM := let ⟨a, b, h', c, d⟩ := m.script V hV M hM
    ⟨w.view a, b, h', c, fun i hi => let ⟨e, f, hf, r⟩ := d i hi; ⟨e, f, hf, fun c => let ⟨e, he, r⟩ := r c; ⟨e, w.find he, r⟩⟩⟩
  said M hM y hy := let ⟨y', a, b⟩ := m.said M hM y hy; ⟨y', w.claim a, h _ b⟩
  voted := m.voted
  opened c M hM := let ⟨a, b, d⟩ := m.opened (o c) M hM; ⟨a, b, d.trans (count_mono h ..)⟩
theorem dealer_bare (s : Shadow p π) (a : State p π) : (s.on a.bare).dealer = (s.on a).dealer := by
  funext sid i; simp only [Shadow.dealer, Shadow.on, State.bare, List.getElem?_map]
  cases sid.2 i with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    cases a.procs[n]? with
    | none => rfl
    | some x => simp only [Option.map_some, Option.filter, Proc.bare]; split <;> rfl
theorem same_of_bare' {a b : State p π} (e : b.bare = a.bare) : Same a b := fun s sid i => by
  rw [← dealer_bare, e, dealer_bare]
theorem shadow_dealer {s : Shadow p π} {sid i y} : s.dealer sid i = some y ↔ ∃ w ∈ s.state.dealer sid i, y = (w.1, w.2.out, w.2.own) := by
  simp only [Shadow.dealer, State.dealer, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, h, x, hx, rfl⟩; exact ⟨(n, x), ⟨n, h, x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, h, x, hx, rfl⟩, rfl⟩; exact ⟨n, h, x, hx, rfl⟩
theorem wider_of_later (e : s.entries <+: u.entries) (l : s.state.Later u.state) : Wider s u := ⟨e, fun sid i y hy => by
  obtain ⟨w, hw, rfl⟩ := shadow_dealer.1 hy
  obtain ⟨w', hw', a, b, c, -⟩ := l.dealer hw
  exact shadow_dealer.2 ⟨w', hw', by rw [a, b, c]⟩⟩
/-- The invariant of the parties reads the book, and the values at dealers that stay. -/
theorem Good.carry {st : State p π} (G : Good (reader g z wd ω gf) enc st s) (b : u.book = s.book)
    (d : ∀ sid i, ∀ w ∈ st.dealer sid i, (∃ y ∈ s.dealer sid i, y.2.1 = w.2.out) ∧ ∃ y ∈ u.dealer sid i, y.2.1 = w.2.out) :
    Good (reader g z wd ω gf) enc st u := by
  refine G.across b fun sid i y hy l w c => ⟨?_, c.2⟩
  obtain ⟨⟨y, y1, y2⟩, y', y3, y4⟩ := d sid i y hy
  exact (c.1.trans (if_pos ⟨y, y1, congrFun y2 l⟩)).trans (if_pos ⟨y', y3, congrFun y4 l⟩).symm
theorem forall₂_mono {α β : Type} {R S : α → β → Prop} {a b} (h : List.Forall₂ R a b) (i : ∀ x y, R x y → S x y) : List.Forall₂ S a b :=
  h.imp fun _ _ => i _ _
theorem Tied.update {s' st' n} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (e : s.entries <+: u.entries) (l : s.state.Later u.state)
    (L : Listed g u) (sh : Shows (Disclosed t₁) u) (good : Good (reader g z wd ω gf) enc u.state u) (bare : Dressed st' u.state)
    (others : ∀ m ≠ n, u.state.procs[m]? = s.state.procs[m]? ∧ t₁.procs[m]? = t.procs[m]? ∧ u.items m = s.items m ∧
      u.known m = s.known m ∧ (m ∈ u.opened → m ∈ s.opened))
    (len : t₁.procs.length = u.state.procs.length) (me : ∀ y, u.state.procs[n]? = some y → ∃ a W, Mirrors g ω u t₁ n y a W)
    (old : ∀ c ∈ t.said, c ∈ t₁.said)
    (new : ∀ y ∈ t₁.said, y ∈ t.said ∨ ∃ x M, u.state.procs[n]? = some x ∧ x.members = some M ∧ x.party = y.1 ∧
      trSid u (x.job, M.1) = some y.2.1 ∧ ∃ c ∈ x.said, trClaim u (x.job, M.1) c = some y.2.2)
    (disk : List.Forall₂ (fun a b => a.1 = b.1 ∧ trName u a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) u.state.disk t₁.disk)
    (first : List.Forall₂ (fun a b => trSid u a.1 = some b.1 ∧ trView u a.1 a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) u.state.first t₁.first)
    (shown : ∀ m ∈ u.opened, m ∈ s.opened ∨ ∃ x, u.state.procs[m]? = some x ∧ x.members.isSome) :
    Tied g z ω enc (reader g z wd ω gf) u (u.on st') t₁ := by
  have w := wider_of_later e l
  refine ⟨rfl, bare, L, sh, good, len, fun m x hx => ?_, fun y hy => ?_, disk, first, fun m hm => (shown m hm).elim (fun h =>
    let ⟨x, a, b⟩ := T.shown m h; let ⟨y, c, _, _, _, _, d⟩ := l.procs m x a; ⟨y, c, (d b).1 ▸ b⟩) id⟩
  · by_cases c : m = n
    · subst c; exact me x hx
    · obtain ⟨a, b, d, f, o⟩ := others m c
      obtain ⟨A, W, r⟩ := T.procs m x (a ▸ hx); exact ⟨A, W, r.wider w b d f o old⟩
  · rcases new y hy with h | ⟨x, M, h⟩
    · obtain ⟨m, x, M, a, b, c, d, k, f, r⟩ := T.said y h
      obtain ⟨x', a', p1, p2, -, p3, p4⟩ := l.procs m x a
      exact ⟨m, x', M, a', (p4 (by simp [b])).1.trans b, p1.trans c, p2 ▸ w.sid d, k, p3 k f, p2 ▸ w.claim r⟩
    · exact ⟨n, x, M, h⟩
theorem Tied.diskW {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (w : Wider s u) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ trName u a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) s.state.disk t.disk :=
  forall₂_mono T.disk fun _ _ h => ⟨h.1, w.name h.2.1, h.2.2⟩
theorem Tied.firstW {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (w : Wider s u) :
    List.Forall₂ (fun a b => trSid u a.1 = some b.1 ∧ trView u a.1 a.2.1 = some b.2.1 ∧ a.2.2 = b.2.2) s.state.first t.first :=
  forall₂_mono T.first fun _ _ h => ⟨w.sid h.1, w.view h.2.1, h.2.2⟩
/-- Reads and signatures alone. -/
theorem Tied.moved {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (m : Moved g s u) (good : Good (reader g z wd ω gf) enc s.state u) :
    Tied g z ω enc (reader g z wd ω gf) u (u.on s'.state) t := by
  refine T.update (n := s.state.procs.length) m.entries (m.state ▸ .refl _) m.listed (T.shows.moved m) (m.state ▸ good)
    (m.state ▸ T.bare) (fun _ _ => by rw [m.state, m.items, m.known, m.opened]; exact ⟨rfl, rfl, rfl, rfl, id⟩) (m.state ▸ T.length)
    (fun y hy => by rw [m.state] at hy; simp at hy) (fun _ h => h) (fun _ h => .inl h) (m.state ▸ T.diskW m.wider) (m.state ▸ T.firstW m.wider)
    fun _ h => .inl (m.opened ▸ h)
theorem Tied.grown {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (m : Grown g s u) : Tied g z ω enc (reader g z wd ω gf) u (u.on s'.state) t :=
  T.moved m.moved (T.good.carry (by rw [m.eq]) fun sid i w hw => by
    rw [m.dealer]; exact and_self_iff.2 ⟨_, shadow_dealer.2 ⟨w, hw, rfl⟩, rfl⟩)
theorem Tied.same {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) : Same s.state s'.state := same_of_bare' T.bare.1

/-- The invariant does not read the noted shares. -/
theorem Good.regift {st : State p π} {gf'} (G : Good (reader g z wd ω gf) enc st s) : Good (reader g z wd ω gf') enc st s :=
  G.across rfl fun _ _ _ _ _ _ c => c
theorem Tied.regift {s' gf'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) : Tied g z ω enc (reader g z wd ω gf') s s' t :=
  { T with good := T.good.regift }

/-! ## Places -/
theorem stored_eq [Countable π.kem.EK] {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (sh : s.entries.length < q ^ 16) {i a a'} (h : trName s a = some a') :
    t.stored i a' = s.state.stored i a := by
  unfold Reshare.State.stored State.stored
  have := T.disk
  generalize s.state.disk = A at this; generalize t.disk = B at this
  induction this with
  | nil => rfl
  | @cons x y _ _ r _ ih =>
    have : (y.1 = i ∧ y.2.1 = a') ↔ (x.1 = i ∧ x.2.1 = a) := and_congr (by rw [r.1])
      ⟨fun e => name_inj T.listed sh (e ▸ r.2.1) h, fun e => Option.some.inj (r.2.1.symm.trans (e ▸ h))⟩
    by_cases c : x.1 = i ∧ x.2.1 = a
    · rw [List.find?_cons_of_pos (by simpa using this.2 c), List.find?_cons_of_pos (by simpa using c)]; exact congrArg some r.2.2.symm
    · rw [List.find?_cons_of_neg (by simpa using mt this.1 c), List.find?_cons_of_neg (by simpa using c)]; exact ih
theorem rows_eq {job a} (h : trTask s job = some a) (M) : rowsOf (a, M) = Batch.rows (job, M) := by
  simp only [Batch.rows, rowsOf, trTask_rows h]; rfl
theorem size_eq {job a} (h : trTask s job = some a) (M D) : Reshare.size (a, M) D = Reshare.size (job.task, M) D := by
  simp only [Reshare.size, rows_eq h, trTask_com h, Job.task_com]; rfl
/-- The program reads the key and the new committee alone. -/
theorem program_tr {S : Type} [CommRing S] [Algebra Fq S] {job a} (h : trTask s job = some a) (n) (s1 : Vec 5 S) (τ) :
    program Γ H E n s1 τ a.kind = program Γ H E n s1 τ job.task.kind := by
  cases job with
  | keygen => cases h; rfl
  | sign => obtain ⟨b, hb, rfl⟩ := trTask_sign.1 h; simp only [program, Job.task, trName_key hb]
  | reshare => obtain ⟨b, hb, rfl⟩ := trTask_reshare.1 h; rfl
theorem tape_congr {c : Committee p} {D : Finset (Party p)} {v v' : Party p → Rows p Fq} (h : ∀ i ∈ D, v i = v' i) : tape c D v = tape c D v' :=
  funext fun _ => sum_congr rfl fun i hi => by rw [h i hi]
/-- The ideal process stands where the true one does. -/
theorem node_eq [Countable π.kem.EK] {s'} (T : Tied g z ω enc (reader g z wd ω gf) s s' t) (sh : s.entries.length < q ^ 16) {n x a W M}
    (m : Mirrors g ω s t n x a W) (hM : x.members = some M) : node Γ H E ω t (a, M.1) x.party W = place Γ H E s.state x := by
  unfold place
  cases hV : x.script with
  | none => rw [m.fresh hV]; rfl
  | some V =>
    obtain ⟨-, -, h', rfl, r⟩ := m.script V hV M hM
    rw [hM]; simp only [node]
    rw [size_eq m.task, program_tr m.task, trTask_com m.task, tape_congr (v' := x.points) fun i hi => (r i hi).1.symm]
    obtain ⟨e, k⟩ := trTask_name m.task
    have : a.name.bind (t.stored x.party) = x.job.name.bind (s.state.stored x.party) := by
      rw [e]; cases hn : x.job.name with
      | none => rfl
      | some b => obtain ⟨b', hb⟩ := Option.isSome_iff_exists.1 (k b hn); simp only [Option.bind_some, hb, stored_eq T sh hb]
    rw [this]
/-- The shape of a place does not read points or shares. -/
theorem place_shape (G : Γ.Good) (a b : State p π) {x y : Proc p π} (e : y.bare = x.bare) :
    (place Γ H E b y).2 = (place Γ H E a x).2 ∧ (place Γ H E b y).1.map (fun _ => PUnit.unit) = (place Γ H E a x).1.map fun _ => PUnit.unit := by
  have h1 : y.script = x.script := (congrArg Proc.script e :)
  have h2 : y.members = x.members := (congrArg Proc.members e :)
  have h3 : y.job = x.job := (congrArg Proc.job e :)
  unfold place; rw [h1, h2, h3]
  split
  · rename_i V M _ _
    have k s1 τ := Reshare.skeleton_eq (S := Fq) G H E (x.job.task, M.1) V.D (fun _ => none) s1 τ V.rest
    have k' s1 τ s1' τ' := (k s1 τ).symm.trans (k s1' τ')
    exact ⟨(Prod.ext_iff.1 (k' _ _ _ _)).2, (Prod.ext_iff.1 (k' _ _ _ _)).1⟩
  · exact ⟨rfl, rfl⟩
end Gyre.Records
