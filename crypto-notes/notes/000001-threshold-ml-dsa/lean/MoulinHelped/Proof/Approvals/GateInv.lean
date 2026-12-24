import MoulinHelped.Proof.Approvals.GateBase
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open Moulin.Engine (nth)
variable {G : Setup} (k : Kit G) (o : Oracles) (h : Bytes → Dig)

inductive Rooted (seen : List Bytes) (parts : List Bytes) : Bytes → Prop
  | rid (nb) : encode (label "rid" :: (parts ++ nb)) ∈ seen → Rooted seen parts (hashOf h "rid" (parts ++ nb))
  | view (d common) : Rooted seen parts d → encode [label "view", d, common] ∈ seen → Rooted seen parts (hashOf h "view" [d, common])
def Short (parts : List Bytes) : Prop := ∀ p ∈ parts, p.length < 2 ^ 100
def Toward (parts : List Bytes) (y : Bytes) : Prop := Short parts ∧
  ((∃ v K s, parts = [v, [1], K, y, s, []]) ∨ ∃ v K r s n x, parts = [v, [3], K, r, s, n, y, x])
variable (d : Hosts G) (z : St G)
def Vouched (e : Party G × Report) (m : Bytes) : Prop := e ∈ d.vouched ∧ e ∈ d.disk ∧ e.2.Reads ∧ holdsIn e.2 ∈ d.seen ∧ m = holdsOf h e.2
def Spent (τ : Trace G) : Task G → Prop
  | .keygen ρ => τ.makes ∧ τ.joins ∧ (ρ, τ.new) ∈ d.committees ∧ τ.new = τ.parts.getD 3 [] ∧
      ∃ g, (τ.party, g) ∈ d.spent ∧ g.r.name = [] ∧ (ρ, g.new) ∈ d.committees
  | .batch .. => ¬ τ.makes ∧ ¬ τ.joins
  | .reshare S key ρ => ¬ τ.makes ∧ (τ.joins ↔ τ.party ∉ S) ∧ (ρ, τ.new) ∈ d.committees ∧ τ.new = τ.parts.getD 6 [] ∧ τ.r.rho = key.rho ∧ τ.r.t = key.t ∧
      ∃ g, (τ.party, g) ∈ d.spent ∧ g.r.name = τ.parts.getD 5 [] ∧ (g.joins ↔ τ.party ∉ S) ∧ (ρ, g.new) ∈ d.committees ∧
        (key.committee, g.r.committee) ∈ d.committees ∧ g.r.rho = key.rho ∧ g.r.t = key.t
structure Tied (τ : Trace G) (l : Link G) : Prop where
  (seat : τ.party = l.party) (parts : τ.parts = l.parts) (spent : Spent d τ l.task) (own : ¬ τ.joins → (τ.party, τ.r) ∈ d.disk)
  (count : l.task.attempts = 0 → l.isOpen → τ.n = l.n)
  (rid : l.task.attempts = 0 → l.n ≠ 0 → ∃ nb, encode (label "rid" :: (l.parts ++ nb)) ∈ d.seen ∧ l.sid = hashOf h "rid" (l.parts ++ nb))
  (rho : τ.makes → l.isOpen → 25 ≤ l.n → τ.r.rho = rhoSeen z.2 l)
  (lst : τ.makes → l.isOpen → 27 ≤ l.n → τ.r.t = Moulin.Proof.reduced fun c => (coeffs l.task (listSeen z.2 l) (c % (l.task.f + 1)) (c / (l.task.f + 1))).1)
  (rooted : τ.n ≠ 0 → Rooted h d.seen τ.parts τ.digest)
structure Filing (e : Party G × Report) : Prop where
  (home : (G.committee e.1, e.2.committee) ∈ d.committees) (key : keyIn o h e.2 ∈ d.seen)
  (name : ∃ parts, Toward parts e.2.committee ∧ Rooted h d.seen parts e.2.name)
structure Good : Prop where
  rosters : d.committees = z.1.committees.map (fun x => (x.1, x.2.2)) ∧ ∀ x ∈ z.1.committees, encode [label "cohort", x.2.1] ∈ d.seen
  traces : d.traces.length = z.1.links.length ∧ ∀ (c : ℕ) τ l, d.traces[c]? = some τ → z.1.links[c]? = some l → Tied h d z τ l
  disk : List.Forall₂ (fun e p => e.1 = p.1 ∧ e.2.rho = p.2.rho ∧ e.2.t = p.2.t) d.disk (pubs z.2)
  filed : ∀ e ∈ d.disk, Filing o h d e
  apart : d.disk.Pairwise fun e e' => ¬ (k.host e.1 = k.host e'.1 ∧ e.2.committee = e'.2.committee)
  grants : ∀ g ∈ d.grants, ¬ g.joins → ∃ j, k.host j = g.host ∧ (j, g.r) ∈ d.disk
  approved : ∀ x ∈ d.approved, x.2.2.take 1 = [255] → ∃ e, k.host e.1 = x.1 ∧ e.2.name = x.2.1 ∧ Vouched h d e x.2.2
  began : ∀ j m, Began z.2 j m → (j, m) ∈ d.opened
  opened : ∀ x ∈ d.opened, x.2.take 1 = [255] → ∃ r, Vouched h d (x.1, r) x.2
variable {k o h d z}

theorem Rooted.mono {l l' parts y} (u : Rooted h l parts y) (s : l ⊆ l') : Rooted h l' parts y := by
  induction u with
  | rid nb m => exact .rid nb (s m)
  | view d c _ m ih => exact .view d c ih (s m)
theorem Rooted.length {l parts y} (u : Rooted h l parts y) : y.length = 64 := by cases u <;> exact hashOf_length ..
theorem rid_start {p p' nb nb' : List Bytes} (s : Short p) (s' : Short p')
    (e : encode (label "rid" :: (p ++ nb)) = encode (label "rid" :: (p' ++ nb'))) : p <+: p' ∨ p' <+: p :=
  encode_start s s' (encode_head label_short label_short e).2
theorem Rooted.start {l p p' y} (n : ¬ Clash h l) (s : Short p) (s' : Short p') (u : Rooted h l p y) (u' : Rooted h l p' y) :
    p <+: p' ∨ p' <+: p := by
  have apart : label "rid" ≠ label "view" := by decide
  generalize e : y = y' at u'
  induction u generalizing y' with
  | rid nb m => cases u' with
    | rid nb' m' => exact rid_start s s' (same_input n m m' e)
    | view d c _ m' => exact (apart (encode_head label_short label_short (same_input n m m' e)).1).elim
  | view d c v m ih => cases u' with
    | rid nb' m' => exact (apart (encode_head label_short label_short (same_input n m m' e)).1.symm).elim
    | view d' c' v' m' =>
      exact ih _ (encode_head (by rw [v.length]; norm_num) (by rw [v'.length]; norm_num)
        (encode_head label_short label_short (same_input n m m' e)).2).1 v'
theorem Toward.same {p p' y y'} (u : Toward p y) (u' : Toward p' y') (e : p <+: p' ∨ p' <+: p) : y = y' := by
  rcases u.2 with ⟨v, K, s, rfl⟩ | ⟨v, K, r, s, n, x, rfl⟩ <;> rcases u'.2 with ⟨v, K, s, rfl⟩ | ⟨v, K, r, s, n, x, rfl⟩ <;>
    rcases e with e | e <;> simp_all
theorem pairwise_eq {α : Type} {r : α → α → Prop} (sym : ∀ a b, r a b → r b a) {l : List α} (u : l.Pairwise fun a b => ¬ r a b) {a b}
    (m : a ∈ l) (m' : b ∈ l) (e : r a b) : a = b := by
  induction u with
  | nil => cases m
  | cons v _ ih =>
    rcases List.mem_cons.1 m with rfl | n <;> rcases List.mem_cons.1 m' with rfl | n'
    exacts [rfl, (v _ n' e).elim, (v _ n (sym _ _ e)).elim, ih n n']
variable (g : Good k o h d z)
include g
theorem Good.one {e e'} (m : e ∈ d.disk) (m' : e' ∈ d.disk) (a : k.host e.1 = k.host e'.1) (b : e.2.committee = e'.2.committee) : e = e' :=
  pairwise_eq (fun _ _ u => ⟨u.1.symm, u.2.symm⟩) g.apart m m' ⟨a, b⟩
theorem Good.named (n : ¬ Clash h d.seen) {e e'} (m : e ∈ d.disk) (m' : e' ∈ d.disk) (a : k.host e.1 = k.host e'.1)
    (b : e.2.name = e'.2.name) : e = e' := by
  obtain ⟨p, t, r⟩ := (g.filed e m).name; obtain ⟨p', t', r'⟩ := (g.filed e' m').name
  exact g.one m m' a (t.same t' (r.start n t.1 t'.1 (b ▸ r')))
theorem Good.home {y ρ} : (ρ, y) ∈ d.committees ↔ Home z.1 y ρ := by
  rw [g.rosters.1]; simp only [List.mem_map, Prod.mk.injEq, Home]
  exact ⟨fun ⟨x, m, a, b⟩ => ⟨x.2.1, by rw [← a, ← b]; exact m⟩, fun ⟨data, m⟩ => ⟨_, m, rfl, rfl⟩⟩
theorem Good.hash_of (w : WireFacts o h z) {ρ y y'} (m : (ρ, y) ∈ d.committees) (m' : (ρ, y') ∈ d.committees) : y = y' := by
  obtain ⟨a, u⟩ := g.home.1 m; obtain ⟨a', u'⟩ := g.home.1 m'
  have := pairwise_eq (r := fun x y : ℕ × Bytes × Bytes => x.1 = y.1) (fun _ _ => .symm) (w.rosters.2.imp And.left) u u' rfl
  simp_all
theorem Good.roster_of (w : WireFacts o h z) (n : ¬ Clash h d.seen) {ρ ρ' y} (m : (ρ, y) ∈ d.committees) (m' : (ρ', y) ∈ d.committees) : ρ = ρ' := by
  obtain ⟨a, u⟩ := g.home.1 m; obtain ⟨a', u'⟩ := g.home.1 m'
  have v := w.rosters.1 _ u; have v' := w.rosters.1 _ u'
  have e := (encode_head v.2 v'.2 (encode_head label_short label_short
    (same_input n (g.rosters.2 _ u) (g.rosters.2 _ u') (v.1.symm.trans v'.1))).2).1
  have := pairwise_eq (r := fun x y : ℕ × Bytes × Bytes => x.2.1 = y.2.1) (fun _ _ => .symm) (w.rosters.2.imp And.right) u u' e
  simp_all
theorem Good.seat (w : WireFacts o h z) {e e'} (m : e ∈ d.disk) (m' : e' ∈ d.disk) (a : e.1 = e'.1) : e = e' :=
  g.one m m' (a ▸ rfl) (g.hash_of w (g.filed e m).home (a ▸ (g.filed e' m').home))
theorem Good.of_pub {p} (m : p ∈ pubs z.2) : ∃ e ∈ d.disk, e.1 = p.1 ∧ e.2.rho = p.2.rho ∧ e.2.t = p.2.t := by
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, List.getElem_mem (g.disk.length_eq ▸ u), g.disk.get _ u⟩
theorem Good.of_disk {e} (m : e ∈ d.disk) : ∃ p ∈ pubs z.2, e.1 = p.1 ∧ e.2.rho = p.2.rho ∧ e.2.t = p.2.t := by
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, List.getElem_mem (g.disk.length_eq ▸ u), g.disk.get u _⟩
omit g
theorem read_some {hh y e} (u : d.read k hh y = some e) : e ∈ d.disk ∧ k.host e.1 = hh ∧ e.2.committee = y :=
  ⟨List.mem_of_find?_eq_some u, by simpa using List.find?_some u⟩
theorem read_none {hh y} (u : d.read k hh y = none) : ∀ e ∈ d.disk, ¬ (k.host e.1 = hh ∧ e.2.committee = y) := by
  simpa [Hosts.read] using u

structure Grows (d d' : Hosts G) : Prop where
  (rosters : d.committees ⊆ d'.committees) (disk : d.disk ⊆ d'.disk) (spent : d.spent ⊆ d'.spent) (vouched : d.vouched ⊆ d'.vouched)
  (seen : d.seen ⊆ d'.seen)
theorem Vouched.mono {d' e m} (u : Vouched h d e m) (s : Grows d d') : Vouched h d' e m :=
  ⟨s.vouched u.1, s.disk u.2.1, u.2.2.1, s.seen u.2.2.2.1, u.2.2.2.2⟩
theorem Spent.mono {d' τ τ' t} (u : Spent d τ t) (s : Grows d d') (a : τ'.party = τ.party) (b : τ'.parts = τ.parts) (c : τ'.new = τ.new)
    (e : τ'.makes = τ.makes) (f : τ'.joins = τ.joins) (r : ¬ τ.makes → τ'.r = τ.r) : Spent d' τ' t := by
  cases t <;> simp only [Spent, a, b, c, e, f] at u ⊢
  · obtain ⟨u1, u2, u3, u4, g, u5, u6, u7⟩ := u; exact ⟨u1, u2, s.rosters u3, u4, g, s.spent u5, u6, s.rosters u7⟩
  · exact u
  · obtain ⟨u1, u2, u3, u4, u5, u6, g, v1, v2, v3, v4, v5, v6⟩ := u
    exact ⟨u1, u2, s.rosters u3, u4, r u1 ▸ u5, r u1 ▸ u6, g, s.spent v1, v2, v3, s.rosters v4, s.rosters v5, v6⟩
theorem Filing.mono {d' e} (u : Filing o h d e) (s : Grows d d') : Filing o h d' e :=
  ⟨s.rosters u.home, s.seen u.key, u.name.imp fun _ v => ⟨v.1, v.2.mono s.seen⟩⟩
theorem Tied.mono {d' z' τ l} (u : Tied h d z τ l) (s : Grows d d') (b b' : Bool) (c : b' → l.isOpen) (r : rhoSeen z'.2 l = rhoSeen z.2 l)
    (r' : listSeen z'.2 l = listSeen z.2 l) : Tied h d' z' { τ with live := b } { l with isOpen := b' } :=
  ⟨u.seat, u.parts, u.spent.mono s rfl rfl rfl rfl rfl fun _ => rfl, fun v => s.disk (u.own v), fun v w => u.count v (c w),
    fun v w => (u.rid v w).imp fun _ x => ⟨s.seen x.1, x.2⟩, fun v w x => (u.rho v (c w) x).trans r.symm,
    fun v w x => (u.lst v (c w) x).trans (by rw [← r']; rfl), fun v => (u.rooted v).mono s.seen⟩
theorem Clash.mono {l l' : List Bytes} (u : Clash h l) (s : l ⊆ l') : Clash h l' :=
  let ⟨a, m, b, m', v⟩ := u; ⟨a, s m, b, s m', v⟩
end MoulinHelped.Approvals
