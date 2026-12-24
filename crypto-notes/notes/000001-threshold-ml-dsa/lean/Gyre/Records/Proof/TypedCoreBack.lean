import Gyre.Records.Proof.TypedCoreApart
/-! # From a meaning to the input behind it, and from a hashed input to its meaning -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Typed.Core
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out}
  {E : Rho → Mat} {c : Core p π} {γ γ' : ℕ → Ext Fq}

theorem sized_length (c : Core p π) (k : ℕ) : (c.sized k).seen.length = k := List.length_replicate
theorem number_some {task i m n} (hi : i ∉ p.C) (h : c.number task i m = some n) : c.get m.1 = some (.nonce n i task m.2) := by
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 ((if_neg hi).symm.trans h)
  cases y <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e; exact hy
/-- The kind of meaning that an input can have, and the kind of a meaning. -/
def kindIn : In p π → ℕ
  | .hash (.parcel _) => 0 | .hash (.list ..) => 1 | .hash (.first ..) => 2 | .hash (.next ..) => 3 | .hash (.name ..) => 4
  | .hash (.body _) => 5 | .hash (.matrix _) => 6 | .hash (.key ..) => 7 | .hash (.task ..) => 8 | .hash (.gamma ..) => 9
  | .hash (.statement ..) => 10 | .hash (.group ..) => 11 | .hash (.purpose ..) => 13 | .hash (.record ..) => 14 | .hash (.gift _) => 15
  | _ => 12
def kindOut : Meaning p π → ℕ
  | .parcel _ => 0 | .batch .. => 1 | .script _ V => if V.rest = [] then 2 else 3 | .label _ => 4 | .body _ => 5 | .matrix _ => 6
  | .key .. => 7 | .task _ => 8 | .dealing .. => 9 | .claim .. => 10 | .group .. => 11 | .nonce .. => 12
  | .purpose _ => 13 | .record .. | .stray .. => 14 | .gift _ => 15
theorem Core.Meant.kind {x : In p π} {m} (h : c.Meant pub mat Γ H E γ x m) : kindIn x = kindOut m := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => obtain ⟨_, rfl⟩ := h; rfl
  case hash =>
    cases y <;> simp only [Core.Meant] at h
    case record => obtain ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ := h <;> rfl
    case task => obtain ⟨_, _, rfl⟩ := h; rfl
    case list => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; rfl
    case gamma => obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
    case first => obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
    case next => obtain ⟨_, _, _, rfl⟩ := h; simp [kindIn, kindOut, Script.push]
    case group => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
    case name => obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := h <;> rfl
    case statement => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
    all_goals subst h; rfl
  all_goals exact h.elim
theorem Core.Meant.nonce {x : In p π} {n i task ek} (h : c.Meant pub mat Γ H E γ x (.nonce n i task ek)) :
    x = .nonce n i task ek ∧ ∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek := by
  have k := h.kind
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => obtain ⟨a, e⟩ := h; cases e; exact ⟨rfl, a⟩
  case hash => cases y <;> first | exact h.elim | simp [kindIn, kindOut] at k
  all_goals exact h.elim
/-- An input with a meaning other than a nonce is a hashed node of the same kind. -/
theorem Core.Meant.node {x : In p π} {m} (h : c.Meant pub mat Γ H E γ x m) (k : kindOut m ≠ 12) :
    ∃ y, x = .hash y ∧ kindIn (.hash y) = kindOut m := by
  have e := h.kind
  cases x <;> first | exact ⟨_, rfl, e⟩ | exact absurd e.symm k
theorem Core.Meant.batch {x : In p π} {b o} (h : c.Meant pub mat Γ H E γ x (.batch b o)) :
    ∃ task M, x = .hash (.list task (hellos b.1.com M) (pairs b.1.com o)) ∧ (∀ i, (M i).isSome → i ∈ b.1.com.members) ∧
      c.task task = some b.1 ∧ c.members task M o = some b.2 := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  obtain ⟨_, _, _, t, s, rfl, rfl, a, e⟩ := h; cases e; exact ⟨_, _, rfl, s, t, a⟩
theorem Core.Meant.purpose {x : In p π} {u} (h : c.Meant pub mat Γ H E γ x (.purpose u)) : ∃ label origin parent f T ids,
    x = .hash (.purpose label origin parent f T ids) ∧ u = c.aim (mark label ids) origin parent (seats pub f T ids) := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  cases h; exact ⟨_, _, _, _, _, _, rfl, rfl⟩
theorem Core.Meant.record {x : In p π} {u R} (h : c.Meant pub mat Γ H E γ x (.record u R)) :
    ∃ e, x = .hash (.record e ((everyone R.com).map R.keys)) ∧ c.purpose e = some u ∧ u.2 = (R.label, R.com) ∧ R.com.Ok := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  obtain ⟨_, a, ⟨z, ok, e⟩ | e⟩ := h <;> cases e
  exact ⟨_, congrArg (fun l => In.hash (.record _ l)) z.symm, a, rfl, ok⟩
theorem Core.Meant.stray {x : In p π} {u links} (h : c.Meant pub mat Γ H E γ x (.stray u links)) :
    ∃ e, x = .hash (.record e links) ∧ c.purpose e = some u := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  obtain ⟨_, a, ⟨-, -, e⟩ | e⟩ := h <;> cases e
  exact ⟨_, rfl, a⟩
theorem Core.Meant.task {x : In p π} {j} (h : c.Meant pub mat Γ H E γ x (.task j)) :
    ∃ job who key next, x = .hash (.task job who key next) ∧ c.Tasked who key next job j := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  obtain ⟨_, a, e⟩ := h; cases e; exact ⟨_, _, _, _, rfl, a⟩
/-- A name is made by a key generation or by a resharing. -/
def Made (b : Below p π) (W : Script p π.bare) (a : Label p π.bare) : Prop :=
  (∃ R r rho t, b.1 = .keygen R r ∧ a = .born R r b.2 W rho t) ∨ ∃ old R r, b.1 = .reshare old R r ∧ a = .moved old R r b.2 W
theorem Core.Meant.label {x : In p π} {a} (h : c.Meant pub mat Γ H E γ x (.label a)) : ∃ sid V e b W, x = .hash (.name sid V e) ∧
    c.batch sid = some b ∧ c.get V = some (.script b W) ∧ c.get e = some (.key a.bare.key.1 a.bare.key.2) ∧ Made b W a := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  obtain ⟨b, W, rho, t, hb, hV, hk, ⟨R, r, j, e⟩ | ⟨old, R, r, j, key, e⟩⟩ := h <;> cases e
  · exact ⟨_, _, _, b, W, rfl, hb, hV, hk, .inl ⟨R, r, rho, t, j, rfl⟩⟩
  · exact ⟨_, _, _, b, W, rfl, hb, hV, hk.trans (congrArg (fun y : Rho × Vec 6 Fq => some (Meaning.key y.1 y.2)) key), .inr ⟨old, R, r, j, rfl⟩⟩
theorem Core.Meant.gift {x : In p π} {a} (h : c.Meant pub mat Γ H E γ x (.gift a)) : x = .hash (.gift a) := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  cases h; rfl
theorem Core.Meant.key {x : In p π} {rho t} (h : c.Meant pub mat Γ H E γ x (.key rho t)) : x = .hash (.key rho t) := by
  obtain ⟨y, rfl, k⟩ := h.node nofun
  cases y <;> try cases k
  cases h; rfl
theorem Core.Tasked.meaning {who key next job j} (h : c.Tasked who key next job j) :
    c.meaning pub mat Γ H E γ (.hash (.task job who key next)) = some (.task j) := by
  rcases job with _ | _ | _
  · obtain ⟨rfl, rfl, u, R, hR, a, e, rfl⟩ := h; simp [Core.meaning, hR, a, e]
  · obtain ⟨rfl, e, a, rfl, ha, rfl⟩ := h; simp [Core.meaning, ha]
  · obtain ⟨e, e', a, u, R, rfl, rfl, ha, hR, o, ev, rfl⟩ := h; simp [Core.meaning, ha, hR, o, ev]
theorem tasked_sized {k who key next job j} : (c.sized k).Tasked who key next job j ↔ c.Tasked who key next job j := by
  cases job <;> rfl

variable [Inhabited π.kem.CT] {G : Ghost p π}
namespace Wf
variable (w : Wf pub mat Γ H E c G)
include w
/-! ## One digest for each meaning -/
theorem same {d d' m} (h : c.get d = some m) (h' : c.get d' = some m) : d = d' := w.inj d d' m trivial h h'
theorem purpose_inj {d d' u} (h : c.purpose d = some u) (h' : c.purpose d' = some u) : d = d' :=
  w.same (get_purpose.1 h) (get_purpose.1 h')
theorem record_inj {d d' y} (h : c.record d = some y) (h' : c.record d' = some y) : d = d' := w.same (get_record.1 h) (get_record.1 h')
theorem task_inj {d d' j} (h : c.task d = some j) (h' : c.task d' = some j) : d = d' := w.same (get_task.1 h) (get_task.1 h')
theorem label_inj {d d' a} (h : c.label d = some a) (h' : c.label d' = some a) : d = d' := w.same (get_label.1 h) (get_label.1 h')
theorem gift_inj {d d' a} (h : c.gift d = some a) (h' : c.gift d' = some a) : d = d' := w.same (get_gift.1 h) (get_gift.1 h')
theorem script_inj {d d' y} (h : c.script d = some y) (h' : c.script d' = some y) : d = d' := w.same (get_script h) (get_script h')
theorem named_get {d m} (h : c.get d = some m) : d ∈ G.named ∧ d ≠ 0 :=
  let ⟨_, k, l⟩ := (w.source _ (get_mem h)).2; ⟨(w.lt _ _ k l).2.1, (w.lt _ _ k l).2.2.1⟩
theorem get_zero : c.get 0 = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => (w.named_get h).2 rfl

/-! ## From a meaning to its input -/
theorem origin {d m} (h : c.get d = some m) (k : kindOut m ≠ 12) : ∃ x n γ, (x, d, n) ∈ G.log ∧ (c.sized n).Meant pub mat Γ H E γ x m := by
  obtain ⟨x, n, log⟩ := (w.source _ (get_mem h)).2
  rcases w.spec x d n log with ⟨γ, s⟩ | ⟨_, _, _, _, -, s⟩
  · exact ⟨x, n, γ, log, meant (s.symm.trans h)⟩
  · exact absurd (by rw [s m h]; rfl) k
theorem purpose_back {d u} (h : c.purpose d = some u) : ∃ label origin parent f T ids k,
    (.hash (.purpose label origin parent f T ids), d, k) ∈ G.log ∧ u = (c.sized k).aim (mark label ids) origin parent (seats pub f T ids) := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_purpose.1 h) nofun
  obtain ⟨n, o, a, f, T, ids, rfl, e⟩ := s.purpose; exact ⟨n, o, a, f, T, ids, k, l, e⟩
theorem record_back {d u R} (h : c.record d = some (u, R)) : ∃ e k, (.hash (.record e ((everyone R.com).map R.keys)), d, k) ∈ G.log ∧
    c.purpose e = some u ∧ u.2 = (R.label, R.com) ∧ R.com.Ok := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_record.1 h) nofun
  obtain ⟨e, rfl, a⟩ := s.record; exact ⟨e, k, l, a⟩
theorem task_back {d j} (h : c.task d = some j) : ∃ job who key next k, (.hash (.task job who key next), d, k) ∈ G.log ∧
    c.Tasked who key next job j := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_task.1 h) nofun
  obtain ⟨job, who, key, next, rfl, a⟩ := s.task; exact ⟨job, who, key, next, k, l, tasked_sized.1 a⟩
theorem label_back {d a} (h : c.label d = some a) : ∃ sid V e k b W, (.hash (.name sid V e), d, k) ∈ G.log ∧ c.batch sid = some b ∧
    c.script V = some (b, W) ∧ c.get e = some (.key a.bare.key.1 a.bare.key.2) ∧ Made b W a := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_label.1 h) nofun
  obtain ⟨sid, V, e, b, W, rfl, hb, hV, a⟩ := s.label
  exact ⟨sid, V, e, k, b, W, l, hb, by rw [Core.script, show c.get V = _ from hV]; rfl, a⟩
theorem gift_back {d a} (h : c.gift d = some a) : ∃ k, (.hash (.gift a), d, k) ∈ G.log := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_gift.1 h) nofun
  exact ⟨k, s.gift ▸ l⟩
theorem key_back {d rho t} (h : c.get d = some (.key rho t)) : ∃ k, (.hash (.key rho t), d, k) ∈ G.log := by
  obtain ⟨_, k, _, l, s⟩ := w.origin h nofun
  exact ⟨k, s.key ▸ l⟩
theorem listing_back {d b o} (h : c.listing d = some (b, o)) : ∃ task M k, (.hash (.list task (hellos b.1.com M) (pairs b.1.com o)), d, k) ∈ G.log ∧
    (∀ i, (M i).isSome → i ∈ b.1.com.members) ∧ c.task task = some b.1 ∧ (c.sized k).members task M o = some b.2 := by
  obtain ⟨_, k, _, l, s⟩ := w.origin (get_listing h) nofun
  obtain ⟨task, M, rfl, a⟩ := s.batch; exact ⟨task, M, k, l, a⟩

/-! ## From a hashed input to its meaning -/
theorem hashed {y d k} (l : (.hash y, d, k) ∈ G.log) : ∃ γ, c.get d = (c.sized k).meaning pub mat Γ H E γ (.hash y) :=
  (w.spec _ _ _ l).resolve_right nofun
theorem purpose_of {label origin parent f T ids d k} (l : (.hash (.purpose label origin parent f T ids), d, k) ∈ G.log) :
    c.purpose d = some ((c.sized k).aim (mark label ids) origin parent (seats pub f T ids)) := let ⟨_, e⟩ := w.hashed l; get_purpose.2 e
theorem record_get {u links d k} (l : (.hash (.record u links), d, k) ∈ G.log) : c.get d = (c.purpose u).map fun y =>
    if (everyone y.2.2).map (readKeys y.2.2 links) = links ∧ y.2.2.Ok then .record y ⟨y.2.1, y.2.2, readKeys (π := π) y.2.2 links⟩ else .stray y links :=
  let ⟨_, e⟩ := w.hashed l; e.trans (meaning_record ..)
/-- The digest of a record of the right form means the record. -/
theorem record_of {u links d k y} (l : (.hash (.record u links), d, k) ∈ G.log) (hu : c.purpose u = some y)
    (all : (everyone y.2.2).map (readKeys y.2.2 links) = links) (ok : y.2.2.Ok) :
    c.record d = some (y, ⟨y.2.1, y.2.2, readKeys (π := π) y.2.2 links⟩) := by
  rw [get_record, w.record_get l, hu, Option.map_some, if_pos ⟨all, ok⟩]
theorem record_meant {u links d k y R} (l : (.hash (.record u links), d, k) ∈ G.log) (h : c.record d = some (y, R)) :
    c.purpose u = some y ∧ R = ⟨y.2.1, y.2.2, readKeys (π := π) y.2.2 links⟩ ∧ (everyone y.2.2).map (readKeys y.2.2 links) = links ∧ y.2.2.Ok := by
  obtain ⟨y', hu, e⟩ := Option.map_eq_some_iff.1 ((w.record_get l).symm.trans (get_record.1 h))
  split_ifs at e with a <;> cases e
  exact ⟨hu, rfl, a⟩
theorem gift_of {a d k} (l : (.hash (.gift a), d, k) ∈ G.log) : c.gift d = some a := let ⟨_, e⟩ := w.hashed l; get_gift.2 e
theorem task_of {job who key next d k j} (l : (.hash (.task job who key next), d, k) ∈ G.log) :
    c.task d = some j ↔ c.Tasked who key next job j := by
  obtain ⟨_, e⟩ := w.hashed l
  refine ⟨fun h => ?_, fun h => get_task.2 (e.trans (tasked_sized.2 h).meaning)⟩
  obtain ⟨_, a, z⟩ := meant (e.symm.trans (get_task.1 h))
  cases z; exact tasked_sized.1 a
theorem label_of {sid V e d k b W a} (l : (.hash (.name sid V e), d, k) ∈ G.log) (hb : c.batch sid = some b) (hV : c.script V = some (b, W))
    (he : c.get e = some (.key a.bare.key.1 a.bare.key.2)) (m : Made b W a) : c.label d = some a := by
  obtain ⟨_, z⟩ := w.hashed l
  have h₁ : (c.sized k).batch sid = _ := hb
  have h₂ : (c.sized k).within b V = some W := by simp [Core.within, show (c.sized k).script V = _ from hV]
  have h₃ : (c.sized k).get e = _ := he
  obtain ⟨j, M⟩ := b
  obtain ⟨R, r, rho, t, rfl, rfl⟩ | ⟨old, R, r, rfl, rfl⟩ := m <;> simp [get_label, z, Core.meaning, h₁, h₂, h₃, Label.bare, Reshare.Name.key]
/-- What the digest of a record means has the record's purpose, committee and keys. -/
theorem named_back {s : Sheet π} {u a k k' y R} (l : (.hash (.purpose s.label s.origin s.parent s.f s.T s.ids), u, k) ∈ G.log)
    (l' : (.hash (.record u s.links), a, k') ∈ G.log) (h : c.record a = some (y, R)) :
    c.purpose u = some y ∧ R.com = (s.seated pub).com ∧ R.keys = (s.seated pub).keys := by
  obtain ⟨hu, rfl, -⟩ := w.record_meant l' h
  cases (w.purpose_of l).symm.trans hu
  exact ⟨hu, aim_com .., congrArg (readKeys · s.links) (aim_com ..)⟩
theorem key_of {rho t d k} (l : (.hash (.key rho t), d, k) ∈ G.log) : c.get d = some (.key rho t) := let ⟨_, e⟩ := w.hashed l; e
/-- The task of a signing. -/
theorem sign_of {name who e v B d k a} (ha : c.label name = some a) (hR : c.record who = some (a.purpose, a.record))
    (he : c.get e = some (.key a.bare.key.1 a.bare.key.2)) (l : (.hash (.task (.sign name v B) who (some e) none), d, k) ∈ G.log) :
    c.task d = some (.sign a v B (setting (.sign name v B) a.record.com a.record.com)) :=
  (w.task_of l).2 ⟨rfl, e, a, rfl, held_some.2 ⟨ha, hR, he⟩, rfl⟩

/-! ## Purposes, records, tasks and names together -/
theorem record_fits {d u R} (h : c.record d = some (u, R)) : u.2 = (R.label, R.com) := let ⟨_, _, _, _, e, _⟩ := w.record_back h; e
/-- An odd label belongs to one purpose. -/
theorem odd_once {d d' u u'} (h : c.purpose d = some u) (h' : c.purpose d' = some u') (odd : Odd u.2.1) (e : u.2.1 = u'.2.1) : d = d' := by
  obtain ⟨_, _, _, _, _, _, k, l, a⟩ := w.purpose_back h
  obtain ⟨_, _, _, _, _, _, k', l', a'⟩ := w.purpose_back h'
  have b := congrArg (·.2.1) (a.trans (aim_odd (a ▸ odd)))
  have b' := congrArg (·.2.1) (a'.trans (aim_odd (a' ▸ e ▸ odd)))
  simp only [sized_length] at b b'
  obtain rfl : k = k' := by omega
  exact (w.one _ _ _ _ _ l (w.index _ _ _ _ _ l l' ▸ l')).1
/-- A task names the record that runs it, the old name, and the record that takes shares. -/
theorem task_parts {d j} (h : c.task d = some j) : (∃ e, c.record e = some (j.purpose, j.record)) ∧ (∀ a ∈ j.name, ∃ e, c.label e = some a) ∧
    ∀ y ∈ j.fresh, Even y.2.label ∧ ∃ e, c.record e = some y := by
  obtain ⟨job, who, key, next, _, -, a⟩ := w.task_back h
  rcases job with _ | ⟨name, _, _⟩ | name
  · obtain ⟨-, -, u, R, hR, o, ev, rfl⟩ := a
    obtain rfl : u = (none, R.label, R.com) := Prod.ext o (w.record_fits hR)
    exact ⟨⟨who, hR⟩, nofun, fun y hy => by cases hy; exact ⟨ev, who, hR⟩⟩
  · obtain ⟨-, _, a, -, ha, rfl⟩ := a
    exact ⟨⟨who, (held_some.1 ha).2.1⟩, fun y hy => by cases hy; exact ⟨name, (held_some.1 ha).1⟩, nofun⟩
  · obtain ⟨_, e, a, u, R, -, -, ha, hR, o, ev, rfl⟩ := a
    obtain rfl : u = (some a, R.label, R.com) := Prod.ext o (w.record_fits hR)
    exact ⟨⟨who, (held_some.1 ha).2.1⟩, fun y hy => by cases hy; exact ⟨name, (held_some.1 ha).1⟩, fun y hy => by cases hy; exact ⟨ev, e, hR⟩⟩
theorem batch_parts {d b} (h : c.batch d = some b) : (∃ task, c.task task = some b.1) ∧ ∃ i, (b.2 i).isSome := by
  obtain ⟨o, g⟩ := get_batch.1 h
  obtain ⟨task, M, k, -, -, ht, hM⟩ := w.listing_back (d := d) (b := b) (o := o) (by rw [Core.listing, g]; rfl)
  simp only [members_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hM
  obtain ⟨⟨⟨i, hi⟩, -, all⟩, e⟩ := hM
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hi
  exact ⟨⟨task, ht⟩, i, by rw [← e]; simpa [hm] using all i m hm⟩
theorem narrow : Narrow c := by
  have task : ∀ d j, c.task d = some j → j.com.Ok := fun d j h => let ⟨_, g⟩ := (w.task_parts h).1; let ⟨_, _, _, _, _, ok⟩ := w.record_back g; ok
  refine ⟨task, fun d b h => ?_⟩
  obtain ⟨o, g⟩ := get_batch.1 h
  obtain ⟨t, M, k, -, sub, ht, hM⟩ := w.listing_back (d := d) (b := b) (o := o) (by rw [Core.listing, g]; rfl)
  simp only [members_eq, Option.ite_none_right_eq_some, Option.some.injEq] at hM
  refine ⟨task _ _ ht, fun i hi => sub i ?_⟩
  rw [← hM.2] at hi
  exact Option.isSome_of_isSome_bind hi
/-- A blank name is the meaning of no digest. -/
theorem label_ne_blank {d a} (h : c.label d = some a) (u R) : a ≠ blank u R := by
  obtain ⟨_, _, _, _, b, W, -, hb, -, -, m⟩ := w.label_back h
  obtain ⟨i, hi⟩ := (w.batch_parts hb).2
  unfold blank
  obtain ⟨_, _, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ := m <;> split <;> intro e <;> injection e <;> simp_all
/-- The record of a name has a digest and an even label. -/
theorem label_record {d a} (h : c.label d = some a) : Even a.record.label ∧ ∃ e, c.record e = some (a.purpose, a.record) := by
  obtain ⟨_, _, _, _, b, W, -, hb, -, -, m⟩ := w.label_back h
  obtain ⟨task, ht⟩ := (w.batch_parts hb).1
  obtain ⟨R, _, _, _, j, rfl⟩ | ⟨old, R, _, j, rfl⟩ := m <;> exact (w.task_parts ht).2.2 (_, R) (by rw [j]; rfl)
theorem label_old {d old R r M W} (h : c.label d = some (.moved old R r M W)) : ∃ e, c.label e = some old := by
  obtain ⟨_, _, _, _, b, _, -, hb, -, -, ⟨_, _, _, _, -, e⟩ | ⟨_, _, _, j, e⟩⟩ := w.label_back h <;> cases e
  obtain ⟨task, ht⟩ := (w.batch_parts hb).1
  exact (w.task_parts ht).2.1 old (by rw [j]; rfl)
theorem label_root {d a} (h : c.label d = some a) : ∃ e, c.label e = some a.root := by
  induction a generalizing d with
  | born => exact ⟨d, h⟩
  | moved old _ _ _ _ ih => obtain ⟨e, he⟩ := w.label_old h; exact ih he
end Wf
end Gyre.Records.Typed
