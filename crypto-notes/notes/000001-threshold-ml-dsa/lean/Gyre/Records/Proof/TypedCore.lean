import Gyre.Records.Proof.TypedDefs
import Gyre.Records.Proof.TypedSeats
/-! # The record of names: what its parts read, how it grows, and why routes are one to one -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
variable {p : Setup} {π : Primitives}

theorem last_lines (c : Committee p) (h : Party p → Option (Head p)) (d : Digest) : lastDigest (lines c h (some d)) = d := by
  rw [lastDigest, lines, List.drop_left' (by simp)]
  funext i
  exact (List.getD_eq_getElem _ _ (i.isLt.trans_eq (Party.Bridge.length_digestBytes d).symm)).trans (List.getElem_ofFn _)
/-- The committees of tasks and batches pass the check, and lists name members alone. -/
structure Narrow (c : Core p π) : Prop where
  task : ∀ d j, c.task d = some j → j.com.Ok
  batch : ∀ d b, c.batch d = some b → b.1.com.Ok ∧ ∀ i, (b.2 i).isSome → i ∈ b.1.com.members

namespace Core
variable {c c' : Core p π}
theorem get_mem {d m} (h : c.get d = some m) : (d, m) ∈ c.means := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : y.1 = d := by simpa using List.find?_some hy
  exact List.mem_of_find?_eq_some hy
theorem get_none {d} : c.get d = none ↔ ∀ y ∈ c.means, y.1 ≠ d := by simp [get, List.find?_eq_none]
/-- Reading a record whose meanings have grown by at most one. -/
theorem get_add {o : Option (Meaning p π)} {d : Digest} (h : c'.means = c.means ++ (o.map (d, ·)).toList) (e : Digest) :
    c'.get e = (c.get e).or (if d = e then o else none) := by
  unfold get
  rw [h, List.find?_append]
  cases c.means.find? _ <;> cases o <;> by_cases k : d = e <;> simp [k]
theorem wires_C {sid i d} (hi : i ∈ p.C) : c.wires sid i d = (c.entries.find? (·.1 = (sid, i, d))).map (·.2) := if_pos hi

/-! ## Parts that read some names alone -/
theorem parcel_congr {d} (h : c.get d = c'.get d) : c.parcel d = c'.parcel d := by rw [parcel, parcel, h]
theorem listing_congr {d} (h : c.get d = c'.get d) : c.listing d = c'.listing d := by rw [listing, listing, h]
theorem batch_congr {d} (h : c.get d = c'.get d) : c.batch d = c'.batch d := by rw [batch, batch, listing_congr h]
theorem script_congr {d} (h : c.get d = c'.get d) : c.script d = c'.script d := by rw [script, script, h]
theorem label_congr {d} (h : c.get d = c'.get d) : c.label d = c'.label d := by rw [label, label, h]
theorem body_congr {d} (h : c.get d = c'.get d) : c.body d = c'.body d := by rw [body, body, h]
theorem task_congr {d} (h : c.get d = c'.get d) : c.task d = c'.task d := by rw [task, task, h]
theorem purpose_congr {d} (h : c.get d = c'.get d) : c.purpose d = c'.purpose d := by rw [purpose, purpose, h]
theorem record_congr {d} (h : c.get d = c'.get d) : c.record d = c'.record d := by rw [record, record, h]
theorem stray_congr {d} (h : c.get d = c'.get d) : c.stray d = c'.stray d := by rw [stray, stray, h]
theorem pair_congr {d} (h : c.get d = c'.get d) (i l) : c.pair d i l = c'.pair d i l := by rw [pair, pair, batch_congr h]
theorem due_congr {d} (h : c.get d = c'.get d) (L rest) : c.due d L rest = c'.due d L rest := by rw [due, due, parse_congr (batch_congr h)]
theorem gift_congr {d} (h : c.get d = c'.get d) : c.gift d = c'.gift d := by rw [gift, gift, h]
theorem held_congr {name who key} (hn : c.get name = c'.get name) (hw : c.get who = c'.get who) (hk : c.get key = c'.get key) :
    c.held name who key = c'.held name who key := by rw [held, held, label_congr hn, record_congr hw, hk]
theorem within_congr {d} (h : c.get d = c'.get d) (b) : c.within b d = c'.within b d := by rw [within, within, script_congr h]
theorem claim_congr {d} (h : c.get d = c'.get d) (b) : c.claim b d = c'.claim b d := by rw [claim, claim, h]
theorem wire_congr (N : Narrow c) {sid} {d : List Digest} (hs : c.get sid = c'.get sid) (hd : ∀ k < p.T, ∀ e ∈ d[k]?, c.get e = c'.get e) (i l) :
    c.wire sid i d l = c'.wire sid i d l := by
  unfold wire
  rw [← listing_congr hs]
  rcases z : c.listing sid with _ | ⟨b, o⟩
  · rfl
  obtain ⟨ok, sub⟩ := N.batch sid b (by rw [batch, z]; rfl)
  simp only [Option.bind_eq_bind, Option.bind_some]
  by_cases hl : (b.2 l).isSome
  swap
  · simp [hl]
  rcases e : d[(roll b.1.com b.2).idxOf l]? with _ | a
  · rfl
  · simp only [Option.bind_some, parcel_congr (hd _ (roll_idx ok sub hl) _ e)]
theorem wires_congr (N : Narrow c) {sid i} {d : List Digest} (hs : c.get sid = c'.get sid) (hd : ∀ k < p.T, ∀ e ∈ d[k]?, c.get e = c'.get e)
    (hC : i ∈ p.C → c.wires sid i d = c'.wires sid i d) : c.wires sid i d = c'.wires sid i d := by
  by_cases hi : i ∈ p.C
  · exact hC hi
  simp only [wires, if_neg hi, ← batch_congr hs, ← wire_congr N hs hd]
  refine if_congr (exists_congr fun b => and_congr_right fun hb => and_congr_right fun len => and_congr_left' <|
    exists_congr fun e => and_congr_right fun he => ?_) rfl rfl
  rw [parcel_congr (hd _ (((List.getElem?_eq_some_iff.1 he).1.trans_eq len).trans_le (roll_le (N.batch _ _ hb).1 (N.batch _ _ hb).2)) e he)]
theorem route_congr {y : In p π} (h : ∀ d ∈ y.names, c.get d = c'.get d) : c.route y = c'.route y := by
  cases y <;> simp only [In.names, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  case tag => simp only [route, pair_congr h.1, claim_congr h.2]
  case pad => simp only [route, pair_congr h.1, h.2]
  case give => simp only [route, batch_congr h.1, within_congr h.2]
  case coin => simp only [route, h]
  case hash => rfl
  case nonce => rfl
  all_goals simp only [route, pair_congr h]
theorem turn_congr {y : In p π} (h : ∀ d ∈ y.names, c.get d = c'.get d) : c.turn y = c'.turn y := by
  cases y <;> try rfl
  funext w
  simp only [turn, pair_congr (h _ (mem_insert_self ..))]
/-- A change of sign undoes itself and keeps the distribution. -/
theorem turn_turn (c : Core p π) (x : In p π) (w : x.Out) : c.turn x (c.turn x w) = w := by
  cases x <;> try rfl
  simp only [turn]
  split_ifs
  exacts [neg_neg _, rfl]
theorem turn_law (c : Core p π) (x : In p π) : x.law.map (c.turn x) = x.law := by
  cases x
  case pad k sid i l _ _ =>
   by_cases h : ∃ y ∈ c.pair sid i l, y.2.2 < y.2.1
   · exact (congrArg (PMF.map · (unif Long)) (funext fun _ => if_pos h)).trans (unif_map_equiv (Equiv.neg Long))
   · exact (congrArg (PMF.map · (unif Long)) (funext fun _ => if_neg h)).trans (PMF.map_id _)
  all_goals exact PMF.map_id _
/-- The number that a list gives to a hello. -/
def number (c : Core p π) (task : Digest) (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some c.seen.length else
  (c.get m.1).bind fun | .nonce n i' task' ek => if i' = i ∧ task' = task ∧ ek = m.2 then some n else none | _ => none
theorem members_eq (c : Core p π) (task) (M : Hellos p π) (o) : c.members task M o =
    if (∃ i, (M i).isSome) ∧ (o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome) ∧ ∀ i, ∀ m ∈ M i, (c.number task i m).isSome then
      some fun i => (M i).bind (c.number task i) else none := rfl
theorem members_congr {task} {M : Hellos p π} {o} (h : ∀ i, ∀ m ∈ M i, c.get m.1 = c'.get m.1) (hl : c.seen.length = c'.seen.length) :
    c.members task M o = c'.members task M o := by
  have hn : ∀ i, ∀ m ∈ M i, c.number task i m = c'.number task i m := fun i m hm => by rw [number, number, hl, h i m hm]
  rw [members_eq, members_eq]
  exact if_congr (and_congr_right' (and_congr_right' (forall_congr' fun i => forall₂_congr fun m hm => by rw [hn i m hm])))
    (congrArg _ (funext fun i => Option.bind_congr (hn i))) rfl

/-- The headers of a first view are among those whose challenges are read. -/
theorem mem_due {sid L rest b h m i k} (e : c.parse sid L rest = some (b, h, m)) (ok : b.1.com.Ok) (hk : h i = some k) :
    (num b.1.com i, k.digests) ∈ c.due sid L rest := by
  rw [due, e, Option.elim_some, List.take_of_length_le ((List.length_filterMap_le ..).trans ((everyone_length _).trans_le ok.1))]
  exact List.mem_filterMap.2 ⟨i, mem_everyone.2 (setOf_subset _ _ (((parse_iff.1 e).2.2.1 i).1 (by simp [hk]))), by simp [hk]⟩

variable [Inhabited π.kem.EK]
theorem aim_congr {origin parent} (ho : c.get origin = c'.get origin) (hp : c.get parent = c'.get parent)
    (hl : c.seen.length = c'.seen.length) (n com) : c.aim n origin parent com = c'.aim n origin parent com := by
  rw [aim, aim, label_congr ho, record_congr hp, stray_congr hp, hl]
variable (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem meaning_record (c : Core p π) (γ u links) : c.meaning pub mat Γ H E γ (.hash (.record u links)) = (c.purpose u).map fun y =>
    if (everyone y.2.2).map (readKeys y.2.2 links) = links ∧ y.2.2.Ok then .record y ⟨y.2.1, y.2.2, readKeys (π := π) y.2.2 links⟩ else .stray y links := by
  show (c.purpose u).bind _ = _
  cases c.purpose u
  · rfl
  · exact (apply_ite some _ _ _).symm
theorem meaning_list (c : Core p π) (γ task L O) : c.meaning pub mat Γ H E γ (.hash (.list task L O)) = (c.task task).bind fun j =>
    if hellos j.com (readHellos j.com L) = L ∧ pairs j.com (readPairs j.com O) = O then
      (c.members task (readHellos j.com L) (readPairs j.com O)).bind fun M => some (.batch (j, M) (readPairs j.com O)) else none := rfl
theorem meaning_first (c : Core p π) (γ sid L rest) : c.meaning pub mat Γ H E γ (.hash (.first sid L rest)) = (c.parse sid L rest).bind fun y =>
    if (∀ i, ∀ k ∈ y.2.1 i, (c.wires sid i k.digests).isSome ∧ values y.1.1.com y.1.2 i (coefficients y.1.1.com y.1.2 i k.sums) = k.sums) ∧
        ∀ a ∈ y.1.1.name, ∃ d ∈ y.2.2, c.get d = some (.matrix (mat a.bare.key.1 a.bare.key.2)) then
      some (.script y.1 ⟨setOf y.1.1.com L, c.heads sid y.1 y.2.1 (γ ∘ num y.1.1.com), []⟩) else none := rfl
theorem meaning_congr (N : Narrow c) (γ : ℕ → Ext Fq) {x : In p π} (h : ∀ d ∈ x.names, c.get d = c'.get d) (hl : c.seen.length = c'.seen.length)
    (hg : ∀ sid n d, x = .hash (.gamma sid n d) → ∀ b ∈ c.batch sid, ∀ i ∈ member b.1.com n, i ∈ p.C → c.wires sid i d = c'.wires sid i d)
    (hf : ∀ sid L rest, x = .hash (.first sid L rest) → ∀ y ∈ c.parse sid L rest, ∀ i, ∀ k ∈ y.2.1 i, c.wires sid i k.digests = c'.wires sid i k.digests)
    (hn : ∀ n i task ek, x = .nonce n i task ek → c.means = c'.means) : c.meaning pub mat Γ H E γ x = c'.meaning pub mat Γ H E γ x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => simp only [meaning, hn _ _ _ _ rfl]
  case hash =>
    cases y
    case purpose n origin parent _ _ _ =>
      simp only [meaning, aim_congr (h origin (by simp [In.names])) (h parent (by simp [In.names])) hl]
    case record u keys => simp only [meaning, purpose_congr (h u (by simp [In.names]))]
    case task job who k next =>
      have hw := h who (by simp [In.names])
      rcases job with _ | ⟨name, w, B⟩ | name <;> rcases k with _ | k <;> rcases next with _ | next <;> try rfl
      · simp only [meaning, record_congr hw]
      · simp only [meaning, held_congr (h name (by simp [In.names])) hw (h k (by simp [In.names]))]
      · simp only [meaning, held_congr (h name (by simp [In.names])) hw (h k (by simp [In.names])),
          record_congr (h next (by simp [In.names]))]
    case list task L O =>
      rw [meaning_list, meaning_list, ← task_congr (h task (mem_insert_self ..))]
      refine Option.bind_congr fun j hj => if_ctx_congr Iff.rfl (fun a => ?_) fun _ => rfl
      have len : L.length ≤ p.T := a.1 ▸ hellos_le (N.task _ _ hj) fun _ => readHellos_member
      rw [members_congr (fun i m hm => h m.1 (mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
        ⟨_, by rw [List.take_of_length_le len]; exact readHellos_mem hm, rfl⟩)))) hl]
    case gamma sid n d =>
      have hs := h sid (mem_insert_self ..)
      simp only [meaning, ← batch_congr hs, Option.bind_eq_bind]
      refine Option.bind_congr fun b hb => Option.bind_congr fun i hi => ?_
      rw [wires_congr N hs (fun k hk e he => h e (mem_insert_of_mem (mem_take hk he))) (hg _ _ _ rfl b hb i hi)]
    case first sid L rest =>
      rw [meaning_first, meaning_first, ← parse_congr (batch_congr (h sid (mem_insert_self ..)))]
      refine Option.bind_congr fun ⟨b, hh, m⟩ hy => ?_
      have hw := hf _ _ _ rfl _ hy
      have heads : c.heads sid b hh (γ ∘ num b.1.com) = c'.heads sid b hh (γ ∘ num b.1.com) :=
        funext fun i => Option.bind_congr fun k hk => by rw [hw i k hk]
      refine if_congr (and_congr (forall_congr' fun i => forall₂_congr fun k hk => by rw [hw i k hk])
        (forall₂_congr fun a _ => exists_congr fun d => and_congr_right fun hd => ?_)) (by rw [heads]) rfl
      cases hd
      rw [h d (by simp [In.names, ← (parse_iff.1 hy).2.2.2.2.2, last_lines])]
    case next V e => simp only [meaning, script_congr (h V (by simp [In.names]))]
    case group V G => simp only [meaning, script_congr (h V (by simp [In.names]))]
    case name sid V k =>
      simp only [meaning, batch_congr (h sid (by simp [In.names])), h k (by simp [In.names]), within_congr (h V (by simp [In.names]))]
    case statement kind sid V d =>
      simp only [meaning, batch_congr (h sid (by simp [In.names])), body_congr (h d (by simp [In.names])),
        within_congr (h V (by simp [In.names]))]
    all_goals rfl
  all_goals rfl
omit [Inhabited π.kem.EK]

/-! ## From a part to the meaning behind it -/
theorem get_parcel {d w} (h : c.parcel d = some w) : c.get d = some (.parcel w) := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> cases e; exact hm
theorem get_listing {d b o} (h : c.listing d = some (b, o)) : c.get d = some (.batch b o) := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> cases e; exact hm
theorem get_batch {d b} : c.batch d = some b ↔ ∃ o, c.get d = some (.batch b o) := by
  refine ⟨fun h => ?_, fun ⟨o, h⟩ => by simp [batch, listing, h]⟩
  obtain ⟨⟨_, o⟩, k, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨o, get_listing k⟩
theorem get_script {d b V} (h : c.script d = some (b, V)) : c.get d = some (.script b V) := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> cases e; exact hm
theorem get_body {d v} (h : c.body d = some v) : c.get d = some (.body v) := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> cases e; exact hm
theorem get_label {d a} : c.label d = some a ↔ c.get d = some (.label a) := by
  unfold label; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem get_task {d j} : c.task d = some j ↔ c.get d = some (.task j) := by
  unfold task; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem get_purpose {d u} : c.purpose d = some u ↔ c.get d = some (.purpose u) := by
  unfold purpose; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem get_record {d u R} : c.record d = some (u, R) ↔ c.get d = some (.record u R) := by
  unfold record; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem get_stray {d u} : c.stray d = some u ↔ ∃ links, c.get d = some (.stray u links) := by
  unfold stray; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem pair_iff {sid i l b i' l'} : c.pair sid i l = some (b, i', l') ↔ c.batch sid = some b ∧ member b.1.com i = some i' ∧ member b.1.com l = some l' := by
  simp only [pair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, a, _, e, rfl, rfl⟩ => ⟨a, both_iff.1 e⟩, fun ⟨a, e⟩ => ⟨_, a, _, both_iff.2 e, rfl, rfl⟩⟩
theorem get_gift {d w} : c.gift d = some w ↔ c.get d = some (.gift w) := by
  unfold gift; rcases c.get d with _ | m <;> [simp; cases m <;> simp]
theorem held_some {name who key a} : c.held name who key = some a ↔ c.label name = some a ∧
    c.record who = some (a.purpose, a.record) ∧ c.get key = some (.key a.bare.key.1 a.bare.key.2) := by
  simp only [held, Option.filter_eq_some_iff, decide_eq_true_eq]
theorem get_within {b d V} (h : c.within b d = some V) : c.get d = some (.script b V) := by
  obtain ⟨⟨_, _⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
  obtain rfl := of_decide_eq_true h2
  exact get_script h1
theorem get_claim {b d y} (h : c.claim b d = some y) : c.get d = some (.claim b y) := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e; exact hm
theorem wire_some {sid i d l w} (h : c.wire sid i d l = some w) : ∃ b o e a, c.listing sid = some (b, o) ∧
    d[(roll b.1.com b.2).idxOf l]? = some e ∧ c.parcel e = some (some a) ∧
    a.item.length = (if l ∈ seeded b.1.com b.2 i then 0 else b.rows + 16) ∧
    w = ⟨(l, i) ∈ o, a.ct, a.c, a.kappa, embed b.rows a.item⟩ := by
  simp only [wire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨b, o⟩, hb, e, he, _, ha, a, rfl, k, rfl⟩ := h
  exact ⟨b, o, e, a, hb, he, ha, k.2, rfl⟩

/-! ## Purposes -/
theorem blank_record (u : Purpose p π.bare) (R) : (blank u R).record = R := by unfold blank; split <;> rfl
theorem blank_purpose {u : Purpose p π.bare} {R : Records.Record p π.bare} (h : u.2 = (R.label, R.com)) : (blank u R).purpose = u := by
  obtain ⟨_ | a, y⟩ := u <;> cases h <;> rfl
variable [Inhabited π.kem.EK]
/-- The old name of a purpose with an odd label. -/
def foster (c : Core p π) (parent : Digest) : Option (Label p π.bare) := match c.record parent with
  | some y => some (blank y.1 y.2)
  | none => (c.stray parent).map fun u => blank u ⟨u.2.1, u.2.2, fun _ => (default : π.kem.EK)⟩
/-- A purpose has an even label with no old name, an even label with an old name that fits the old record, or an odd label of its own. -/
theorem aim_cases (c : Core p π) (n origin parent com) :
    (origin = 0 ∧ parent = 0 ∧ c.aim n origin parent com = (none, 2 * n, com)) ∨
    (∃ a, c.label origin = some a ∧ c.record parent = some (a.purpose, a.record) ∧ c.aim n origin parent com = (some a, 2 * n, com)) ∨
    c.aim n origin parent com = (c.foster parent, 2 * c.seen.length + 1, com) := by
  unfold aim foster
  split_ifs with z
  · exact .inl ⟨z.1, z.2, rfl⟩
  rcases c.record parent with _ | y <;> rcases c.label origin with _ | a <;> try exact .inr (.inr rfl)
  dsimp only
  split_ifs with e
  · exact .inr (.inl ⟨a, rfl, congrArg _ e, rfl⟩)
  · exact .inr (.inr rfl)
theorem aim_com (c : Core p π) (n origin parent com) : (c.aim n origin parent com).2.2 = com := by
  rcases c.aim_cases n origin parent com with ⟨-, -, e⟩ | ⟨_, -, -, e⟩ | e <;> rw [e]
theorem aim_zero (c : Core p π) (n com) : c.aim n 0 0 com = (none, 2 * n, com) := if_pos ⟨rfl, rfl⟩
theorem aim_fits {origin parent a} (z : origin ≠ 0) (ha : c.label origin = some a) (hr : c.record parent = some (a.purpose, a.record))
    (n com) : c.aim n origin parent com = (some a, 2 * n, com) := by
  simp only [aim, z, false_and, if_false, ha, hr, if_true]
/-- A purpose with an even label is one of the first two kinds. -/
theorem aim_even {n origin parent com} (h : Even (c.aim n origin parent com).2.1) :
    (origin = 0 ∧ parent = 0 ∧ c.aim n origin parent com = (none, 2 * n, com)) ∨
    ∃ a, c.label origin = some a ∧ c.record parent = some (a.purpose, a.record) ∧ c.aim n origin parent com = (some a, 2 * n, com) := by
  rcases c.aim_cases n origin parent com with a | a | e
  · exact .inl a
  · exact .inr a
  · rw [e] at h; exact absurd h (Nat.not_even_two_mul_add_one _)
theorem aim_odd {n origin parent com} (h : Odd (c.aim n origin parent com).2.1) :
    c.aim n origin parent com = (c.foster parent, 2 * c.seen.length + 1, com) := by
  rcases c.aim_cases n origin parent com with ⟨-, -, e⟩ | ⟨_, -, -, e⟩ | e
  · rw [e] at h; exact absurd (even_two_mul n) (Nat.not_even_iff_odd.2 h)
  · rw [e] at h; exact absurd (even_two_mul n) (Nat.not_even_iff_odd.2 h)
  · exact e
end Core
end Gyre.Records.Typed
