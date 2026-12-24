import Gyre.Keyed.Proof.TypedDefs
/-! # The record of names: what its parts read, how it grows, and why routes are one to one -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives}

theorem mem_somes {ι : Type} [Fintype ι] {d : ι → Option Digest} {a : Digest} : a ∈ somes d ↔ ∃ i, d i = some a := by simp [somes]
theorem roll_nodup (M : Members p) : (roll M).Nodup := (List.nodup_finRange _).filter _
theorem idx_lt (M : Members p) (l : Party p) : (roll M).idxOf l < p.N := by
  have len : (roll M).length ≤ p.N := (List.length_filter_le ..).trans (List.length_finRange).le
  by_cases h : l ∈ roll M
  · exact (List.idxOf_lt_length_iff.2 h).trans_le len
  · rw [List.idxOf_eq_length h]
    have := (List.nodup_cons.2 ⟨h, roll_nodup M⟩).length_le_card
    simpa using this
theorem mem_take {d : List Digest} {k n : ℕ} (hk : k < n) {e} (h : d[k]? = some e) : e ∈ (d.take n).toFinset :=
  List.mem_toFinset.2 (List.mem_iff_getElem?.2 ⟨k, by rwa [List.getElem?_take_of_lt hk]⟩)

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
theorem within_congr {d} (h : c.get d = c'.get d) (b) : c.within b d = c'.within b d := by rw [within, within, script_congr h]
theorem claim_congr {d} (h : c.get d = c'.get d) (b) : c.claim b d = c'.claim b d := by rw [claim, claim, h]
theorem wire_congr {sid} {d : List Digest} (hs : c.get sid = c'.get sid) (hd : ∀ k < p.N, ∀ e ∈ d[k]?, c.get e = c'.get e) (i l) :
    c.wire sid i d l = c'.wire sid i d l := by
  unfold wire
  rw [listing_congr hs]
  rcases c'.listing sid with _ | ⟨b, o⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases e : d[(roll b.2).idxOf l]? with _ | a
  · rfl
  · simp only [Option.bind_some, parcel_congr (hd _ (idx_lt ..) _ e)]
theorem wires_congr {sid i} {d : List Digest} (hs : c.get sid = c'.get sid) (hd : ∀ k < p.N, ∀ e ∈ d[k]?, c.get e = c'.get e)
    (hC : i ∈ p.C → c.wires sid i d = c'.wires sid i d) : c.wires sid i d = c'.wires sid i d := by
  by_cases hi : i ∈ p.C
  · exact hC hi
  have own (b : Below p π) : (∃ e ∈ d[(roll b.2).idxOf i]?, c.parcel e = some none) ↔ ∃ e ∈ d[(roll b.2).idxOf i]?, c'.parcel e = some none :=
    exists_congr fun e => and_congr_right fun he => by rw [parcel_congr (hd _ (idx_lt ..) e he)]
  simp only [wires, if_neg hi, batch_congr hs, wire_congr hs hd, own]
theorem route_congr {y : In p π} (h : ∀ d ∈ y.names, c.get d = c'.get d) : c.route y = c'.route y := by
  cases y <;> simp only [In.names, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
  case tag => simp only [route, batch_congr h.1, claim_congr h.2]
  case pad => simp only [route, batch_congr h.1, h.2]
  case coin => simp only [route, h]
  case hash => rfl
  case nonce => rfl
  all_goals simp only [route, batch_congr h]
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

variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem meaning_congr (γ : Party p → Ext Fq) {x : In p π} (h : ∀ d ∈ x.names, c.get d = c'.get d) (hl : c.seen.length = c'.seen.length)
    (hg : ∀ sid i d, x = .hash (.gamma sid i d) → i ∈ p.C → c.wires sid i d = c'.wires sid i d)
    (hf : ∀ sid D hh m, x = .hash (.first sid D hh m) → ∀ i ∈ p.C, ∀ k ∈ hh i, c.wires sid i k.digests = c'.wires sid i k.digests)
    (hn : ∀ n i task ek, x = .nonce n i task ek → c.means = c'.means) : c.meaning mat Γ H E γ x = c'.meaning mat Γ H E γ x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => simp only [meaning, hn _ _ _ _ rfl]
  case hash =>
    cases y
    case task job _ k =>
      rcases job with _ | ⟨name, w, B⟩ <;> rcases k with _ | k <;> try rfl
      simp only [meaning, label_congr (h name (by simp [In.names])), h k (by simp [In.names])]
    case list task M o =>
      simp only [meaning, task_congr (h task (by simp [In.names])), members_congr (c := c) (c' := c') (M := M) (fun i m hm => h m.1
        (mem_insert_of_mem (mem_somes.2 ⟨i, by rw [Option.mem_def.1 hm]; rfl⟩))) hl]
    case gamma sid i d =>
      have hs := h sid (mem_insert_self ..)
      simp only [meaning, batch_congr hs, wires_congr hs (fun k hk e he => h e (mem_insert_of_mem (mem_take hk he))) (hg _ _ _ rfl)]
    case first sid D hh m =>
      have hs := h sid (mem_insert_self ..)
      have hw : ∀ i, ∀ k ∈ hh i, c.wires sid i k.digests = c'.wires sid i k.digests := fun i k hk =>
        wires_congr hs (fun j hj e he => h e (mem_insert_of_mem (mem_union_right _ (mem_somes.2
          ⟨(i, ⟨j, hj⟩), by rw [Option.mem_def.1 hk]; exact he⟩)))) fun hi => hf _ _ _ _ rfl i hi k hk
      have hm (v : Meaning p π) : (∃ d ∈ m, c.get d = some v) ↔ ∃ d ∈ m, c'.get d = some v :=
        exists_congr fun d => and_congr_right fun hd => by rw [h d (mem_insert_of_mem (mem_union_left _ (by simpa using hd)))]
      have heads (b) : c.heads sid b hh γ = c'.heads sid b hh γ := funext fun i => Option.bind_congr fun k hk => by rw [hw i k hk]
      simp only [meaning, batch_congr hs, heads]
      refine Option.bind_congr fun b _ => if_congr (and_congr (forall_congr' fun i => forall₂_congr fun k hk => by rw [hw i k hk]) ?_) rfl rfl
      rcases b with ⟨_ | _, _⟩
      · rfl
      · exact hm _
    case next V e => simp only [meaning, script_congr (h V (by simp [In.names]))]
    case group V G => simp only [meaning, script_congr (h V (by simp [In.names]))]
    case name sid V k =>
      simp only [meaning, batch_congr (h sid (by simp [In.names])), h k (by simp [In.names]), within_congr (h V (by simp [In.names]))]
    case statement kind sid V d =>
      simp only [meaning, batch_congr (h sid (by simp [In.names])), body_congr (h d (by simp [In.names])),
        within_congr (h V (by simp [In.names]))]
    all_goals rfl
  all_goals rfl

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
    d[(roll b.2).idxOf l]? = some e ∧ c.parcel e = some (some a) ∧ a.item.length = (if l ∈ seeded b.2 i then 0 else b.rows + 16) ∧
    w = ⟨(l, i) ∈ o, a.ct, a.c, a.kappa, embed b.rows a.item⟩ := by
  simp only [wire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨b, o⟩, hb, e, he, _, ha, a, rfl, k, rfl⟩ := h
  exact ⟨b, o, e, a, hb, he, ha, k.2, rfl⟩
end Core
end Gyre.Keyed.Typed
