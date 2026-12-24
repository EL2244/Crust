import Gyre.Links.Proof.HashDefs
/-! # The record of names: how it grows, what its parts depend on, and why routes are one to one -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives}

theorem mem_somes {ι : Type} [Fintype ι] {d : ι → Option Digest} {a : Digest} : a ∈ somes d ↔ ∃ i, d i = some a := by
  simp [somes]

namespace Core

theorem get_some_mem {c : Core p π} {d : Digest} {m : Meaning p π} (h : c.get d = some m) : (d, m) ∈ c.means := by
  unfold get at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.find?_some hy
  simp only [decide_eq_true_eq] at h1
  subst h1
  exact List.mem_of_find?_eq_some hy

theorem get_none {c : Core p π} {d : Digest} : c.get d = none ↔ ∀ y ∈ c.means, y.1 ≠ d := by
  unfold get
  simp [List.find?_eq_none]

theorem get_add_ne (c : Core p π) (o : Option (Meaning p π)) {d e : Digest} (h : e ≠ d) (sn : List (In p π)) :
    ({ c with seen := sn, means := c.means ++ (o.map (d, ·)).toList } : Core p π).get e = c.get e := by
  unfold get
  rw [List.find?_append]
  cases o with
  | none => simp
  | some m =>
    have : List.find? (fun y : Digest × Meaning p π => decide (y.1 = e)) [(d, m)] = none := by
      simp [Ne.symm h]
    simp [this]

theorem get_add_eq (c : Core p π) (o : Option (Meaning p π)) {d : Digest} (h : c.get d = none) (sn : List (In p π)) :
    ({ c with seen := sn, means := c.means ++ (o.map (d, ·)).toList } : Core p π).get d = o := by
  have h' := get_none.1 h
  unfold get
  rw [List.find?_append]
  have h0 : List.find? (fun y : Digest × Meaning p π => decide (y.1 = d)) c.means = none :=
    List.find?_eq_none.2 fun y hy => by simpa using h' y hy
  rw [h0]
  cases o <;> simp

theorem wires_C {c : Core p π} {sid : Digest} {i : Party p} {d : Digests p} (hi : i ∈ p.C) :
    c.wires sid i d = (c.entries.find? (·.1 = (sid, i, d))).map (·.2) := by
  unfold wires; rw [if_pos hi]

theorem wires_H {c : Core p π} {sid : Digest} {i : Party p} {d : Digests p} (hi : i ∉ p.C) :
    c.wires sid i d = if ∀ l, ∀ a ∈ d l, (c.wire a).isSome then some fun l => (d l).bind c.wire else none := by
  unfold wires; rw [if_neg hi]

/-! ## Parts that read only some names -/
section Congr
variable {c c' : Core p π}

theorem batch_congr {d : Digest} (h : c.get d = c'.get d) : c.batch d = c'.batch d := by unfold batch; rw [h]
theorem script_congr {d : Digest} (h : c.get d = c'.get d) : c.script d = c'.script d := by unfold script; rw [h]
theorem label_congr {d : Digest} (h : c.get d = c'.get d) : c.label d = c'.label d := by unfold label; rw [h]
theorem body_congr {d : Digest} (h : c.get d = c'.get d) : c.body d = c'.body d := by unfold body; rw [h]
theorem wire_congr {d : Digest} (h : c.get d = c'.get d) : c.wire d = c'.wire d := by unfold wire; rw [h]
theorem within_congr {b} {d : Digest} (h : c.get d = c'.get d) : c.within b d = c'.within b d := by
  unfold within; rw [script_congr h]

theorem job_congr {job : Job} (h : ∀ d ∈ job.names, c.get d = c'.get d) : c.job job = c'.job job := by
  cases job with
  | keygen => rfl
  | sign d w B => simp only [Core.job]; rw [label_congr (h d (by simp [Job.names]))]

theorem claim_congr {b} {y : Claim} (h : ∀ d ∈ y.names, c.get d = c'.get d) : c.claim b y = c'.claim b y := by
  cases y with
  | vouch V => simp only [Core.claim]; rw [within_congr (h V (by simp [Claim.names]))]
  | shares V d =>
    simp only [Core.claim]
    rw [within_congr (h V (by simp [Claim.names])), body_congr (h d (by simp [Claim.names]))]
  | vote => rfl

theorem wires_congr_H {sid : Digest} {i : Party p} {d : Digests p} (hi : i ∉ p.C) (h : ∀ a ∈ somes d, c.get a = c'.get a) :
    c.wires sid i d = c'.wires sid i d := by
  rw [wires_H hi, wires_H hi]
  have hw : ∀ l, ∀ a ∈ d l, c.wire a = c'.wire a := fun l a ha => wire_congr (h a (mem_somes.2 ⟨l, ha⟩))
  have e1 : (∀ l, ∀ a ∈ d l, (c.wire a).isSome) ↔ (∀ l, ∀ a ∈ d l, (c'.wire a).isSome) :=
    ⟨fun H l a ha => hw l a ha ▸ H l a ha, fun H l a ha => (hw l a ha).symm ▸ H l a ha⟩
  have e2 : (fun l => (d l).bind c.wire) = fun l => (d l).bind c'.wire := by
    funext l; cases hd : d l with
    | none => rfl
    | some a => simp [hw l a hd]
  simp only [e1, e2]

theorem route_congr {y : In p π} (h : ∀ d ∈ y.names, c.get d = c'.get d)
    (hw : ∀ sid i d, y = .deal sid i d → i ∈ p.C → c.wires sid i d = c'.wires sid i d) : c.route y = c'.route y := by
  cases y with
  | mask f K ct sid i l κ => simp only [route]; rw [batch_congr (h sid (by simp [In.names]))]
  | kappa k sid i l => simp only [route]; rw [batch_congr (h sid (by simp [In.names]))]
  | stream k sid i l => simp only [route]; rw [batch_congr (h sid (by simp [In.names]))]
  | half k sid i l => simp only [route]; rw [batch_congr (h sid (by simp [In.names]))]
  | tag k sid i l y =>
    simp only [route]
    rw [batch_congr (h sid (by simp [In.names]))]
    have : ∀ b, c.claim b y = c'.claim b y := fun b => claim_congr fun d hd => h d (by simp [In.names, hd])
    simp only [this]
  | pad k sid V G v i l =>
    simp only [route]
    rw [batch_congr (h sid (by simp [In.names]))]
    have : ∀ b, c.within b V = c'.within b V := fun b => within_congr (h V (by simp [In.names]))
    simp only [this]
  | deal sid i d =>
    simp only [route]
    rw [batch_congr (h sid (by simp [In.names]))]
    have : c.wires sid i d = c'.wires sid i d := by
      by_cases hi : i ∈ p.C
      · exact hw sid i d rfl hi
      · exact wires_congr_H hi fun a ha => h a (by simp [In.names, ha])
    rw [this]
  | coin V => simp only [route]; rw [script_congr (h V (by simp [In.names]))]
  | hash x => rfl
  | nonce n i job ek => rfl

end Congr
end Core

namespace Core
section Congr2
variable {c c' : Core p π}

/-- The number that a list gives to a hello, as in `members`. -/
def nm (c : Core p π) (job : Job) (i : Party p) (m : Digest × π.kem.EK) : Option ℕ := if i ∈ p.C then some c.seen.length else
  (c.get m.1).bind fun | .nonce n i' job' ek => if i' = i ∧ job' = job ∧ ek = m.2 then some n else none | _ => none

theorem members_eq (c : Core p π) (job : Job) (M : Hellos p π) (o : Finset (Party p × Party p)) :
    c.members job M o = if (o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome) ∧ ∀ i, ∀ m ∈ M i, (c.nm job i m).isSome then
      some fun i => (M i).bind (c.nm job i) else none := rfl

theorem members_congr {job : Job} {M : Hellos p π} {o} (h : ∀ i, ∀ m ∈ M i, c.get m.1 = c'.get m.1)
    (hl : c.seen.length = c'.seen.length) : c.members job M o = c'.members job M o := by
  rw [members_eq, members_eq]
  have hn : ∀ i, ∀ m ∈ M i, c.nm job i m = c'.nm job i m := by
    intro i m hm; unfold nm; split_ifs
    · rw [hl]
    · rw [h i m hm]
  have e1 : (∀ i, ∀ m ∈ M i, (c.nm job i m).isSome) ↔ (∀ i, ∀ m ∈ M i, (c'.nm job i m).isSome) :=
    ⟨fun H i m hm => hn i m hm ▸ H i m hm, fun H i m hm => (hn i m hm).symm ▸ H i m hm⟩
  have e2 : (fun i => (M i).bind (c.nm job i)) = fun i => (M i).bind (c'.nm job i) := by
    funext i; cases hM : M i with
    | none => rfl
    | some m => simp [hn i m hM]
  simp only [e1, e2]

theorem meaning_congr (γ : Party p → Ext Fq) {x : In p π} (h : ∀ d ∈ x.names, c.get d = c'.get d)
    (hl : c.seen.length = c'.seen.length)
    (hw : ∀ sid D hh, x = .hash (.first sid D hh) → ∀ i ∈ p.C, ∀ k ∈ hh i, c.wires sid i k.digests = c'.wires sid i k.digests)
    (hn : ∀ n i job ek, x = .nonce n i job ek → c.means = c'.means) : c.meaning γ x = c'.meaning γ x := by
  cases x with
  | hash y =>
    cases y with
    | parcel w => rfl
    | list job M o =>
      simp only [meaning]
      rw [job_congr fun d hd => h d (by simp [In.names, hd]),
        members_congr (fun i m hm => h m.1 (by simp only [In.names]; exact mem_union_right _ (mem_somes.2 ⟨i, by rw [Option.mem_def.1 hm]; rfl⟩))) hl]
    | first sid D hh =>
      simp only [meaning]
      rw [batch_congr (h sid (by simp [In.names]))]
      have hw' : ∀ i, ∀ k ∈ hh i, c.wires sid i k.digests = c'.wires sid i k.digests := by
        intro i k hk
        by_cases hi : i ∈ p.C
        · exact hw sid D hh rfl i hi k hk
        · refine wires_congr_H hi fun a ha => h a ?_
          obtain ⟨l, hl⟩ := mem_somes.1 ha
          simp only [In.names]
          exact mem_insert_of_mem (mem_somes.2 ⟨(i, l), by simp [Option.mem_def.1 hk, hl]⟩)
      have e1 : (∀ i, ∀ k ∈ hh i, (c.wires sid i k.digests).isSome) ↔ (∀ i, ∀ k ∈ hh i, (c'.wires sid i k.digests).isSome) :=
        ⟨fun H i k hk => hw' i k hk ▸ H i k hk, fun H i k hk => (hw' i k hk).symm ▸ H i k hk⟩
      have e2 : (fun i => (hh i).bind fun k => (c.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩ : Wires p π.bare → Links.Head p π.bare)) =
          fun i => (hh i).bind fun k => (c'.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩ : Wires p π.bare → Links.Head p π.bare) := by
        funext i; cases hk : hh i with
        | none => rfl
        | some k => simp [hw' i k hk]
      simp only [e1, e2]
    | next V e => simp only [meaning]; rw [script_congr (h V (by simp [In.names]))]
    | name sid V rho t =>
      simp only [meaning]
      rw [batch_congr (h sid (by simp [In.names]))]
      have : ∀ b, c.within b V = c'.within b V := fun b => within_congr (h V (by simp [In.names]))
      simp only [this]
    | body v => rfl
  | nonce n i job ek => simp only [meaning, hn n i job ek rfl]
  | _ => rfl

end Congr2

/-! ## The record only grows before a call -/
/-- The same transcripts and meanings, and more entries. -/
def Grows (c c' : Core p π) : Prop := c'.seen = c.seen ∧ c'.means = c.means ∧ ∃ l, c'.entries = c.entries ++ l

theorem Grows.refl (c : Core p π) : Grows c c := ⟨rfl, rfl, [], by simp⟩
theorem Grows.trans {c c' c'' : Core p π} (h : Grows c c') (h' : Grows c' c'') : Grows c c'' := by
  obtain ⟨a, b, l, e⟩ := h; obtain ⟨a', b', l', e'⟩ := h'
  exact ⟨a'.trans a, b'.trans b, l ++ l', by rw [e', e, List.append_assoc]⟩
theorem Grows.get {c c' : Core p π} (h : Grows c c') (d : Digest) : c'.get d = c.get d := by unfold Core.get; rw [h.2.1]
theorem Grows.wire {c c' : Core p π} (h : Grows c c') (d : Digest) : c'.wire d = c.wire d := wire_congr (h.get d)
theorem Grows.wires_H {c c' : Core p π} (h : Grows c c') {sid i d} (hi : i ∉ p.C) : c'.wires sid i d = c.wires sid i d :=
  wires_congr_H hi fun a _ => h.get a
theorem Grows.wires {c c' : Core p π} (h : Grows c c') {sid i d w} (hw : c.wires sid i d = some w) : c'.wires sid i d = some w := by
  by_cases hi : i ∈ p.C
  · rw [wires_C hi] at hw ⊢
    obtain ⟨l, hl⟩ := h.2.2
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hw
    rw [hl, List.find?_append, hy]; rfl
  · rw [h.wires_H hi]; exact hw
theorem Grows.isSome {c c' : Core p π} (h : Grows c c') {sid i d} (hw : (c.wires sid i d).isSome) : (c'.wires sid i d).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
  rw [h.wires hw]; rfl

variable [Inhabited π.kem.CT]

theorem grows_sight (c : Core p π) (sid : Digest) (i : Party p) (d : Digests p) : Grows c (c.sight sid i d) := by
  unfold sight; split_ifs
  · exact ⟨rfl, rfl, _, rfl⟩
  · exact Grows.refl c

theorem sight_isSome (c : Core p π) (sid : Digest) {i : Party p} (d : Digests p) (hi : i ∈ p.C) :
    ((c.sight sid i d).wires sid i d).isSome := by
  unfold sight; split_ifs with hc
  · rw [wires_C hi]
    have h0 : c.entries.find? (·.1 = (sid, i, d)) = none := by
      have := hc.2; rw [wires_C hi] at this; simpa using this
    simp [List.find?_append, h0]
  · simp only [hi, true_and, Option.isNone_iff_eq_none] at hc
    exact Option.ne_none_iff_isSome.1 hc

theorem foldl_sight (P : Core p π → Prop) (sid : Digest) (hh : Party p → Option (Head p)) (L : List (Party p))
    (hs : ∀ c i k, i ∈ L → hh i = some k → P c → P (c.sight sid i k.digests)) :
    ∀ c, P c → P (L.foldl (fun c i => (hh i).elim c fun k => c.sight sid i k.digests) c) := by
  induction L with
  | nil => intro c hc; exact hc
  | cons j L ih =>
    intro c hc
    simp only [List.foldl_cons]
    refine ih (fun c i k hi => hs c i k (List.mem_cons_of_mem _ hi)) _ ?_
    cases hj : hh j with
    | none => exact hc
    | some k => exact hs c j k List.mem_cons_self hj hc

/-- A property kept by each sight of a header whose names the input reads holds before the call. -/
theorem before_induct (P : Core p π → Prop) (c : Core p π) (x : In p π) (h0 : P c)
    (hs : ∀ c sid i d, insert sid (somes d) ⊆ x.names → P c → P (c.sight sid i d)) : P (c.before x) := by
  cases x with
  | deal sid i d => exact hs c sid i d (by simp [In.names]) h0
  | hash y =>
    cases y with
    | first sid D hh =>
      refine foldl_sight P sid hh _ (fun c i k _ hk hc => hs c sid i k.digests ?_ hc) c h0
      intro a ha
      simp only [In.names]
      rcases mem_insert.1 ha with rfl | ha
      · exact mem_insert_self _ _
      · obtain ⟨l, hl⟩ := mem_somes.1 ha
        exact mem_insert_of_mem (mem_somes.2 ⟨(i, l), by simp [hk, hl]⟩)
    | _ => exact h0
  | _ => exact h0

theorem grows_before (c : Core p π) (x : In p π) : Grows c (c.before x) :=
  before_induct (Grows c) c x (Grows.refl c) fun c' sid i d _ h => h.trans (grows_sight c' sid i d)

theorem before_seen (c : Core p π) (x : In p π) : (c.before x).seen = c.seen := (grows_before c x).1
theorem before_means (c : Core p π) (x : In p π) : (c.before x).means = c.means := (grows_before c x).2.1
theorem before_get (c : Core p π) (x : In p π) (d : Digest) : (c.before x).get d = c.get d := (grows_before c x).get d

/-- Each corrupt header in the input is known before the call. -/
theorem before_first (c : Core p π) {sid : Digest} {D : Finset (Party p)} {hh : Party p → Option (Head p)} :
    ∀ i ∈ p.C, ∀ k ∈ hh i, ((c.before (.hash (.first sid D hh))).wires sid i k.digests).isSome := by
  intro i hi k hk
  show (((List.finRange p.N).foldl (fun c i => (hh i).elim c fun k => c.sight sid i k.digests) c).wires sid i k.digests).isSome
  have key : ∀ L : List (Party p), ∀ c : Core p π, i ∈ L →
      ((L.foldl (fun c i => (hh i).elim c fun k => c.sight sid i k.digests) c).wires sid i k.digests).isSome := by
    intro L
    induction L with
    | nil => intro c h; simp at h
    | cons j L ih =>
      intro c h
      simp only [List.foldl_cons]
      by_cases hL : i ∈ L
      · exact ih _ hL
      · have hj : i = j := by simpa [hL] using h
        subst hj
        have g := foldl_sight (Grows ((hh i).elim c fun k => c.sight sid i k.digests)) sid hh L
          (fun c' _ k' _ _ hg => hg.trans (grows_sight c' _ _ _)) _ (Grows.refl _)
        refine g.isSome ?_
        rw [Option.mem_def.1 hk]
        exact sight_isSome c sid k.digests hi
  exact key _ c (List.mem_finRange i)

theorem before_deal (c : Core p π) {sid : Digest} {i : Party p} {d : Digests p} (hi : i ∈ p.C) :
    ((c.before (.deal sid i d)).wires sid i d).isSome := sight_isSome c sid d hi

end Core

namespace Core

theorem get_of_batch {c : Core p π} {d b} (h : c.batch d = some b) : c.get d = some (.batch b) := by
  unfold batch at h
  obtain ⟨m, hm, hb⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp at hb
  subst hb; exact hm
theorem get_of_script {c : Core p π} {d y} (h : c.script d = some y) : c.get d = some (.script y.1 y.2) := by
  unfold script at h
  obtain ⟨m, hm, hb⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp at hb
  subst hb; exact hm
theorem get_of_label {c : Core p π} {d a} (h : c.label d = some a) : c.get d = some (.label a) := by
  unfold label at h
  obtain ⟨m, hm, hb⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp at hb
  subst hb; exact hm
theorem get_of_body {c : Core p π} {d v} (h : c.body d = some v) : c.get d = some (.body v) := by
  unfold body at h
  obtain ⟨m, hm, hb⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp at hb
  subst hb; exact hm
theorem get_of_wire {c : Core p π} {d w} (h : c.wire d = some w) : c.get d = some (.wire w) := by
  unfold wire at h
  obtain ⟨m, hm, hb⟩ := Option.bind_eq_some_iff.1 h
  cases m <;> simp at hb
  subst hb; exact hm
theorem script_of_within {c : Core p π} {b V W} (h : c.within b V = some W) : c.script V = some (b, W) := by
  unfold within at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
  simp only [decide_eq_true_eq] at h2
  rw [h1, ← h2]

/-! ## Entries -/
variable [Inhabited π.kem.CT]

/-- The entries read as in `Wf.entry`. -/
def EntryOK (c : Core p π) (S : Finset Digest) : Prop := ∀ k sid i d w, c.entries[k]? = some ((sid, i, d), w) → i ∈ p.C ∧
  insert sid (somes d) ⊆ S ∧ c.wires sid i d = some w ∧
  w = fun l => if l = i then some (counter k) else if l ∈ p.C then none else (d l).bind c.wire

theorem EntryOK.mono {c : Core p π} {S S'} (h : c.EntryOK S) (hS : S ⊆ S') : c.EntryOK S' := fun k sid i d w hk =>
  let ⟨a, b, e, f⟩ := h k sid i d w hk; ⟨a, b.trans hS, e, f⟩

theorem EntryOK.sight {c : Core p π} {S} (h : c.EntryOK S) {sid i d} (hS : insert sid (somes d) ⊆ S) :
    (c.sight sid i d).EntryOK S := by
  have g := grows_sight c sid i d
  unfold Core.sight at g ⊢
  split_ifs at g ⊢ with hc
  · intro k sid' i' d' w' hk
    rcases lt_or_ge k c.entries.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨h1, h2, h3, h4⟩ := h k sid' i' d' w' hk
      exact ⟨h1, h2, g.wires h3, h4.trans rfl⟩
    · rw [List.getElem?_append_right hge] at hk
      have hk0 : k = c.entries.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hk
        cases hk
      subst hk0
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hk
      refine ⟨hc.1, hS, ?_, rfl⟩
      rw [wires_C hc.1]
      have h0 : c.entries.find? (·.1 = (sid, i, d)) = none := by
        have := hc.2; rw [wires_C hc.1] at this; simpa using this
      simp [List.find?_append, h0]
  · exact h

theorem entryOK_before {c : Core p π} {S} (h : c.EntryOK S) (x : In p π) (hS : x.names ⊆ S) : (c.before x).EntryOK S :=
  before_induct (fun c => c.EntryOK S) c x h fun _ _ _ _ hn hc => hc.sight (hn.trans hS)

theorem digits_eq {b : ℕ} (hb : 0 < b) :
    ∀ n k k', k < b ^ n → k' < b ^ n → (∀ t < n, k / b ^ t % b = k' / b ^ t % b) → k = k'
  | 0, k, k', hk, hk', _ => by simp at hk hk'; omega
  | n + 1, k, k', hk, hk', h => by
    have h0 : k % b = k' % b := by simpa using h 0 (by omega)
    have hd : ∀ m, m < b ^ (n + 1) → m / b < b ^ n := fun m hm => by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact hm
    have := digits_eq hb n (k / b) (k' / b) (hd k hk) (hd k' hk') fun t ht => by
      have := h (t + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod k b, ← Nat.div_add_mod k' b, this, h0]

set_option exponentiation.threshold 400 in
theorem counter_inj {k k' : ℕ} (h : (counter k : Parcel p π) = counter k') (hk : k < 2 ^ 300) (hk' : k' < 2 ^ 300) : k = k' := by
  have hi := congrArg Wire.item h
  simp only [counter] at hi
  have hq : (2 : ℕ) ^ 300 ≤ q ^ 16 := by
    have h1 : (2 : ℕ) ^ 300 ≤ 2 ^ (22 * 16) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    rw [pow_mul] at h1
    exact h1.trans (Nat.pow_le_pow_left (by norm_num) 16)
  refine digits_eq (b := q) (by norm_num) 16 k k' (lt_of_lt_of_le hk hq) (lt_of_lt_of_le hk' hq) fun t ht => ?_
  have := congrFun hi ⟨t, by omega⟩
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

theorem wires_inj {c : Core p π} {S} (hinj : ∀ d d' m, c.get d = some m → c.get d' = some m → d = d')
    (he : c.EntryOK S) (hs : c.entries.length < 2 ^ 300) {sid i d d' w}
    (h : c.wires sid i d = some w) (h' : c.wires sid i d' = some w) : d = d' := by
  by_cases hi : i ∈ p.C
  · have key : ∀ d, c.wires sid i d = some w → ∃ k < c.entries.length, c.entries[k]? = some ((sid, i, d), w) := by
      intro d hd
      rw [wires_C hi] at hd
      obtain ⟨e, he1, rfl⟩ := Option.map_eq_some_iff.1 hd
      have h1 := List.find?_some he1
      have h2 := List.mem_of_find?_eq_some he1
      simp only [decide_eq_true_eq] at h1
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h2
      refine ⟨k, (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
      rw [hk, ← h1]
    obtain ⟨k, hk, ek⟩ := key d h
    obtain ⟨k', hk', ek'⟩ := key d' h'
    have f := (he k sid i d w ek).2.2.2
    have f' := (he k' sid i d' w ek').2.2.2
    have hc : (counter k : Parcel p π) = counter k' := by
      have := congrFun (f.symm.trans f') i
      simpa using this
    have hkk := counter_inj hc (hk.trans hs) (hk'.trans hs)
    subst hkk
    rw [ek] at ek'
    simp only [Option.some.injEq, Prod.mk.injEq] at ek'
    exact ek'.1.2.2
  · rw [wires_H hi] at h h'
    split_ifs at h h' with c1 c2
    simp only [Option.some.injEq] at h h'
    funext l
    have e := congrFun (h.trans h'.symm) l
    cases hd : d l with
    | none =>
      cases hd' : d' l with
      | none => rfl
      | some a' =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c2 l a' hd')
        simp [hd, hd', hv] at e
    | some a =>
      cases hd' : d' l with
      | none =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c1 l a hd)
        simp [hd, hd', hv] at e
      | some a' =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c1 l a hd)
        simp only [hd, hd', Option.bind_some] at e
        rw [hinj a a' _ (get_of_wire hv) (get_of_wire (e ▸ hv))]

end Core

namespace Core
section Inj
variable {c : Core p π}

/-- What a claim means, case by case. -/
def ClaimShape (c : Core p π) (b : Batch p π.bare) : Claim → Links.Claim p π.bare → Prop
  | .vouch V, z => ∃ W, c.within b V = some W ∧ z = .vouch W
  | .shares V d, z => ∃ W v, c.within b V = some W ∧ c.body d = some v ∧ z = .shares W v
  | .vote, z => z = .vote

theorem claim_shape {b} {y : Claim} {z} (h : c.claim b y = some z) : c.ClaimShape b y z := by
  cases y with
  | vouch V =>
    simp only [Core.claim] at h
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨W, hW, rfl⟩
  | shares V d =>
    simp only [Core.claim] at h
    obtain ⟨W, hW, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, hv, h3⟩ := Option.bind_eq_some_iff.1 h2
    exact ⟨W, v, hW, hv, (Option.some.inj h3).symm⟩
  | vote => exact (Option.some.inj h).symm

/-- Where an input is routed, case by case. -/
def RouteShape (c : Core p π) : In p π → Links.In p π.bare → Prop
  | .mask f K ct sid i l κ, y => ∃ b, c.batch sid = some b ∧ y = .mask f K ct b i l κ
  | .kappa k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .kappa k b i l
  | .stream k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .stream k b i l
  | .half k sid i l, y => ∃ b, c.batch sid = some b ∧ y = .half k b i l
  | .tag k sid i l cl, y => ∃ b z, c.batch sid = some b ∧ c.claim b cl = some z ∧ y = .tag k b i l z
  | .pad k sid V G v i l, y => ∃ b W, c.batch sid = some b ∧ c.within b V = some W ∧ y = .pad k b W G v i l
  | .deal sid i d, y => ∃ b w, c.batch sid = some b ∧ c.wires sid i d = some w ∧ y = .deal b i w
  | .coin V, y => ∃ s, c.script V = some s ∧ y = .coin s.1 s.2
  | _, _ => False

theorem route_shape {x : In p π} {y} (h : c.route x = some y) : c.RouteShape x y.1 := by
  cases x with
  | mask f K ct sid i l κ =>
    simp only [route] at h; obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, hb, rfl⟩
  | kappa k sid i l =>
    simp only [route] at h; obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, hb, rfl⟩
  | stream k sid i l =>
    simp only [route] at h; obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, hb, rfl⟩
  | half k sid i l =>
    simp only [route] at h; obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨b, hb, rfl⟩
  | tag k sid i l cl =>
    simp only [route] at h
    obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨b, z, hb, hz, rfl⟩
  | pad k sid V G v i l =>
    simp only [route] at h
    obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨b, W, hb, hW, rfl⟩
  | deal sid i d =>
    simp only [route] at h
    obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨b, w, hb, hw, rfl⟩
  | coin V =>
    simp only [route] at h; obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨s, hs, rfl⟩
  | hash _ => cases h
  | nonce n i job ek => cases h

/-- A route keeps the kind of input. -/
theorem RouteShape.kind {x : In p π} {y} (h : c.RouteShape x y) : x.ctorIdx = y.ctorIdx := by
  cases x <;> simp only [RouteShape] at h
  case tag => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case pad => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case deal => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  all_goals obtain ⟨_, _, rfl⟩ := h; rfl

variable (hinj : ∀ d d' m, c.get d = some m → c.get d' = some m → d = d')
include hinj

theorem batch_inj {d d' b} (h : c.batch d = some b) (h' : c.batch d' = some b) : d = d' :=
  hinj d d' _ (get_of_batch h) (get_of_batch h')
theorem script_inj {d d' y} (h : c.script d = some y) (h' : c.script d' = some y) : d = d' :=
  hinj d d' _ (get_of_script h) (get_of_script h')
theorem label_inj {d d' a} (h : c.label d = some a) (h' : c.label d' = some a) : d = d' :=
  hinj d d' _ (get_of_label h) (get_of_label h')
theorem body_inj {d d' v} (h : c.body d = some v) (h' : c.body d' = some v) : d = d' :=
  hinj d d' _ (get_of_body h) (get_of_body h')
theorem within_inj {b d d' W} (h : c.within b d = some W) (h' : c.within b d' = some W) : d = d' :=
  script_inj hinj (script_of_within h) (script_of_within h')

theorem job_inj {a a' : Job} {j} (h : c.job a = some j) (h' : c.job a' = some j) : a = a' := by
  cases a <;> cases a' <;> simp [Core.job] at h h' ⊢
  · obtain ⟨_, _, rfl⟩ := h'; cases h
  · obtain ⟨_, _, rfl⟩ := h; cases h'
  · obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨a', ha', he⟩ := h'
    cases he
    exact ⟨label_inj hinj ha ha', rfl, rfl⟩

theorem claim_inj {b} {y y' : Claim} {z} (h : c.claim b y = some z) (h' : c.claim b y' = some z) : y = y' := by
  have s := claim_shape h
  have s' := claim_shape h'
  cases y <;> cases y' <;> simp only [ClaimShape] at s s'
  · obtain ⟨W, hW, rfl⟩ := s; obtain ⟨W', hW', he⟩ := s'; cases he
    rw [within_inj hinj hW hW']
  · obtain ⟨W, hW, rfl⟩ := s; obtain ⟨W', v', _, _, he⟩ := s'; cases he
  · obtain ⟨W, hW, rfl⟩ := s; cases s'
  · obtain ⟨W, v, _, _, rfl⟩ := s; obtain ⟨W', hW', he⟩ := s'; cases he
  · obtain ⟨W, v, hW, hv, rfl⟩ := s; obtain ⟨W', v', hW', hv', he⟩ := s'; cases he
    rw [within_inj hinj hW hW', body_inj hinj hv hv']
  · obtain ⟨W, v, _, _, rfl⟩ := s; cases s'
  · subst s; obtain ⟨W', hW', he⟩ := s'; cases he
  · subst s; obtain ⟨W', v', _, _, he⟩ := s'; cases he
  · rfl

end Inj
end Core

namespace Core
section Inj2
variable [Inhabited π.kem.CT] {c : Core p π} {S : Finset Digest}
  (hinj : ∀ d d' m, c.get d = some m → c.get d' = some m → d = d') (hE : c.EntryOK S) (hs : c.entries.length < 2 ^ 300)
include hinj hE hs

theorem route_inj {x x' : In p π} {Y : Links.In p π.bare} (h : c.RouteShape x Y) (h' : c.RouteShape x' Y) : x = x' := by
  have k := h.kind.trans h'.kind.symm
  cases x <;> cases x' <;> simp only [In.ctorIdx, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
    OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero, Nat.reduceEqDiff] at k <;> simp only [RouteShape] at h h'
  case tag.tag =>
    obtain ⟨_, _, hb, hz, rfl⟩ := h; obtain ⟨_, _, hb', hz', e⟩ := h'; cases e
    rw [batch_inj hinj hb hb', claim_inj hinj hz hz']
  case pad.pad =>
    obtain ⟨_, _, hb, hW, rfl⟩ := h; obtain ⟨_, _, hb', hW', e⟩ := h'; cases e
    rw [batch_inj hinj hb hb', within_inj hinj hW hW']
  case deal.deal =>
    obtain ⟨_, _, hb, hw, rfl⟩ := h; obtain ⟨_, _, hb', hw', e⟩ := h'; cases e
    obtain rfl := batch_inj hinj hb hb'
    rw [wires_inj hinj hE hs hw hw']
  case coin.coin =>
    obtain ⟨⟨_, _⟩, hV, rfl⟩ := h; obtain ⟨⟨_, _⟩, hV', e⟩ := h'; cases e
    rw [script_inj hinj hV hV']
  all_goals
    obtain ⟨_, hb, rfl⟩ := h; obtain ⟨_, hb', e⟩ := h'; cases e
    rw [batch_inj hinj hb hb']

end Inj2
end Core

theorem oneToOne : OneToOne := by
  intro p π _ c G hw
  have hE : c.EntryOK G.named := hw.entry
  refine ⟨fun x x' y y' h h' e => Core.route_inj hw.inj hE hw.short (Core.route_shape h) (by rw [e]; exact Core.route_shape h'),
    fun sid i d d' w h h' => Core.wires_inj hw.inj hE hw.short h h',
    fun a a' j h h' => Core.job_inj hw.inj h h', fun b y y' z h h' => Core.claim_inj hw.inj h h'⟩

end Gyre.Links.Hashed
