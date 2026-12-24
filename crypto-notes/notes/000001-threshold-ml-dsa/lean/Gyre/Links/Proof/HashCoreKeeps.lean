import Gyre.Links.Proof.HashCore
/-! # The record keeps its form through each call -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives}

namespace Core

/-- What a new digest means, case by case. -/
def MeaningShape (c : Core p π) (γ : Party p → Ext Fq) : In p π → Meaning p π → Prop
  | .hash (.parcel w), m => m = .wire w
  | .hash (.list job M o), m => ∃ j mem, c.job job = some j ∧ c.members job M o = some mem ∧ m = .batch (j, mem)
  | .hash (.first sid D h), m => ∃ b, c.batch sid = some b ∧ (∀ i, ∀ k ∈ h i, (c.wires sid i k.digests).isSome) ∧
      m = .script b ⟨D, fun i => (h i).bind fun k => (c.wires sid i k.digests).map (⟨·, k.sigma, γ i⟩), []⟩
  | .hash (.next V e), m => ∃ y, c.script V = some y ∧ m = .script y.1 (y.2.push e)
  | .hash (.name sid V rho t), m => ∃ b W, c.batch sid = some b ∧ b.1 = .keygen ∧ c.within b V = some W ∧
      m = .label ⟨b.2, W, rho, t⟩
  | .hash (.body v), m => m = .body v
  | .nonce n i job ek, m => (∀ y ∈ c.means, ∀ i job ek, y.2 ≠ .nonce n i job ek) ∧ m = .nonce n i job ek
  | _, _ => False

theorem meaning_shape {c : Core p π} {γ} {x : In p π} {m} (h : c.meaning γ x = some m) : c.MeaningShape γ x m := by
  cases x with
  | hash y =>
    cases y with
    | parcel w => exact (Option.some.inj h).symm
    | list job M o =>
      simp only [meaning] at h
      obtain ⟨j, hj, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨mem, hm, h3⟩ := Option.bind_eq_some_iff.1 h2
      exact ⟨j, mem, hj, hm, (Option.some.inj h3).symm⟩
    | first sid D hh =>
      simp only [meaning] at h
      obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h2 with hc
      exact ⟨b, hb, hc, (Option.some.inj h2).symm⟩
    | next V e =>
      simp only [meaning] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨y, hy, rfl⟩
    | name sid V rho t =>
      simp only [meaning] at h
      obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h2 with hc
      obtain ⟨W, hW, h3⟩ := Option.bind_eq_some_iff.1 h2
      exact ⟨b, W, hb, hc, hW, (Option.some.inj h3).symm⟩
    | body v => exact (Option.some.inj h).symm
  | nonce n i job ek =>
    simp only [meaning] at h
    split_ifs at h with hc
    exact ⟨hc, (Option.some.inj h).symm⟩
  | mask => cases h
  | kappa => cases h
  | stream => cases h
  | half => cases h
  | tag => cases h
  | pad => cases h
  | deal => cases h
  | coin => cases h

end Core

namespace Core

theorem sized_get (c : Core p π) (k : ℕ) (d : Digest) : (c.sized k).get d = c.get d := rfl
theorem sized_means (c : Core p π) (k : ℕ) : (c.sized k).means = c.means := rfl
theorem sized_entries (c : Core p π) (k : ℕ) : (c.sized k).entries = c.entries := rfl
theorem sized_length (c : Core p π) (k : ℕ) : (c.sized k).seen.length = k := by simp [sized]
theorem sized_batch (c : Core p π) (k : ℕ) (d : Digest) : (c.sized k).batch d = c.batch d := rfl
theorem sized_script (c : Core p π) (k : ℕ) (d : Digest) : (c.sized k).script d = c.script d := rfl
theorem sized_within (c : Core p π) (k : ℕ) (b) (d : Digest) : (c.sized k).within b d = c.within b d := rfl
theorem sized_wires (c : Core p π) (k : ℕ) (sid : Digest) (i : Party p) (d : Digests p) :
    (c.sized k).wires sid i d = c.wires sid i d := rfl
theorem sized_job (c : Core p π) (k : ℕ) (a : Job) : (c.sized k).job a = c.job a := by cases a <;> rfl

theorem nm_C {c : Core p π} {job : Job} {i : Party p} {m : Digest × π.kem.EK} (hi : i ∈ p.C) : c.nm job i m = some c.seen.length := by
  unfold nm; rw [if_pos hi]
theorem nm_H {c : Core p π} {job : Job} {i : Party p} {m : Digest × π.kem.EK} {n : ℕ} (hi : i ∉ p.C) (h : c.nm job i m = some n) :
    c.get m.1 = some (.nonce n i job m.2) := by
  unfold nm at h; rw [if_neg hi] at h
  obtain ⟨mm, hmm, h2⟩ := Option.bind_eq_some_iff.1 h
  cases mm with
  | nonce n' i' job' ek =>
    simp only at h2
    split_ifs at h2 with hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    cases h2
    exact hmm
  | _ => simp at h2

theorem members_some {c : Core p π} {job : Job} {M : Hellos p π} {o} {mem} (h : c.members job M o = some mem) :
    ((o = ∅ ∨ ∃ i ∈ p.C, (M i).isSome) ∧ ∀ i, ∀ m ∈ M i, (c.nm job i m).isSome) ∧ mem = fun i => (M i).bind (c.nm job i) := by
  rw [members_eq] at h
  split_ifs at h with hc
  exact ⟨hc, (Option.some.inj h).symm⟩

/-- A list with a corrupt member carries the count of inputs seen; one without is read off the nonces. -/
theorem members_inj {c : Core p π}
    (hnum : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d')
    {job : Job} {M M' : Hellos p π} {o o'} {k k' : ℕ} {mem}
    (h : (c.sized k).members job M o = some mem) (h' : (c.sized k').members job M' o' = some mem) : (M = M' ∧ o = o') ∨ k = k' := by
  obtain ⟨c1, e1⟩ := members_some h
  obtain ⟨c2, e2⟩ := members_some h'
  have e := e1.symm.trans e2
  have corrupt : ∀ {k k' : ℕ} {M M' : Hellos p π}, (fun i => (M i).bind ((c.sized k).nm job i)) =
      (fun i => (M' i).bind ((c.sized k').nm job i)) → (∃ i ∈ p.C, (M i).isSome) → k = k' := by
    intro k k' M M' e ⟨i, hi, hM⟩
    obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.1 hM
    have := congrFun e i
    simp only [hm0, Option.bind_some, nm_C hi, sized_length] at this
    cases hM' : M' i with
    | none => simp [hM'] at this
    | some m1 =>
      simpa only [hM', Option.bind_some, nm_C hi, sized_length, Option.some.injEq] using this
  by_cases hC : ∃ i ∈ p.C, (M i).isSome
  · exact Or.inr (corrupt e hC)
  by_cases hC' : ∃ i ∈ p.C, (M' i).isSome
  · exact Or.inr (corrupt e.symm hC').symm
  left
  refine ⟨?_, (c1.1.resolve_right hC).trans (c2.1.resolve_right hC').symm⟩
  funext i
  by_cases hi : i ∈ p.C
  · have a : M i = none := by
      cases hM : M i with
      | none => rfl
      | some _ => exact absurd ⟨i, hi, by simp [hM]⟩ hC
    have b : M' i = none := by
      cases hM : M' i with
      | none => rfl
      | some _ => exact absurd ⟨i, hi, by simp [hM]⟩ hC'
    rw [a, b]
  · have same : ∀ m, (c.sized k).nm job i m = (c.sized k').nm job i m := by
      intro m; unfold nm; rw [if_neg hi, if_neg hi]; rfl
    have ei := congrFun e i
    cases hM : M i with
    | none =>
      cases hM' : M' i with
      | none => rfl
      | some m' =>
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (c2.2 i m' hM')
        simp [hM, hM', hn] at ei
    | some m =>
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (c1.2 i m hM)
      cases hM' : M' i with
      | none => simp [hM, hM', hn] at ei
      | some m' =>
        simp only [hM, hM', Option.bind_some, hn] at ei
        have g1 := nm_H hi hn
        have g2 := nm_H hi ei.symm
        rw [sized_get] at g1 g2
        have e1 := hnum _ _ _ _ _ _ _ _ _ g1 g2
        rw [e1, g2] at g1
        simp only [Option.some.injEq, Meaning.nonce.injEq, true_and] at g1
        rw [Prod.ext e1 g1.symm]

/-- The kind of meaning that an input can have, and the kind of a meaning. -/
def kindIn : In p π → ℕ
  | .hash (.parcel _) => 0 | .hash (.list ..) => 1 | .hash (.first ..) => 2 | .hash (.next ..) => 3 | .hash (.name ..) => 4
  | .hash (.body _) => 5 | _ => 6
def kindOut : Meaning p π → ℕ
  | .wire _ => 0 | .batch _ => 1 | .script _ V => if V.rest = [] then 2 else 3 | .label _ => 4 | .body _ => 5 | .nonce .. => 6

theorem MeaningShape.kind {c : Core p π} {γ} {x : In p π} {m} (h : c.MeaningShape γ x m) : kindIn x = kindOut m := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | _ <;> simp only [MeaningShape] at h
  case parcel => subst h; rfl
  case list => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  case first => obtain ⟨_, _, _, rfl⟩ := h; rfl
  case next => obtain ⟨_, _, rfl⟩ := h; simp [kindIn, kindOut, Script.push]
  case name => obtain ⟨_, _, _, _, _, rfl⟩ := h; rfl
  case body => subst h; rfl
  case nonce => obtain ⟨_, rfl⟩ := h; rfl

theorem shape_nonce {c : Core p π} {γ} {x : In p π} {n i job ek} (h : c.MeaningShape γ x (.nonce n i job ek)) :
    x = .nonce n i job ek ∧ ∀ y ∈ c.means, ∀ i job ek, y.2 ≠ .nonce n i job ek := by
  have k := h.kind
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | _ <;> simp only [MeaningShape] at h
  case nonce => obtain ⟨hc, e⟩ := h; cases e; exact ⟨rfl, hc⟩
  all_goals simp [kindIn, kindOut] at k

end Core

namespace Core
section MInj
variable [Inhabited π.kem.CT] {c : Core p π} {S : Finset Digest}
  (hinj : ∀ d d' m, c.get d = some m → c.get d' = some m → d = d')
  (hnum : ∀ d d' n i j e i' j' e', c.get d = some (.nonce n i j e) → c.get d' = some (.nonce n i' j' e') → d = d')
  (hE : c.EntryOK S) (hs : c.entries.length < 2 ^ 300)
include hinj hnum hE hs

/-- Two inputs with one meaning are one input, unless they were read at different counts and list a corrupt member. -/
theorem meaning_inj {x x' : In p π} {k k' : ℕ} {γ γ' : Party p → Ext Fq} {m : Meaning p π}
    (hx : ∀ n i job ek, x ≠ .nonce n i job ek)
    (h : (c.sized k).meaning γ x = some m) (h' : (c.sized k').meaning γ' x' = some m) : x = x' ∨ k = k' := by
  have s := meaning_shape h
  have s' := meaning_shape h'
  have kind := s.kind.trans s'.kind.symm
  clear h h'
  obtain ⟨y, rfl⟩ : ∃ y, x = .hash y := by
    cases x <;> first | exact ⟨_, rfl⟩ | exact s.elim | exact absurd rfl (hx _ _ _ _)
  obtain ⟨y', rfl⟩ : ∃ y', x' = .hash y' := by
    cases x' <;> first | exact ⟨_, rfl⟩ | exact s'.elim | (cases y <;> simp [kindIn] at kind)
  cases y <;> cases y' <;> simp only [kindIn, Nat.reduceEqDiff, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero] at kind <;>
    simp only [MeaningShape, sized_job, sized_batch, sized_script, sized_within, sized_wires] at s s'
  case parcel.parcel => subst s; cases s'; exact .inl rfl
  case body.body => subst s; cases s'; exact .inl rfl
  case list.list =>
    obtain ⟨j, mem, hj, hm, rfl⟩ := s
    obtain ⟨j', mem', hj', hm', e⟩ := s'
    cases e
    obtain rfl := job_inj hinj hj hj'
    exact (members_inj hnum hm hm').imp_left fun ⟨a, b⟩ => by rw [a, b]
  case first.first sid D hh sid' D' hh' =>
    obtain ⟨b, hb, hw, rfl⟩ := s
    obtain ⟨b', hb', hw', e⟩ := s'
    simp only [Meaning.script.injEq, Script.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, eH⟩ := e
    obtain rfl := batch_inj hinj hb hb'
    refine .inl (congrArg (fun h => In.hash (.first sid D h)) (funext fun i => ?_))
    have ei := congrFun eH i
    rcases hk : hh i with _ | a <;> rcases hk' : hh' i with _ | a'
    · rfl
    · obtain ⟨w', ew'⟩ := Option.isSome_iff_exists.1 (hw' i a' hk')
      simp [hk, hk', ew'] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (hw i a hk)
      simp [hk, hk', ew] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (hw i a hk)
      obtain ⟨w', ew'⟩ := Option.isSome_iff_exists.1 (hw' i a' hk')
      simp only [hk, hk', ew, ew', Option.bind_some, Option.map_some, Option.some.injEq, Links.Head.mk.injEq] at ei
      obtain ⟨rfl, es, -⟩ := ei
      have ed := wires_inj hinj hE hs ew ew'
      cases a; cases a'; cases ed; cases es; rfl
  case next.next =>
    obtain ⟨⟨_, _, _, _⟩, hy, rfl⟩ := s
    obtain ⟨⟨_, _, _, _⟩, hy', e⟩ := s'
    simp only [Script.push, Meaning.script.injEq, Script.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, er⟩ := e
    obtain ⟨rfl, ee⟩ := List.append_inj' er rfl
    cases ee
    exact .inl (by rw [script_inj hinj hy hy'])
  case name.name =>
    obtain ⟨⟨_, _⟩, W, hb, rfl, hW, rfl⟩ := s
    obtain ⟨⟨_, _⟩, W', hb', rfl, hW', e⟩ := s'
    cases e
    exact .inl (by rw [batch_inj hinj hb hb', within_inj hinj hW hW'])

end MInj
end Core

namespace Core

theorem get_add_some (c : Core p π) {e : Digest} {m : Meaning p π} (h : c.get e = some m) (sn : List (In p π))
    (l : List (Digest × Meaning p π)) : ({ c with seen := sn, means := c.means ++ l } : Core p π).get e = some m := by
  unfold get at h ⊢
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.find?_append, hy]; rfl

variable [Inhabited π.kem.CT]

theorem before_quiet {c : Core p π} {x : In p π} (h : x.loud = false) : c.before x = c := by
  cases x <;> simp [In.loud] at h <;> rfl

theorem after_none {c : Core p π} {x : In p π} {γ} {v : x.Out} (h : x.digest v = none) : c.after x γ v = c.before x := by
  unfold after; rw [h]
theorem after_old {c : Core p π} {x : In p π} {γ} {v : x.Out} {d : Digest} (h : x.digest v = some d) (hx : x ∈ c.seen) :
    c.after x γ v = c.before x := by
  unfold after; rw [h]; simp only [before_seen, hx, ↓reduceIte]
theorem after_new {c : Core p π} {x : In p π} {γ} {v : x.Out} {d : Digest} (h : x.digest v = some d) (hx : x ∉ c.seen) :
    c.after x γ v = { (c.before x) with
      seen := x :: (c.before x).seen
      means := (c.before x).means ++ (((c.before x).meaning γ x).map (d, ·)).toList } := by
  unfold after; rw [h]; simp only [before_seen, hx, ↓reduceIte]

theorem after_entries (c : Core p π) (x : In p π) (γ) (v : x.Out) : (c.after x γ v).entries = (c.before x).entries := by
  rcases hd : x.digest v with _ | d
  · rw [after_none hd]
  · by_cases hx : x ∈ c.seen
    · rw [after_old hd hx]
    · rw [after_new hd hx]

theorem after_get (c : Core p π) (x : In p π) (γ) (v : x.Out) {d : Digest} {m : Meaning p π} (h : c.get d = some m) :
    (c.after x γ v).get d = some m := by
  rcases hd : x.digest v with _ | e
  · rw [after_none hd, before_get]; exact h
  · by_cases hx : x ∈ c.seen
    · rw [after_old hd hx, before_get]; exact h
    · rw [after_new hd hx]; exact get_add_some _ (by rw [before_get]; exact h) _ _

theorem after_wires (c : Core p π) (x : In p π) (γ) (v : x.Out) {sid : Digest} {i : Party p} {d : Digests p} {w}
    (hi : i ∈ p.C) (h : c.wires sid i d = some w) : (c.after x γ v).wires sid i d = some w := by
  have := (grows_before c x).wires h
  rw [wires_C hi] at this ⊢
  rw [after_entries]; exact this

end Core

theorem Ghost.step_none {G : Ghost p π} {c : Core p π} {x : In p π} {v : x.Out} [Inhabited π.kem.CT] (h : x.digest v = none) :
    G.step c x v = ⟨if x.loud then G.named ∪ x.names else G.named, G.log, G.bad ∨ 2 ^ 300 ≤ (c.before x).entries.length⟩ := by
  unfold Ghost.step; rw [h]
theorem Ghost.step_old {G : Ghost p π} {c : Core p π} {x : In p π} {v : x.Out} [Inhabited π.kem.CT] {d : Digest}
    (h : x.digest v = some d) (hx : x ∈ c.seen) :
    G.step c x v = ⟨if x.loud then G.named ∪ x.names else G.named, G.log, G.bad ∨ 2 ^ 300 ≤ (c.before x).entries.length⟩ := by
  unfold Ghost.step; rw [h]; simp only [hx, ↓reduceIte]
theorem Ghost.step_new {G : Ghost p π} {c : Core p π} {x : In p π} {v : x.Out} [Inhabited π.kem.CT] {d : Digest}
    (h : x.digest v = some d) (hx : x ∉ c.seen) :
    G.step c x v = ⟨insert d (if x.loud then G.named ∪ x.names else G.named), (x, d, c.seen.length) :: G.log,
      G.bad ∨ 2 ^ 300 ≤ (c.before x).entries.length ∨ d ∈ (if x.loud then G.named ∪ x.names else G.named)⟩ := by
  unfold Ghost.step; rw [h]; simp only [hx, ↓reduceIte]

theorem Ghost.step_mono {G : Ghost p π} {c : Core p π} {x : In p π} {v : x.Out} [Inhabited π.kem.CT] :
    G.named ⊆ (G.step c x v).named ∧ (∀ y ∈ G.log, y ∈ (G.step c x v).log) ∧ (G.bad → (G.step c x v).bad) := by
  have hS : G.named ⊆ (if x.loud then G.named ∪ x.names else G.named) := by split_ifs <;> simp
  rcases hd : x.digest v with _ | d
  · rw [Ghost.step_none hd]; exact ⟨hS, fun y hy => hy, Or.inl⟩
  · by_cases hx : x ∈ c.seen
    · rw [Ghost.step_old hd hx]; exact ⟨hS, fun y hy => hy, Or.inl⟩
    · rw [Ghost.step_new hd hx]; exact ⟨hS.trans (subset_insert _ _), fun y hy => List.mem_cons_of_mem _ hy, Or.inl⟩

theorem Ghost.step_bad {G : Ghost p π} {c : Core p π} {x : In p π} {v : x.Out} [Inhabited π.kem.CT] (h : ¬ (G.step c x v).bad) :
    ¬ G.bad ∧ (c.before x).entries.length < 2 ^ 300 := by
  rcases hd : x.digest v with _ | d
  · rw [Ghost.step_none hd] at h; simp only [not_or, not_le] at h; exact h
  · by_cases hx : x ∈ c.seen
    · rw [Ghost.step_old hd hx] at h; simp only [not_or, not_le] at h; exact h
    · rw [Ghost.step_new hd hx] at h; simp only [not_or, not_le] at h; exact ⟨h.1, h.2.1⟩


namespace Core
variable [Inhabited π.kem.CT]

theorem wf_bad {c : Core p π} {S : Finset Digest} {L : List (In p π × Digest × ℕ)} {b b' : Prop} (h : Wf c ⟨S, L, b⟩) :
    Wf c ⟨S, L, b'⟩ :=
  ⟨h.seen, h.one, h.lt, h.apart, h.spec, h.source, h.inj, h.number, h.sighted, h.entry, h.short⟩

/-- Before a call the record stays well formed, with the names that the call reads. -/
theorem wf_before {c : Core p π} {G : Ghost p π} (hw : Wf c G) (x : In p π) (hs : (c.before x).entries.length < 2 ^ 300) :
    Wf (c.before x) ⟨if x.loud then G.named ∪ x.names else G.named, G.log, G.bad⟩ := by
  have g := grows_before c x
  have hS : G.named ⊆ (if x.loud then G.named ∪ x.names else G.named) := by split_ifs <;> simp
  refine ⟨?_, hw.one, ?_, hw.apart, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  · rw [before_seen]; exact hw.seen
  · intro y d k h
    obtain ⟨a, b, e⟩ := hw.lt y d k h
    exact ⟨by rw [before_seen]; exact a, hS b, e.trans hS⟩
  · intro y d k h
    rcases hw.spec y d k h with ⟨γ, e⟩ | ⟨n, i, job, ek, rfl, e⟩
    · left; refine ⟨γ, ?_⟩
      rw [before_get, e]
      refine meaning_congr γ (fun e _ => by rw [sized_get, sized_get, before_get]) (by rw [sized_length, sized_length]) ?_ ?_
      · intro sid D hh hy i hi a ha
        subst hy
        obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (hw.sighted sid D hh d k h i hi a ha)
        rw [sized_wires, sized_wires, hw', g.wires hw']
      · intro _ _ _ _ _; rw [sized_means, sized_means, before_means]
    · right; exact ⟨n, i, job, ek, rfl, by rw [before_get]; exact e⟩
  · intro y hy
    rw [before_means] at hy
    obtain ⟨a, b⟩ := hw.source y hy
    exact ⟨by rw [before_get]; exact a, b⟩
  · intro d d' m h h'
    rw [before_get] at h h'
    exact hw.inj d d' m h h'
  · intro d d' n i j e i' j' e' h h'
    rw [before_get] at h h'
    exact hw.number d d' n i j e i' j' e' h h'
  · intro sid D hh d k h i hi a ha
    exact g.isSome (hw.sighted sid D hh d k h i hi a ha)
  · have hE : c.EntryOK G.named := hw.entry
    show (c.before x).EntryOK (if x.loud then G.named ∪ x.names else G.named)
    by_cases hl : x.loud = true
    · refine entryOK_before (hE.mono hS) x ?_
      rw [if_pos hl]; exact subset_union_right
    · rw [before_quiet (by simpa using hl)]; exact hE.mono hS

/-- A new input with a new digest keeps the record well formed. -/
theorem wf_add {c c' : Core p π} {G : Ghost p π} (hw : Wf c G) {x : In p π} {d : Digest} (γ : Party p → Ext Fq) (bad : Prop)
    (k₀ : ℕ) (hk₀ : c.seen.length = k₀) (hd : d ∉ G.named) (hx : x ∉ c.seen) (hn : x.names ⊆ G.named)
    (hsight : ∀ sid D hh, x = .hash (.first sid D hh) → ∀ i ∈ p.C, ∀ a ∈ hh i, (c.wires sid i a.digests).isSome)
    (hc : c' = { c with seen := x :: c.seen, means := c.means ++ ((c.meaning γ x).map (d, ·)).toList }) :
    Wf c' ⟨insert d G.named, (x, d, k₀) :: G.log, bad⟩ := by
  subst hk₀
  have named_of_mean : ∀ y ∈ c.means, y.1 ∈ G.named := fun y hy => by
    obtain ⟨_, x', k', h⟩ := hw.source y hy
    exact (hw.lt x' y.1 k' h).2.1
  have g0 : c.get d = none := get_none.2 fun y hy e => hd (e ▸ named_of_mean y hy)
  have gne : ∀ e, e ≠ d → c'.get e = c.get e := fun e he => by rw [hc]; exact get_add_ne c _ he _
  have gnm : ∀ e ∈ G.named, c'.get e = c.get e := fun e he => gne e fun h => hd (h ▸ he)
  have gd : c'.get d = c.meaning γ x := by rw [hc]; exact get_add_eq c _ g0 _
  have hseen : c'.seen = x :: c.seen := by rw [hc]
  have hmeans : c'.means = c.means ++ ((c.meaning γ x).map (d, ·)).toList := by rw [hc]
  have hent : c'.entries = c.entries := by rw [hc]
  have wC : ∀ sid i dd, i ∈ p.C → c'.wires sid i dd = c.wires sid i dd := fun sid i dd hi => by
    rw [wires_C hi, wires_C hi, hent]
  have mold : ∀ x' k γ', x'.names ⊆ G.named → (∀ n i job ek, x' ≠ .nonce n i job ek) →
      (c.sized k).meaning γ' x' = (c'.sized k).meaning γ' x' := by
    intro x' k γ' hn' hx'
    refine meaning_congr γ' (fun e he => by rw [sized_get, sized_get, gnm e (hn' he)]) (by rw [sized_length, sized_length]) ?_ ?_
    · intro sid D hh _ i hi a _; rw [sized_wires, sized_wires, wC _ _ _ hi]
    · intro n i job ek h; exact absurd h (hx' n i job ek)
  have csz : ∀ γ' y, c.meaning γ' y = (c.sized c.seen.length).meaning γ' y := fun γ' y =>
    meaning_congr γ' (fun e _ => (sized_get c _ e).symm) (sized_length c _).symm (fun _ _ _ _ _ _ _ _ => (sized_wires ..).symm)
      fun _ _ _ _ _ => (sized_means c _).symm
  have fresh : ∀ e m, e ≠ d → c.get e = some m → c.meaning γ x = some m → False := by
    intro e m he hg hm
    by_cases hxn : ∃ n i job ek, x = .nonce n i job ek
    · obtain ⟨n, i, job, ek, rfl⟩ := hxn
      obtain ⟨hcnd, rfl⟩ := meaning_shape hm
      exact hcnd _ (get_some_mem hg) i job ek rfl
    · simp only [not_exists] at hxn
      obtain ⟨_, x', k', hl⟩ := hw.source _ (get_some_mem hg)
      have hk' := (hw.lt x' e k' hl).1
      rcases hw.spec x' e k' hl with ⟨γ', hs⟩ | ⟨n, i, job, ek, rfl, hs⟩
      · have h1 : (c.sized c.seen.length).meaning γ x = some m := by rw [← csz]; exact hm
        have h2 : (c.sized k').meaning γ' x' = some m := by rw [← hs]; exact hg
        rcases meaning_inj hw.inj hw.number hw.entry hw.short hxn h1 h2 with rfl | hkk
        · exact hx ((hw.seen _).2 ⟨e, k', hl⟩)
        · omega
      · have := hs m hg
        subst this
        exact hxn _ _ _ _ (shape_nonce (meaning_shape hm)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- seen
    intro y
    rw [hseen]; simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (rfl | hy)
      · exact ⟨d, c.seen.length, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨d', k', h⟩ := (hw.seen y).1 hy; exact ⟨d', k', Or.inr h⟩
    · rintro ⟨d', k', ⟨rfl, -, -⟩ | h⟩
      · exact Or.inl rfl
      · exact Or.inr ((hw.seen y).2 ⟨d', k', h⟩)
  · -- one
    intro y d1 k1 d2 k2 h1 h2
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2x, h2d, h2k⟩ | h2
    · exact ⟨h2d.symm, h2k.symm⟩
    · exact absurd ((hw.seen _).2 ⟨_, _, h2⟩) hx
    · subst h2x; exact absurd ((hw.seen _).2 ⟨_, _, h1⟩) hx
    · exact hw.one y d1 k1 d2 k2 h1 h2
  · -- lt
    intro y d1 k1 h
    rw [hseen]
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨by simp, mem_insert_self _ _, hn.trans (subset_insert _ _)⟩
    · obtain ⟨a, b, e⟩ := hw.lt y d1 k1 h
      exact ⟨by simp; omega, mem_insert_of_mem b, e.trans (subset_insert _ _)⟩
  · -- apart
    intro y1 d1 k1 y2 k2 h1 h2
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | h1 <;> rcases h2 with ⟨h2x, h2d, -⟩ | h2
    · exact h2x.symm
    · exact absurd (hw.lt _ _ _ h2).2.1 hd
    · subst h2d; exact absurd (hw.lt _ _ _ h1).2.1 hd
    · exact hw.apart y1 d1 k1 y2 k2 h1 h2
  · -- spec
    intro y d1 k1 h
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · by_cases hxn : ∃ n i job ek, y = .nonce n i job ek
      · obtain ⟨n, i, job, ek, rfl⟩ := hxn
        right; refine ⟨n, i, job, ek, rfl, fun m hm => ?_⟩
        rw [gd] at hm
        exact (meaning_shape hm).2
      · simp only [not_exists] at hxn
        left; refine ⟨γ, ?_⟩
        rw [gd, csz γ y]
        exact mold y _ γ hn hxn
    · have hd1 := (hw.lt _ _ _ h).2.1
      rcases hw.spec y d1 k1 h with ⟨γ', e⟩ | ⟨n, i, job, ek, rfl, e⟩
      · by_cases hxn : ∃ n i job ek, y = .nonce n i job ek
        · obtain ⟨n, i, job, ek, rfl⟩ := hxn
          right; refine ⟨n, i, job, ek, rfl, fun m hm => ?_⟩
          rw [gnm d1 hd1, e] at hm
          exact (meaning_shape hm).2
        · simp only [not_exists] at hxn
          left; refine ⟨γ', ?_⟩
          rw [gnm d1 hd1, e]
          exact mold y k1 γ' (hw.lt _ _ _ h).2.2 hxn
      · right; refine ⟨n, i, job, ek, rfl, fun m hm => ?_⟩
        rw [gnm d1 hd1] at hm
        exact e m hm
  · -- source
    intro y hy
    rw [hmeans] at hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨a, x', k', h⟩ := hw.source y hy
      exact ⟨by rw [gnm _ (named_of_mean y hy)]; exact a, x', k', List.mem_cons_of_mem _ h⟩
    · cases hm : c.meaning γ x with
      | none => simp [hm] at hy
      | some m =>
        simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hy
        subst hy
        exact ⟨by show c'.get d = some m; rw [gd, hm], x, c.seen.length, List.mem_cons_self⟩
  · -- inj
    intro e1 e2 m h1 h2
    by_cases d1 : e1 = d <;> by_cases d2 : e2 = d
    · rw [d1, d2]
    · subst d1; rw [gd] at h1; rw [gne e2 d2] at h2; exact (fresh e2 m d2 h2 h1).elim
    · subst d2; rw [gd] at h2; rw [gne e1 d1] at h1; exact (fresh e1 m d1 h1 h2).elim
    · rw [gne e1 d1] at h1; rw [gne e2 d2] at h2; exact hw.inj e1 e2 m h1 h2
  · -- number
    intro e1 e2 n i j ee i' j' ee' h1 h2
    by_cases d1 : e1 = d <;> by_cases d2 : e2 = d
    · rw [d1, d2]
    · subst d1; rw [gd] at h1; rw [gne e2 d2] at h2
      exact ((shape_nonce (meaning_shape h1)).2 _ (get_some_mem h2) i' j' ee' rfl).elim
    · subst d2; rw [gd] at h2; rw [gne e1 d1] at h1
      exact ((shape_nonce (meaning_shape h2)).2 _ (get_some_mem h1) i j ee rfl).elim
    · rw [gne e1 d1] at h1; rw [gne e2 d2] at h2; exact hw.number e1 e2 n i j ee i' j' ee' h1 h2
  · -- sighted
    intro sid D hh d1 k1 h i hi a ha
    rw [wC _ _ _ hi]
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨hxe, -, -⟩ | h
    · exact hsight sid D hh hxe.symm i hi a ha
    · exact hw.sighted sid D hh d1 k1 h i hi a ha
  · -- entry
    intro k sid i dd w hk
    rw [hent] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hw.entry k sid i dd w hk
    refine ⟨h1, h2.trans (subset_insert _ _), by rw [wC _ _ _ h1]; exact h3, ?_⟩
    rw [h4]; funext l
    split_ifs with hl1 hl2
    · rfl
    · rfl
    · cases hdl : dd l with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        exact (wire_congr (gnm a (h2 (mem_insert_of_mem (mem_somes.2 ⟨l, hdl⟩))))).symm
  · -- short
    rw [hent]; exact hw.short

/-- The routes of inputs that do not read the new digest stay. -/
theorem route_after {c : Core p π} {x : In p π} {γ} {v : x.Out} (y : In p π)
    (hy : ∀ d ∈ x.digest v, x ∉ c.seen → d ∉ y.names) : (c.before x).route y = (c.after x γ v).route y := by
  rcases hd : x.digest v with _ | d
  · rw [after_none hd]
  · by_cases hx : x ∈ c.seen
    · rw [after_old hd hx]
    · rw [after_new hd hx]
      refine route_congr (fun e he => ?_) (fun sid i dd _ hi => ?_)
      · have hne : e ≠ d := fun h => hy d hd hx (h ▸ he)
        exact (get_add_ne _ _ hne _).symm
      · rw [wires_C hi, wires_C hi]

/-- Sights before a call change no route whose corrupt header is known. -/
theorem route_before (c : Core p π) (x : In p π) (y : In p π)
    (hy : ∀ sid i d, y = .deal sid i d → i ∈ p.C → (c.wires sid i d).isSome) : c.route y = (c.before x).route y := by
  refine route_congr (fun d _ => (before_get c x d).symm) fun sid i d e hi => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hy sid i d e hi)
  rw [hw, (grows_before c x).wires hw]

end Core

theorem keeps : Keeps := by
  intro p π _ c G x γ v
  obtain ⟨m1, m2, m3⟩ := Ghost.step_mono (G := G) (c := c) (x := x) (v := v)
  refine ⟨⟨fun d m h => Core.after_get c x γ v h, fun sid i d hi w h => Core.after_wires c x γ v hi h, m1, m2, m3⟩, ?_,
    fun y hy => Core.route_before c x y hy⟩
  intro hw hb
  obtain ⟨hnb, hs⟩ := Ghost.step_bad hb
  have W0 := Core.wf_before hw x hs
  refine ⟨?_, W0, fun y hy => Core.route_after y hy⟩
  rcases hd : x.digest v with _ | d
  · rw [Core.after_none hd, Ghost.step_none hd]; exact Core.wf_bad W0
  · by_cases hx : x ∈ c.seen
    · rw [Core.after_old hd hx, Ghost.step_old hd hx]; exact Core.wf_bad W0
    · have hb' := hb
      rw [Ghost.step_new hd hx] at hb'
      simp only [not_or] at hb'
      have hl : x.loud = true := by cases x <;> simp [In.digest] at hd <;> rfl
      rw [Core.after_new hd hx, Ghost.step_new hd hx]
      refine Core.wf_add W0 γ _ _ (by rw [Core.before_seen]) hb'.2.2 (by rw [Core.before_seen]; exact hx) ?_ ?_ rfl
      · simp only [hl, ↓reduceIte]; exact subset_union_right
      · intro sid D hh e i hi a ha
        subst e
        exact Core.before_first c i hi a ha

end Gyre.Links.Hashed
