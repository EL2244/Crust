import Sylvanite.Proof.Math.Quantum.Q1
import Sylvanite.Proof.Math.Protocol.Client.GameBad
import Sylvanite.Proof.Math.Protocol.Client.KeySound
import Sylvanite.Spec.Seeded
import Sylvanite.Spec.Bridge
/-! Views with a collision among key digests or a zero point, and how fast they arise. -/
open ENNReal Matrix
namespace Sylvanite.Quantum.Claim
open Suite Seeding Bridge Privacy Function
variable {S : Suite} {Z : Seeding S} {Bq A : Type}

abbrev KQ (Z : Seeding S) (Bq : Type) := Bq ⊕ Z.Q
abbrev KR (Z : Seeding S) (Bq A : Type) : KQ Z Bq → Type := SumR (RB Bq A) Z.R

abbrev k1 (pk : PubKey S.H) : KQ Z Bq := .inr (.inr (.kid1 pk))
abbrev k2 (π : S.pk.Proof) : KQ Z Bq := .inr (.inr (.kid2 π))
abbrev k0 (d e : Z.Sd) : KQ Z Bq := .inr (.inr (.kid0 d e))
abbrev q1 (κ : S.H.Kid) (t : S.H.Tag) (x : S.H.Input) : KQ Z Bq := .inr (.inl (.inl (.h1 κ t x)))
abbrev qt (κ : S.H.Kid) (t : S.H.Tag) : KQ Z Bq := .inr (.inl (.inl (.ht κ t)))

/-- The kinds of entry that matter. -/
inductive Ent (Z : Seeding S)
  | B (pk : PubKey S.H) (d : Z.Sd)
  | P (π : S.pk.Proof) (d : Z.Sd)
  | K (d e : Z.Sd) (κ : S.H.Kid)
  | T (κ : S.H.Kid) (t : S.H.Tag) (r : S.H.RT)
  | X (κ : S.H.Kid) (t : S.H.Tag) (x : S.H.Input) (r : S.H.R1)
  | O

def ent : ∀ q : KQ Z Bq, KR Z Bq A q → Ent Z
  | .inr (.inr (.kid1 pk)), d => .B pk d
  | .inr (.inr (.kid2 π)), d => .P π d
  | .inr (.inr (.kid0 d e)), κ => .K d e κ
  | .inr (.inl (.inl (.ht κ t))), r => .T κ t r
  | .inr (.inl (.inl (.h1 κ t x))), r => .X κ t x r
  | _, _ => .O

/-- The inputs of those entries. -/
def rel : KQ Z Bq → Prop
  | .inr (.inr (.kid1 _)) | .inr (.inr (.kid2 _)) | .inr (.inr (.kid0 ..))
  | .inr (.inl (.inl (.ht ..))) | .inr (.inl (.inl (.h1 ..))) => True
  | _ => False

def has (p : Part (KR Z Bq A)) (e : Ent Z) : Prop := ∃ q r, p q = some r ∧ ent q r = e

/-- Two inputs of one key digest collide. -/
def Coll (h : Ent Z → Prop) : Prop :=
  (∃ pk pk' d, h (.B pk d) ∧ h (.B pk' d) ∧ pk ≠ pk') ∨
  (∃ π π' d, h (.P π d) ∧ h (.P π' d) ∧ π ≠ π') ∨
  (∃ d e d' e' κ, h (.K d e κ) ∧ h (.K d' e' κ) ∧ (d, e) ≠ (d', e'))

/-- A point is zero or cancels the key that its id names. -/
def Zero (kf : PubKey S.H → S.P.Blk → S.P.F) (h : Ent Z → Prop) : Prop :=
  (∃ κ t x r, h (.X κ t x r) ∧ S.H.toX r = 0) ∨
  (∃ pk d e κ t x r, h (.B pk d) ∧ h (.K d e κ) ∧ h (.X κ t x r) ∧
    Fin.tail (kf pk) = 0 ∧ kf pk 0 + S.H.toX r = 0) ∨
  (∃ pk d e κ t x r rt v, h (.B pk d) ∧ h (.K d e κ) ∧ h (.T κ t rt) ∧ S.H.toH rt = some v ∧
    h (.X κ t x r) ∧ S.P.tagKey (kf pk) v + S.H.toX r = 0)

def Bad (kf : PubKey S.H → S.P.Blk → S.P.F) (h : Ent Z → Prop) : Prop := Coll h ∨ Zero kf h

def Good (kf : PubKey S.H → S.P.Blk → S.P.F) (p : Part (KR Z Bq A)) : Prop := ¬ Bad kf (has p)

variable {kf : PubKey S.H → S.P.Blk → S.P.F} {h h' : Ent Z → Prop}

theorem Bad.mono (e : ∀ x, x ≠ .O → h x → h' x) : Bad kf h → Bad kf h' := by
  rintro ((⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g, i, j⟩) |
    ⟨a, b, c, d, f, g⟩ | ⟨a, b, c, d, f, g, i, j, k, l, m⟩ | ⟨a, b, c, d, f, g, i, j, k, l, m, n, o, r, s⟩)
  · exact .inl (.inl ⟨a, b, c, e _ nofun d, e _ nofun f, g⟩)
  · exact .inl (.inr (.inl ⟨a, b, c, e _ nofun d, e _ nofun f, g⟩))
  · exact .inl (.inr (.inr ⟨a, b, c, d, f, e _ nofun g, e _ nofun i, j⟩))
  · exact .inr (.inl ⟨a, b, c, d, e _ nofun f, g⟩)
  · exact .inr (.inr (.inl ⟨a, b, c, d, f, g, i, e _ nofun j, e _ nofun k, e _ nofun l, m⟩))
  · exact .inr (.inr (.inr ⟨a, b, c, d, f, g, i, j, k, e _ nofun l, e _ nofun m, e _ nofun n, o,
      e _ nofun r, s⟩))

theorem rel_of_ent {q : KQ Z Bq} {r : KR Z Bq A q} (e : ent q r ≠ .O) : rel q := by
  rcases q with b | ((q | q) | q)
  · exact absurd rfl e
  · cases q <;> trivial
  · exact absurd rfl e
  · cases q <;> trivial

/-- The digest of a `B` or a `P` entry, and the first digest of a `K` entry. -/
def sdOf : Ent Z → Option Z.Sd
  | .B _ d | .P _ d | .K d _ _ => some d
  | _ => none

/-- The key id of a `K` or an `X` entry. -/
def kidOf : Ent Z → Option S.H.Kid
  | .K _ _ κ | .X κ .. => some κ
  | _ => none

section steps
variable (hb : ¬ Bad kf h)
include hb

theorem step_B {pk d} (H : Bad kf fun e => e = .B pk d ∨ h e) : ∃ e, h e ∧ sdOf e = some d := by
  simp only [Bad, Coll, Zero, Ent.B.injEq, reduceCtorEq, false_or] at H hb
  push Not at hb
  obtain ⟨⟨b1, b2, b3⟩, b4, b5, b6⟩ := hb
  rcases H with (⟨a, b, c, i | i, j | j, k⟩ | ⟨a, b, c, i, j, k⟩ | ⟨a, b, c, d, f, i, j, k⟩) |
    ⟨a, b, c, d, i, j⟩ | ⟨a, b, c, d, f, g, i, j | j, k, l, m⟩ | ⟨a, b, c, d, f, g, i, n, o, j | j, k, l, m, r, s⟩
  · exact absurd (i.1.trans j.1.symm) k
  · exact ⟨_, j, by rw [← i.2]; rfl⟩
  · exact ⟨_, i, by rw [← j.2]; rfl⟩
  · exact absurd (b1 _ _ _ i j) k
  · exact absurd (b2 _ _ _ i j) k
  · exact absurd (b3 _ _ _ _ _ i j) k
  · exact absurd j (b4 _ _ _ _ i)
  · exact ⟨_, k, by rw [← j.2]; rfl⟩
  · exact absurd m.2 (b5 _ _ _ _ _ _ _ j k l m.1)
  · exact ⟨_, k, by rw [← j.2]; rfl⟩
  · exact absurd s (b6 _ _ _ _ _ _ _ _ _ j k l m r)

theorem step_P {π d} (H : Bad kf fun e => e = .P π d ∨ h e) : ∃ e, h e ∧ sdOf e = some d := by
  simp only [Bad, Coll, Zero, Ent.P.injEq, reduceCtorEq, false_or] at H hb
  rcases H with (H | ⟨a, b, c, i | i, j | j, k⟩ | H) | H
  · exact absurd (.inl (.inl H)) hb
  · exact absurd (i.1.trans j.1.symm) k
  · exact ⟨_, j, by rw [← i.2]; rfl⟩
  · exact ⟨_, i, by rw [← j.2]; rfl⟩
  · exact absurd (.inl (.inr (.inl ⟨a, b, c, i, j, k⟩))) hb
  · exact absurd (.inl (.inr (.inr H))) hb
  · exact absurd (.inr H) hb

theorem step_K {d e κ} (H : Bad kf fun x => x = .K d e κ ∨ h x) : ∃ x, h x ∧ kidOf x = some κ := by
  simp only [Bad, Coll, Zero, Ent.K.injEq, reduceCtorEq, false_or] at H hb
  rcases H with (H | H | ⟨a, b, c, d, f, i | i, j | j, k⟩) |
    H | ⟨a, b, c, d, f, g, i, j, k | k, l, m⟩ | ⟨a, b, c, d, f, g, i, n, o, j, k | k, l, m, r, s⟩
  · exact absurd (.inl (.inl H)) hb
  · exact absurd (.inl (.inr (.inl H))) hb
  · exact absurd (Prod.ext (i.1.trans j.1.symm) (i.2.1.trans j.2.1.symm)) k
  · exact ⟨_, j, by rw [← i.2.2]; rfl⟩
  · exact ⟨_, i, by rw [← j.2.2]; rfl⟩
  · exact absurd (.inl (.inr (.inr ⟨a, b, c, d, f, i, j, k⟩))) hb
  · exact absurd (.inr (.inl H)) hb
  · exact ⟨_, l, by rw [← k.2.2]; rfl⟩
  · exact absurd (.inr (.inr (.inl ⟨a, b, c, d, f, g, i, j, k, l, m⟩))) hb
  · exact ⟨_, r, by rw [← k.2.2]; rfl⟩
  · exact absurd (.inr (.inr (.inr ⟨a, b, c, d, f, g, i, n, o, j, k, l, m, r, s⟩))) hb

/-- An id names at most one key. -/
theorem named (κ) : ∃ k, ∀ pk d e, h (.B pk d) → h (.K d e κ) → kf pk = k := by
  by_cases H : ∃ pk d e, h (.B pk d) ∧ h (.K d e κ)
  · obtain ⟨pk, d, e, a, b⟩ := H
    refine ⟨kf pk, fun pk' d' e' a' b' => ?_⟩
    obtain ⟨rfl, -⟩ : d' = d ∧ e' = e := Prod.mk.inj (by_contra fun c =>
      hb (.inl (.inr (.inr ⟨_, _, _, _, _, b', b, c⟩))))
    rw [show pk' = pk from by_contra fun c => hb (.inl (.inl ⟨_, _, _, a', a, c⟩))]
  · exact ⟨0, fun pk d e a b => absurd ⟨pk, d, e, a, b⟩ H⟩

theorem step_X (κ t x) (uT : ∀ r r', h (.T κ t r) → h (.T κ t r') → r = r') :
    ∃ a b : S.P.F, ∀ r, (Bad kf fun e => e = .X κ t x r ∨ h e) →
      S.H.toX r = 0 ∨ S.H.toX r = a ∨ S.H.toX r = b := by
  obtain ⟨k, hk⟩ := named hb κ
  obtain ⟨b, hb'⟩ : ∃ b, ∀ r v, h (.T κ t r) → S.H.toH r = some v → b = -S.P.tagKey k v := by
    by_cases H : ∃ r v, h (.T κ t r) ∧ S.H.toH r = some v
    · obtain ⟨r, v, a, b⟩ := H
      refine ⟨-S.P.tagKey k v, fun r' v' a' b' => ?_⟩
      obtain rfl := uT _ _ a a'
      rw [Option.some.inj (b.symm.trans b')]
    · exact ⟨0, fun r v a b => absurd ⟨r, v, a, b⟩ H⟩
  refine ⟨-k 0, b, fun r H => ?_⟩
  simp only [Bad, Coll, Zero, Ent.X.injEq, reduceCtorEq, false_or] at H hb
  rcases H with H | ⟨a, b, c, d, i | i, j⟩ | ⟨a, b, c, d, f, g, i, j, k, l | l, m⟩ |
    ⟨a, b, c, d, f, g, i, n, o, j, k, l, m, r | r, s⟩
  · exact absurd (.inl H) hb
  · exact .inl (i.2.2.2 ▸ j)
  · exact absurd (.inr (.inl ⟨a, b, c, d, i, j⟩)) hb
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l
    exact .inr (.inl (by rw [← hk _ _ _ j k]; exact eq_neg_of_add_eq_zero_right m.2))
  · exact absurd (.inr (.inr (.inl ⟨a, b, c, d, f, g, i, j, k, l, m⟩))) hb
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := r
    exact .inr (.inr (by rw [hb' _ _ l m, ← hk _ _ _ j k]; exact eq_neg_of_add_eq_zero_right s))
  · exact absurd (.inr (.inr (.inr ⟨a, b, c, d, f, g, i, n, o, j, k, l, m, r, s⟩))) hb

def Hits (k : S.P.Blk → S.P.F) (r : S.H.RT) : Ent Z → Prop
  | .X _ _ _ x => ∃ v, S.H.toH r = some v ∧ v ⬝ᵥ Fin.tail k = -(k 0 + S.H.toX x)
  | _ => False

theorem step_T (κ t) : ∃ k : S.P.Blk → S.P.F, ∀ r, (Bad kf fun e => e = .T κ t r ∨ h e) →
    Fin.tail k ≠ 0 ∧ ∃ x, h x ∧ Hits k r x := by
  obtain ⟨k, hk⟩ := named hb κ
  refine ⟨k, fun r H => ?_⟩
  simp only [Bad, Coll, Zero, Ent.T.injEq, reduceCtorEq, false_or] at H hb
  rcases H with H | H | H | ⟨a, b, c, d, f, g, i, n, o, j, k', l | l, m, r, s⟩
  · exact absurd (.inl H) hb
  · exact absurd (.inr (.inl H)) hb
  · exact absurd (.inr (.inr (.inl H))) hb
  · obtain ⟨rfl, rfl, rfl⟩ := l
    obtain rfl := hk _ _ _ j k'
    rw [Suite.Bad.tagKey_eq] at s
    refine ⟨fun h0 => hb (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, j, k', r, h0, ?_⟩))), _, r, o, m, ?_⟩
    · simpa [h0] using s
    · linear_combination s
  · exact absurd (.inr (.inr (.inr ⟨a, b, c, d, f, g, i, n, o, j, k', l, m, r, s⟩))) hb
end steps

variable [DecidableEq (KQ Z Bq)]

theorem has_update {p : Part (KR Z Bq A)} {c} (hc : p c = none) (u) (e) :
    has (update p c (some u)) e ↔ e = ent c u ∨ has p e := by
  constructor
  · rintro ⟨q, r, a, b⟩
    by_cases h : q = c
    · subst h; rw [update_self] at a; cases a; exact .inl b.symm
    · rw [update_of_ne h] at a; exact .inr ⟨q, r, a, b⟩
  · rintro (rfl | ⟨q, r, a, b⟩)
    · exact ⟨c, u, update_self .., rfl⟩
    · exact ⟨q, r, by rwa [update_of_ne (by rintro rfl; simp [hc] at a)], b⟩

theorem dep : Dep (Good (Bq := Bq) (A := A) kf) (rel (Z := Z)) := fun c hc p o => by
  have key : ∀ p p' : Part (KR Z Bq A), (∀ q, q ≠ c → p q = p' q) → Bad kf (has p) → Bad kf (has p') :=
    fun p p' e => Bad.mono fun x hx ⟨q, r, a, b⟩ =>
      ⟨q, r, e q (by rintro rfl; exact hc (rel_of_ent (b ▸ hx))) ▸ a, b⟩
  exact not_congr ⟨key _ _ fun q hq => update_of_ne hq .., key _ _ fun q hq => (update_of_ne hq ..).symm⟩

omit [DecidableEq (KQ Z Bq)] in
theorem pr_has {α} (μ : PMF α) {p : Part (KR Z Bq A)} {s} (hs : Small rel s p)
    (φ : Ent Z → α → Prop) (h0 : ∀ a, ¬ φ .O a) {ε} (hφ : ∀ e, Pr μ (φ e) ≤ ε) :
    Pr μ (fun a => ∃ e, has p e ∧ φ e a) ≤ s * ε := by
  obtain ⟨F, hF, hp⟩ := hs
  refine le_trans (Pr_mono _ (F := fun a => ∃ q ∈ F.toList, ∃ r, p q = some r ∧ φ (ent q r) a) ?_)
    ((pr_exists_mem_le _ _ _ ε fun q _ => ?_).trans (by rw [Finset.length_toList]; gcongr))
  · rintro a - ⟨_, ⟨q, r, e, rfl⟩, h⟩
    exact ⟨q, Finset.mem_toList.2 (hp q (rel_of_ent fun e' => h0 a (e' ▸ h)) (by simp [e])), r, e, h⟩
  · cases e : p q with
    | none => exact (pr_eq_zero (by simp)).le.trans zero_le
    | some r => exact le_trans (Pr_mono _ (by simp)) (hφ (ent q r))

theorem pr_some {α} [Fintype α] [Nonempty α] (o : Option α) :
    Pr (PMF.uniformOfFintype α) (fun a => o = some a) ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  cases o with
  | none => exact (pr_eq_zero (by simp)).le.trans zero_le
  | some b => exact le_trans (Pr_mono _ fun a _ e => (Option.some.inj e).symm) (pr_uniform_eq b)

variable [Fintype A] [Nonempty A]
instance (q : KQ Z Bq) : Fintype (KR Z Bq A q) := by cases q <;> infer_instance
instance (q : KQ Z Bq) : Nonempty (KR Z Bq A q) := by cases q <;> infer_instance

/-- One new entry makes a good view with at most `s` entries bad with at most this probability. -/
theorem cap {κ εx εT : ℝ≥0∞} (hs : S.H.Spread εx εT) (h1 : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ)
    (h2 : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ) (s : ℕ) (c : KQ Z Bq) :
    Cap (Good (A := A) kf) rel s c (s * κ + 3 * εx + s * εT) := by
  by_cases hc : rel c
  swap; · exact (dep.cap hc s).mono zero_le
  intro p hp hn
  by_cases hb : Bad kf (has p)
  · refine (pr_eq_zero fun u _ => not_not.2 (iff_of_false (not_not.2 ?_) (not_not.2 hb))).le.trans zero_le
    exact hb.mono fun x _ hx => (has_update hn u x).2 (.inr hx)
  refine le_trans (Pr_mono _ (F := fun u => Bad kf fun e => e = ent c u ∨ has p e) fun u _ H => ?_) ?_
  · by_contra n
    exact H (iff_of_true (fun b => n (b.mono fun x _ hx => (has_update hn u x).1 hx)) hb)
  have sd : Pr (PMF.uniformOfFintype Z.Sd) (fun d => ∃ e, has p e ∧ sdOf e = some d)
      ≤ s * κ + 3 * εx + s * εT :=
    ((pr_has _ hp (fun e d => sdOf e = some d) (by simp [sdOf]) fun e => (pr_some _).trans h1).trans
      le_self_add).trans le_self_add
  rcases c with b | ((q | q) | q)
  · exact hc.elim
  · cases q <;> try exact hc.elim
    case h1 k t x =>
      obtain ⟨a, b, H⟩ := step_X hb k t x (by
        rintro r r' ⟨q, u, a, b⟩ ⟨q', u', a', b'⟩
        have f : ∀ (q : KQ Z Bq) u r, p q = some u → ent q u = .T k t r → p (qt k t) = some r := by
          rintro (_ | ((q | q) | q)) u r a b
          · cases b
          · cases q <;> cases b; exact a
          · cases b
          · cases q <;> cases b
        exact Option.some.inj ((f _ _ _ a b).symm.trans (f _ _ _ a' b')))
      refine le_trans (Pr_mono _ fun r _ hr => H _ hr) ?_
      refine ((Pr_or ..).trans (add_le_add (hs.x 0) ((Pr_or ..).trans
        (add_le_add (hs.x a) (hs.x b))))).trans ?_
      exact le_add_right (le_add_left (by
        rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num]; simp [add_mul]))
    case ht k t =>
      obtain ⟨v, H⟩ := step_T hb k t
      by_cases hv : Fin.tail v = 0
      · exact (pr_eq_zero fun r _ hr => (H r hr).1 hv).le.trans zero_le
      refine le_trans (Pr_mono _ fun r _ hr => (H r hr).2) (le_add_left
        (pr_has _ hp (fun e r => Hits v r e) (fun _ h => h) fun e => ?_))
      cases e
      case X => exact hs.h _ _ hv
      all_goals exact (pr_eq_zero fun _ _ h => h).le.trans zero_le
  · exact hc.elim
  · cases q <;> try exact hc.elim
    case kid0 d e =>
      exact le_trans (Pr_mono _ fun r _ hr => step_K hb hr) (((pr_has _ hp
        (fun e d => kidOf e = some d) (by simp [kidOf]) fun e => (pr_some _).trans h2).trans
        le_self_add).trans le_self_add)
    case kid1 pk => exact le_trans (Pr_mono _ fun r _ hr => step_B hb hr) sd
    case kid2 π => exact le_trans (Pr_mono _ fun r _ hr => step_P hb hr) sd

end Sylvanite.Quantum.Claim
