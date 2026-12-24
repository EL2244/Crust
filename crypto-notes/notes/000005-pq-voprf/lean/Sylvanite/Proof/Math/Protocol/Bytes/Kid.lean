import Sylvanite.Spec.Math.Protocol.Bytes.Kid
import Sylvanite.Proof.Math.Protocol.Bytes.Mid
import Sylvanite.Proof.Math.Oracle.Eager
/-!
The two-level key id behaves as one random oracle on (key, proof), as long as the digests of every
key and proof that honest parties hash are also asked in the open.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

theorem lift_ro {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [DecidableEq Q']
    (D : ∀ q, PMF (R q)) (D' : ∀ q, PMF (R' q)) {q : Q} {q' : Q'} (f : R q → R' q')
    (hD : (D q).map f = D' q') {L : Log Q R} {L' : Log Q' R'} (h : (L.get q).map f = L'.get q') :
    Lift (fun o o' => f o.1 = o'.1 ∧ ((L.get q = some o.1 ∧ o.2 = L ∧ o'.2 = L') ∨
      (L.get q = none ∧ o.2 = ⟨q, o.1⟩ :: L ∧ o'.2 = ⟨q', o'.1⟩ :: L'))) 0
      (ro D q L) (ro D' q' L') := by
  cases e : L.get q with
  | some r =>
    rw [ro_of_some D e, ro_of_some D' (r := f r) (by rw [← h, e]; rfl)]
    exact Lift.pure ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | none =>
    rw [ro_of_none D e, ro_of_none D' (by rw [← h, e]; rfl), ← hD, PMF.map_comp]
    exact Lift.of_map _ _ _ fun c _ => ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩

namespace Seeding
open Suite
variable {S : Suite} (Z : Seeding S)

variable {Z}
variable (Z) in
/-- The simulator. -/
noncomputable def raise : ∀ q : Z.Q, Z.Tab → S.M (Z.R q × Z.Tab)
  | .inl q => raiseB q
  | .inr q => raiseX q

/-- Counts the three key-id hashes. -/
def wX : Z.XQ → ℕ
  | .kid0 .. => 1 | .kid1 _ => 1 | .kid2 _ => 1 | _ => 0
variable (Z) in
def wK : Z.Q → ℕ := Sum.elim (fun _ => 0) wX

def isKid : S.HQ → Prop | .kid .. => True | _ => False
def isKid0 : Z.XQ → Prop | .kid0 .. => True | _ => False

/-- A digest collision, or a pair of digests that was hashed before its preimages were known. -/
def Bad (X : Log Z.XQ Z.XR) : Prop :=
  (∃ a a' d, a ≠ a' ∧ X.get (.kid1 a) = some d ∧ X.get (.kid1 a') = some d) ∨
  (∃ a a' d, a ≠ a' ∧ X.get (.kid2 a) = some d ∧ X.get (.kid2 a') = some d) ∨
  ∃ d d' a, Pre X d d' a ∧ X.get (.kid0 d d') ≠ none

theorem Bad.mono {X X' : Log Z.XQ Z.XR} (h : X.Le X') : Bad X → Bad X' := by
  rintro (⟨a, a', d, n, h1, h2⟩ | ⟨a, a', d, n, h1, h2⟩ | ⟨d, d', a, ⟨h1, h2⟩, h3⟩)
  · exact .inl ⟨a, a', d, n, h _ _ h1, h _ _ h2⟩
  · exact .inr (.inl ⟨a, a', d, n, h _ _ h1, h _ _ h2⟩)
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h3
    exact .inr (.inr ⟨d, d', a, ⟨h _ _ h1, h _ _ h2⟩, by rw [h _ _ hk]; simp⟩)

theorem find_of_pre {X : Log Z.XQ Z.XR} (hb : ¬ Bad X) {d d' a} (h : Pre X d d' a) :
    find X d d' = some a := by
  have e : ∃ a, Pre X d d' a := ⟨a, h⟩
  rw [find, dif_pos e]
  have h' := e.choose_spec
  congr 1
  refine Prod.ext ?_ ?_ <;> by_contra n
  · exact hb (.inl ⟨_, _, d, n, h'.1, h.1⟩)
  · exact hb (.inr (.inl ⟨_, _, d', n, h'.2, h.2⟩))

theorem pre_of_find {X : Log Z.XQ Z.XR} {d d' a} (h : find X d d' = some a) : Pre X d d' a := by
  unfold find at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec

theorem not_pre {X : Log Z.XQ Z.XR} {d d'} (h : find X d d' = none) (a) : ¬ Pre X d d' a :=
  fun p => by rw [find, dif_pos ⟨a, p⟩] at h; cases h

/-- How the real tables correspond to the simulator's and the typed ones. -/
structure Rel (s : Z.Logs) (u : Z.Tab × S.Logs) : Prop where
  rest : s.1.2 = u.2.2
  h : ∀ q, ¬ isKid q → s.1.1.get q = u.2.1.get q
  junk : ∀ q, isKid q → s.1.1.get q = u.1.1.get q
  x : ∀ q, ¬ isKid0 q → s.2.get q = u.1.2.get q
  pre : ∀ d d' a, Pre u.1.2 d d' a → s.2.get (.kid0 d d') = u.2.1.get (.kid a.1 a.2)
  free : ∀ d d', (∀ a, ¬ Pre u.1.2 d d' a) → s.2.get (.kid0 d d') = u.1.2.get (.kid0 d d')
  reg : ∀ pk π, u.2.1.get (.kid pk π) ≠ none → ∃ d d', Pre u.1.2 d d' (pk, π)

variable (Z) in
noncomputable abbrev ideal := compose Z.raise S.rom

theorem ideal_own (q : Z.XQ) (u : Z.Tab × S.Logs) :
    (((own q u.1).run S.rom u.2).map fun o => (o.1.1, o.1.2, o.2)) =
      (ro (unif Z.XR) q u.1.2).map fun o => (o.1, (u.1.1, o.2), u.2) := by
  simp [own, PMF.map_comp, Function.comp_def]

theorem rom_x (q : Z.XQ) (s : Z.Logs) :
    Z.rom (.inr q) s = (ro (unif Z.XR) q s.2).map fun o => (o.1, s.1, o.2) := rfl
theorem rom_b (q : S.Q) (s : Z.Logs) :
    Z.rom (.inl q) s = (S.rom q s.1).map fun o => (o.1, o.2, s.2) := rfl
theorem rom_h (q : S.HQ) (L : S.Logs) :
    S.rom (.inl q) L = (ro (unif S.HR) q L.1).map fun o => (o.1, o.2, L.2) := rfl

theorem ideal_x {q : Z.XQ} (u : Z.Tab × S.Logs) (h : ∀ d d', q = .kid0 d d' → find u.1.2 d d' = none) :
    Z.ideal (.inr q) u = (ro (unif Z.XR) q u.1.2).map fun o => (o.1, (u.1.1, o.2), u.2) := by
  rw [← ideal_own]
  cases q with
  | kid0 d d' => simp only [compose, raise, raiseX, h d d' rfl]
  | _ => rfl

theorem ideal_kid0 {d d' a} (u : Z.Tab × S.Logs) (h : find u.1.2 d d' = some a) :
    Z.ideal (.inr (.kid0 d d')) u =
      (ro (unif S.HR) (.kid a.1 a.2) u.2.1).map fun o => (o.1, u.1, o.2, u.2.2) := by
  simp only [compose, raise, raiseX, h, Suite.hash, run_map, PMF.map_comp]
  erw [run_ask, rom_h, PMF.map_comp]; rfl

theorem ideal_junk (pk π) (u : Z.Tab × S.Logs) : Z.ideal (.inl (.inl (.kid pk π))) u =
    (ro (unif S.HR) (.kid pk π) u.1.1).map fun o => (o.1, (o.2, u.1.2), u.2) := by
  simp [compose, raise, raiseB, PMF.map_comp, Function.comp_def]

theorem raiseB_of {q : S.Q} (h : ∀ pk π, q ≠ .inl (.kid pk π)) (t : Z.Tab) :
    raiseB q t = (·, t) <$> ask q := by
  rcases q with q | q
  · cases q with
    | kid pk π => exact absurd rfl (h pk π)
    | _ => rfl
  · rfl

theorem ideal_b {q : S.Q} (h : ∀ pk π, q ≠ .inl (.kid pk π)) (u : Z.Tab × S.Logs) :
    Z.ideal (.inl q) u = (S.rom q u.2).map fun o => (o.1, u.1, o.2) := by
  simp only [compose, raise, raiseB_of h, run_map, run_ask, PMF.map_comp]; rfl

/-- What one step does to the simulator's table of extra queries. -/
theorem ideal_tab (q : Z.Q) (u : Z.Tab × S.Logs) : ∀ o ∈ (Z.ideal q u).support,
    o.2.1.2 = u.1.2 ∨ ∃ x r, q = .inr x ∧ u.1.2.get x = none ∧ o.2.1.2 = ⟨x, r⟩ :: u.1.2 ∧
      ∀ d d', x = .kid0 d d' → find u.1.2 d d' = none := by
  intro o ho
  rcases q with q | x
  · by_cases h : ∀ pk π, q ≠ .inl (.kid pk π)
    · rw [ideal_b h] at ho; obtain ⟨_, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho; exact .inl rfl
    · push Not at h; obtain ⟨pk, π, rfl⟩ := h
      rw [ideal_junk] at ho; obtain ⟨_, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho; exact .inl rfl
  · by_cases h : ∀ d d', x = .kid0 d d' → find u.1.2 d d' = none
    · rw [ideal_x u h] at ho
      obtain ⟨o', ho', rfl⟩ := (mem_support_map_iff _ _ _).1 ho
      rcases mem_support_ro _ ho' with ⟨-, e⟩ | ⟨n, -, e⟩
      exacts [.inl e, .inr ⟨x, o'.1, rfl, n, e, h⟩]
    · push Not at h; obtain ⟨d, d', rfl, h⟩ := h
      obtain ⟨a, h⟩ := Option.ne_none_iff_exists'.1 h
      rw [ideal_kid0 u h] at ho; obtain ⟨_, -, rfl⟩ := (mem_support_map_iff _ _ _).1 ho
      exact .inl rfl

theorem ideal_le (q : Z.Q) (u : Z.Tab × S.Logs) : ∀ o ∈ (Z.ideal q u).support,
    u.1.2.Le o.2.1.2 := fun o ho => by
  rcases ideal_tab q u o ho with e | ⟨x, r, -, n, e, -⟩ <;> rw [e]
  exacts [.refl _, .cons n r]

theorem step (q : Z.Q) (s : Z.Logs) (u : Z.Tab × S.Logs) (h : Rel s u) (hb : ¬ Bad u.1.2) :
    Lift (fun o o' => Bad o'.2.1.2 ∨ (o.1 = o'.1 ∧ Rel o.2 o'.2)) 0 (Z.rom q s) (Z.ideal q u) := by
  rcases q with q | x
  · by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
    · rw [ideal_b hq, rom_b]
      refine Lift.map_iff ?_
      rcases q with q | q
      · have nk : ¬ isKid q := by cases q <;> simp [isKid] at hq ⊢
        rw [rom_h, rom_h]
        refine Lift.map_iff ((lift_ro _ _ id (PMF.map_id _) (by simpa using h.h q nk)).mono ?_ le_rfl)
        rintro ⟨r, L⟩ ⟨r', L'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
          subst e e1 e2
        · exact .inr ⟨rfl, h⟩
        have ne : ∀ pk π, HQ.kid pk π ≠ q := fun pk π e => nk (e ▸ trivial)
        refine .inr ⟨rfl, h.rest, fun q' n => ?_, fun q' n => ?_, h.x, fun d d' a p => ?_, h.free,
          fun pk π n => ?_⟩
        · by_cases e : q' = q
          · subst e; simp
          · simp only [Log.get_cons_ne e, h.h q' n]
        · rw [Log.get_cons_ne (fun e => nk (by rwa [← e])), h.junk q' n]
        · rw [Log.get_cons_ne (ne _ _), h.pre d d' a p]
        · rw [Log.get_cons_ne (ne _ _)] at n; exact h.reg pk π n
      · change Lift _ 0 ((sumH S.cl.ro S.pk.ro q s.1.2).map _) ((sumH S.cl.ro S.pk.ro q u.2.2).map _)
        rw [h.rest]
        exact Lift.of_map _ _ _ fun c _ =>
          .inr ⟨rfl, rfl, h.h, h.junk, h.x, h.pre, h.free, h.reg⟩
    · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq
      rw [ideal_junk, rom_b, rom_h, PMF.map_comp]
      refine Lift.map_iff ((lift_ro _ _ id (PMF.map_id _)
        (by simpa using h.junk (.kid pk π) trivial)).mono ?_ le_rfl)
      rintro ⟨r, L⟩ ⟨r', L'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
        subst e e1 e2
      · exact .inr ⟨rfl, h⟩
      refine .inr ⟨rfl, h.rest, fun q' n => ?_, fun q' n => ?_, h.x, h.pre, h.free, h.reg⟩
      · exact (Log.get_cons_ne (fun e => n (by rw [e]; trivial)) _ _).trans (h.h q' n)
      · by_cases e : q' = .kid pk π
        · subst e; simp
        · simp only [Function.comp_def, Log.get_cons_ne e, h.junk q' n]
  · by_cases hx : ∀ d d', x = .kid0 d d' → find u.1.2 d d' = none
    · rw [ideal_x u hx, rom_x]
      have hg : s.2.get x = u.1.2.get x := by
        by_cases k : isKid0 x
        · cases x <;> simp only [isKid0] at k
          exact h.free _ _ (not_pre (hx _ _ rfl))
        · exact h.x x k
      refine Lift.map_iff ((lift_ro _ _ id (PMF.map_id _) (by simpa using hg)).mono ?_ le_rfl)
      rintro ⟨r, L⟩ ⟨r', L'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨n, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
        subst e e1 e2
      · exact .inr ⟨rfl, h⟩
      by_cases hb' : Bad (⟨x, r⟩ :: u.1.2)
      · exact .inl hb'
      have le : u.1.2.Le (⟨x, r⟩ :: u.1.2) := .cons (hg ▸ n) r
      have both : ∀ y, s.2.get y = u.1.2.get y →
          Log.get (⟨x, r⟩ :: s.2) y = Log.get (⟨x, r⟩ :: u.1.2) y := fun y e => by
        by_cases e' : y = x
        · subst e'; simp
        · simp only [Log.get_cons_ne e', e]
      refine .inr ⟨rfl, h.rest, h.h, h.junk, fun y k => both y (h.x y k), fun d d' a p => ?_,
        fun d d' f => both _ (h.free d d' fun a p => f a ⟨le _ _ p.1, le _ _ p.2⟩),
        fun pk π n => ?_⟩
      · have z : Log.get (⟨x, r⟩ :: u.1.2) (.kid0 d d') = none :=
          by_contra fun n => hb' (.inr (.inr ⟨d, d', a, p, n⟩))
        have nx : XQ.kid0 d d' ≠ x := fun e => by subst e; simp at z
        dsimp only
        rw [Log.get_cons_ne nx] at z ⊢
        by_cases old : ∃ a', Pre u.1.2 d d' a'
        · obtain ⟨a', p'⟩ := old
          have : a' = a := Option.some.inj
            ((find_of_pre hb' ⟨le _ _ p'.1, le _ _ p'.2⟩).symm.trans (find_of_pre hb' p))
          exact this ▸ h.pre d d' a' p'
        · rw [h.free d d' (not_exists.1 old), z]
          by_contra n
          obtain ⟨e, e', p'⟩ := h.reg a.1 a.2 (Ne.symm n)
          obtain rfl : e = d := Option.some.inj ((le _ _ p'.1).symm.trans p.1)
          obtain rfl : e' = d' := Option.some.inj ((le _ _ p'.2).symm.trans p.2)
          exact old ⟨a, p'⟩
      · obtain ⟨d, d', p⟩ := h.reg pk π n
        exact ⟨d, d', le _ _ p.1, le _ _ p.2⟩
    · push Not at hx; obtain ⟨d, d', rfl, hx⟩ := hx
      obtain ⟨a, hx⟩ := Option.ne_none_iff_exists'.1 hx
      have p := pre_of_find hx
      rw [ideal_kid0 u hx, rom_x]
      refine Lift.map_iff ((lift_ro (unif Z.XR) (unif S.HR) (q := .kid0 d d') (q' := .kid a.1 a.2)
        id (PMF.map_id _) (by simpa using h.pre d d' a p)).mono ?_ le_rfl)
      rintro ⟨r, L⟩ ⟨r', L'⟩ ⟨e, ⟨-, e1, e2⟩ | ⟨n, e1, e2⟩⟩ <;> dsimp only [id] at e e1 e2 <;>
        subst e e1 e2
      · exact .inr ⟨rfl, h⟩
      refine .inr ⟨rfl, h.rest, fun y k => ?_, h.junk, fun y k => ?_, fun e e' b pb => ?_,
        fun e e' f => ?_, fun pk π n => ?_⟩
      · exact (h.h y k).trans (Log.get_cons_ne (fun e => k (by rw [e]; trivial)) _ _).symm
      · exact (Log.get_cons_ne (fun e => k (by rw [e]; trivial)) _ _).trans (h.x y k)
      · dsimp only
        by_cases eb : b = a
        · subst eb
          obtain rfl : e = d := Option.some.inj (pb.1.symm.trans p.1)
          obtain rfl : e' = d' := Option.some.inj (pb.2.symm.trans p.2)
          exact (Log.get_cons_self _ _ _).trans 
            (Log.get_cons_self (R := S.HR) (HQ.kid b.1 b.2) r u.2.1).symm
        · rw [Log.get_cons_ne, Log.get_cons_ne, h.pre e e' b pb]
          · intro k; injection k with k1 k2; exact eb (Prod.ext k1 k2)
          · intro k; injection k with k1 k2; subst k1 k2
            exact eb (Option.some.inj ((find_of_pre hb pb).symm.trans hx))
      · refine (Log.get_cons_ne (fun k => ?_) _ _).trans (h.free e e' f)
        injection k with k1 k2; subst k1 k2; exact f a p
      · by_cases k : HQ.kid pk π = .kid a.1 a.2
        · injection k with k1 k2; subst k1 k2; exact ⟨d, d', p⟩
        · exact h.reg pk π (by rwa [Log.get_cons_ne k] at n)

/-- The digests that occur in the table. -/
def digs : Log Z.XQ Z.XR → List Z.Sd
  | [] => []
  | ⟨.kid0 d d', _⟩ :: X => d :: d' :: digs X
  | ⟨.kid1 _, d⟩ :: X => d :: digs X
  | ⟨.kid2 _, d⟩ :: X => d :: digs X
  | _ :: X => digs X

theorem length_digs (x : Z.XQ) (r) (X) : (digs (⟨x, r⟩ :: X)).length ≤ (digs X).length + 2 * wX x := by
  cases x <;> simp [digs, wX]

theorem digs_sub (e) (X : Log Z.XQ Z.XR) : digs X ⊆ digs (e :: X) := by
  obtain ⟨x, r⟩ := e
  cases x <;> simp +contextual [digs, List.subset_def]

theorem mem_digs {X : Log Z.XQ Z.XR} {e} (h : e ∈ X) : digs [e] ⊆ digs X := by
  induction X with
  | nil => cases h
  | cons f X ih =>
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨x, r⟩ := e; cases x <;> simp [digs]
    · exact List.Subset.trans (ih h) (digs_sub _ _)

theorem bad_cons {X : Log Z.XQ Z.XR} (hb : ¬ Bad X) {x r} (h : Bad (⟨x, r⟩ :: X))
    (hx : ∀ d d', x = .kid0 d d' → find X d d' = none) :
    (∃ a d, (⟨x, r⟩ : Σ q, Z.XR q) = ⟨.kid1 a, d⟩ ∧ d ∈ digs X) ∨
      ∃ a d, (⟨x, r⟩ : Σ q, Z.XR q) = ⟨.kid2 a, d⟩ ∧ d ∈ digs X := by
  have c : ∀ y v, Log.get (⟨x, r⟩ :: X) y = some v →
      (⟨x, r⟩ : Σ q, Z.XR q) = ⟨y, v⟩ ∨ (y ≠ x ∧ X.get y = some v) := fun y v e => by
    by_cases k : y = x
    · subst k; simp at e; exact .inl (e ▸ rfl)
    · exact .inr ⟨k, by rwa [Log.get_cons_ne k] at e⟩
  have m := fun y v (e : X.get y = some v) => mem_digs (Log.mem_of_get e)
  rcases h with ⟨a, a', d, n, h1, h2⟩ | ⟨a, a', d, n, h1, h2⟩ | ⟨d, d', a, ⟨h1, h2⟩, h3⟩
  · rcases c _ _ h1 with e1 | e1 <;> rcases c _ _ h2 with e2 | e2
    · exact absurd (XQ.kid1.inj (congrArg Sigma.fst (e1.symm.trans e2))) n
    · exact .inl ⟨_, _, e1, m _ _ e2.2 (by simp [digs])⟩
    · exact .inl ⟨_, _, e2, m _ _ e1.2 (by simp [digs])⟩
    · exact absurd (.inl ⟨a, a', d, n, e1.2, e2.2⟩) hb
  · rcases c _ _ h1 with e1 | e1 <;> rcases c _ _ h2 with e2 | e2
    · exact absurd (XQ.kid2.inj (congrArg Sigma.fst (e1.symm.trans e2))) n
    · exact .inr ⟨_, _, e1, m _ _ e2.2 (by simp [digs])⟩
    · exact .inr ⟨_, _, e2, m _ _ e1.2 (by simp [digs])⟩
    · exact absurd (.inr (.inl ⟨a, a', d, n, e1.2, e2.2⟩)) hb
  · obtain ⟨k, h3⟩ := Option.ne_none_iff_exists'.1 h3
    rcases c _ _ h1 with e1 | e1
    · rcases c _ _ h3 with e3 | e3
      · cases congrArg Sigma.fst (e1.symm.trans e3)
      · exact .inl ⟨_, _, e1, m _ _ e3.2 (by simp [digs])⟩
    rcases c _ _ h2 with e2 | e2
    · rcases c _ _ h3 with e3 | e3
      · cases congrArg Sigma.fst (e2.symm.trans e3)
      · exact .inr ⟨_, _, e2, m _ _ e3.2 (by simp [digs])⟩
    rcases c _ _ h3 with e3 | e3
    · exact absurd ⟨e1.2, e2.2⟩ (not_pre (hx d d' (congrArg Sigma.fst e3)) a)
    · exact absurd (.inr (.inr ⟨d, d', a, ⟨e1.2, e2.2⟩, by rw [e3.2]; simp⟩)) hb

theorem pr_mem_le {D : Type} [Fintype D] [Nonempty D] (l : List D) :
    Pr (uniformOfFintype D) (· ∈ l) ≤ l.length / (Fintype.card D : ℝ≥0∞) := by
  induction l with
  | nil => simp [Pr]
  | cons a l ih =>
    simp only [List.mem_cons, List.length_cons, Nat.cast_succ]
    refine (Pr_or _ _ _).trans ?_
    rw [ENNReal.add_div, add_comm]
    gcongr
    classical
    rw [Pr_eq_tsum, tsum_eq_single a] <;> simp +contextual

/-- The error of the two-level key id after `T` calls of its three hashes. -/
noncomputable def kidErr (Z : Seeding S) (T : ℕ) : ℝ≥0∞ :=
  T * ((2 * T : ℕ) / (Fintype.card Z.Sd : ℝ≥0∞))

theorem bad_le {α} {p : Z.M α} {T : ℕ} (hp : p.Cost Z.wK T) (L : S.Logs) :
    Pr (p.run Z.ideal (([], []), L)) (fun o => Bad o.2.1.2) ≤ Z.kidErr T := by
  refine run_hazard (fun m (u : Z.Tab × S.Logs) => (digs u.1.2).length + 2 * m ≤ 2 * T)
    (fun u => Bad u.1.2) ?_ ?_
    hp hp _ (by simp [digs]) (by simp [Bad, Pre])
  · intro q m u hI _ o ho
    rcases ideal_tab q u o ho with e | ⟨x, r, rfl, -, e, -⟩ <;> refine .inr ?_ <;> rw [e]
    · omega
    · have := length_digs x r u.1.2; simp only [wK, Sum.elim_inr] at hI; omega
  · intro q m u hI hb
    by_cases k : ∃ x, q = .inr x ∧ u.1.2.get x = none ∧ ((∃ a, x = .kid1 a) ∨ ∃ a, x = .kid2 a)
    · obtain ⟨x, rfl, n, k⟩ := k
      have hx : ∀ d d', x = .kid0 d d' → find u.1.2 d d' = none := by
        rcases k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
      rw [ideal_x u hx, ro_of_none _ n, Pr_map, Pr_map]
      have hl : ((digs u.1.2).length : ℝ≥0∞) / Fintype.card Z.Sd ≤
          (2 * T : ℕ) / (Fintype.card Z.Sd : ℝ≥0∞) := by gcongr; omega
      rcases k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      · refine (Pr_mono _ fun r _ hr => ?_).trans
          (((pr_mem_le (digs u.1.2)).trans hl).trans (by simp [wK, wX]))
        rcases bad_cons hb hr hx with ⟨_, d, e, h⟩ | ⟨_, d, e, h⟩ <;> cases e; exact h
    · refine (pr_eq_zero fun o ho hb' => ?_).le.trans zero_le
      rcases ideal_tab q u o ho with e | ⟨x, r, rfl, n, e, hx⟩ <;> rw [e] at hb'
      · exact hb hb'
      · rcases bad_cons hb hb' hx with ⟨a, d, e, -⟩ | ⟨a, d, e, -⟩
        · exact k ⟨x, rfl, n, .inl ⟨a, congrArg Sigma.fst e⟩⟩
        · exact k ⟨x, rfl, n, .inr ⟨a, congrArg Sigma.fst e⟩⟩

/-- Any program over the extended oracle can be run on the typed oracle with the simulator. -/
theorem raise_close {α} {p : Z.M α} {T : ℕ} (hp : p.Cost Z.wK T) :
    Close (Z.kidErr T) ((p.run Z.rom Z.noLogs).map Prod.fst)
      ((p.run Z.ideal (([], []), S.noLogs)).map Prod.fst) := by
  have h := run_until_bad (h := Z.rom) (h' := Z.ideal) Rel (fun _ => False) (fun u => Bad u.1.2)
    (by simp) (fun q u hb o ho => hb.mono (ideal_le q u o ho))
    (fun q s u h _ hb => (step q s u h hb).mono (fun _ _ => .inr) le_rfl) p
    (s := Z.noLogs) (t := (([], []), S.noLogs))
    ⟨rfl, by simp, by simp, by simp, by simp [Pre], by simp, by simp⟩
  refine (h.close_bad_right (bad := fun o => Bad o.2.1.2) fun a b hab => ?_).mono
    (by simpa using bad_le hp _)
  rcases hab with f | f | f
  exacts [f.elim, .inl f, .inr f.1]

/-- Honest queries in the typed world. -/
noncomputable def hon : ∀ q : S.Q, Z.Tab → S.M (S.R q × Z.Tab)
  | .inl (.kid pk π), t => do
    let t ← reg pk π t
    (·, t) <$> hash (.kid pk π)
  | q, t => (·, t) <$> ask q

variable (Z)
/-- Honest queries on the left, direct ones on the right. -/
noncomputable def both : ∀ q : S.Q ⊕ Z.Q, Z.Tab → S.M (SumR S.R Z.R q × Z.Tab)
  | .inl q => hon q
  | .inr q => Z.raise q

def lowerK : ∀ q : S.Q ⊕ Z.Q, Z.M (SumR S.R Z.R q)
  | .inl q => Z.base q
  | .inr q => ask q
variable {Z}

theorem base_of {q : S.Q} (h : ∀ pk π, q ≠ .inl (.kid pk π)) :
    Z.base q = ask (Q := Z.Q) (R := Z.R) (.inl q) := by
  rcases q with q | q
  · cases q with
    | kid pk π => exact absurd rfl (h pk π)
    | _ => rfl
  · rfl

theorem hon_of {q : S.Q} (h : ∀ pk π, q ≠ .inl (.kid pk π)) (t : Z.Tab) :
    hon q t = (·, t) <$> ask q := by
  rcases q with q | q
  · cases q with
    | kid pk π => exact absurd rfl (h pk π)
    | _ => rfl
  · rfl

theorem step_both (q : S.Q ⊕ Z.Q) (u : Z.Tab × S.Logs) :
    Lift (fun o o' => Bad o'.2.1.2 ∨ o = o') 0 (compose Z.both S.rom q u)
      ((Z.lowerK q).run Z.ideal u) := by
  rcases q with q | q
  · by_cases hq : ∀ pk π, q ≠ .inl (.kid pk π)
    · simp only [lowerK, base_of hq]
      erw [run_ask, ideal_b hq]
      simp only [compose, both, hon_of hq, run_map, run_ask, PMF.map_comp]
      exact Lift.refl _ fun _ _ => .inr rfl
    · push Not at hq; obtain ⟨pk, π, rfl⟩ := hq
      have e1 : compose Z.both S.rom (.inl (.inl (.kid pk π))) u =
          (ro (unif Z.XR) (.kid1 pk) u.1.2).bind fun o => (ro (unif Z.XR) (.kid2 π) o.2).bind
            fun o' => (ro (unif S.HR) (.kid pk π) u.2.1).map
              fun k => (k.1, (u.1.1, o'.2), k.2, u.2.2) := by
        simp only [compose, both, hon, reg, own, run_bind, run_map, run_coin, PMF.map_bind,
          PMF.bind_map, PMF.bind_bind, PMF.map_comp, Function.comp_def, Suite.hash]
        congr 1; funext o; congr 1; funext o'
        erw [run_ask, rom_h, PMF.map_comp]; rfl
      have e2 : (Z.lowerK (.inl (.inl (.kid pk π)))).run Z.ideal u =
          (ro (unif Z.XR) (.kid1 pk) u.1.2).bind fun o => (ro (unif Z.XR) (.kid2 π) o.2).bind
            fun o' => Z.ideal (.inr (.kid0 o.1 o'.1)) ((u.1.1, o'.2), u.2) := by
        simp only [lowerK, base, extra]
        erw [run_bind, run_ask, ideal_x u (by simp), PMF.bind_map]
        congr 1; funext o; dsimp only [Function.comp]
        erw [run_bind, run_ask, ideal_x _ (by simp), PMF.bind_map]
        congr 1; funext o'; dsimp only [Function.comp]
        erw [run_ask]
      rw [e1, e2]
      refine Lift.bind_same _ fun o ho => Lift.bind_same _ fun o' ho' => ?_
      by_cases hb : Bad o'.2
      · exact Lift.of_forall fun _ _ b h => .inl (hb.mono
          (ideal_le (.inr (.kid0 o.1 o'.1)) ((u.1.1, o'.2), u.2) b h))
      · rw [ideal_kid0 (a := (pk, π)) _
          (find_of_pre hb ⟨ro_le _ ho' _ _ (ro_get _ ho), ro_get _ ho'⟩)]
        exact Lift.refl _ fun _ _ => .inr rfl
  · erw [run_ask]; exact Lift.refl _ fun _ _ => .inr rfl

/-- **The two-level key id.** Honest code that hashes in two levels next to direct queries is
close to honest code with the typed oracle next to the simulator. -/
theorem both_close {α} (c : Comp (S.Q ⊕ Z.Q) (SumR S.R Z.R) α) {T : ℕ}
    (hc : (c.subst Z.lowerK).Cost Z.wK T) :
    Close (2 * Z.kidErr T) (((c.subst Z.lowerK).run Z.rom Z.noLogs).map Prod.fst)
      (((c.sim Z.both ([], [])).run S.rom S.noLogs).map fun o => o.1.1) := by
  have h := (close_until_bad (h₁ := compose Z.both S.rom)
    (h₂ := fun q u => (Z.lowerK q).run Z.ideal u) (fun u => Bad u.1.2)
    (fun q u hb => run_inv _ (fun u => Bad u.1.2)
      (fun q u hb o ho => hb.mono (ideal_le q u o ho)) _ u hb)
    (fun q u _ => step_both q u) c (([], []), S.noLogs)).map Prod.fst
  rw [← run_subst] at h
  rw [two_mul, run_sim, PMF.map_comp]
  exact (raise_close hc).trans (h.symm.mono (bad_le hc _))

end Seeding
end Sylvanite
