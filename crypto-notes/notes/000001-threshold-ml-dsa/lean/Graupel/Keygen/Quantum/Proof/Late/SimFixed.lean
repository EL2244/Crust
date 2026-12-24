import Graupel.Keygen.Quantum.Proof.Late.SimBase
/-! # The store and the simulator at fixed private functions -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Finset Function Common Common.Threshold Whole Links
open MoulinUnaided (Bits)
open Common.KeyOnly (fixed_bind fixed_map fixed_sample)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {v : Links.Early}
  (g : (c : Cell) → c.Ans)

variable (C) in
def lookAt (t : Tables Λ) (x : Pt) : Vow :=
  if x.2.1 ∈ C then (g (.print x), g (.pad (x.1, x.2.1, g (.print x)))) else (t.com x).getD (g (.base x))
theorem fixed_look (t : Tables Λ) (x) : fixed g (look C t x) = .pure (lookAt C g t x) := by
  unfold look lookAt; split_ifs
  · rfl
  · cases t.com x <;> rfl
theorem fixed_each {β : Type} {n : ℕ} {f : Fin n → Prog Cell Cell.Ans β} {y : Fin n → β} (e : ∀ j, fixed g (f j) = .pure (y j)) :
    fixed g (each n f) = .pure y := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    rw [each_succ, fixed_bind, e, PMF.pure_bind, fixed_bind, ih fun j => e j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail y)
theorem fixed_among {β : Type} [Zero β] {c : Party → Prop} {f : Party → Prog Cell Cell.Ans β} {y : Party → β} (e : ∀ j, fixed g (f j) = .pure (y j)) :
    fixed g (among c f) = .pure fun j => if c j then y j else 0 := fixed_each g fun j => by split_ifs; exacts [e j, rfl]
variable (N C) in
/-- The values that a reply with the common part p reads in the session s join the tables. -/
def morePrints (s : Digest) (p : Part) (P : Pt → Option Digest) : Pt → Option Digest := match p with
  | .openings r => fun x => if x = (s, x.2.1, r x.2.1) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (g (.print x)) else P x
  | _ => P
variable (N C) in
def morePads (s : Digest) (p : Part) (D : Pt → Option Bits) : Pt → Option Bits := match p with
  | .vows c => fun x => if x = (s, x.2.1, (c x.2.1).1) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (g (.pad x)) else D x
  | .openings r => fun x => if x = (s, x.2.1, g (.print (s, x.2.1, r x.2.1))) ∧ x.2.1 ∈ C ∧ x.2.1.val < N then some (g (.pad x)) else D x
  | _ => D
variable (N C) in
def moreBase (s : Digest) (p : Part) (B : Pt → Option Vow) : Pt → Option Vow := match p with
  | .openings r => fun x => if x = (s, x.2.1, r x.2.1) ∧ x.2.1 ∉ C ∧ x.2.1.val < N then some (g (.base x)) else B x
  | _ => B
variable {g} {m : Mid Λ} {P : Pt → Option Digest} {D : Pt → Option Bits} {B : Pt → Option Vow}
variable (g P D B) in
/-- The tables hold values of the private functions. -/
structure Agree : Prop where
  prints : ∀ x y, P x = some y → y = g (.print x)
  pads : ∀ x y, D x = some y → y = g (.pad x)
  base : ∀ x y, B x = some y → y = g (.base x)
theorem Agree.look (a : Agree g P D B) (x) : lookAt C g (fit m P D B False).t.bare x = lookAt C g m.t x := by
  unfold lookAt; refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  change ((m.t.com x).orElse fun _ => B x).getD _ = _
  rcases m.t.com x with _ | y
  · rcases e : B x with _ | y; exacts [rfl, a.base x y e]
  · rfl
theorem Agree.more (a : Agree g P D B) (s p) : Agree g (morePrints N C g s p P) (morePads N C g s p D) (moreBase N C g s p B) := by
  refine ⟨fun x y e => ?_, fun x y e => ?_, fun x y e => ?_⟩ <;> cases p <;> simp only [morePrints, morePads, moreBase] at e <;>
    first | exact a.prints x y e | exact a.pads x y e | exact a.base x y e | skip
  all_goals split_ifs at e <;> first | exact (Option.some.inj e).symm | exact a.prints x y e | exact a.pads x y e | exact a.base x y e
theorem Agree.fetch (a : Agree g P D B) (s p) : fixed g (fetch N C s (fit m P D B False).t.bare p) =
    .pure (fit m (morePrints N C g s p P) (morePads N C g s p D) (moreBase N C g s p B) False).t.bare := by
  cases p
  case vows c =>
    rw [Late.fetch, fixed_map, fixed_among g (y := fun j => g (.pad (s, j, (c j).1))) fun _ => rfl, PMF.pure_map]
    refine congrArg PMF.pure ?_
    simp only [fit, Tables.bare, morePads, morePrints, moreBase]; congr 1; funext x
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    rw [if_pos h.2, ← h.1]
  case openings r =>
    rw [Late.fetch, fixed_map, fixed_among g fun _ => fixed_look g _ _, PMF.pure_map]
    refine congrArg PMF.pure ?_
    simp only [a.look]
    simp only [fit, Tables.bare, morePads, morePrints, moreBase]; congr 1 <;> funext x
    · split_ifs with h l
      · rw [← h.1, lookAt, if_neg h.2.1]; cases m.t.com x <;> rfl
      · exact (l h.2.2).elim
      · rfl
    · refine ite_congr rfl (fun h => ?_) fun _ => rfl
      rw [if_pos h.2.2, ← h.1, lookAt, if_pos h.2.1]
    · by_cases h : x.2.1 ∈ C ∧ x.2.1.val < N
      · simp only [h, lookAt, if_true]
        refine ite_congr rfl (fun h => ?_) fun _ => rfl
        rw [← h.1]
      · rw [if_neg fun c => h c.2, if_neg fun c => h c.2]
  all_goals rfl
theorem Agree.grew (a : Agree g P D B) (s p) :
    (fit m P D B False).t.Grew (fit m (morePrints N C g s p P) (morePads N C g s p D) (moreBase N C g s p B) False).t := by
  refine ⟨rfl, .refl _, fun x y e => ?_, fun x y e => ?_, fun x y e => ?_⟩
  · change ((m.t.com x).orElse fun _ => B x) = _ at e
    change ((m.t.com x).orElse fun _ => moreBase N C g s p B x) = _
    rcases w : m.t.com x with _ | z <;> rw [w] at e
    · cases p <;> first | exact e | skip
      simp only [moreBase, Option.orElse]; split_ifs; exacts [congrArg some (a.base x y e).symm, e]
    · exact e
  · change morePrints N C g s p P x = _
    cases p <;> first | exact e | skip
    simp only [morePrints]; split_ifs; exacts [congrArg some (a.prints x y e).symm, e]
  · change morePads N C g s p D x = _
    cases p <;> first | exact e | skip
    all_goals simp only [morePads]; split_ifs; exacts [congrArg some (a.pads x y e).symm, e]

/-! ## Calls that find their values in the tables -/
variable (C g P D B) in
def Hit : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop
  | .inr (.G x) => if x.2.1 ∈ C then P x = some (g (.print x)) ∧ D (x.1, x.2.1, g (.print x)) = some (g (.pad (x.1, x.2.1, g (.print x))))
      else B x = some (g (.base x))
  | .inr (.test _ j (.vow c) h _) => j ∈ C → ∃ y, D (Λ.sid h.1, j, c.1) = some y
  | _ => True
theorem Silent.hit {x} (h : Silent (Λ := Λ) C x) : Hit C g P D B x := by
  rcases x with z | x
  · trivial
  cases x
  case G => exact h.elim
  case test e _ _ => cases e <;> first | trivial | exact fun c => (h c).elim
  all_goals trivial
variable (N C v g) in
/-- The store at fixed private functions. -/
def held : Hosting (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ)) (Answers × Mid Λ) := fun x s => fixed g (celled N C v x s)
theorem held_G (x) (s : Answers × Mid Λ) : held N C v g (.inr (.G x)) s = .pure (lookAt C g s.2.t x, s) := by
  rw [held, celled, fixed_map, fixed_look, PMF.pure_map]
theorem lower_hit {x} (hx : Hit (Λ := Λ) C g P D B x) (o) :
    lower N C v x (o, fit m P D B False) = (held N C v g x (o, m)).map fun r => (r.1, r.2.1, fit r.2.2 P D B False) := by
  by_cases q : Silent C x
  · rw [held, celled_silent q, fixed_sample, lower_fit q]
  rcases x with z | x
  · exact (q trivial).elim
  cases x
  case G x =>
    rw [held_G, PMF.pure_map]
    simp only [lower, both, Mid.answer, Mid.tables_eq, Tables.law_hash, PMF.map_comp, lookAt]
    simp only [Hit] at hx
    split_ifs at hx ⊢ with c
    · rw [ro_some _ (show (fit m P D B False).t.prints x = _ from hx.1), PMF.pure_bind,
        ro_some _ (show (fit m P D B False).t.pads _ = _ from hx.2), PMF.pure_map, PMF.pure_map]
      simp [fit, hx.1]
    · rw [ro_some _ (show (fit m P D B False).t.com x = some ((m.t.com x).getD (g (.base x))) by
        simp only [fit, hx]; cases m.t.com x <;> rfl), PMF.pure_map, PMF.pure_map]
      simp [fit, c]
  case test i j e h y =>
    cases e <;> try exact (q trivial).elim
    have hj : j ∈ C := not_not.1 q
    obtain ⟨y, e⟩ := hx hj
    simp only [lower, both, Mid.answer, Mid.tables_eq, Tables.law_test, held, celled, if_pos hj, PMF.map_comp]
    rw [ro_some _ (show (fit m P D B False).t.pads _ = _ from e), PMF.pure_map]
    exact Eq.symm (PMF.pure_map ..)
  all_goals exact (q trivial).elim
theorem run_fit {α : Type} {p : Steps Λ α} (hp : Only (Hit C g P D B) p) (o m) : lawWith (lower N C v) p (o, fit m P D B False) =
    (lawWith (held N C v g) p (o, m)).map fun r => (r.1, r.2.1, fit r.2.2 P D B False) := by
  induction p generalizing o m with
  | ret a => exact Eq.symm (PMF.pure_map _ (a, _))
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (hp b) o m)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show PMF.bind _ _ = PMF.map _ (PMF.bind _ _)
    rw [lower_hit hp.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) _ _)
/-- The tests on a reply find their values. -/
theorem hit_hear (a : Seat Λ) (tags) (p : Part) : let s := Λ.sid a.hist.1
    Only (Hit C g (morePrints N C g s p P) (morePads N C g s p D) (moreBase N C g s p B)) (a.hear N tags p) := by
  intro s
  cases p
  case digits => exact .map (.each fun _ => .ite (fun _ => .map (only_prim trivial)) fun _ => trivial)
  case vows c =>
    exact .map (.map (.each fun j => .ite (fun l => .map (only_prim fun k => ⟨_, if_pos ⟨rfl, k, l.1⟩⟩)) fun _ => trivial))
  case openings r =>
    refine .bind (.map (.each fun _ => .ite (fun _ => .map (only_prim trivial)) fun _ => trivial)) fun _ =>
      .bind (.each fun j => .ite (fun l => .map (only_prim ?_)) fun _ => trivial) fun _ => trivial
    simp only [Hit]; split_ifs with c
    exacts [⟨if_pos ⟨rfl, c, l⟩, if_pos ⟨rfl, c, l⟩⟩, if_pos ⟨rfl, c, l⟩]
  all_goals trivial
variable (N C g) in
/-- What the game logs before a reply. -/
def logAt (s : Digest) : Part → Log
  | .openings r => (C.filter (·.val < N)).toList.map fun j => ((s, j, r j), g (.print (s, j, r j)))
  | _ => []
theorem held_watch (s p) (u : Answers × Mid Λ) : lawWith (held N C v g) (watch N C s p) u = .pure (logAt N C g s p, u) := by
  cases p
  case openings r =>
    have e {n : ℕ} (f : Fin n → Steps Λ Vow) (y : Fin n → Vow) (e : ∀ j, lawWith (held N C v g) (f j) u = .pure (y j, u)) :
        lawWith (held N C v g) (each n f) u = .pure (y, u) := by
      induction n with
      | zero => exact congrArg (fun y => PMF.pure (y, u)) (Subsingleton.elim ..)
      | succ n ih =>
        rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih _ _ fun j => e j.succ, PMF.pure_bind]
        exact congrArg (fun y => PMF.pure (y, u)) (Fin.cons_self_tail y)
    rw [watch, lawWith_map, among, e _ (fun j => if j ∈ C ∧ j.val < N then lookAt C g u.2.t (s, j, r j) else 0) fun j => by
      split_ifs; exacts [(PMF.bind_pure _).trans (held_G ..), rfl], PMF.pure_map]
    refine congrArg (fun y => PMF.pure (y, u)) (List.map_congr_left fun j k => ?_)
    have := mem_filter.1 (mem_toList.1 k)
    dsimp only; rw [if_pos this, lookAt, if_pos this.1]
  all_goals rfl
end Graupel.Keygen.Quantum.Late
