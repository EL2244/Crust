import RobustTools.Proof.Veils
import RobustTools.Witness.Words
/-! Veiled answers at work: a caller that keeps all promises, a setting among four holders, and a control with no veil. -/
noncomputable section
namespace RobustTools.Witness.Answers
open Finset Function Classical Common Veiling Proof Places
open SeedEngine (Points Sets)

section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Veiling H f}

/-- The program makes the listed calls and keeps the answers. -/
def answers : List G.Call → Prog G.Call (fun _ => G.Vals) (List G.Vals)
  | [] => .ret []
  | x :: l => .ask x fun m => (answers l).bind fun ms => .ret (m :: ms)
/-- The result of a caller against the true answers on a uniform table. -/
def veiled {α : Type} (A : Prog G.Call (fun _ => G.Vals) α) : PMF α := (unif G.Table).bind fun w => fixed (Veiled.ans w) A
variable (G) in
/-- The result of a caller against the simulation, with the last log. -/
def drawn {α : Type} (A : Prog G.Call (fun _ => G.Vals) α) : PMF (α × G.Log) := lawWith ideal A ⟨fun _ _ _ => none, fun _ _ => none, False⟩

variable (Y : H → G.Label → H → G.Vals)
/-- An honest holder is asked on the points `Y` of its prover and label, which have degree `f` and a zero at an honest prover. -/
def Proper (x : G.Call) : Prop :=
  x.l ∉ G.corrupt ∧ x.y = Y x.j x.g ∧ (∀ c, Lies (G.pts c) Set.univ f (x.y · c)) ∧ (x.j ∉ G.corrupt → x.y x.j = 0)

omit [Fintype H] in
theorem proper_fair {s : G.Log} (same : ∀ j g y, s.first j g = some y → y = Y j g) {x : G.Call} (h : Proper Y x) : ¬ s.Fouls x := by
  rintro (k | ⟨y, e, k⟩ | ⟨c, k⟩ | k)
  exacts [h.1 k, k ((same _ _ _ e).trans h.2.1.symm), k (h.2.2.1 c), k.2 (h.2.2.2 k.1)]

theorem answers_fair (l : List G.Call) (h : ∀ x ∈ l, Proper Y x) (s : G.Log) (hs : ¬ s.foul ∧ ∀ j g y, s.first j g = some y → y = Y j g) :
    ∀ r ∈ (lawWith ideal (answers l) s).support, ¬ r.2.foul := by
  induction l generalizing s with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hs.1
  | cons x l ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ ⟨fun k => Or.elim k hs.1 (proper_fair Y hs.2 (h x List.mem_cons_self)),
      fun j g y e => ?_⟩ z hz
    have := (Veiled.first_note s x 0 j g).symm.trans e
    split_ifs at this with a
    · rw [← Option.some.inj this, (h x List.mem_cons_self).2.1, a.1, a.2]
    · exact hs.2 j g y this

/-- **Holders answer with no foul.** For any list of calls on points of degree `f` that prover and label fix, with a zero at each honest
prover and with repeats allowed, the simulation marks no foul and has the distribution of the true answers. -/
theorem answersPlay (ok : G.Ok) (l : List G.Call) (h : ∀ x ∈ l, Proper Y x) :
    (∀ r ∈ (drawn G (answers l)).support, ¬ r.2.foul) ∧ veiled (answers l) = (drawn G (answers l)).map Prod.fst :=
  have fair := answers_fair Y l h _ ⟨id, fun _ _ _ e => by cases e⟩
  ⟨fair, Table.eq_of_fair (veils H f G ok _ _) fair⟩

variable (G) in
/-- A uniform value for each ring. -/
def anyValue : PMF G.Vals := unif G.Vals

omit Y in
theorem drawn_first (x : G.Call) (a : x.l ≠ x.j) (b : #(insert x.j G.corrupt) ≤ f) : (drawn G (call x)).map Prod.fst = anyValue G := by
  rw [drawn, lawWith_call, ideal, PMF.map_comp]
  refine (congrArg (PMF.map · _) (funext fun u => ?_)).trans (PMF.map_id _)
  simp [Said.next, a, b]

omit Y in
theorem bare (h : G.hidden = ∅) (x : G.Call) : veiled (call x) = .pure (x.y x.l) :=
  have one (w : G.Table) : Veiled.ans w x = x.y x.l := funext fun c => by simp [Veiled.ans, answer, Veil.veil_eq, only, h]
  (congrArg _ (funext fun w => congrArg PMF.pure (one w))).trans (PMF.bind_const _ _)
theorem mem_anyValue (u : G.Vals) : u ∈ (anyValue G).support := PMF.mem_support_uniformOfFintype _
end General

/-- If `f` holders are corrupt, a hidden family spans beside each holder. -/
theorem covers_full {H : Type} {f : ℕ} {C : Finset H} {F : Finset (Sets H f)} (h : Hides C F) (e : #C = f) : HidesAll C F := ⟨h, fun j => by
  by_cases a : j ∈ C
  · rw [insert_eq_of_mem a]; exact h.2.2
  · refine ⟨_, subset_rfl, by rw [card_insert_of_notMem a, e], fun U k _ => absurd (card_le_card k) ?_⟩
    rw [card_insert_of_notMem a, U.2]; omega⟩
/-- One label and one ring among four holders, with holder 0 corrupt and the hidden family `F`. -/
abbrev veiling (F : Finset (Sets (Fin 4) 1)) : Veiling (Fin 4) 1 :=
  { Label := Unit, Rg := Unit, K := fun _ => ZMod 7, pts := fun _ => four, slot := fun _ => 0, corrupt := {0}, hidden := F }
/-- The points of `X - p_j` for the honest prover 1, and of `X + v` for the others. -/
def line (v : ZMod 7) (j : Fin 4) (_ : Unit) (l : Fin 4) (_ : Unit) : ZMod 7 := four.x l + if j = 1 then -2 else v

theorem line_proper (F) (v : ZMod 7) {j l : Fin 4} (hj : j = 0 ∨ j = 1) (hl : l ≠ 0) : Proper (G := veiling F) (line v) ⟨j, (), l, line v j ()⟩ :=
  ⟨by simpa using hl, rfl, fun _ => ⟨Polynomial.X + Polynomial.C (if j = 1 then -2 else v), Polynomial.natDegree_add_le_of_degree_le
      Polynomial.natDegree_X_le (by simp), fun _ _ => by simp [line]⟩,
    fun h => by
      obtain rfl : j = 1 := hj.resolve_left (by simpa using h)
      funext c; simp only [line, four, if_true, Pi.zero_apply]; norm_num⟩

/-- **The premises can be met.** Among four holders with one corrupt, honest holders answer for an honest and for a corrupt prover with
no foul, and the first answer for the corrupt prover is uniform, whatever value its wire holds. -/
theorem answersMeet (v : ZMod 7) : (veiling {lone 0}).Ok ∧
    (∀ x ∈ ([⟨1, (), 1, line v 1 ()⟩, ⟨1, (), 2, line v 1 ()⟩, ⟨0, (), 2, line v 0 ()⟩, ⟨0, (), 3, line v 0 ()⟩, ⟨0, (), 2, line v 0 ()⟩] :
      List (veiling {lone 0}).Call), Proper (line v) x) ∧
    veiled (call (⟨0, (), 2, line v 0 ()⟩ : (veiling {lone 0}).Call)) = anyValue _ := by
  have ok : (veiling {lone 0}).Ok := ⟨covers_full (hides_lone 0) rfl, fun _ => three.slot 0⟩
  refine ⟨ok, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl) <;>
    exact line_proper _ v (by decide) (by decide), ?_⟩
  refine (Table.eq_of_fair (veils _ 1 _ ok _ _) fun r hr => ?_).trans (drawn_first _ (by simp) (by simp))
  rw [lawWith_call] at hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact fun h => h.elim id (proper_fair (line v) (fun _ _ _ e => by cases e) (line_proper _ v (by decide) (by decide)))

/-- **No veil.** If no hidden piece veils the answer, an honest holder shows its point on the wire of a corrupt prover, while the
simulation is uniform and marks no foul. So the claim on veils fails without its premise on the hidden family. -/
theorem noVeil (v : ZMod 7) : let A := call (R := fun _ => (veiling ∅).Vals) (⟨0, (), 2, line v 0 ()⟩ : (veiling ∅).Call)
    veiled A = .pure (line v 0 () 2) ∧ ¬ Within (veiled A) (drawn _ A) (·.foul) 0 := by
  intro A
  have real : veiled A = .pure (line v 0 () 2) := bare rfl _
  refine ⟨real, fun h => ?_⟩
  have := (Table.eq_of_fair h fun r hr => by
    rw [drawn, lawWith_call] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact fun h => h.elim id (proper_fair (line v) (fun _ _ _ e => by cases e) (line_proper _ v (by decide) (by decide)))).trans
      (drawn_first _ (by simp) (by simp))
  have mem : line v 0 () 2 + 1 ∈ (anyValue (veiling ∅)).support := mem_anyValue _
  rw [← this, real, PMF.mem_support_pure_iff] at mem
  exact one_ne_zero (add_eq_left.1 (show line v 0 () 2 () + 1 = _ from congrFun mem ()))

end RobustTools.Witness.Answers
