import Graupel.Adaptive.Keygen.Proof.ManyRounds.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Many key generations on real messages: a win lies in the game of the least party that never falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (Cp win)
open Graupel.Keygen.Whole (lead)
open Moulin.Engine (Crs distM)
open Net (Seat Base)
open Rounds (Joint Tag bottom ground cells leaves_cells)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N}

variable (T J F) in
abbrev Low := Halls (N := N) (Stage T J F) × Tab (Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key) × Tosses.State (J.plan ∅)
variable (T J loads F Q) in
abbrev truly := under (bottom J) (below T J loads F Q)
variable (T J loads F c Q h) in
abbrev close := under (bottom J) (within T J loads F c Q h)
/-- The two games answer alike but for a fall of h. -/
theorem within_eq {x} (nf : x ≠ .inl (.fall h.party)) (v) : within T J loads F c Q h x v = below T J loads F Q x v := by
  obtain ⟨a, L, l⟩ := v
  rcases x with (⟨s, x⟩ | i | s | ⟨s, j, x⟩) | z <;> try rfl
  · have ne : i ≠ h.party := fun e => nf (e ▸ rfl)
    simp only [within, below, halls, ne_eq, Option.some.injEq, ne, not_false_eq_true, and_true, reduceCtorEq]
  · simp only [within, below, halls, Option.some.injEq, reduceCtorEq, if_false]
    split_ifs with q
    · subst q; rfl
    · rfl
/-- The fallen parties stay fallen, and they stay fewer than T. -/
theorem halls_moves (o x) (v : Halls (N := N) (Stage T J F)) : Leaves (fun r => r.2.2.1 = v.2.1 ∨
    ∃ i, x = .fall i ∧ r.2.2.1 = i :: v.2.1 ∧ v.2.1.length + 1 < T) (halls T J loads F Q o x v) := by
  obtain ⟨a, L, l⟩ := v
  rcases x with ⟨s, x⟩ | i | s | ⟨s, j, x⟩
  · rw [halls]
    split_ifs
    · exact Hop.leaves_map _ fun _ => .inl rfl
    · generalize Option.filter _ _ = y
      cases y; exacts [.inl rfl, Hop.leaves_map _ fun _ => .inl rfl]
  · rw [halls]
    split_ifs with q
    exacts [.inr ⟨i, rfl, rfl, q.1.2.2⟩, .inl rfl]
  · exact .inl rfl
  · exact .inl rfl
theorem truly_moves (x) (a : Low T J F) : ∀ r ∈ (truly T J loads F Q x a).support, r.2.1.2.1 = a.1.2.1 ∨
    ∃ i, x = .inl (.fall i) ∧ r.2.1.2.1 = i :: a.1.2.1 ∧ a.1.2.1.length + 1 < T := fun r m => by
  obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases x with x | z
  · exact (leaves_cells (halls_moves none x a.1) _ y q).imp_right fun ⟨i, e, u⟩ => ⟨i, e ▸ rfl, u⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; exact .inl rfl
theorem call_step (x) (a b : Low T J F) (e : b = a ∧ h.party ∉ a.1.2.1) :
    Cp (fun r r' => h.party ∈ r.2.1.2.1 ∨ r.1 = r'.1 ∧ r'.2 = r.2 ∧ h.party ∉ r.2.1.2.1)
      (truly T J loads F Q x a) (close T J loads F c Q h x b) := by
  obtain ⟨rfl, safe⟩ := e
  by_cases q : x = .inl (.fall h.party)
  · subst q
    obtain ⟨⟨a, L, l⟩, y⟩ := b
    simp only [truly, close, under, below, within, halls, ne_eq, not_true_eq_false, and_false, if_false, reduceCtorEq,
      not_false_eq_true, and_true]
    split_ifs
    · exact Coupled.map (Coupled.pure (.inl List.mem_cons_self))
    · exact Coupled.map (Coupled.pure (.inr ⟨rfl, rfl, safe⟩))
  have same : close T J loads F c Q h x b = truly T J loads F Q x b := by simp only [close, truly, under, within_eq q]
  rw [same, ← PMF.map_id (truly T J loads F Q x b)]
  refine Cp.maps _ fun r m => .inr ⟨rfl, rfl, ?_⟩
  rcases truly_moves x b r m with e | ⟨i, e, u, -⟩
  · exact e ▸ safe
  · exact fun k => (List.mem_cons.1 (u ▸ k)).elim (fun f : h.party = i => q (e.trans (f ▸ rfl))) safe

variable (T J F) in
def outset : Low T J F := ((default, [], []), fun _ => none, .init _)
variable (A : Adversary T J F)
attribute [local irreducible] Moulin.Engine.crs in
theorem forge_eq : .ofReal (forge T J loads F c n Q A) = mean (distM 0 Moulin.Engine.crs) fun s =>
    mean (lawWith (truly T J loads F Q) ((A s).serve (ownMoves T J F n s) (.start J)) (outset T J F)) fun r =>
      win (bottom J) (cells J (won T J F c r.1.1 r.2.1)) r.2.2 := by
  have swap (p : Prog (Rounds.Below J) (Rounds.Below.Ans J) Prop) : .ofReal ((Env.random (laws (Wire.Cell.law J.late) fun _ => unif Key)).Pr
      (Prod.fst <$> Prog.serve (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) p (.init _))) =
      win (bottom J) p (fun _ => none, .init _) := by
    rw [Env.ofReal_pr, Env.law_true]
    refine (mean_pure ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ?_))
    refine Eq.trans ?_ (congrArg (mean · _) (lawWith_abs (h := under (ground J) fun
      | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) (h' := bottom J) Prod.swap (fun x u => ?_)
      p (Tosses.State.init _, fun _ => none)))
    · rw [mean_map]; rfl
    · rcases x with z | x <;> simp only [under, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp, Keygen.Links.both] <;> rfl
  refine (swap _).trans ?_
  rw [win]
  exact (Net.mean_draws ..).trans (congrArg _ (funext fun s => (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)))
attribute [local irreducible] Moulin.Engine.crs in
theorem near_eq : win (bottom J) (near T J loads F c n Q h A) (fun _ => none, .init _) = mean (distM 0 Moulin.Engine.crs) fun s =>
    mean (lawWith (close T J loads F c Q h) ((A s).serve (ownMoves T J F n s) (.start J)) (outset T J F)) fun r =>
      win (bottom J) (cells J ((after T J loads F c Q h).last r.1.1 r.2.1)) r.2.2 := by
  rw [win, near]
  exact (Net.mean_draws ..).trans (congrArg _ (funext fun s => (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)))
omit A in
theorem share_le (room : T ≤ N) (most : N ≤ 128) {β : Type}
    (p : Prog (Among T J F ⊕ Rounds.Below J) (Two (Among.Ans T J F) (Rounds.Below.Ans J)) ((Rounds.Nonces N × Forgery types) × β)) :
    (mean (lawWith (truly T J loads F Q) p (outset T J F)) fun r =>
      ind (#r.2.1.2.1.toFinset < T ∧ lead N r.2.1.2.1.toFinset = h.party) * win (bottom J) (cells J (won T J F c r.1.1 r.2.1)) r.2.2) ≤
    mean (lawWith (close T J loads F c Q h) p (outset T J F)) fun r =>
      win (bottom J) (cells J ((after T J loads F c Q h).last r.1.1 r.2.1)) r.2.2 := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : Low T J F => h.party ∈ u.1.2.1) (Rel := fun a b => b = a ∧ h.party ∉ a.1.2.1)
    (fun x u lost r m => by
      rcases truly_moves (loads := loads) (Q := Q) x u r m with e | ⟨i, -, e, -⟩ <;> rw [e]
      exacts [lost, List.mem_cons_of_mem _ lost])
    (call_step (loads := loads) (c := c) (Q := Q)) p (s := outset T J F) (t := outset T J F) ⟨rfl, List.not_mem_nil⟩
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, v, y⟩ ⟨f', v', y'⟩ e
  by_cases q : #v.2.1.toFinset < T ∧ lead N v.2.1.toFinset = h.party
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  obtain ⟨a₀, a₁, -⟩ := e.resolve_left fun k => (Plays.mem_honest.1 (q.2 ▸ (Plays.lead_mem room most q.1).1)).2 (List.mem_toFinset.2 k)
  cases a₀; cases a₁
  refine ((congrArg (· * _) (ind_pos q)).trans (one_mul _)).trans_le ?_
  simp only [win, Rounds.cells, via_map, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun won => ⟨q.2, won⟩
omit A in
attribute [local irreducible] Moulin.Engine.crs near outset won in
theorem lays : Lays := fun T N J loads E F c n Q A pos room most => by
  rw [forge_eq]
  refine le_trans (mean_mono _ fun s _ => ?_) ((mean_sum ..).trans (sum_congr rfl fun h _ => (near_eq A).symm)).le
  refine le_trans (mean_mono _ fun r m => ?_) ((mean_sum ..).le.trans (sum_le_sum fun h _ => share_le (h := h) room most _))
  have few : #r.2.1.2.1.toFinset < T := lawWith_inv (Inv := fun u : Low T J F => #u.1.2.1.toFinset < T)
    (fun x u few r m => by
      rcases truly_moves (loads := loads) (Q := Q) x u r m with e | ⟨i, -, e, l⟩ <;> rw [e]
      exacts [few, (List.toFinset_card_le _).trans_lt l])
    _ (by unfold outset; exact pos) r m
  have lt := (Plays.lead_mem room most few).2
  let k : Seat N := ⟨_, lt.trans_le room⟩
  refine le_trans ?_ (single_le_sum (f := fun h : Seat N => ind (#r.2.1.2.1.toFinset < T ∧ lead N r.2.1.2.1.toFinset = h.party) *
    win (bottom J) (cells J (won T J F c r.1.1 r.2.1)) r.2.2) (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ k, lt⟩))
  rw [ind_pos ⟨few, Fin.ext (Net.party_val most k).symm⟩, one_mul]
end Graupel.Adaptive.Keygen.ManyRounds
