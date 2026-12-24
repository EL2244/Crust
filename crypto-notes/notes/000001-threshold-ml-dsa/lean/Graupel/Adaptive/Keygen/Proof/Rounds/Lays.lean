import Graupel.Adaptive.Keygen.Proof.Rounds.Plan
import Graupel.Adaptive.Keygen.Proof.Net.Splits
import Graupel.Adaptive.Keygen.Proof.Wire.Lays
/-! # All rounds on real messages: a win lies in the game of the least party that never falls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (Cp win)
open Graupel.Keygen.Links.Counts (step_moves)
open Graupel.Keygen.Whole (honest lead)
open Moulin.Engine (Crs distM)
open Net (Seat Base)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first fallen_corrupt signing_corrupt)
open scoped ENNReal
set_option exponentiation.threshold 600

/-! ## Programs that make calls of one kind -/
section
variable {Q α β : Type} {R : Q → Type} (G : Q → Prop)
/-- All calls meet G, and all results meet P. -/
def Calm (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Calm P (k b)
  | .ask x k => G x ∧ ∀ r, Calm P (k r)
variable {G}
theorem Calm.bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (e : Calm G (fun _ => True) p) (k : ∀ a, Calm G P (f a)) :
    Calm G P (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw l g ih => exact fun b => ih b (e b)
  | ask x g ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem Calm.map {P : β → Prop} {p : Prog Q R α} {f : α → β} (e : Calm G (fun _ => True) p) (k : ∀ a, P (f a)) : Calm G P (f <$> p) :=
  e.bind k
theorem Calm.each {m : ℕ} {f : Fin m → Prog Q R α} (e : ∀ i, Calm G (fun _ => True) (f i)) : Calm G (fun _ => True) (each m f) := by
  induction m with
  | zero => trivial
  | succ m ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).bind fun _ => trivial
theorem Calm.ite {P : α → Prop} {b : Prop} [Decidable b] {p p' : Prog Q R α} (e : Calm G P p) (e' : Calm G P p') :
    Calm G P (if b then p else p') := by split_ifs <;> assumption
theorem Calm.elim {P : α → Prop} {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (e : Calm G P p) (e' : ∀ b, Calm G P (f b)) :
    Calm G P (o.elim p f) := by cases o; exacts [e, e' _]
theorem Calm.run {σ τ : Type} {g : (x : Q) → σ → PMF (R x × σ)} {g' : (x : Q) → τ → PMF (R x × τ)} {I : σ → τ → Prop}
    (step : ∀ x s t, G x → I s t → Cp (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (g x s) (g' x t)) {P : α → Prop} {p : Prog Q R α}
    (e : Calm G P p) {s t} (i : I s t) : Cp (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ I r.2 r'.2) (lawWith g p s) (lawWith g' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, e, i⟩
  | draw l k ih => exact Cp.same l fun b => ih b (e b) i
  | ask x k ih => exact Cp.bind (step x s t e.1 i) fun r r' q => q.1 ▸ ih r.1 (e.2 _) q.2
end
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  (s : Crs (Base N))

/-! ## The moves in the engine -/
theorem calm_tags (l i e d x) : Calm (·.isRight) (fun _ => True) (tags (own T J F s).tag l i e d x) :=
  .each fun _ => .ite ⟨rfl, fun _ => trivial⟩ trivial
theorem calm_tested (C l i e d x t) : Calm (·.isRight) (fun _ => True) (tested (own T J F s).tag C l i e d x t) :=
  .map (.each fun _ => .ite ⟨rfl, fun _ => trivial⟩ trivial) fun _ => trivial
theorem calm_toss (x) : Calm (·.isRight) (fun _ => True) ((own T J F s).toss x) := ⟨rfl, fun _ => trivial⟩
theorem calm_emit (u j i l ns d y) : Calm (·.isRight) (·.2.went = u.went) (emit (own T J F s) u j i l ns d y) := by
  unfold emit
  exact .bind (.elim trivial fun _ => .map (calm_toss ..) fun _ => trivial) fun x => .bind (.elim trivial fun _ => calm_tags ..) fun _ => rfl
theorem calm_moves (C) (x : Move T J F) (u) (late : ∀ y, x ≠ .late y) (pass : ∀ j i t, x ≠ .pass j i t) :
    Calm (·.isRight) (·.2.went = u.went) (moves n (own T J F s) C x u) := by
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩
  · exact (late _ rfl).elim
  · exact .ite rfl fun _ => rfl
  · exact .ite rfl (.bind (calm_toss s (.commit ..)) fun _ => .bind (calm_toss s (.commit ..)) fun _ =>
      .bind (calm_toss s (.commit ..)) fun _ => Eq.refl u.went)
  · refine .elim rfl fun ⟨y, e, ns⟩ => .ite rfl (.bind (.elim trivial fun _ => calm_tested ..) fun ok => .ite rfl
      (.bind (.elim trivial fun _ => ⟨rfl, fun _ => trivial⟩) fun x => .elim rfl fun x y => ?_))
    exact calm_emit ..
  · exact (pass _ _ _ rfl).elim
  · exact ⟨rfl, fun _ => rfl⟩
  · exact .ite ⟨rfl, fun _ => rfl⟩ rfl
  · rfl
  · exact .ite ⟨rfl, fun _ => rfl⟩ rfl

/-! ## The later rounds on both sides -/
variable (J) in
abbrev bottom := Keygen.Links.both (ground J) (Tosses.host (P := J.plan ∅) true)
variable (T J F) in
abbrev Low := Wire.Stage J.late T N F × Tab (Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key) × Tosses.State (J.plan ∅)
variable (loads) in
abbrev truly := under (bottom J) (below T J loads F)
variable (loads c h) in
abbrev close := under (bottom J) (within T J loads F c h)
/-- The two stages agree but for their first field, C is the set of fallen parties, and the parties of W wait. -/
def Alike (C : Finset Party) (W : Party → Prop) (a b : Low T J F) : Prop :=
  b.1.2 = a.1.2 ∧ b.2 = a.2 ∧ fallen T N F a.1.2.2.2.1 = C ∧ ∀ i, W i → (a.1.2.1 i).round = 21
variable {C : Finset Party} {W : Party → Prop}
theorem right_step (x) (a b : Low T J F) (r : x.isRight) (e : Alike C W a b) :
    Cp (fun r r' => r.1 = r'.1 ∧ Alike C W r.2 r'.2) (truly loads x a) (close loads c h x b) := by
  rcases x with x | z
  · cases r
  obtain ⟨v, y⟩ := a
  obtain ⟨v', _⟩ := b
  obtain ⟨e₁, rfl, e₂⟩ := e
  simp only [under, below, within, lawWith_map, PMF.map_comp]
  exact Cp.maps _ fun _ _ => ⟨rfl, e₁, rfl, e₂⟩
theorem answer_named (x : Wire.Call J.late T N F) (b b' v) : Wire.answer J.late T N loads F (.inl x) (b', v) =
    (fun r => (r.1, b', r.2.2)) <$> Wire.answer J.late T N loads F (.inl x) (b, v) := by
  obtain ⟨s, w, g, l⟩ := v
  cases x <;> rw [Wire.answer, Wire.answer] <;> (try dsimp only) <;> (try split_ifs) <;> first | rfl | (rw [Functor.map_map])
/-- A call other than a fall keeps the fallen parties and those that wait. -/
theorem answer_still {x : Wire.Call J.late T N F} (nf : ∀ i, x ≠ .fall i) (v : Wire.Stage J.late T N F) : Leaves (fun r =>
    fallen T N F r.2.2.2.2.1 = fallen T N F v.2.2.2.1 ∧ ∀ i, (v.2.1 i).round = 21 → (r.2.2.1 i).round = 21)
      (Wire.answer J.late T N loads F (.inl x) v) := by
  obtain ⟨b, s, w, g, l⟩ := v
  rcases x with x | z | x | ⟨i, o⟩ | i | z | _ <;> rw [Wire.answer] <;> (try dsimp only) <;> (try split_ifs with op) <;>
    try first | exact ⟨rfl, fun _ => id⟩ | exact fun _ => ⟨rfl, fun _ => id⟩ | exact (nf _ rfl).elim
  · refine Hop.leaves_bind (Wire.Laying.signing_leaves _ _) fun _ e => ⟨e.resolve_right ?_, fun _ => id⟩
    rintro ⟨_, rfl, -⟩; exact op
  · rcases step_moves (T := T) (N := N) (loads := loads) (s i) o with q | ⟨low, -⟩
    · rw [q]; exact ⟨rfl, fun j e => by simpa only [update_eq_self] using e⟩
    · exact Hop.leaves_map _ fun y => ⟨Wire.Laying.stores_fallen .., fun j e =>
      (congrArg (·.round) (update_of_ne (by rintro rfl; exact absurd (e ▸ low) (by decide)) _ s)).trans e⟩
theorem leaves_cells {α : Type} {P : α → Prop} {p : Wire.Code J.late α} (e : Leaves P p) (y) :
    ∀ r ∈ (lawWith (bottom J) (cells J p) y).support, P r.1 := lawWith_leaves (Plays.leaves_via _ e) y
theorem late_step {x : Wire.Call J.late T N F} (nf : ∀ i, x ≠ .fall i) (ns : ∀ j y, x ≠ .seat j y) (a b : Low T J F) (e : Alike C W a b) :
    Cp (fun r r' => r.1 = r'.1 ∧ Alike C W r.2 r'.2) (truly loads (.inl x) a) (close loads c h (.inl x) b) := by
  obtain ⟨⟨m, v⟩, y⟩ := a
  obtain ⟨⟨m', v'⟩, y'⟩ := b
  obtain ⟨a₁, a₂, e₁, e₂⟩ := e
  dsimp only at a₁ a₂
  subst v' y'
  have one : below T J loads F (.inl x) (m, v) = cells J (Wire.answer J.late T N loads F (.inl x) (m, v)) := by
    cases x <;> first | rfl | exact (ns _ _ rfl).elim
  have two : within T J loads F c h (.inl x) (m', v) = cells J (Wire.answer J.late T N loads F (.inl x) (m', v)) := by
    cases x <;> first | rfl | exact (ns _ _ rfl).elim | exact (nf _ rfl).elim
  rw [truly, close, under, under, one, two, answer_named x m m', cells, cells, via_map, lawWith_map, PMF.map_comp]
  exact Cp.maps _ fun r q => have := leaves_cells (answer_still nf (m, v)) _ r q
    ⟨rfl, rfl, rfl, this.1.trans e₁, fun i w => this.2 i (e₂ i w)⟩
/-- The answer to a fall. -/
theorem answer_fall (i) (b s w g l) : Wire.answer J.late T N loads F (.inl (.fall i)) (b, s, w, g, l) =
    pure (if i.val < N ∧ #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g then
      (some (s i, g.state i), b, s, w, { g with log := g.log.add (.corrupt i) }, l) else (none, b, s, w, g, l)) := by
  rw [Wire.answer, signing_corrupt]
  by_cases far : N ≤ i.val
  · rw [if_pos far, if_neg fun e => e.1.not_ge far]; rfl
  · rw [if_neg far]; simp only [not_le.1 far, true_and]; split_ifs <;> rfl

/-- A call that both sides answer with no draw. -/
theorem both_pure {α : Type} {x : Wire.Call J.late T N F} {v v' w w' y a a'} {f : x.Ans J.late T N F → α} {Rel : α × Low T J F → α × Low T J F → Prop}
    (e : below T J loads F (.inl x) v = pure (a, w)) (e' : within T J loads F c h (.inl x) v' = pure (a', w')) (r : Rel (f a, w, y) (f a', w', y)) :
    Cp Rel (lawWith (truly loads) (f <$> (own T J F s).later x) (v, y)) (lawWith (close loads c h) (f <$> (own T J F s).later x) (v', y)) := by
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((lawWith_map ..).trans (congrArg _ ((lawWith_call ..).trans (congrArg (PMF.map _ <| lawWith _ · y) e))))
    ((lawWith_map ..).trans (congrArg _ ((lawWith_call ..).trans (congrArg (PMF.map _ <| lawWith _ · y) e'))))) ?_
  exact Coupled.map (Coupled.map (Coupled.pure r))

/-! ## One move -/
variable (T J F) in
abbrev Top := (Front J × Finset Party) × Low T J F
variable (h) in
def Joined (a b : Top T J F) : Prop := b.1 = a.1 ∧ h.party ∉ a.1.2 ∧ Alike a.1.2 (a.1.1.went · = none) a.2 b.2
theorem move_step (hN : N ≤ 128) (x : Move T J F) (a b : Top T J F) (e : Joined h a b) :
    Cp (fun r r' => h.party ∈ fallen T N F r.2.2.1.2.2.2.1 ∨ r.1 = r'.1 ∧ Joined h r.2 r'.2)
      (under (truly loads) (tracked n (own T J F s)) x a) (under (close loads c h) (tracked n (own T J F s)) x b) := by
  obtain ⟨⟨u, C⟩, a⟩ := a
  obtain ⟨_, b⟩ := b
  obtain ⟨rfl, safe, e⟩ := e
  dsimp only at safe e
  refine Coupled.map ?_
  rw [tracked, lawWith_map, lawWith_map]
  refine Coupled.map ?_
  dsimp only
  have calm (late : ∀ y, x ≠ .late y) (pass : ∀ j i t, x ≠ .pass j i t) :=
    Calm.run (right_step (loads := loads) (c := c) (h := h)) (calm_moves (n := n) s C x u late pass) e
  have plain {y : Wire.Call J.late T N F} (nf : ∀ i, y ≠ .fall i) (ns : ∀ j z, y ≠ .seat j z) :
      Cp (fun r r' => r.1 = r'.1 ∧ r.1.2 = u ∧ Alike C (u.went · = none) r.2 r'.2)
        (lawWith (truly loads) ((·, u) <$> (own T J F s).later y) a) (lawWith (close loads c h) ((·, u) <$> (own T J F s).later y) b) := by
    rw [lawWith_map, lawWith_map]
    refine Coupled.map ?_
    exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (lawWith_call ..) (lawWith_call ..))
      ((late_step nf ns a b e).imp fun r r' q => ⟨congrArg (·, u) q.1, rfl, q.2⟩)
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩
  case late =>
    rcases x with x | z | x | ⟨i, _ | _⟩ | i | z | _
    case fall =>
      obtain ⟨⟨m, v, w, g, l⟩, y⟩ := a
      obtain ⟨⟨m', v'⟩, y'⟩ := b
      obtain ⟨a₁, a₂, a₃, e₂⟩ := e
      dsimp only at a₁ a₂ a₃
      subst v' y' C
      have ans (m) := congrArg (cells J) (answer_fall (loads := loads) i m v w g l)
      by_cases z : i.val < N ∧ #(fallen T N F g) + 1 < T ∧ i ∉ fallen T N F g <;> by_cases q : i = h.party
      · exact both_pure s ((ans m).trans (congrArg (cells J <| pure ·) (if_pos z))) (congrArg (cells J) (if_pos q))
          (.inl ((fallen_corrupt g i).symm ▸ mem_insert.2 (.inl q.symm)))
      · exact both_pure s ((ans m).trans (congrArg (cells J <| pure ·) (if_pos z)))
          ((congrArg (cells J) (if_neg q)).trans ((ans m').trans (congrArg (cells J <| pure ·) (if_pos z))))
          (.inr ⟨rfl, rfl, fun m => (mem_insert.1 m).elim (q ·.symm) safe, rfl, rfl, fallen_corrupt g i, e₂⟩)
      · exact both_pure s ((ans m).trans (congrArg (cells J <| pure ·) (if_neg z))) (congrArg (cells J) (if_pos q))
          (.inr ⟨rfl, rfl, safe, rfl, rfl, rfl, e₂⟩)
      · exact both_pure s ((ans m).trans (congrArg (cells J <| pure ·) (if_neg z)))
          ((congrArg (cells J) (if_neg q)).trans ((ans m').trans (congrArg (cells J <| pure ·) (if_neg z))))
          (.inr ⟨rfl, rfl, safe, rfl, rfl, rfl, e₂⟩)
    case seat => exact Coupled.pure (.inr ⟨rfl, rfl, safe, e⟩)
    case order.begin =>
      show Cp _ (lawWith _ ((u.went i).elim _ _) _) (lawWith _ ((u.went i).elim _ _) _)
      cases u.went i
      · exact Coupled.pure (.inr ⟨rfl, rfl, safe, e⟩)
      · refine (plain (y := .order ..) nofun nofun).imp ?_
        rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, rfl, q⟩; exact .inr ⟨rfl, rfl, safe, q⟩
    all_goals
      first | refine (plain (y := .move _) nofun nofun).imp ?_ | refine (plain (y := .stream _) nofun nofun).imp ?_
            | refine (plain (y := .hash _) nofun nofun).imp ?_ | refine (plain (y := .order ..) nofun nofun).imp ?_
            | refine (plain (y := .look _) nofun nofun).imp ?_
      rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, rfl, q⟩; exact .inr ⟨rfl, rfl, safe, q⟩
  case pass =>
    show Cp _ (lawWith _ (Option.elim _ _ _) _) (lawWith _ (Option.elim _ _ _) _)
    generalize Option.bind _ _ = y
    rcases y with _ | ⟨y, k⟩
    · exact Coupled.pure (.inr ⟨rfl, rfl, safe, e⟩)
    dsimp only [Option.elim_some]
    split_ifs with l
    · exact Coupled.pure (.inr ⟨rfl, rfl, safe, e⟩)
    refine (Calm.run (right_step (loads := loads) (c := c) (h := h)) (calm_tested s C _ j _ _ _ t) e).seq ?_
    rintro ⟨ok, ⟨m, v, w, g, l'⟩, z⟩ ⟨ok', ⟨m', v'⟩, z'⟩ ⟨a₀, -, a₁, a₂, a₃, e₂⟩
    dsimp only at a₀ a₁ a₂ a₃ ⊢
    subst ok' v' z' C
    split_ifs
    swap
    · exact Coupled.pure (.inr ⟨rfl, rfl, safe, rfl, rfl, rfl, e₂⟩)
    obtain ⟨live, new⟩ := not_or.1 l
    have waits (x) (k) (q : update u.went j.party (some (u.lines j i, y.dg)) k = none) : (update v j.party x k).round = 21 := by
      have ne : k ≠ j.party := by rintro rfl; rw [update_self] at q; cases q
      rw [update_of_ne ne] at q ⊢; exact e₂ k q
    by_cases q : j.party = h.party
    · refine both_pure s (x := .seat j.party (rows s j k)) (a' := ()) (w' := (true, update v j.party _, w, g, l')) rfl ((if_pos q).trans ?_)
        (.inr ⟨rfl, rfl, safe, rfl, rfl, rfl, waits _⟩)
      rw [q]; rfl
    · refine both_pure s (x := .seat j.party (rows s j k)) (a' := ()) (w' := (m', update v j.party _, w, g, l')) rfl ((if_neg q).trans ?_)
        (.inr ⟨rfl, rfl, safe, rfl, rfl, rfl, waits _⟩)
      exact congrArg (fun y => cells J (pure ((), m', y, w, g, l'))) (if_pos ⟨nofun, Plays.mem_honest.2 ⟨(Net.party_val hN j).trans_lt j.2, live⟩,
        q, e₂ _ (Option.not_isSome_iff_eq_none.1 new)⟩)
  all_goals
    refine (calm nofun nofun).imp ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, q, q'⟩
    exact .inr ⟨rfl, rfl, safe, by dsimp only at q ⊢; rw [q]; exact q'⟩

/-! ## The sum over the parties -/
/-- The fallen parties stay fallen, and they stay fewer than T. -/
theorem truly_moves (x) (a : Low T J F) : ∀ r ∈ (truly loads x a).support, fallen T N F a.1.2.2.2.1 ⊆ fallen T N F r.2.1.2.2.2.1 ∧
    (#(fallen T N F a.1.2.2.2.1) < T → #(fallen T N F r.2.1.2.2.2.1) < T) := fun r m => by
  obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases x with x | z
  · cases x
    case seat => rw [mem_lawWith_pure.1 q]; exact ⟨Subset.rfl, id⟩
    all_goals exact leaves_cells (Wire.Laying.answer_moves (.inl _) a.1) _ y q
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; exact ⟨Subset.rfl, id⟩
variable (c) in
/-- The chance that the forgery f wins on the last state. -/
def winning (f : Forgery types) (a : Low T J F) : ℝ≥0∞ := win (bottom J) (cells J (((∃ i, (a.1.2.1 i).round = 32) ∧ ·) <$>
  Wire.onAsk J.late (onQuery ((model F T N).forged 4 (c.new T N F a.1.2.2.2.2) f a.1.2.2.2.1)))) a.2
variable (T J F) in
def outset : Top T J F := ((.start J, ∅), first T J F, fun _ => none, .init _)
variable (A : Adversary T J F)
omit s in
attribute [local irreducible] Moulin.Engine.crs in
theorem forge_eq : .ofReal (forge T J loads F c n A) = mean (distM 0 Moulin.Engine.crs) fun s =>
    mean (lawWith (under (truly loads) (tracked n (own T J F s))) (A s) (outset T J F)) fun r => winning c r.1 r.2.2 := by
  have swap : .ofReal (forge T J loads F c n A) = win (bottom J) (opened T J loads F c n A) (fun _ => none, .init _) := by
    rw [forge, Env.ofReal_pr, Env.law_true]
    refine (mean_pure ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ?_))
    refine Eq.trans ?_ (congrArg (mean · _) (lawWith_abs (h := under (ground J) fun
      | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) (h' := bottom J) Prod.swap (fun x u => ?_)
      (opened T J loads F c n A) (Tosses.State.init _, fun _ => none)))
    · rw [mean_map]; rfl
    · rcases x with z | x <;> simp only [under, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp, Keygen.Links.both] <;> rfl
  rw [swap, win, opened]
  refine (Net.mean_draws ..).trans (congrArg _ (funext fun s => (mean_lawWith_seq ..).trans ?_))
  exact (mean_lawWith_serve ..).trans (mean_lawWith_serve ..)
omit s in
attribute [local irreducible] Moulin.Engine.crs in
theorem near_eq : win (bottom J) (near T J loads F c n h A) (fun _ => none, .init _) = mean (distM 0 Moulin.Engine.crs) fun s =>
    mean (lawWith (under (close loads c h) (tracked n (own T J F s))) (A s) (outset T J F)) fun r =>
      win (bottom J) (cells J ((host T J loads F c h).last r.1 r.2.2.1)) r.2.2.2 := by
  rw [win, near]
  refine (Net.mean_draws ..).trans (congrArg _ (funext fun s => (mean_lawWith_seq ..).trans ?_))
  exact (mean_lawWith_serve ..).trans (mean_lawWith_serve ..)
theorem share_le (room : T ≤ N) (most : N ≤ 128) :
    (mean (lawWith (under (truly loads) (tracked n (own T J F s))) (A s) (outset T J F)) fun r =>
      ind (#(fallen T N F r.2.2.1.2.2.2.1) < T ∧ lead N (fallen T N F r.2.2.1.2.2.2.1) = h.party) * winning c r.1 r.2.2) ≤
    mean (lawWith (under (close loads c h) (tracked n (own T J F s))) (A s) (outset T J F)) fun r =>
      win (bottom J) (cells J ((host T J loads F c h).last r.1 r.2.2.1)) r.2.2.2 := by
  have run := Keygen.Whole.Mirror.run (Lost := fun u : Top T J F => h.party ∈ fallen T N F u.2.1.2.2.2.1) (Rel := Joined h)
    (fun x u lost r m => by
      obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun a : Low T J F => h.party ∈ fallen T N F a.1.2.2.2.1) (fun x a i r m => (truly_moves x a r m).1 i) _ lost y q)
    (move_step (loads := loads) (c := c) (n := n) s most) (A s) (s := outset T J F) (t := outset T J F)
    ⟨rfl, notMem_empty _, rfl, rfl, fallen_first, fun _ _ => rfl⟩
  refine (run _ _ (fun _ => mul_le_one' (ind_le_one _) (Channels.win_le_one ..)) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨f, u, ⟨m, v⟩, y⟩ ⟨f', u', ⟨m', v'⟩, y'⟩ e
  by_cases q : #(fallen T N F v.2.2.1) < T ∧ lead N (fallen T N F v.2.2.1) = h.party
  swap
  · exact (mul_eq_zero_of_left (ind_neg q) _).le.trans zero_le
  obtain ⟨a₀, -, -, a₁, a₂, -⟩ := e.resolve_left (Plays.mem_honest.1 (q.2 ▸ (Plays.lead_mem room most q.1).1)).2
  dsimp only at a₀ a₁ a₂ ⊢
  subst f' v' y'
  refine ((congrArg (· * _) (ind_pos q)).trans (one_mul _)).trans_le ?_
  simp only [win, host, Wire.cellHost, Wire.verdict, Wire.onAsk, cells, via_map, mean_lawWith_map]
  exact mean_mono _ fun r _ => ind_mono fun won => ⟨q.2, won⟩
omit s A in
attribute [local irreducible] Moulin.Engine.crs near winning outset in
theorem lays : Lays := fun T N J loads E F c n A pos room most => by
  rw [forge_eq]
  refine le_trans (mean_mono _ fun s _ => ?_) ((mean_sum ..).trans (sum_congr rfl fun h _ => (near_eq A).symm)).le
  refine le_trans (mean_mono _ fun r m => ?_) ((mean_sum ..).le.trans (sum_le_sum fun h _ => share_le (h := h) s A room most))
  have few : #(fallen T N F r.2.2.1.2.2.2.1) < T := lawWith_inv (Inv := fun u : Top T J F => #(fallen T N F u.2.1.2.2.2.1) < T)
    (fun x u few r m => by
      obtain ⟨y, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact lawWith_inv (Inv := fun a : Low T J F => #(fallen T N F a.1.2.2.2.1) < T) (fun x a i r m => (truly_moves x a r m).2 i) _ few y q)
    _ (by unfold outset; exact (congrArg card fallen_first).trans_lt pos) r m
  have lt := (Plays.lead_mem room most few).2
  let k : Seat N := ⟨_, lt.trans_le room⟩
  refine le_trans ?_ (single_le_sum (f := fun h : Seat N => ind (#(fallen T N F r.2.2.1.2.2.2.1) < T ∧
    lead N (fallen T N F r.2.2.1.2.2.2.1) = h.party) * winning c r.1 r.2.2) (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ k, lt⟩))
  rw [ind_pos ⟨few, Fin.ext (Net.party_val most k).symm⟩, one_mul]
end Graupel.Adaptive.Keygen.Rounds
