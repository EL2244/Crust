import Graupel.Proof.OneMore.UpPack
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: a packed list holds valid signatures with different commitments -/
noncomputable section
namespace Graupel.Turns.Keys.Strong
open Classical Function Common Common.Threshold
open Common (Layer)
open Graupel.LastMessage (Does sideOk)
open Graupel.Proof.Sign (Yields Valid yields_verify yields_recompute)
open Graupel.Proof.Sign.Low (Gives gives_all trueTop yields_exact yields_mapM unpack_nil)
open Graupel.Proof.Hops.Core (highOf)
open Graupel.OneMore (High unpacks)

/-! ## Exact replies through a layer with stages -/
section
variable {I Q α I' Q' α' D D' Z β ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
/-- Under replies that meet ok', the layer shows a view that meets J, gives replies that meet ok, and turns an output that
meets P into one that meets P'. -/
structure Exact (L : Layer I R α I' R' α') (ok : (x : Q) → R x → Prop) (ok' : (y : Q') → R' y → Prop) (J : I → Prop) (i : I')
    (P : α → Prop) (P' : α' → Prop) : Prop where
  first : Gives (sideOk ok') (fun y => J y.1) (L.first i)
  host : ∀ x s, Gives (sideOk ok') (fun r => ok x r.1) (L.host x s)
  last : ∀ a s, P a → Gives (sideOk ok') P' (L.last a s)
variable {L : Layer I R α I' R' α'} {ok : (x : Q) → R x → Prop} {ok' : (y : Q') → R' y → Prop} {J : I → Prop} {i : I'} {P : α → Prop}
  {P' : α' → Prop} {o : Q → Bool} {no : (x : Q) → R x}
theorem Exact.run (h : Exact L ok ok' J i P P') {A} (u : ∀ y, J y → Gives ok P (A y)) : Gives ok' P' (L.run A i) :=
  Gives.run L (h.first.mono fun _ => u _) h.host h.last
theorem gives_via {W : D → Type} {T : β → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Gives (sideOk ok') T p) :
    Gives (sideOk (sideOk ok')) T (p.via fun
      | .inl x => (call (Sum.inl (Sum.inl x)) : Prog ((Q' ⊕ D) ⊕ Z) (Two (Two R' W) V) _) | .inr z => call (Sum.inr z)) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z <;> exact ⟨trivial, fun r u => ih r (h.2 r u)⟩
theorem Exact.passing (h : Exact L ok ok' J i P P') (free : ∀ x, ¬ o x → ok x (no x)) {lost} (l : P' lost) {down : D → D'} {move} :
    Exact (Tamper.passing L o no lost down move) (sideOk ok) (sideOk ok') J i P P' := by
  refine ⟨(gives_via h.first).map fun _ => id, fun x s => ?_, fun a s u => ?_⟩
  · rcases x with x | d
    swap; · exact gives_all _ fun _ => trivial
    exact .ite (fun _ => (gives_via (h.host x s.2)).map fun _ => id) fun n => free x fun u => n (.inr u)
  · obtain ⟨_ | b, s⟩ := s
    exacts [l, (gives_via (h.last a s u)).map fun _ v => by cases b; exacts [l, v]]
theorem Exact.relayed [Nonempty ρ'] (h : Exact L ok ok' J i P P') (free : ∀ x, ¬ o x → ok x (no x)) {shown} {up : ρ' → ρ} {store} :
    Exact (IdealKeygen.relayed (D := D) L o no shown up store) (sideOk ok) (sideOk ok') (fun y => ∃ x, J x ∧ y = shown x) i P P' := by
  refine ⟨((gives_via h.first).map (P' := fun y => ∃ x, J x ∧ y.1 = shown x) fun y u => ⟨y.1, u, rfl⟩).map fun _ => id,
    fun x s => ?_, fun a s u => gives_via (h.last a s.2 u)⟩
  rcases x with x | d
  swap; · exact gives_all _ fun _ => trivial
  exact .ite (fun _ => (gives_via (h.host x s.2)).map fun _ => id) fun n => free x fun u => n (.inr u)
/-- Both calls at once, for a mark that covers each call on which ok says something. -/
theorem Exact.staged [Nonempty ρ'] (h : Exact L ok ok' J i P P') (free : ∀ x r, ¬ o x → ok x r) {lost} (l : P' lost) {down : D → D'} {move}
    {D₀ : Type} {no' shown} {up : ρ' → ρ} {store} : Exact (IdealKeygen.relayed (D := D₀) (Tamper.passing L o no lost down move)
      (onBelow o) no' shown up store) (sideOk (sideOk ok)) (sideOk (sideOk ok')) (fun y => ∃ x, J x ∧ y = shown x) i P P' :=
  (h.passing (fun x => free x _) l).relayed fun | .inl x, n => free x _ n | .inr _, _ => trivial
end

/-! ## The layer packing -/
section
variable {Aux Mark O D : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {o : Origin} {ora : (z : Oracle) → Prog O RO z.Ans}
  {v : Bytes → Out} {ok : (x : (Move S ⊕ D) ⊕ o.Choice) → Reply o (Move.Reply (S := S)) D x → Prop}
theorem sound_packing (exact : ∀ (P : Forgery (terms Aux Mark) → Prop) y, Yields (Gives (sideOk (V := Nothing) ok) P)
    ((ora (.H y)).via fun z => call (Sum.inl (Sum.inl (Sum.inl (Move.oracle z))))) (v y)) (n) (B : Player o S D (Many Aux Mark)) (i) :
    Gives ok (fun f => Sign.Low.Sound v i.1.pk (some (f.msg, f.sig))) ((packing D S o ora n).run B i) := by
  refine Does.map (Gives.serve (ok := sideOk ok) (P := fun f : Forgery (terms Aux Mark) => Sign.Low.Sound v i.1.pk (some (f.msg, f.sig)))
    (fun x T => ?_) ?_ _) fun _ => id
  · rcases x with x | z
    exacts [⟨trivial, fun _ => id⟩, z.elim]
  have keep (p : Prog _ (Reply o (Move.Reply (S := S)) D) (Many Aux Mark)) : Gives (sideOk ok) (fun r => r.2 = i.1.pk)
      (p.serve (packing D S o ora n).host i.1.pk) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih
    | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
  refine (keep (B i)).bind ?_
  rintro ⟨a, _⟩ rfl
  let H (y : Bytes) : Prog _ (Two (Reply o (Move.Reply (S := S)) D) Nothing) Out :=
    (ora (.H y)).via fun z => call (Sum.inl (Sum.inl (Sum.inl (Move.oracle z))))
  have acc (P) (s : Sig) : Yields (Gives (sideOk ok) P) (accepts H 55 i.1.pk a.2.1 s) (Valid v i.1.pk (a.2.1, s) ∧ weight s.h ≤ 55) :=
    (yields_verify (exact P) _ _ _).bind (.pure _)
  have all (P) := yields_mapM (f' := fun s => (Valid v i.1.pk (a.2.1, s) ∧ weight s.h ≤ 55, highOf v i.1.pk s, s))
    (f := fun s => do pure (← accepts H 55 i.1.pk a.2.1 s, (← recompute H i.1.pk a.2.1 s).2.1, s))
    (fun s => (acc P s).bind ((yields_recompute (exact P) _ _ _).bind (.pure _))) (a.2.2.take n)
  refine (all _ _).mpr ?_
  rintro _ ⟨⟩
  dsimp only
  split_ifs with c
  swap; · rw [unpack_nil]; exact ⟨nofun, .nil⟩
  have each (e : High × Sig) (m : e ∈ ((a.2.2.take n).map fun s =>
      (Valid v i.1.pk (a.2.1, s) ∧ weight s.h ≤ 55, highOf v i.1.pk s, s)).map (·.2)) :
      Valid v i.1.pk (a.2.1, e.2) ∧ weight e.2.h ≤ 55 ∧ e.1 = highOf v i.1.pk e.2 := by
    obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
    have := c.1 d md
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 md
    exact ⟨this.1, this.2, rfl⟩
  rw [unpacks _ fun e m => (congrArg List.length (each e m).1.2).trans (length_take48 _)]
  refine ⟨each, ?_⟩
  have d := c.2
  simp only [List.map_map, comp_def] at d ⊢
  exact d
theorem light_packing (n) (B : Player o S D (Many Aux Mark)) (i) :
    Leaves (fun f : Forgery (terms Aux Mark) => weight f.sig.h ≤ 55) ((packing D S o ora n).run B i) :=
  Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun _ _ _ => leaves_map _ fun _ => by simp [weight]) i
end

/-! ## The layers down to the sums -/
namespace Tokens
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
variable (v : Bytes → Out) (rho : Key) (A : Mat)
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps}
def trueCall : (x : Tokens.Call C S) → x.Reply → Prop | .ora (.inl z), y => trueTop v rho A z y | _, _ => True
def trueOp : (x : Tokens.Op C S) → x.Reply → Prop | .ora (.inl z), y => trueTop v rho A z y | _, _ => True
def trueSum : (x : Ask S) → x.Reply → Prop | .sum (.ora z) .., y => trueTop v rho A z y | _, _ => True
theorem trueAsk_eq {D D₀ ρ : Type} : trueAsk (S := S) (D := D) (D₀ := D₀) (ρ := ρ) v rho A = sideOk (sideOk (trueSum v rho A)) := by
  funext x y; rcases x with ((_ | ⟨_ | _ | _ | _ | _ | _ | _, _, _⟩ | _ | _ | _) | _) | _ <;> rfl
variable (R : Rosters S) (N : Tokens.Links S) (P : Sign.Output → Prop)
theorem exact_control (i) : Exact (Whole.Wide.Tokens.control R N C Sign.Output) (trueCall v rho A) (trueOp v rho A) (· = (i.1.toPublic, i.2)) i P
    fun y => P y.1 := by
  refine ⟨rfl, fun x s => ?_, fun _ _ u => u⟩
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
theorem exact_handed (i) : Exact (Whole.Wide.Tokens.toHanded R N C Sign.Output) (trueOp v rho A) (trueSum v rho A) (·.1.toPublic = i.1) i
    (fun y => P y.1) P := by
  refine ⟨⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩, fun x s => ?_, fun _ _ u => u⟩
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
end
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party)
def trueMove : (x : Move (Whole.scheme F Z)) → Whole.Moves F Z x → Prop | .oracle (.inl (.H y)), r => r = v y | _, _ => True
theorem exact_silent (i) (pk) : Exact (WithTokens.silent F Z C) (trueMove v F Z) (trueCall v i.1.rho A)
    (·.1.pk = ⟨i.1.rho, A, high i.1.T⟩) i (fun f => Sign.Low.Sound v pk (some (f.msg, f.sig))) (Sign.Low.Sound v pk) := by
  refine ⟨⟨trivial, fun M e => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ _ _ => ?_⟩⟩⟩, fun x s => ?_, fun f s u => ?_⟩
  · obtain rfl : M = A := e rfl
    rfl
  · rcases x with (z | z) | _ | _ | _
    · cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
    all_goals exact gives_all _ fun _ => trivial
  · show Sign.Low.Sound _ _ (if _ then _ else _)
    split_ifs; exacts [u, nofun]
attribute [local irreducible] Does Layer.run in
theorem packed : Packed := fun E F Z o C n B => by
  refine ⟨light_packing n B, fun v A i => ?_⟩
  have a (j P) (l : P none) : Exact (toHanded F Z o C) (sideOk (sideOk (trueOp v i.1.rho A))) (sideOk (sideOk (trueSum v i.1.rho A)))
      (fun y => ∃ x, x.1.toPublic = j.1 ∧ y = id x) j (fun y => P y.1) P := by
    unfold toHanded both
    refine Exact.staged (ρ' := Halves) (exact_handed ..) (fun x _ n => ?_) l
    cases x <;> first | exact (n rfl).elim | trivial
  have b (j P) (l : P none) : Exact (control F Z o C) (sideOk (sideOk (trueCall v i.1.rho A))) (sideOk (sideOk (trueOp v i.1.rho A)))
      (fun y => ∃ x, x = (j.1.toPublic, j.2) ∧ y = id x) j P fun y => P y.1 := by
    unfold control both
    refine Exact.staged (ρ' := Halves) (exact_control ..) (fun x _ n => ?_) l
    cases x <;> first | exact (n rfl).elim | trivial
  have c (j pk) : Exact (toWide F Z o C) (sideOk (sideOk (trueMove v F Z))) (sideOk (sideOk (trueCall v j.1.rho A)))
      (fun y => ∃ x, x.1.pk = ⟨j.1.rho, A, high j.1.T⟩ ∧ y = (WithTokens.dealt F Z C).hide x) j
      (fun f => Sign.Low.Sound v pk (some (f.msg, f.sig))) (Sign.Low.Sound v pk) := by
    unfold toWide
    refine Exact.staged (ρ' := Halves) (exact_silent ..) (fun x _ n => ?_) ?_
    · cases x <;> first | exact (n rfl).elim | trivial
    · nofun
  rw [trueAsk_eq]
  refine (a i _ nofun).run ?_
  rintro k ⟨j, e, w⟩
  obtain rfl : j = k := w.symm
  refine (b _ _ nofun).run ?_
  rintro _ ⟨_, rfl, rfl⟩
  have := c (j.1.toPublic, j.2) ⟨i.1.rho, A, high i.1.T⟩
  rw [← e] at this ⊢
  refine this.run ?_
  rintro _ ⟨y, e, rfl⟩
  rw [← e]
  exact sound_packing (fun P y => yields_exact (fun _ => Iff.rfl) P) n B ((WithTokens.dealt F Z C).hide y)
end Tokens
end Graupel.Turns.Keys.Strong
