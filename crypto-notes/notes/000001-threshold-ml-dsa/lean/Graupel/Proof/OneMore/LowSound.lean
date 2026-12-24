import Graupel.Proof.LastMessage.QuietTool
import Graupel.Proof.OneMore.Plan
open Graupel.Proof.Two.Whole.Wide Graupel.Reductions
/-! # Graupel: under exact replies of the hash and of the matrix, a packed list holds valid signatures with distinct commitments -/
noncomputable section
namespace Graupel.Proof.Sign.Low
open Classical Function Graupel.Proof.Games Common Graupel.LastMessage
open Graupel.OneMore (unpack pack counting marked packing Unpacks High)
open Common (Layer)
open Graupel (Key)
open Graupel.Proof.Hops.Core (muOf highOf)
open Common (length_take48)
section
variable {I Q α σ I' Q' α' Z δ X β : Type} {R : Q → Type} {R' : Q' → Type}
/-- In each run whose replies meet ok, the output meets P. -/
abbrev Gives (ok : (x : Q) → R x → Prop) (P : α → Prop) (p : Prog Q R α) : Prop := Does ok (fun _ => True) P p
variable {ok : (x : Q) → R x → Prop} {ok' : (y : Q') → R' y → Prop} {P : α → Prop}
theorem gives_all (p : Prog Q R α) (h : ∀ a, P a) : Gives ok P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem Gives.stays {note : (x : Q) → R x → σ → σ} {p : Prog Q R α} (h : Gives ok P p) (s) : Stays ok note (fun a _ => P a) p s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact fun r u => ih r (h.2 r u) _
theorem Gives.serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (step : ∀ x s, Gives ok' (fun r => ok x r.1) (H x s))
    {p : Prog Q R α} (h : Gives ok P p) (s) : Gives ok' (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact (step x s).bind fun r u => ih r.1 (h.2 r.1 u) r.2
theorem Gives.run (L : Layer I R α I' R' α') {P' : α' → Prop} {A : I → Prog Q R α} {i}
    (first : Gives (sideOk ok') (fun y => Gives ok P (A y.1)) (L.first i))
    (host : ∀ x s, Gives (sideOk ok') (fun r => ok x r.1) (L.host x s))
    (last : ∀ a s, P a → Gives (sideOk ok') P' (L.last a s)) : Gives ok' P' (L.run A i) := by
  refine Does.map (Gives.serve (ok := sideOk ok') (fun x T => ?_)
    (first.bind fun y u => (Gives.serve host u y.2).bind fun r w => last r.1 r.2 w) _) fun _ => id
  rcases x with x | z
  · exact ⟨trivial, fun _ => id⟩
  · exact gives_all _ fun _ => trivial
theorem yields_exact {x : Q} {a : R x} (e : ∀ r, ok x r ↔ r = a) (P : δ → Prop) : Yields (Gives ok P) (call x) a := fun k =>
  propext ⟨fun h => h.2 a ((e a).2 rfl), fun h => ⟨trivial, fun r u => (e r).1 u ▸ h⟩⟩
theorem yields_mapM {ev : Prog Q R δ → X} {f : α → Prog Q R β} {f' : α → β} (h : ∀ a, Yields ev (f a) (f' a)) (l : List α) :
    Yields ev (l.mapM f) (l.map f') := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (.pure _))
end

/-- Each entry of the string is a valid signature with its commitment, and the commitments differ. -/
def Sound (v : Bytes → Out) (pk : PK) (o : Output) : Prop := ∀ f ∈ o, (∀ e ∈ unpack f.2.ct,
  Valid v pk (f.1, e.2) ∧ Common.weight e.2.h ≤ 55 ∧ e.1 = highOf v pk e.2) ∧ ((unpack f.2.ct).map (·.1)).Nodup
variable (v : Bytes → Out) (rho : Key) (A : Mat)
/-- The hash answers by v, and the matrix at rho is A. -/
def trueTop {E : Engine} : (z : Top) → z.Ans E → Prop
  | .inl (.inl (.inl (.h y))), o => o = v y
  | .inr (.a r), B => r = rho → B = A
  | _, _ => True

section
open Graupel Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (n : ℕ)
def trueMove : (x : Move (scheme F T N)) → Moves F T N x → Prop | .oracle (.H y), o => o = v y | _, _ => True
theorem unpack_nil : unpack [] = [] := List.eq_nil_of_length_eq_zero (by simp [unpack])
theorem sound_packing (un : Unpacks) (B : ManyAdversary F T N) (i : Graupel.Given E) :
    Gives (trueMove v F T N) (fun f => Sound v i.1.pk (some (f.msg, f.sig))) ((packing F T N n).run B i) := by
  refine Does.map (Gives.serve (ok := sideOk (trueMove v F T N)) (P := fun f : Forgery types => Sound v i.1.pk (some (f.msg, f.sig)))
    (fun x T => ?_) ?_ _) fun _ => id
  · rcases x with x | z
    · exact ⟨trivial, fun _ => id⟩
    · exact z.elim
  have keep (p : Prog (Move (scheme F T N)) (Moves F T N) Many) : Gives (sideOk (trueMove v F T N)) (fun r => r.2 = i.1.pk)
      (p.serve (packing F T N n).host i.1.pk) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact ih
    | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
  refine (keep (B i)).bind ?_
  rintro ⟨a, _⟩ rfl
  have hash (P : Forgery types → Prop) (y) : Yields (Gives (sideOk (V := Nothing) (trueMove v F T N)) P)
      (call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H y)))) (v y) := yields_exact (fun _ => Iff.rfl) P
  have acc (P) (s : Sig) : Yields (Gives (sideOk (V := Nothing) (trueMove v F T N)) P) (accepts (fun x =>
      call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) 55 i.1.pk a.2.1 s)
      (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55) := (yields_verify (hash P) _ _ _).bind (.pure _)
  have all (P) := yields_mapM (f' := fun s => (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55, highOf v i.1.pk s, s))
    (f := fun s => do
      pure (← accepts (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) 55 i.1.pk a.2.1 s,
        (← recompute (fun x => call (R := Two (Moves F T N) Nothing) (Sum.inl (.oracle (.H x)))) i.1.pk a.2.1 s).2.1, s))
    (fun s => (acc P s).bind ((yields_recompute (hash P) _ _ _).bind (.pure _))) (a.2.2.take n)
  refine (all _ _).mpr ?_
  rintro _ ⟨⟩
  dsimp only
  split_ifs with c
  swap; · rw [unpack_nil]; exact ⟨nofun, .nil⟩
  have each (e : High × Sig) (m : e ∈ ((a.2.2.take n).map fun s => (Valid v i.1.pk (a.2.1, s) ∧ Common.weight s.h ≤ 55, highOf v i.1.pk s, s)).map (·.2)) :
      Valid v i.1.pk (a.2.1, e.2) ∧ Common.weight e.2.h ≤ 55 ∧ e.1 = highOf v i.1.pk e.2 := by
    obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
    have := c.1 d md
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 md
    exact ⟨this.1, this.2, rfl⟩
  rw [un _ fun e m => (congrArg List.length (each e m).1.2).trans (length_take48 _)]
  refine ⟨each, ?_⟩
  have d := c.2
  simp only [List.map_map, comp_def] at d ⊢
  exact d
end

section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
variable {E : Two.Sign.Engine} {S : Setup E} {C : Caps}
def trueCall : (x : Two.Whole.Wide.Call C S) → x.Reply → Prop | .ora (.inl z), o => trueTop v rho A z o | _, _ => True
def trueOp : (x : Two.Whole.Wide.Op C S) → x.Reply → Prop | .ora (.inl z), o => trueTop v rho A z o | _, _ => True
def trueAsk : (x : Held.Ask S) → x.Reply → Prop | .sum (.ora z) .., o => trueTop v rho A z o | _, _ => True
def trueHeld : (x : Held.Call S) → x.Reply → Prop | .sum (.ora z) .., o => trueTop v rho A z o | _, _ => True
def trueSign {E : Engine} : (x : Sign.Call Top Batch) → Reply E x → Prop | .ora z, o => trueTop v rho A z o | _, _ => True
variable {v rho A} (R : Rosters S) (N : Links S) (H : ℕ) {P : Output → Prop} (none : P none)
include none in
theorem gives_counting {X : Two.Up.Given S → Prog (Two.Whole.Wide.Call C S) Two.Whole.Wide.Call.Reply Output}
    {i} (h : Gives (trueCall v rho A) P (X i)) : Gives (trueCall v rho A) P ((counting R C).run X i) := by
  refine Gives.run (counting R C) h (fun x s => ⟨trivial, fun r u => gives_all _ ?_ |>.map fun _ => id⟩) fun o s u => ?_
  · exact fun _ => u
  rcases o with _ | f
  · exact none
  · exact .over (gives_all _ fun _ => trivial) fun _ => by split_ifs; exacts [u, none]
theorem gives_control {X : Two.Up.Given S → Prog (Two.Whole.Wide.Call C S) Two.Whole.Wide.Call.Reply Output}
    {i : Up.Table E × (Party → S.Share)} (h : Gives (trueCall v rho A) P (X (i.1.toPublic, i.2))) :
    Gives (trueOp v rho A) (fun o => P o.1) ((Reductions.control R N C Output).run X i) := by
  refine Gives.run (Reductions.control R N C Output) h (fun x s => ?_) fun o s u => u
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
theorem gives_handed {X : Up.Table E × (Party → S.Share) → Prog (Two.Whole.Wide.Op C S) Op.Reply (Output × List (Party × Content S))}
    {i : Two.Up.Given S} (h : ∀ B a a', Gives (trueOp v rho A) (fun o => P o.1) (X (⟨i.1, B, a, a'⟩, i.2))) :
    Gives (trueAsk v rho A) P ((toHanded R N C Output).run X i) := by
  refine Gives.run (toHanded R N C Output) ⟨trivial, fun B _ => ⟨trivial, fun a _ => ⟨trivial, fun a' _ => h B a a'⟩⟩⟩
    (fun x s => ?_) fun o s u => u
  cases x
  case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
  all_goals exact gives_all _ fun _ => trivial
theorem gives_held {X : Two.Up.Given S → Prog (Held.Ask S) Held.Ask.Reply Output} {i : Public E}
    (h : ∀ y, Gives (trueAsk v rho A) P (X (i, y))) : Gives (trueHeld v rho A) P ((toHeld R Output).run X i) := by
  refine Gives.run (toHeld R Output) ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ _ => h _⟩⟩⟩
    (fun x s => ?_) fun o s u => u
  rcases x with _ | ⟨y, _, _⟩ | _ | _
  case sum => cases y <;> first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  all_goals exact gives_all _ fun _ => trivial
theorem gives_sign {X : Public E → Prog (Held.Call S) Held.Call.Reply Output} {i : Public E}
    (h : Gives (trueHeld v rho A) P (X i)) : Gives (trueSign v rho A) P ((toSign R C H Output).run X i) := by
  refine Gives.run (toSign R C H Output) ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => h⟩⟩⟩
    (fun x s => ?_) fun o s u => u
  rcases x with _ | ⟨y, _, _⟩ | _
  case sum => cases y <;> first | exact gives_all _ fun _ => trivial | exact ⟨trivial, fun _ => id⟩
  all_goals exact gives_all _ fun _ => trivial
end

section
open Graupel Common Common.Threshold Graupel.OneMore
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ)
theorem sound_wide (un : Unpacks) (B : ManyAdversary F T N) (i : Two.Up.Given (Graupel.setup E T N C)) :
    Gives (trueCall v i.1.rho A) (Sound v ⟨i.1.rho, A, high i.1.T⟩) ((toWide F T N C).run (packed F T N n B) i) := by
  refine Gives.run (ok := trueMove v F T N) (P := fun f => Sound v ⟨i.1.rho, A, high i.1.T⟩ (some (f.msg, f.sig))) (toWide F T N C)
    ⟨trivial, fun M e => ⟨trivial, fun a _ => ⟨trivial, fun a' _ K => ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩ (fun x s => ?_) fun f s u => ?_
  · obtain rfl : M = A := e rfl
    have := fun y => sound_packing v F T N n un B (Table.above ⟨i.1, M, a, a'⟩, y)
    exact this _
  · cases x
    case oracle z => cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
    all_goals exact gives_all _ fun _ => trivial
  · show Sound _ _ (if _ then _ else _)
    split_ifs; exacts [u, nofun]
attribute [local irreducible] Does Layer.run
theorem sound_handed (un : Unpacks) (B : ManyAdversary F T N) (i : Public engine.toEngine) :
    Gives (trueSign v i.rho A) (Sound v ⟨i.rho, A, high i.T⟩) (handed F T N C (packed F T N n B) i) :=
  gives_sign _ 0 (gives_held _ fun y => gives_handed _ _ fun _ _ _ => gives_control _ _ (gives_counting _ nofun
    (sound_wide v A F T N C n un B (i, y))))
end
end Graupel.Proof.Sign.Low
