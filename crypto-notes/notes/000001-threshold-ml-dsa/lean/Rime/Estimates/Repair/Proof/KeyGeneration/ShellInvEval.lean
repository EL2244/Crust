import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Repair.Model.Protocol
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} (o : (z : Ora T) → z.Ans)
@[simp] theorem eval_H (x : Point G) : @Hop.eval _ (no_index _) _ o (@OptionT.run _ (no_index _) (H (T := T) x)) = some (o (.h x)) := rfl
@[simp] theorem eval_expand (rho : Key) : Hop.eval o (expandA (T := T) rho).run = some (o (.a rho)) := rfl
@[simp] theorem eval_test (p : Prop) : Hop.eval o (test (T := T) p).run = if p then some () else none := by
  unfold test; split_ifs <;> simp
@[simp] theorem eval_need (x : Option α) : Hop.eval o (need (T := T) x).run = x := rfl
theorem opt_unit (x : Option Unit) : x = if x = some () then some () else none := by rcases x with _ | ⟨⟨⟩⟩ <;> simp
@[simp] theorem eval_all (l : List ι) (f : ι → Y T Unit) :
    Hop.eval o (all l f).run = if ∀ i ∈ l, Hop.eval o (f i).run = some () then some () else none := by
  rw [opt_unit (Hop.eval o (all l f).run)]; exact if_congr (eval_optionForM o l f) rfl rfl
@[simp] theorem eval_discard (p : Y T α) : Hop.eval o (discard p).run = (Hop.eval o p.run).map fun _ => () := eval_optionMap o _ p
theorem eval_ite (c : Prop) [Decidable c] (p q : Y T α) :
    Hop.eval o (if c then p else q).run = if c then Hop.eval o p.run else Hop.eval o q.run := by split_ifs <;> rfl
theorem mapM_some (l : List ι) (f : ι → α) : (l.mapM fun i => some (f i)) = some (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]
theorem mapM_ite (l : List ι) (c : ι → Prop) {_ : ∀ i, Decidable (c i)} (f : ι → α) :
    (l.mapM fun i => if c i then some (f i) else none) = if ∀ i ∈ l, c i then some (l.map f) else none := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.mapM_cons, ih]; split_ifs with h h' h'' <;> simp_all
@[simp] theorem bind_test (c : Prop) [Decidable c] (f : Unit → Option α) :
    (if c then some () else none).bind f = if c then f () else none := by split_ifs <;> rfl
theorem bind_ite (c : Prop) {_ : Decidable c} (x : α) (f : α → Option β) :
    (if c then some x else none).bind f = if c then f x else none := by split_ifs <;> rfl
theorem ite_ite (c d : Prop) [Decidable c] [Decidable d] (x : Option α) : (if c then (if d then x else none) else none) = if c ∧ d then x else none := by
  by_cases c <;> by_cases d <;> simp [*]

@[simp] theorem asked_optionBind (p : Y T α) (f : α → Y T β) : asked o (p >>= f).run =
    ((Hop.eval o p.run).elim [] fun a => asked o (f a).run) ++ asked o p.run := by
  refine (asked_bind o p.run _).trans ?_
  cases Hop.eval o p.run <;> rfl
@[simp] theorem asked_optionPure (a : α) : asked o (pure a : Y T α).run = [] := rfl
@[simp] theorem asked_optionFail : asked o (failure : Y T α).run = [] := rfl
@[simp] theorem asked_optionMap (f : α → β) (p : Y T α) : asked o (f <$> p).run = asked o p.run := by
  refine (asked_bind o p.run _).trans ?_
  cases Hop.eval o p.run <;> rfl
@[simp] theorem asked_H (x : Point G) : @asked _ (no_index _) _ o (@OptionT.run _ (no_index _) (H (T := T) x)) = [.h x] := rfl
@[simp] theorem asked_expand (x : Key) : asked o (expandA (T := T) x).run = [.a x] := rfl
@[simp] theorem asked_test (p : Prop) : asked o (test (T := T) p).run = [] := by unfold test; split_ifs <;> rfl
@[simp] theorem asked_need (x : Option α) : asked o (need (T := T) x).run = [] := rfl
@[simp] theorem asked_discard (p : Y T α) : asked o (discard p).run = asked o p.run := asked_optionMap o _ p
theorem asked_ite (c : Prop) [Decidable c] (p q : Y T α) :
    asked o (if c then p else q).run = if c then asked o p.run else asked o q.run := by split_ifs <;> rfl
theorem asked_mapM {l : List ι} {f : ι → Y T α} (h : (Hop.eval o (l.mapM f).run).isSome) {i : ι} (hi : i ∈ l) :
    asked o (f i).run ⊆ asked o (l.mapM f).run := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    rw [List.mapM_cons] at h ⊢
    simp only [eval_optionBind, asked_optionBind] at h ⊢
    cases ha : Hop.eval o (f a).run with
    | none => simp [ha] at h
    | some b =>
      simp only [ha, Option.bind_some, Option.elim_some] at h ⊢
      have h' : (Hop.eval o (l.mapM f).run).isSome := by cases hl : Hop.eval o (l.mapM f).run <;> simp_all
      rcases List.mem_cons.1 hi with rfl | hi
      · exact List.subset_append_right ..
      · exact fun z hz => List.mem_append_left _ (List.mem_append_right _ (ih h' hi hz))
theorem asked_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i ∈ l, Hop.eval o (f i).run = some ()) {i : ι} (hi : i ∈ l) :
    asked o (f i).run ⊆ asked o (all l f).run := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    show _ ⊆ asked o (f a >>= fun _ => all l f).run
    simp only [asked_optionBind, h a List.mem_cons_self, Option.elim_some]
    rcases List.mem_cons.1 hi with rfl | hi
    · exact List.subset_append_right ..
    · exact fun z hz => List.mem_append_left _ (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) hi hz)
theorem asked_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (r : (z : Z') → Prog Z V (V' z))
    (p : Prog Z' V' α) {z : Z'} (h : z ∈ asked (fun z => Hop.eval g (r z)) p) : asked g (r z) ⊆ asked g (p.via r) := by
  induction p with
  | ret a => cases h
  | draw p k ih => exact ih _ h
  | ask y k ih =>
    show _ ⊆ asked g (r y >>= fun v => (k v).via r)
    rw [asked_bind]
    rcases List.mem_append.1 (show z ∈ asked _ (k (Hop.eval g (r y))) ++ [y] from h) with h | h
    · exact fun z hz => List.mem_append_left _ (ih _ h hz)
    · rw [List.mem_singleton.1 h]; exact List.subset_append_right ..

def viewOf (V : Dig) (k : ℕ) (es : Party G → Entry G) : Dig := o (.h (.view V k ((parties G).map fun j => o (.h (.entry (es j)))) []))
@[simp] theorem eval_view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Hop.eval o (view (T := T) V k es).run = some (viewOf o V k es) := by
  simp only [view, viewOf, eval_optionBind, eval_optionMapM, eval_H, mapM_some, Option.bind_some]
theorem asked_view (V : Dig) (k : ℕ) (es : Party G → Entry G) :
    .h (.view V k ((parties G).map fun j => o (.h (.entry (es j)))) []) ∈ asked o (view (T := T) V k es).run ∧
    ∀ j, .h (.entry (es j)) ∈ asked o (view (T := T) V k es).run := by
  refine ⟨by simp only [view, asked_optionBind, eval_optionMapM, eval_H, mapM_some, Option.elim_some, asked_H]; simp, fun j => ?_⟩
  have := asked_mapM o (l := parties G) (f := fun j => H (T := T) (.entry (es j))) (by simp only [eval_optionMapM, eval_H, mapM_some]; rfl)
    (List.mem_finRange j)
  simp only [view, asked_optionBind, List.mem_append]
  exact .inr (this (List.mem_singleton.2 rfl))
def payloadOf (rs : Dig) (i j : Party G) : List Key := (sent i j).map fun C => o (.h (.dealDraw rs (.seed C)))
@[simp] theorem eval_payload (rs : Dig) (i j : Party G) : Hop.eval o (dealSeeds (T := T) rs i j).run = some (payloadOf o rs i j) := by
  simp only [dealSeeds, payloadOf, eval_optionMapM, eval_H, mapM_some]
def seedIdOf (seed : Key) (sid : Dig) (C : PieceSet G) : Dig := (o (.h (.pieceKey seed sid C))).2
@[simp] theorem eval_seedId (seed : Key) (sid : Dig) (C : PieceSet G) : Hop.eval o (seedId (T := T) seed sid C).run = some (seedIdOf o seed sid C) := by
  rfl
def sigOf (seed : Key) (c : String) (m : Dig) (rnd : Key) : Option G.W.identity.Sig :=
  (G.W.identity.sign (G.W.identity.gen (o (.h (.identity seed)))).2 (context c) m.bytes rnd).filter
    fun s => G.W.identity.verify (G.W.identity.gen (o (.h (.identity seed)))).1 (context c) m.bytes s
@[simp] theorem eval_hostSign (seed : Key) (c : String) (m : Dig) (rnd : Key) :
    Hop.eval o (identitySign (T := T) seed c m rnd).run = sigOf o seed c m rnd := by
  simp only [identitySign, eval_optionBind, eval_H, Option.bind_some, eval_need, eval_test, eval_optionPure, sigOf, bind_test]
  cases G.W.identity.sign _ _ _ _ <;> simp [Option.filter]
theorem eval_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Hop.eval o (unbox (T := T) seed gid i b).run =
    if o (.h (.mac seed gid i (xorBytes b.1 (B.bytes (o (.h (.box seed b.2))))))) = b.2
    then some (xorBytes b.1 (B.bytes (o (.h (.box seed b.2))))) else none := by
  simp only [unbox, eval_optionBind, eval_H, Option.bind_some, eval_test, bind_test, eval_optionPure]; congr
end Rime.Estimates.Repair.Still.Keygen.Shell
