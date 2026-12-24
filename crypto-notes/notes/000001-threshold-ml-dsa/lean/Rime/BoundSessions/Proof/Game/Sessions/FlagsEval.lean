import Quantum.Proof.BaseServe
import Rime.BoundSessions.Proof.Game.Sessions.FlagsSpec
import Rime.BoundSessions.Proof.Game.Sessions.Spec
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

section
variable {Z Q α β : Type} {V : Z → Type} {R : Q → Type}
theorem leaves_bind {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  show Leaves P (p.bind f)
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask z k ih => exact fun v => ih v
theorem leaves_map {P : β → Prop} (p : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind p fun a => h a
theorem leaves_via {P : α → Prop} {p : Prog Q R α} {r : (x : Q) → Prog Z V (R x)} (h : Leaves P p) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (r x) fun v => ih v (h v)
theorem leaves_fixed {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (g : (z : Z) → V z) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact h
  | draw q k ih => intro b hb; obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb; exact ih x (h x) b hx
  | ask z k ih => intro b hb; exact ih _ (h _) b hb
end

section
variable (G : (q : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans q)
theorem eval_ite {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prop) [Decidable c] (p q : Prog Z V α) :
    Hop.eval g (if c then p else q) = if c then Hop.eval g p else Hop.eval g q := by
  split <;> rfl
variable (a : Share (setting ρ W)) (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (X : Dig) (k : Fin ρ.K)
theorem eval_share (c : Challenge) :
    Hop.eval G (Masked.share a S v X k c) = if Hop.eval G (flag a S v X k c) then some (Hop.eval G (respond a S v X k c)) else none := by
  simp only [Masked.share, flag, respond, eval_bind, eval_pure, eval_ite]
theorem share_isSome (o : Option Pick) : (Hop.eval G (o.elim (pure none) fun y => Masked.share a S v X k y.c)).isSome =
    Hop.eval G (o.elim (pure false) fun y => flag a S v X k y.c) := by
  cases o with
  | none => rfl
  | some y => simp only [Option.elim, eval_share]; split <;> simp_all
theorem share_bind (o : Option Pick) :
    ((Hop.eval G (o.elim (pure none) fun y => Masked.share a S v X k y.c)).bind fun _ => o.map fun y => ((k : ℕ), y.point)) =
      (o.filter fun _ => Hop.eval G (o.elim (pure false) fun y => flag a S v X k y.c)).map fun y => ((k : ℕ), y.point) := by
  cases o with
  | none => rfl
  | some y => simp only [Option.elim, eval_share]; split <;> simp_all
theorem share_value (o : Option Pick) : Hop.eval G (o.elim (pure none) fun y => Masked.share a S v X k y.c) =
    ((o.filter fun _ => Hop.eval G (o.elim (pure false) fun y => flag a S v X k y.c)).map (·.c)).map
      fun c => Hop.eval G (respond a S v X k c) := by
  cases o with
  | none => rfl
  | some y => simp only [Option.elim, eval_share]; split <;> simp_all
end
theorem eval_sign (G : (q : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans q) (gr : Group (setting ρ W))
    (a : Share (setting ρ W)) (hd : Dig) (sd : Fin ρ.n → Seed) (t : Fin ρ.n → Key) (s : Store ρ W) (f : Dig → Option (Flagged ρ W)) :
    (Hop.eval G (signStep gr a hd sd t s f)).1 = (Hop.eval G (session gr a (.sign hd sd t) s)).1.map (fun z k => (z k).isSome) ∧
    (Hop.eval G (signStep gr a hd sd t s f)).2.1.1 = (Hop.eval G (session gr a (.sign hd sd t) s)).2.1 ∧
    (Hop.eval G (signStep gr a hd sd t s f)).2.2 = (Hop.eval G (session gr a (.sign hd sd t) s)).2.2 ∧
    ((Hop.eval G (session gr a (.sign hd sd t) s)).1 = none → (Hop.eval G (signStep gr a hd sd t s f)).2.1.2 = f) ∧
    ∀ z, (Hop.eval G (session gr a (.sign hd sd t) s)).1 = some z → ∃ e : Flagged ρ W,
      (Hop.eval G (signStep gr a hd sd t s f)).2.1.2 = update f hd (some e) ∧
      z = fun k => (e.c k).map fun c => Hop.eval G (respond a e.S e.v e.lb k c) := by
  unfold signStep session Masked.step
  rcases h : s.revealed hd with _ | ⟨v, c⟩
  · simp [h]
  · simp only [h, eval_bind, eval_pure, eval_ite, eval_each]
    split_ifs with h1 h3 h2
    · refine ⟨?_, rfl, ?_, ?_, ?_⟩
      · simp only [Option.map_some]
        exact congrArg some (funext fun k => (share_isSome ..).symm)
      · simp only [share_bind]
      · simp
      · intro z hz
        simp only [Option.some.injEq] at hz
        subst hz
        exact ⟨_, rfl, funext fun k => share_value ..⟩
    all_goals simp

theorem eval_answer (G : (q : Ask (setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans q) (a : Share (setting ρ W)) (hd : Dig)
    (want : Fin ρ.K → Bool) (f : Dig → Option (Flagged ρ W)) : Hop.eval G (answerStep a hd want f) =
    (((f hd).map fun e k => (e.c k).map fun c => Hop.eval G (respond a e.S e.v e.lb k c)).bind fun z =>
      if #{k | want k} ≤ 4 then some fun k => if want k then z k else none else none, update f hd none) := by
  unfold answerStep
  rcases h : f hd with _ | e
  · exact congrArg (none, ·) (h ▸ (update_eq_self hd f).symm)
  · simp only [eval_ite, eval_bind, eval_pure, eval_each, Option.map_some, Option.bind_some]
    split_ifs
    · refine congrArg (·, _) (congrArg some (funext fun k => ?_))
      cases want k <;> cases e.c k <;> simp [Option.filter, eval_map]
    · rfl

section
variable {Z Q α : Type} {V : Z → Type}
theorem noDraw_of {p : Prog Z V α} (h : Drawless p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
end
theorem still_elim {Z α β : Type} {V : Z → Type} {o : Option β} {d : α} {f : β → Prog Z V α} (h : ∀ y, NoDraw (f y)) :
    NoDraw (o.elim (pure d) f) := by
  cases o
  · exact noDraw_pure _
  · exact h _
theorem still_ite {Z α : Type} {V : Z → Type} {c : Prop} [Decidable c] {p q : Prog Z V α} (h : NoDraw p) (h' : NoDraw q) :
    NoDraw (if c then p else q) := by
  split <;> assumption
section
variable (g : Group (setting ρ W)) (a : Share (setting ρ W)) (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (X : Dig) (k : Fin ρ.K)
  (c : Challenge)
theorem still_picks (ct : Session ρ W) (pad : Masked.Wraps ρ) :
    NoDraw (Masked.picks (Q := Ask (setting ρ W) (Masked.Point ρ W)) (R := Ask.Reply Masked.Point.Ans) g Masked.fips ct pad) := by
  unfold Masked.picks steer
  exact noDraw_each fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => noDraw_pure _
theorem still_masks (lab : Dig) : NoDraw (Masked.masks a S lab) := by
  unfold Masked.masks
  exact noDraw_bind (noDraw_each fun _ => still_ite (noDraw_map _ (noDraw_call _)) (noDraw_pure _)) fun _ => noDraw_pure _
theorem still_flag : NoDraw (flag a S v X k c) := by
  unfold flag
  exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem still_respond : NoDraw (respond a S v X k c) := by
  unfold respond
  exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (still_masks a S _) fun _ => noDraw_pure _
set_option maxRecDepth 4000 in
theorem still_share : NoDraw (Masked.share a S v X k c) := by
  unfold Masked.share
  exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    still_ite (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (still_masks a S _) fun _ => noDraw_pure _) (noDraw_pure _)
theorem still_tag (j : Fin ρ.n) (c : ℕ) (lab : Dig) :
    NoDraw (Masked.tag (Q := Ask (setting ρ W) (Masked.Point ρ W)) (R := Ask.Reply Masked.Point.Ans) (Masked.pair j) c lab) := by
  refine noDraw_bind (noDraw_call _) fun _ => ?_
  split_ifs
  · exact noDraw_map _ (noDraw_call _)
  · exact noDraw_map _ (noDraw_call _)
  · exact noDraw_pure _
theorem still_tags (S : SignerSet (setting ρ W)) (c : Fin ρ.n → ℕ) (lab : Dig) :
    NoDraw (Masked.tags (Q := Ask (setting ρ W) (Masked.Point ρ W)) (R := Ask.Reply Masked.Point.Ans) Masked.pair a.i S c lab) := by
  unfold Masked.tags
  exact noDraw_each fun _ => still_ite (still_tag _ _ _) (noDraw_pure _)
theorem still_signStep (hd : Dig) (sd : Fin ρ.n → Seed) (t : Fin ρ.n → Key) (s : Store ρ W) (f : Dig → Option (Flagged ρ W)) :
    NoDraw (signStep g a hd sd t s f) := by
  unfold signStep
  split
  · refine noDraw_bind (noDraw_each fun _ => still_ite (noDraw_call _) (noDraw_pure _)) fun _ => still_ite ?_ (noDraw_pure _)
    refine noDraw_bind (still_tags a _ _ _) fun _ => still_ite ?_ (noDraw_pure _)
    refine noDraw_bind (still_picks g _ _) fun pk => still_ite ?_ (noDraw_pure _)
    exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun k => still_elim fun y => still_flag a _ _ _ _ _)
      fun _ => noDraw_pure _
  · exact noDraw_pure _
set_option maxRecDepth 4000 in
theorem still_sign (hd : Dig) (sd : Fin ρ.n → Seed) (t : Fin ρ.n → Key) (s : Store ρ W) :
    NoDraw (session g a (.sign hd sd t) s) := by
  dsimp only [session, Masked.step]
  split
  · rename_i v c _
    refine noDraw_bind (noDraw_each fun _ => still_ite (noDraw_call _) (noDraw_pure _)) fun _ => still_ite ?_ (noDraw_pure _)
    refine noDraw_bind (still_tags a _ _ _) fun _ => still_ite ?_ (noDraw_pure _)
    refine noDraw_bind (still_picks g _ _) fun pk => still_ite ?_ (noDraw_pure _)
    exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun k => still_elim fun y => still_share a c.S v _ k y.c)
      fun _ => noDraw_pure _
  · exact noDraw_pure _
theorem still_answerStep (hd : Dig) (want : Fin ρ.K → Bool) (f : Dig → Option (Flagged ρ W)) :
    NoDraw (answerStep a hd want f) := by
  unfold answerStep
  split
  · exact still_ite (noDraw_bind (noDraw_each fun k => still_elim fun c => noDraw_map _ (still_respond a _ _ _ _ _))
      fun _ => noDraw_pure _) (noDraw_pure _)
  · exact noDraw_pure _
end

theorem leaves_and {Z α β : Type} {V : Z → Type} {P : β → Prop} {P' : α → Prop} {p : Prog Z V α} {f : α → Prog Z V β}
    (h : Leaves P' p) (h' : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  show Leaves P (p.bind f)
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_each {Z α : Type} {V : Z → Type} {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Z V α}
    (h : ∀ i, Leaves (P i) (f i)) : Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact leaves_and (h 0) fun a ha => leaves_and (ih (P := fun i => P i.succ) fun i => h i.succ) fun v hv i =>
      Fin.cases ha hv i
theorem leaves_all {Z α : Type} {V : Z → Type} {P : α → Prop} (h : ∀ a, P a) (p : Prog Z V α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem records : Records := by
  intro ρ W g a hd sd t s f
  unfold signStep
  split
  · refine leaves_bind _ fun o => ?_
    split
    · refine leaves_bind _ fun t' => ?_
      split
      swap
      · exact rfl
      refine leaves_bind _ fun pk => ?_
      split
      · refine leaves_bind _ fun lb => leaves_and (leaves_each (P := fun k b => b = true → (pk k).isSome) fun k => ?_)
          fun b hb => ⟨_, _, rfl, fun k => ?_⟩
        · cases pk k
          · exact nofun
          · exact leaves_all (fun _ _ => rfl) _
        · simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨y, j, p, e, rfl, -⟩
            exact ⟨j.2, (Option.filter_eq_some_iff.1 e).2⟩
          · rintro ⟨h, e⟩
            obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hb _ e)
            exact ⟨p.point, ⟨k, h⟩, p, Option.filter_eq_some_iff.2 ⟨hp, e⟩, rfl, rfl⟩
      · exact rfl
    · exact rfl
  · exact rfl
end Rime.BoundSessions.Model.Flags
