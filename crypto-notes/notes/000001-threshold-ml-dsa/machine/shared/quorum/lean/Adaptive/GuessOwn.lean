import Adaptive.GuessFar
/-! What hold knows after a command. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Classical Orc LazyTools
open E2E (Y upd)
variable {Q σ α β γ : Type} {m : Machine Q σ} {O : Q → Y} {V W : Num → Com} {w v : World σ} {p : Id} {P : Proc σ}

theorem mask_owner (P : Proc σ) : (mask m V P).who = P.who := by unfold mask; split <;> rfl
theorem mask_e (P : Proc σ) : (mask m V P).task.e = P.task.e := by unfold mask; split <;> rfl
theorem Knows.at (K : Knows m V w v) (h : Nat) : v.procs[h]? = w.procs[h]?.map (mask m V) := by rw [K.procs, List.getElem?_map]
theorem Knows.actor (K : Knows m V w v) : v.actor (Q := Q) = w.actor := funext fun q => by
  cases q <;> simp only [World.actor, K.at, Option.map_map] <;> exact congrArg (Option.map · _) (funext mask_owner)
theorem Knows.owner (K : Knows m V w v) : owner (Q := Q) v = owner w := funext fun q => by cases q <;> simp only [Guess.owner, K.actor]
theorem Knows.shift (K : Knows m V w v) : shift (Q := Q) V v = shift V w := funext fun q => by
  have e : ∀ h, (v.procs.take h).countP (Honest V ·.who) = (w.procs.take h).countP (Honest V ·.who) := fun h => by
    rw [K.procs, ← List.map_take, List.countP_map]; exact congrArg (List.countP · _) (funext fun P => by simp [mask_owner])
  cases q <;> simp only [Guess.shift, e]
theorem Knows.vouched (K : Knows m V w v) : Vouched (Q := Q) W v = Vouched W w := funext fun q => by cases q <;> simp only [Vouched, K.names]
theorem Knows.copy (K : Knows m V w v) (h : Nat) (kg : Bool) : v.procs ++ v.procs[h]?.toList.filter (fun P => decide (P.task.e = .keygen) == kg) =
    (w.procs ++ w.procs[h]?.toList.filter fun P => decide (P.task.e = .keygen) == kg).map (mask m V) := by
  rw [K.at, K.procs, List.map_append]
  cases w.procs[h]? with
  | none => rfl
  | some P => simp only [Option.map, Option.toList, List.filter_cons, mask_e]; split <;> rfl
theorem Knows.loot (K : Knows m V w v) (hp : ¬ Honest V p) : v.loot p = w.loot p := by
  have f : ∀ u : World σ, u.files.filter (·.1 = p) = (u.files.filter (¬ Honest V ·.1)).filter (·.1 = p) := fun u => by
    rw [List.filter_filter]; exact List.filter_congr fun x _ => by by_cases z : x.1 = p <;> simp [z, hp]
  unfold World.loot
  rw [K.secret p hp, f v, f w, K.files, K.procs, List.filter_map, List.map_map]
  congr 1
  rw [show ((fun P : Proc σ => decide (P.who = p)) ∘ mask m V) = fun P => decide (P.who = p) from funext fun P => by simp [mask_owner]]
  exact List.map_congr_left fun P a => congrArg Proc.store (if_neg (of_decide_eq_true (List.mem_filter.1 a).2 ▸ hp))
theorem oct_nat {b : Bytes} (h : ∀ x ∈ b, x < 256) : (oct b).nat = b := by
  unfold oct Octets.nat; rw [List.map_map]; exact (List.map_congr_left fun x a => Nat.mod_eq_of_lt (h x a)).trans (List.map_id _)
theorem calm {l : List (Ev σ)} {a b : Bool} (h : (a || b || decide (¬ orderly l)) = false) :
    l.map (see m) ≠ [] ∧ ∃ o, replies l = [o] ∧ reply (.seen (l.map (see m))) = o.1 := by
  have k : orderly l := by simp at h; exact h.2
  have n : ∀ l : List (Ev σ), (replies l).length = (l.filterMap (fun | .commit _ => some true | .reply .. => some false | _ => none)).count false ∧
      replies (l.map (see m)) = (replies l).map fun o => (o.1, []) := fun l => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons x l ih => unfold replies at ih ⊢; cases x <;> simp [see, ih]
  have one : (replies l).length = 1 := by
    rw [(n l).1]; unfold orderly at k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with k | k <;> exact (congrArg (List.count false) k).trans rfl
  obtain ⟨o, e⟩ := List.length_eq_one_iff.1 one
  refine ⟨fun z => ?_, o, e, by rw [reply, said, (n l).2, e]; rfl⟩
  rw [List.map_eq_nil_iff.1 z] at e; cases e

theorem wrote_see (l : List (Ev σ)) : wrote (l.map (see m)) = wrote l := by
  unfold wrote; rw [List.foldl_map]; congr 1; funext z e; cases e <;> rfl
theorem run_knows (T : ∀ e s x, Rets Told (m.exec e s x)) (K : Knows m V w v) (hp : Honest V P.who) (c x) {put : σ → Bool → List (Proc σ)}
    {l : List (Proc σ)} (e : ∀ s a, l = (put s a).map (mask m V)) :
    Rets (fun r => r.2.flag = false → said r.1 ≠ [] ∧ Knows m V r.2 { filed v r.1 P.who with procs := l }) (w.run m P c x put) :=
  (T ..).map fun t k h => by
    refine ⟨(calm (m := m) h).1, K.1, K.2, e _ _, ?_, fun q x => ?_⟩
    · simp only [filed, List.filter_append, List.filter_map, Function.comp_def, hp, not_true, decide_false, keep_none, List.map_nil, K.4]
    · have := K.5 q x
      simp only [Has, filed, said, wrote_see, show (wrote t).2 = _ from k, List.map_map, List.mem_append, or_and_right, exists_or, List.mem_map] at this ⊢
      refine or_congr ⟨?_, ?_⟩ this <;> rintro ⟨_, ⟨o, a, rfl⟩, b, c⟩ <;> refine ⟨_, ⟨o, a, rfl⟩, b, ?_⟩
      · exact List.take_take.trans c
      · exact List.take_take.symm.trans c
theorem far_knows (T : ∀ e s x, Rets Told (m.exec e s x)) (K : Knows m V w v) (h : Inside V W) (q : Cmd Q) (hq : ∀ p ∈ owner w q, Honest V p) :
    Rets (fun r => r.2.flag = false → Knows m V r.2 (seen m v r.1 q)) (step m W w q) := by
  cases q with
  | xof x => exact fun _ _ => K
  | claim p e => simp only [step, h.2 p (hq p rfl), not_true, false_and, if_false]; exact fun _ => K
  | hear p x =>
    simp only [step]; split
    · exact rets_map _ fun _ _ => ⟨K.1, K.2, K.3, K.4, K.5⟩
    · exact fun _ => K
  | copy j kg => exact fun _ => ⟨K.1, K.2, K.copy j kg, K.4, K.5⟩
  | make p =>
    simp only [step]; split
    · refine fun ys _ => rets_map _ fun l z => ?_
      obtain ⟨h1, o, h2, h3⟩ := calm (m := m) z
      simp only [seen, said, if_neg h1, h2, h3]
      exact ⟨by rw [K.1]; rfl, fun x a => (K.2 x a).trans (if_neg fun (e : x = p) => a (e ▸ hq p rfl)).symm, K.3, K.4, K.5⟩
    · exact fun _ => K
  | call j e x y =>
    simp only [step, seen, K.at]; split
    · next P z =>
      have hp : Honest V P.who := hq _ (by simp [owner, World.actor, z])
      simp only [z, Option.map_some, Option.getD_some, mask_owner]
      split
      · refine (run_knows T K hp _ _ fun s a => K.3.trans (map_set_same z ?_).symm).mono fun r a b => (a b).2
        split <;> simp only [mask, if_pos hp]
      · exact fun _ => K
    · next z => rw [z]; exact fun _ => K
  | start p e o a b x y =>
    simp only [step]; split
    · split
      · refine (run_knows (l := v.procs ++ [stub m p e o y.nat]) T K (hq p rfl) _ _ fun s a => ?_).mono fun r a b => ?_
        · rw [List.map_append, K.3]; simp only [List.map, mask, if_pos (hq p rfl)]
        · simp only [seen, if_neg (a b).1]; exact (a b).2
      · exact fun _ => K
    · exact fun _ => K

def Le (O : Q → Y) (T : Prog Q Y α) (T' : Prog Q Y β) (R : α → β → Prop) : Prop :=
  ∀ g g' : _ → Rat, (∀ a b, R a b → g a ≤ g' b) → (under O T).E g ≤ (under O T').E g'
theorem Le.ret {R : α → β → Prop} {a b} (h : R a b) : Le O (.ret a) (.ret b) R := fun g g' H => by rw [under_ret, under_ret]; exact H _ _ h
theorem Le.map {R : α → β → Prop} (T : Prog Q Y γ) {f f'} (h : ∀ x, R (f x) (f' x)) : Le O (T.map f) (T.map f') R := fun g g' H => by
  rw [under_map, under_map]; exact E_mono _ fun x => H _ _ (h x)
/-- After a command on the own party p. -/
def Own (m : Machine Q σ) (V : Num → Com) (w : World σ) (p : Id) (r r' : Ans × World σ) : Prop := r'.1 = r.1 ∧ Knows m V r.2 r'.2 ∧
  out V r.2 = { out V w with ek := r.2.ek, flag := r.2.flag } ∧ (r.2.ek = w.ek ∨ w.ek p = none ∧ ∃ b, r.2.ek = upd w.ek p (some b))
theorem run_own (K : Knows m V w v) (hp : ¬ Honest V P.who) (c x) {put put' : σ → Bool → List (Proc σ)}
    (e : ∀ s a, put' s a = (put s a).map (mask m V) ∧ (put s a).filter (Honest V ·.who) = w.procs.filter (Honest V ·.who)) :
    Le O (w.run m P c x put) (v.run m P c x put') (Own m V w p) := Le.map _ fun l => by
  refine ⟨rfl, ⟨K.1, K.2, (e _ _).1, by simp only [List.filter_append, K.4], fun q x => ?_⟩, ?_, .inl rfl⟩
  · have := K.5 q x
    simp only [Has, List.mem_append, or_and_right, exists_or] at this ⊢
    rw [this]
  · simp only [out, (e _ _).2, List.filter_append, World.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [List.filter_eq_nil_iff.2 fun y a => ?_]; rfl
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 a
      simp [hp]
    · split
      · exact List.filter_cons_of_neg (by simp [hp])
      · rfl
theorem own (K : Knows m V w v) (q : Cmd Q) (hq : owner w q = some p) (hp : ¬ Honest V p) : Le O (step m W w q) (step m W v q) (Own m V w p) := by
  have idle : Le O (.ret (Ans.seen [], w)) (.ret (Ans.seen [], v)) (Own m V w p) := .ret ⟨rfl, K, rfl, .inl rfl⟩
  have inp : ∀ e o (x : Octets), v.input W p e o x.nat = w.input W p e o x.nat := fun e o x =>
    input_eq (f := fun y => decide (¬ Honest V y.1)) (comDescr_eq ⟨fun _ => rfl, fun _ => id⟩ K.1) (fun _ z => decide_eq_true (z ▸ hp)) K.4
      (fun _ => exists_congr fun q => K.5 q x) o
  have proc : ∀ j : Nat, w.procs[j]?.map (·.who) = some p → ∃ P : Proc σ, w.procs[j]? = some P ∧ v.procs[j]? = some P ∧ ¬ Honest V P.who := fun j z => by
    obtain ⟨P, a, rfl⟩ := Option.map_eq_some_iff.1 z
    exact ⟨P, a, by rw [K.at, a]; exact congrArg some (if_neg hp), hp⟩
  cases q with
  | xof x => cases hq
  | make p' =>
    cases hq
    simp only [step, K.1]; split
    · next z =>
      intro g g' H
      rw [under_coin, under_coin]
      refine E_mono _ fun ys => Le.map _ (fun l => ⟨rfl, ⟨rfl, fun x a => ?_, K.3, K.4, K.5⟩, ?_, .inr ⟨z.2, _, rfl⟩⟩) g g' H
      · simp only [upd, K.2 x a]
      · simp only [out, World.mk.injEq, true_and, and_true]
        funext x; split
        · next a => exact if_neg fun (e : x = p) => hp (e ▸ a)
        · rfl
    · exact idle
  | claim p' e =>
    cases hq
    simp only [step, K.1]; split
    · next z => exact .ret ⟨rfl, ⟨rfl, K.2, K.3, K.4, K.5⟩, rfl, .inr ⟨z.2.1, _, rfl⟩⟩
    · exact idle
  | hear p' x =>
    cases hq
    simp only [step, inp]; split
    · exact Le.map _ fun _ => ⟨rfl, ⟨K.1, K.2, K.3, K.4, K.5⟩, rfl, .inl rfl⟩
    · exact idle
  | copy j kg =>
    obtain ⟨P, a, -, c⟩ := proc j hq
    refine .ret ⟨rfl, ⟨K.1, K.2, K.copy j kg, K.4, K.5⟩, ?_, .inl rfl⟩
    simp [out, a, c]
  | call j e x y =>
    obtain ⟨P, a, b, c⟩ := proc j hq
    simp only [step, a, b]; split
    · refine run_own K c _ _ fun s u => ⟨?_, pick_skip a (decide_eq_false c) (by split <;> exact decide_eq_false c)⟩
      rw [List.map_set, K.3]; congr 1; split <;> exact (if_neg c).symm
    · exact idle
  | start p' e o a b x y =>
    cases hq
    simp only [step, K.1, inp, K.2 p hp]; split
    · split
      · exact run_own K hp _ _ fun s u => ⟨by rw [List.map_append, K.3]; simp only [List.map, mask, if_neg hp], by simp [hp]⟩
      · exact idle
    · exact idle
end Threshold.Moulin.Guess
