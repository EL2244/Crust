import Adaptive.GuessDef
import Oracle.GenBaseA
/-! A command on a party that is honest in V: the static game does the same. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Classical Orc LazyTools
open E2E (Y upd)

section
variable {α : Type} {p : α → Bool} {a b : α}
theorem pick_at : ∀ {l : List α} {h : Nat}, l[h]? = some a → p a = true → (l.filter p)[(l.take h).countP p]? = some a
  | x :: l, 0, e, hp => by cases e; simp [hp]
  | x :: l, h + 1, e, hp => by
    have ih := pick_at (l := l) (h := h) e hp
    cases q : p x <;> simp [List.countP_cons, q, ih]
theorem pick_none {l : List α} {h : Nat} (e : l[h]? = none) : (l.filter p)[(l.take h).countP p]? = none := by
  rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 e), List.countP_eq_length_filter]; exact List.getElem?_eq_none (Nat.le_refl _)
theorem pick_set : ∀ {l : List α} {h : Nat}, l[h]? = some a → p a = true → p b = true →
    (l.set h b).filter p = (l.filter p).set ((l.take h).countP p) b
  | x :: l, 0, e, hp, hb => by cases e; simp [hp, hb]
  | x :: l, h + 1, e, hp, hb => by
    have ih := pick_set (l := l) (h := h) e hp hb
    cases q : p x <;> simp [List.countP_cons, q, ih]
theorem pick_skip : ∀ {l : List α} {h : Nat}, l[h]? = some a → p a = false → p b = false → (l.set h b).filter p = l.filter p
  | x :: l, 0, e, hp, hb => by cases e; simp [hp, hb]
  | x :: l, h + 1, e, hp, hb => by rw [List.set_cons_succ, List.filter_cons, List.filter_cons, pick_skip (l := l) (h := h) e hp hb]
theorem map_set_same {β : Type} {f : α → β} {l : List α} {h : Nat} (e : l[h]? = some a) (k : f b = f a) : (l.set h b).map f = l.map f := by
  rw [List.map_set, k]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_set]
  split
  · next z => subst z; rw [List.getElem?_map, e, if_pos (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 e).1)]; rfl
  · rfl
theorem find_pick {n q : α → Bool} (h : ∀ x, q x = true → p x = true) (l : List α) : ((l.filter p).filter n).find? q = (l.filter n).find? q := by
  rw [List.filter_filter, List.find?_filter, List.find?_filter]
  congr 1; funext x
  cases e : q x
  · simp
  · simp [h x e]
end

variable {Q σ : Type} {m : Machine Q σ} {V W : Num → Com} {w v : World σ} {p : Id}
theorem named_iff (x : Octets) : (w.files.filter fun y => y.2.1.take 64 = x.nat.take 64) = [] ↔ ¬ Named w x := by
  rw [List.filter_eq_nil_iff]
  exact ⟨fun h ⟨_, y, a, _, b⟩ => h y a (decide_eq_true b), fun h y a b => h ⟨_, y, a, rfl, of_decide_eq_true b⟩⟩
theorem comDescr_eq (h : Inside V W) (e : v.ek = w.ek) (d : Num) : v.comDescr V d = w.comDescr W d := by
  unfold World.comDescr head; rw [e, h.1 d]
theorem input_eq {f : Id × Bytes × Bytes → Bool} (h : ∀ d, v.comDescr V d = w.comDescr W d) (hf : ∀ x, x.1 = p → f x = true)
    (e1 : v.files.filter f = w.files.filter f) {e : Entry} {x : Octets} (e2 : e = .join → (Named v x ↔ Named w x)) (o : Num) :
    v.input V p e o x.nat = w.input W p e o x.nat := by
  have k : ∀ n, (v.files.filter n).find? (·.1 = p) = (w.files.filter n).find? (·.1 = p) := fun n => by
    rw [← find_pick (p := f) (fun y z => hf y (of_decide_eq_true z)), e1, find_pick fun y z => hf y (of_decide_eq_true z)]
  unfold World.input
  cases e <;> simp only [h, k]
  simp only [named_iff, e2 rfl]
theorem input_out (h : Inside V W) (hp : Honest V p) {e : Entry} {x : Octets} (e2 : e = .join → Named (out V w) x) (o : Num) :
    (out V w).input V p e o x.nat = w.input W p e o x.nat :=
  input_eq (v := out V w) (w := w) (f := fun y => decide (Honest V y.1)) (comDescr_eq h rfl) (fun _ z => decide_eq_true (z ▸ hp)) (by simp [out])
    (fun z => ⟨fun ⟨q, y, a, b⟩ => ⟨q, y, (List.mem_filter.1 a).1, b⟩, fun _ => e2 z⟩) o
/-- One of those that vouch is honest in V. -/
theorem vouched_out (h : Inside V W) (hV : ∀ d, (V d).bad.length ≤ (V d).f) {d : Num} {x : Octets}
    (k : (W d).f < ((List.range (W d).N).filter fun i => i ∈ (W d).bad ∨ Has w (d, i) x).length) : Named (out V w) x :=
  Classical.byContradiction fun n => by
    have e : (W d).f = (V d).f ∧ (W d).N = (V d).N := by rw [h.1 d]; exact ⟨rfl, rfl⟩
    refine Nat.not_le.2 k (Nat.le_trans (List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun i a => ?_) (e.1 ▸ hV d))
    obtain ⟨a, b⟩ := List.mem_filter.1 a
    refine Classical.byContradiction fun z => ?_
    have u : Honest V (d, i) := ⟨e.2 ▸ List.mem_range.1 a, z⟩
    exact (of_decide_eq_true b).elim (h.2 _ u).2 fun ⟨y, c, g⟩ => n ⟨_, y, List.mem_filter.2 ⟨c, decide_eq_true (g.1 ▸ u)⟩, g⟩
theorem run_out {P : Proc σ} (hp : Honest V P.who) (c : Call) (x : Bytes) {put put' : σ → Bool → List (Proc σ)}
    (e : ∀ s a, put' s a = (put s a).filter (Honest V ·.who)) :
    (out V w).run m P c x put' = (w.run m P c x put).map fun r => (r.1, out V r.2) := by
  unfold World.run
  rw [map_map']
  congr 1; funext l
  simp only [out, e, List.filter_append, Prod.mk.injEq, World.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · refine congrArg (· ++ _) (List.filter_eq_self.2 fun y hy => ?_).symm
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hy
    exact decide_eq_true hp
  · split
    · rw [List.filter_cons_of_pos (by exact decide_eq_true hp)]
    · rfl
theorem far (h : Inside V W) (hV : ∀ d, (V d).bad.length ≤ (V d).f) (q : Cmd Q) (hq : ∀ p ∈ owner w q, Honest V p) (k : Vouched W w q) :
    step m V (out V w) (shift V w q) = (step m W w q).map fun r => (r.1, out V r.2) := by
  cases q with
  | xof x => rfl
  | make p =>
    have hp := hq p rfl
    simp only [step, shift, hp, h.2 p hp, true_and, show (out V w).ek = w.ek from rfl]
    split
    · refine congrArg (Prog.coin _) (funext fun ys => ?_)
      refine Eq.trans ?_ (map_map' ..).symm
      congr 1; funext l
      simp only [out, Prod.mk.injEq, World.mk.injEq, true_and, and_true]
      funext x; unfold upd
      by_cases z : x = p
      · rw [if_pos z, if_pos z, if_pos (z ▸ hp)]
      · rw [if_neg z, if_neg z]
    · rfl
  | claim p e =>
    have hp := hq p rfl
    simp only [step, shift, hp, h.2 p hp, not_true, false_and, if_false]; rfl
  | hear p x =>
    simp only [step, shift, input_out h (hq p rfl) (e := .batch) nofun]
    split
    · rw [map_map']; rfl
    · rfl
  | copy j kg =>
    refine congrArg (fun l => (Prog.ret (Ans.seen [], { out V w with procs := l }) : Prog Q Y (Ans × World σ))) ?_
    show _ ++ _ = List.filter _ (_ ++ _)
    rw [List.filter_append]
    congr 1
    show List.filter _ (w.procs.filter _)[_]?.toList = _
    cases e : w.procs[j]? with
    | none => rw [pick_none e]; rfl
    | some P =>
      have hp : Honest V P.who := hq _ (by simp [owner, World.actor, e])
      rw [pick_at e (decide_eq_true hp), List.filter_filter]
      simp [List.filter_cons, hp]
  | call j e x y =>
    simp only [step, shift, show (out V w).procs = w.procs.filter (Honest V ·.who) from rfl]
    cases z : w.procs[j]? with
    | none => rw [pick_none z]; rfl
    | some P =>
      have hp : Honest V P.who := hq _ (by simp [owner, World.actor, z])
      rw [pick_at z (decide_eq_true hp)]
      dsimp only
      split
      · exact run_out hp _ _ fun s a => (pick_set z (decide_eq_true hp) (by split <;> exact decide_eq_true hp)).symm
      · rfl
  | start p e o a b x y =>
    have hp := hq p rfl
    simp only [step, shift, input_out h hp fun j => vouched_out h hV (k j), hp, h.2 p hp, if_true, show (out V w).ek = w.ek from rfl,
      show (out V w).secret p = w.secret p from if_pos hp]
    split
    · exact run_out hp _ _ fun s _ => by rw [List.filter_append, List.filter_cons_of_pos (by exact decide_eq_true hp)]; rfl
    · rfl
theorem grew (q : Cmd Q) : Rets (fun r => Grew w r.2 q) (step m W w q) := by
  cases q with
  | xof x => exact fun _ => .inl rfl
  | make p => simp only [step]; split; exact fun ys _ => rets_map _ fun _ => .inl rfl; exact .inl rfl
  | claim p e => simp only [step, Rets]; split <;> exact .inl rfl
  | hear p x => simp only [step]; split; exact rets_map _ fun _ => .inl rfl; exact .inl rfl
  | copy j kg =>
    simp only [step, Rets, Grew, World.actor, List.map_append]
    cases w.procs[j]? with
    | none => exact .inl (List.append_nil _)
    | some P =>
      simp only [Option.toList, List.filter_cons, List.filter_nil]
      split
      · exact .inr ⟨trivial, _, rfl, rfl⟩
      · exact .inl (List.append_nil _)
  | call j e x y =>
    simp only [step]
    split
    · next P z => split; exact rets_map _ fun _ => .inl (map_set_same z (by split <;> rfl)); exact .inl rfl
    · exact .inl rfl
  | start p e o a b x y =>
    simp only [step]
    split
    · split; exact rets_map _ fun _ => .inr ⟨trivial, p, rfl, List.map_append⟩; exact .inl rfl
    · exact .inl rfl
end Threshold.Moulin.Guess
