import Adaptive.GuessOwn
/-! Keys of own parties reach the static game only when a key run reads them. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Classical Orc LazyTools
open E2E (Y upd)
variable {Q σ : Type} {m : Machine Q σ} {V W : Num → Com} {w v : World σ} {p : Id} {e : Id → Option Bytes} {u : List Id}

theorem mapM_sub {α β : Type} {f g : α → Option β} : ∀ l : List α, (∀ a ∈ l, f a = none ∨ f a = g a) →
    (l.mapM f = none ∨ l.mapM f = l.mapM g) ∧ ((∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g)
  | [], _ => ⟨.inr rfl, fun _ => rfl⟩
  | a :: l, h => by
    have ih := mapM_sub l fun b m => h b (List.mem_cons_of_mem _ m)
    rw [List.mapM_cons, List.mapM_cons]
    refine ⟨?_, fun k => by rw [k a List.mem_cons_self, ih.2 fun b m => k b (List.mem_cons_of_mem _ m)]⟩
    rcases h a List.mem_cons_self with z | z
    · exact .inl (by rw [z]; rfl)
    · exact ih.1.imp (fun y => by rw [y]; cases f a <;> rfl) fun y => by rw [y, z]
theorem Kept.sub (k : Kept V e u w) (x : Id) : e x = none ∨ e x = w.ek x := by
  cases z : e x with
  | none => exact .inl rfl
  | some b => exact .inr (k.1 x b z).1.symm
/-- The keys after the claims for l. -/
noncomputable def more (w : World σ) (l : List Id) (e : Id → Option Bytes) (x : Id) : Option Bytes := if x ∈ l then w.ek x else e x
theorem input_thin (k : Kept V e u w) (en d a b x y) (hp : (w.ek p).isSome) :
    (thin V (more w (u.filter (Due W w · (.start p en d a b x y : Cmd Q))) e) w).input W p en d x.nat = w.input W p en d x.nat := by
  generalize hl : u.filter _ = l
  have f : (thin V (more w l e) w).files = w.files := rfl
  have s := fun c => mapM_sub (f := fun i => (thin V (more w l e) w).ek (c, i)) (g := fun i => w.ek (c, i)) (List.range (W c).N) fun i _ => by
    simp only [thin, more]; split; exact .inr rfl; split; exact .inr rfl; exact k.sub _
  cases z : w.input W p en d x.nat with
  | some o =>
    have r : ∀ c, c = p.1 ∨ c = d → (thin V (more w l e) w).comDescr W c = w.comDescr W c := fun c j => by
      unfold World.comDescr
      rw [(s c).2 fun i _ => ?_]
      simp only [thin, more]; split; rfl
      next n =>
        split; rfl
        next o => exact (k.wait _ n).resolve_right fun a => o (hl ▸ List.mem_filter.2 ⟨a, decide_eq_true ⟨hp, by rw [z]; rfl, j⟩⟩)
    rw [← z]
    unfold World.input
    simp only [f, r _ (.inl rfl), r _ (.inr rfl)]
  | none =>
    have r : ∀ c, (thin V (more w l e) w).comDescr W c = none ∨ (thin V (more w l e) w).comDescr W c = w.comDescr W c := fun c => by
      unfold World.comDescr; exact (s c).1.imp (fun z => by rw [z]; rfl) fun z => by rw [z]
    revert z
    unfold World.input
    rcases r p.1 with a | a <;> rcases r d with b | b <;> cases en <;> simp only [f, a, b] <;> simp
theorem thin_step (h : Inside V W) (k : Kept V e u w) (q : Cmd Q) (hq : ∀ p ∈ owner w q, Honest V p) :
    step m W (thin V (more w (u.filter (Due W w · q)) e) w) q =
      (step m W w q).map fun r => (r.1, thin V (more w (u.filter (Due W w · q)) e) r.2) := by
  have ek : ∀ e p, Honest V p → (thin V e w).ek p = w.ek p := fun _ _ a => if_pos a
  cases q with
  | xof x => rfl
  | copy j kg => rfl
  | claim p b => simp only [step, h.2 p (hq p rfl), not_true, false_and, if_false]; rfl
  | make p =>
    simp only [step, ek _ p (hq p rfl)]; split
    · refine congrArg (Prog.coin _) (funext fun ys => Eq.trans ?_ (map_map' ..).symm)
      congr 1; funext l
      simp only [thin, Prod.mk.injEq, World.mk.injEq, true_and, and_true]
      funext x; unfold upd
      by_cases z : x = p
      · rw [if_pos z, if_pos z, if_pos (z ▸ hq p rfl)]
      · rw [if_neg z, if_neg z]
    · rfl
  | hear p x =>
    simp only [step, show ∀ e, (thin V e w).input W p .batch 0 x.nat = w.input W p .batch 0 x.nat from fun _ => rfl]
    cases w.input W p .batch 0 x.nat with
    | some y => dsimp only; rw [map_map']; rfl
    | none => rfl
  | call j en x y =>
    simp only [step, show ∀ e, (thin V e w).procs = w.procs from fun _ => rfl]; split
    · split
      · rw [World.run, World.run, map_map']; rfl
      · rfl
    · rfl
  | start p en d a b x y =>
    simp only [step, ek _ p (hq p rfl)]
    cases z : w.ek p with
    | none => rfl
    | some u =>
      rw [input_thin k _ _ _ _ _ _ (by rw [z]; rfl)]
      split
      · split
        · rw [World.run, World.run, map_map']; rfl
        · rfl
      · rfl
/-- Keys stay, and so do the committees that were named. -/
def Stays (W : Num → Com) (w : World σ) (q : Cmd Q) (w' : World σ) : Prop :=
  (∀ x, w'.ek x = w.ek x ∨ w.ek x = none ∧ owner w q = some x) ∧ (∀ d, Read w d → Read w' d) ∧ ∀ x, Due W w x q → Read w' x.1
theorem stays (q : Cmd Q) (ok : ∀ p ∈ w.actor q, Honest W p) : Rets (fun r => Stays W w q r.2) (step m W w q) := by
  have idle : (∀ x, w.ek x = w.ek x ∨ w.ek x = none ∧ owner w q = some x) ∧ (∀ d, Read w d → Read w d) ∧ ∀ x : Id, False → Read w x.1 :=
    ⟨fun _ => .inl rfl, fun _ => id, nofun⟩
  have new : ∀ {p y}, w.ek p = none → ∀ x, upd w.ek p y x = w.ek x ∨ w.ek x = none ∧ some p = some x := fun {p _} n x =>
    if c : x = p then .inr ⟨c ▸ n, c ▸ rfl⟩ else .inl (if_neg c)
  cases q with
  | xof x => exact fun _ => idle
  | make p => simp only [step]; split; next z => exact fun _ _ => rets_map _ fun _ => ⟨new z.2, idle.2⟩
              exact idle
  | claim p b => simp only [step, Rets]; split; next z => exact ⟨new z.2.1, idle.2⟩
                 exact idle
  | hear p x => simp only [step]; split; exact rets_map _ fun _ => idle; exact idle
  | copy j kg => exact ⟨idle.1, fun d ⟨P, a, b⟩ => ⟨P, List.mem_append_left _ a, b⟩, nofun⟩
  | call j en x y =>
    simp only [step]; split
    · next P z =>
      split
      · refine rets_map _ fun _ => ⟨idle.1, fun d ⟨U, a, b⟩ => ?_, nofun⟩
        have := List.mem_map_of_mem (f := fun P : Proc σ => (P.who, P.task)) a
        rw [← map_set_same z ?_] at this
        · obtain ⟨U', a', c⟩ := List.mem_map.1 this
          exact ⟨U', a', by rw [(Prod.mk.inj c).1, (Prod.mk.inj c).2]; exact b⟩
        · split <;> rfl
      · exact idle
    · exact idle
  | start p en d a b x y =>
    simp only [step, if_pos (ok p rfl)]; split
    · exact rets_map _ fun _ => ⟨idle.1, fun d ⟨P, a, b⟩ => ⟨P, List.mem_append_left _ a, b⟩,
        fun u z => ⟨_, List.mem_append_right _ List.mem_cons_self, z.2.2.imp Eq.symm Eq.symm⟩⟩
    · next n => exact ⟨idle.1, idle.2.1, fun _ z =>
        let ⟨_, u⟩ := Option.isSome_iff_exists.1 z.1; let ⟨_, u'⟩ := Option.isSome_iff_exists.1 z.2.1; (n _ _ u u').elim⟩
theorem Stays.key {q : Cmd Q} {w' x b} (h : Stays W w q w') (z : w.ek x = some b) : w'.ek x = some b :=
  (h.1 x).elim (·.trans z) fun y => nomatch z.symm.trans y.1
theorem Kept.mine {q : Cmd Q} {w'} (k : Kept V e u w) (h : Stays W w q w') (o : owner w q = some p) (hp : ¬ Honest V p) : Kept V e (p :: u) w' :=
  ⟨fun x b z => ⟨h.key (k.1 x b z).1, h.2.1 _ (k.1 x b z).2⟩, fun x a => (List.mem_cons.1 a).elim (· ▸ hp) (k.2 x), fun x a =>
    (h.1 x).elim (fun y => (k.3 x a).imp (·.trans y.symm) (List.mem_cons_of_mem _)) fun y => .inr (Option.some.inj (o.symm.trans y.2) ▸ List.mem_cons_self)⟩
theorem Kept.other {q : Cmd Q} {w'} (k : Kept V e u w) (h : Stays W w q w') (o : ∀ p ∈ owner w q, Honest V p) :
    Kept V (more w (u.filter (Due W w · q)) e) (u.filter fun x => ¬ decide (Due W w x q)) w' := by
  refine ⟨fun x b z => ?_, fun x a => k.2 x (List.mem_filter.1 a).1, fun x a => ?_⟩ <;> unfold more at *
  · split at z
    · next y => exact ⟨h.key z, h.2.2 x (of_decide_eq_true (List.mem_filter.1 y).2)⟩
    · exact ⟨h.key (k.1 x b z).1, h.2.1 _ (k.1 x b z).2⟩
  · rw [(h.1 x).resolve_right fun y => a (o x y.2)]
    split
    · exact .inl rfl
    · next n => exact (k.3 x a).imp id fun y => List.mem_filter.2 ⟨y, decide_eq_true fun j => n (List.mem_filter.2 ⟨y, j⟩)⟩
theorem Knows.due (K : Knows m V w v) : Due (Q := Q) W v = Due W w := funext fun _ => funext fun q => by
  cases q with
  | start p en d a b x y =>
    have f : ∀ u : World σ, ((u.files.filter fun z => z.2.1.take 64 = x.nat.take 64).find? (·.1 = p)).isSome ↔ Has u p x := fun u => by
      simp [Has, and_comm, and_left_comm]
    have r : ∀ c, v.comDescr W c = w.comDescr W c := comDescr_eq ⟨fun _ => rfl, fun _ => id⟩ K.1
    have : (v.input W p en d x.nat).isSome ↔ (w.input W p en d x.nat).isSome := by
      have := ((f v).trans (K.5 p x)).trans (f w).symm
      unfold World.input
      cases en <;> simp only [r, named_iff, Named, K.5, Option.isSome_map, this]
      revert this
      generalize List.find? _ (List.filter _ v.files) = a; generalize List.find? _ (List.filter _ w.files) = b
      cases a <;> cases b <;> simp
    simp only [Due, K.1, this]
  | _ => rfl
theorem shed_all (K : Knows m V w v) (k : Kept V e u w) (hp : ¬ Honest V p) : Knows m V (w.shed p) (v.shed p) ∧ Kept V e u (w.shed p) ∧
    (w.shed p).procs = w.procs ∧ out V (thin V e w) = out V (thin V e (w.shed p)) := by
  have c : (∀ P ∈ v.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1) ↔ ∀ P ∈ w.procs, P.who.1 ≠ p.1 ∧ P.task.other ≠ p.1 := by
    rw [K.3, List.forall_mem_map]
    exact forall_congr' fun P => by unfold mask; split <;> rfl
  unfold World.shed
  simp only [c]
  split
  · next z =>
    have n : ∀ x b, e x = some b → x ≠ p := fun x b j y => let ⟨P, a1, a2⟩ := (k.1 x b j).2; a2.elim (y ▸ (z P a1).1) (y ▸ (z P a1).2)
    refine ⟨⟨by rw [K.1], fun x a => by simp only [upd, K.2 x a], K.3, K.4, K.5⟩,
      ⟨fun x b j => ⟨(if_neg (n x b j)).trans (k.1 x b j).1, (k.1 x b j).2⟩, k.2, fun x a => ?_⟩, rfl, ?_⟩
    · by_cases y : x = p
      · exact .inl ((Option.eq_none_iff_forall_ne_some.2 fun b j => n x b j y).trans (if_pos y).symm)
      · exact (k.3 x a).imp (·.trans (if_neg y).symm) id
    · simp only [out, thin, World.mk.injEq, and_true]
      constructor <;> funext x <;> split <;> first | rfl | exact (if_neg fun (y : x = p) => hp (y ▸ ‹_›)).symm
  · exact ⟨K, k, rfl, rfl⟩
theorem Own.same' {r r'} (H : Own m V w p r r') (hp : ¬ Honest V p) (f : r.2.flag = w.flag) : out V (thin V e w) = out V (thin V e r.2) := by
  obtain ⟨-, -, a, k⟩ := H
  simp only [out, thin, World.mk.injEq, true_and, and_true] at a ⊢
  refine ⟨funext fun x => ?_, a.1.symm, a.2.1.symm, a.2.2.1.symm, a.2.2.2.symm, f.symm⟩
  split
  · next u => rcases k with k | ⟨-, b, k⟩ <;> rw [k]; exact (if_neg fun (y : x = p) => hp (y ▸ u)).symm
  · rfl
end Threshold.Moulin.Guess
