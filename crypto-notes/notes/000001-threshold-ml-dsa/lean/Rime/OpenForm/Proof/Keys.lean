import Rime.OpenForm.Proof.Rel
import Rime.Proof.Game.KeyMove
/-! # Key generation keeps the relation -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control
open Rime.Open (setting signer)
open Model (Counts Links)
open Model.Key (bind_eq late_test bind_late map_ite avg_fixed_bind avg_fixed_map avg_fixed_pure)
open Common.Hop (avg_map avg_le_avg avg_const)
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β O : Type} {Rep : O → Type} (g : Table ℓ W) (p : Description (setting ℓ W)) (seed : Key)
  (i : Party (setting ℓ W))

theorem val_sign (c m r) : Live.val g (signAs seed c m r) = W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r := by
  simp only [signAs, val_bind, val_H, Option.bind_some, val_need]
theorem val_hostSign (h : Sound W) (c m r) : Live.val g (identitySign seed c m r) = Live.val g (signAs seed c m r) := by
  rw [val_sign]; simp only [identitySign, val_bind, val_H, Option.bind_some, val_need]
  cases e : W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context c) m.bytes r with
  | none => rfl
  | some s => simp only [Option.bind_some, val_test, val_pure]; rw [if_pos (h _ _ _ _ _ e)]; rfl
theorem sure_sign (c m r) : Sure (signAs (T := signer ℓ W) seed c m r) := (Sure.H _).bind fun _ => Sure.need _
attribute [local irreducible] Sure in
theorem sure_round (x a r) : Sure (roundZ (T := signer ℓ W) p seed i x a r) := by
  cases a <;> cases r <;> unfold roundZ pairIds pairKeys <;>
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.test _ | exact Sure.pure _ | exact Sure.failure | exact sure_keyId ..
    | exact sure_piece .. | exact sure_payload .. | exact sure_view .. | exact sure_sign .. | exact sure_unbox ..
    | exact sure_load .. | apply Sure.bind | apply Sure.all | apply Sure.mapM | apply Sure.ite | apply Sure.elim
    | apply Sure.discard | apply Sure.map | intro _ | split
theorem test_bind (q : Prop) (f : Unit → Option β) : (Live.val g (test q)).bind f = if q then f () else none := by rw [val_test, ite_bind]
theorem all_bind {ι : Type} (l : List ι) (t : ι → Y (signer ℓ W) Unit) (f : Unit → Option β) :
    (Live.val g (all l t)).bind f = if ∀ a ∈ l, Live.val g (t a) = some () then f () else none := by rw [val_all, ite_bind]
theorem forall_parties {P : Party (setting ℓ W) → Prop} (h : P i) : (∀ j ∈ parties (setting ℓ W), P j) ↔ ∀ j ∈ others i, P j := by
  refine ⟨fun f j hj => f j (List.mem_filter.1 hj).1, fun f j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ h
  · exact f j (List.mem_filter.2 ⟨hj, by simpa using e⟩)
theorem step_val (h : Sound W) (hk : p.keys i = hostKey g seed) (a r) (ha : Signed g seed i a) :
    (Live.val g (roundZ p seed i true a r)).map id = (Live.val g (Run.step p seed i a r)).map id := by
  cases a <;> cases r <;> try (simp only [roundZ, Run.step]; done)
  · simp only [roundZ, Run.step, val_bind, val_H, Option.bind_some, val_hostSign g seed h]
  · simp only [roundZ, Run.step, pairIds, val_bind, val_H, Option.bind_some, test_bind, all_bind, val_test_some, forall_const, val_expand,
      Bool.false_eq_true, if_false, val_pure]
    refine map_ite .rfl fun e₀ => map_ite (forall_parties i (by rw [e₀, hk]; exact ha)) fun _ => map_ite .rfl fun _ => map_ite .rfl fun _ => ?_
    exact congrArg _ (bind_eq rfl fun _ => Option.bind_comm _ _)
  · simp only [roundZ, Run.step, val_bind, val_H, Option.bind_some, val_pure, test_bind, val_mapM', all_bind, val_test_some]
    exact late_test (by simp only [forall_and]; tauto) (fun _ => Iff.rfl) fun x => rfl
  · simp only [roundZ, Run.step, pairKeys, val_bind, val_H, Option.bind_some, val_hostSign g seed h, forall_const, Bool.false_eq_true, if_false,
      val_pure, Option.map_id, id]
    iterate 4 refine bind_eq rfl fun _ => ?_
    refine bind_eq ?_ fun _ => rfl
    congr 2
theorem step_law (h : Sound W) (hk : p.keys i = hostKey g seed) (a r) (ha : Signed g seed i a) :
    fixed g (roundZ (T := signer ℓ W) p seed i true a r).run = fixed g (Run.step (T := signer ℓ W) p seed i a r).run := by
  rw [fixed_of_noDraw g (sure_round ..), fixed_of_noDraw g (sure_step ..)]
  have := step_val g p seed i h hk a r ha
  rw [Option.map_id] at this; exact congrArg PMF.pure this

def Post (u : Y (signer ℓ W) α) (P : α → Prop) : Prop := ∀ o ∈ (fixed g u.run).support, ∀ y ∈ o, P y
section
variable {g} {P : β → Prop}
theorem Post.pure {b : β} (h : P b) : Post g (Pure.pure b) P := fun o ho y hy => by
  cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy; exact h
theorem Post.failure : Post g Alternative.failure P := fun o ho y hy => by cases (PMF.mem_support_pure_iff _ _).1 ho; cases hy
theorem Post.after {u : Y (signer ℓ W) α} {f : α → Y (signer ℓ W) β} {Q : α → Prop} (hu : Post g u Q) (h : ∀ a, Q a → Post g (f a) P) :
    Post g (u >>= f) P := fun o ho => by
  rw [OptionT.run_bind, Option.elimM, fixed_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨_ | a, ha, ho⟩ := ho
  · exact Post.failure o ho
  · exact h a (hu _ ha a rfl) o ho
theorem Post.bind {u : Y (signer ℓ W) α} {f : α → Y (signer ℓ W) β} (h : ∀ a, Post g (f a) P) : Post g (u >>= f) P :=
  Post.after (Q := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => h a
theorem Post.H {x} {f : x.Ans → Y (signer ℓ W) β} (h : Post g (f (g (.h x))) P) : Post g (_root_.Rime.H x >>= f) P := h
theorem Post.ite {c : Prop} [Decidable c] {u u' : Y (signer ℓ W) β} (h : Post g u P) (h' : Post g u' P) :
    Post g (if c then u else u') P := by split <;> assumption
theorem Post.sign (h : Sound W) (c m r) :
    Post g (signAs seed c m r) fun s => W.identity.verify (hostKey g seed) (context c) m.bytes s := fun o ho y hy => by
  rw [fixed_of_noDraw g (sure_sign seed c m r), PMF.mem_support_pure_iff] at ho
  exact h _ _ _ _ _ ((val_sign g seed c m r).symm.trans (ho.symm.trans hy))
end
attribute [local irreducible] Post
theorem signed_start : Post g (Rime.start p seed i) fun y => seen y.1 = some y.1 ∧ Signed g seed i y.2 := by
  unfold Rime.start
  repeat' first | exact .pure ⟨rfl, trivial⟩ | apply Post.bind | intro _
theorem signed_round (h : Sound W) (x a r) : Post g (roundZ p seed i x a r) fun y => seen y.1 = some y.1 ∧ ∀ a' ∈ y.2, Signed g seed i a' := by
  cases a <;> cases r <;> unfold roundZ <;>
  repeat' first
    | exact .failure | exact .pure ⟨rfl, fun _ e => by cases e <;> trivial⟩
    | exact (Post.sign seed h ..).after fun _ v => .pure ⟨rfl, fun _ e => by cases e; exact v⟩
    | (with_reducible_and_instances apply Post.H) | apply Post.bind | apply Post.ite | intro _

variable {g}
theorem avg_send (γ : (o : O) → Rep o) (y : Send ℓ W) (f : y.Reply → α) (b) (F : α × Low ℓ W → ℝ≥0∞) :
    avg (lawWith (low g γ) (f <$> send y) b) F = avg (fixed g (Rime.answer y.call b)) fun r => F (f r.1, r.2) :=
  (avg_bind ..).trans (congrArg (avg (fixed g (Rime.answer y.call b))) (funext fun r => avg_pure (f r.1, r.2) F))
theorem rel_runs {s L b} (h : Rel g s L b) (l : List (Fin ℓ.n × Option (Run (setting ℓ W))))
    (hl : ∀ y ∈ l, y ∈ s.runs ∨ y.1 ∉ W.C ∧ ∀ a ∈ y.2, Signed g (s.seed y.1) y.1 a) :
    Rel g { s with runs := l } L { b with runs := l } :=
  { h with
    runs := rfl
    seats := fun y hy => (hl y hy).elim (h.seats y) (·.1)
    signed := fun y hy => (hl y hy).elim (h.signed y) (·.2) }
theorem pure_le {α α' : Type} {a : α} {a' : α'} {F F'} (h : F a ≤ F' a') :
    avg (fixed g (pure a : X (signer ℓ W) α)) F ≤ avg (fixed g (pure a' : X (signer ℓ W) α')) F' :=
  (avg_pure ..).trans_le (h.trans_eq (avg_pure a' F').symm)
theorem moves_start {k} (hu : Covers W k) (j) : Moves g k (.start j) := fun O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.start j) (fun r : Option (Message (setting ℓ W)) => (r.bind seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  cases pa' with
  | none => exact pure_le (le _ _ _ _ h)
  | some p =>
    simp only [answer, Rime.answer]
    by_cases hj : j ∈ W.C
    · rw [if_neg (not_not.2 hj), if_neg fun c => c.1 hj]; exact pure_le (le _ _ _ _ h)
    rw [if_pos hj, avg_fixed_bind]
    split
    · rw [avg_fixed_map]
      have sg := signed_start g p (sd' j) j; rw [Post] at sg
      refine avg_le_avg fun o ho => (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq ?_)
      · refine (List.mem_append.1 hy).imp_right fun e => ?_
        cases List.mem_singleton.1 e
        refine ⟨hj, fun a ha => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
        exact (sg o ho y hy).2
      · obtain _ | y := o
        · rfl
        · simp only [Option.map_some, Option.bind_some, (sg _ ho y rfl).1]
    · rename_i c
      refine ((avg_le_avg fun o _ => (avg_pure ..).trans_le (out _ _ ?_).le).trans_eq (avg_const _ 0)).trans zero_le
      by_contra n
      exact c ⟨hj, has_run hu (s := ⟨sd', vk, some p, ru', pr, ke, lg⟩) n⟩
theorem moves_deliver {k} (hs : Sound W) (m r) : Moves g k (.deliver m r) := fun O Rep γ s L b F F' h le out => by
  refine le_of_le_of_eq ?_ (avg_send (g := g) γ (.step m r) (fun r : Option (Message (setting ℓ W)) => (r.bind seen, L)) b F').symm
  obtain ⟨sd, vk, pa, ru, pr, ke, lg⟩ := s; obtain ⟨sd', vk', pa', aw, ru', pr', lk, lg'⟩ := b
  obtain rfl : sd' = sd := h.seed
  obtain rfl : pa' = pa := h.params
  obtain rfl : ru' = ru := h.runs
  simp only [answer, Rime.answer]
  cases pa' with
  | none => exact pure_le (le _ _ _ _ h)
  | some p =>
    rcases e : ru'[m]? with _ | ⟨j, _ | a⟩
    · exact pure_le (le _ _ _ _ h)
    · exact pure_le (le _ _ _ _ h)
    have mem := List.mem_of_getElem? e
    have hj := h.seats _ mem
    have hk : p.keys j = hostKey g (sd' j) := Option.some.inj ((h.named p rfl j hj).symm.trans (h.hosts j hj))
    have sg := signed_round g p (sd' j) j hs true a r; rw [Post] at sg
    dsimp only
    rw [avg_fixed_bind, avg_fixed_bind, ← step_law g p _ j hs hk a r (h.signed _ mem a rfl)]
    refine avg_le_avg fun o ho => (avg_pure ..).trans_le ((le _ _ _ _ (rel_runs h _ fun y hy => ?_)).trans_eq ?_)
    · refine (List.mem_or_eq_of_mem_set hy).imp_right fun e => ?_
      subst e
      refine ⟨hj, fun a ha => ?_⟩
      obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.1 ha
      exact (sg o ho y hy).2 a ha
    · rw [avg_fixed_map]
      cases o with
      | some y => rw [Option.elim_some, avg_fixed_pure]; simp only [Option.map_some, Option.bind_some, (sg _ ho y rfl).1]
      | none =>
        obtain ⟨ks, x, ps, v⟩ := val_spill (T := signer ℓ W) g j a r
        rw [Option.elim_none, fixed_of_noDraw g (sure_spill (T := signer ℓ W) j a r), avg_pure]
        exact (congrArg (fun z : Option (Message (setting ℓ W)) => F' ((z.bind seen, L), _)) v).symm
theorem fixed_hostSign (h : Sound W) (seed c m r) :
    fixed g (identitySign (T := signer ℓ W) seed c m r).run = fixed g (signAs (T := signer ℓ W) seed c m r).run := by
  exact (fixed_of_noDraw g (sure_hostSign seed c m r)).trans ((congrArg PMF.pure (val_hostSign g seed h c m r)).trans
    (fixed_of_noDraw g (sure_sign seed c m r)).symm)
end Rime.Tie.OpenTie.Outer
