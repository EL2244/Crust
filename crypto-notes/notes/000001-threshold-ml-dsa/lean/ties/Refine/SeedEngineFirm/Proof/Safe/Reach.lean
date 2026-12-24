import Refine.SeedEngineFirm.Proof.Safe.Grow
/-! # Firm parties: the invariant holds in all states that are reached -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m : Mem} {x : Member} {y : Party} {aes : Cipher} {k : keys.Keys}

theorem start_good {c s q held P coins out} (h : FirmOk P) (e : Member.start aes k c s q held P coins = .ok (x, out)) : Good x := by
  unfold Member.start at e
  split at e
  swap
  · cases e
  rename_i c
  obtain ⟨⟨⟨-, -, -, -, -, me, -⟩, -⟩, p, -, -, -, -, b, -, -, o⟩ := c
  cases e
  have no {p : Prop} (t : Vec.none.There) : p := absurd rfl t
  refine ⟨⟨h, ?_, Nat.zero_le _, rfl, rfl⟩, fun _ => ⟨fun _ => ⟨rfl, b, rfl, rfl, rfl, rfl,
    ⟨fun _ => no, fun _ _ => no, fun _ _ => no⟩, rfl⟩, nofun, nofun⟩⟩
  simp only [targets, SeedEngine.members, Finset.mem_union, Finset.mem_filter, Finset.mem_range, o] at me
  show P.parties.preparers.val.testBit k.me.val = true
  rw [p]
  exact (me.resolve_right (by simp)).2
theorem locks_more (L : Locks x) (e : y.plan = x.plan) (g : ∀ p, (x.mem.publics p).There → (y.mem.publics p).There) : Locks (x.on y) := by
  unfold Locks Member.noteOf Check.shownAt at *
  dsimp only
  rw [e]
  refine ⟨L.1, fun j hj => ?_⟩
  have := L.2 j hj
  revert this
  cases (step x.plan _).public
  exacts [id, g _]
theorem settle_good (G : Good x) : Good x.settle.2 := by
  unfold Member.settle
  split
  swap
  · exact good_stop G.1
  rename_i s
  obtain ⟨j, l, w⟩ := G.2 (by simp [s])
  refine ⟨G.1, fun _ => ⟨fun t => by simpa [s] using (j t).1, fun t => locks_more (l t) rfl fun _ => form_publics _ ▸ id, fun t => ?_⟩⟩
  have A := (w t).2.1 s
  obtain ⟨g, W⟩ := form_at (σ := x.done) G.1.1 A.mems.shaped A.waits
  exact ⟨(w t).1, fun _ => ⟨A.mems.grows g, W, A.links, A.works, A.names, fun b t => g.handed _ (A.lock b t)⟩,
    fun t => nomatch s.symm.trans t⟩
theorem openBatch_good (G : Good x) : Good x.openBatch.2 := by
  unfold Member.openBatch
  split
  exacts [good_idle G.1 nofun nofun nofun, G]
theorem good_grows (G : Good x) {r} (u : x.Until r) (g : Grows x.plan x.done x.mem m) : Good { x with mem := m } := by
  refine ⟨G.1, fun n => ?_⟩
  obtain ⟨j, l, w⟩ := G.2 n
  refine ⟨fun t => ?_, fun t => locks_more (y := { x.toParty with mem := m }) (l t) rfl g.publics,
    fun t => ⟨(w t).1, fun s => ((w t).2.1 s).grows g, fun s => ?_⟩⟩
  · rcases u.1 with s | s <;> exact nomatch s.symm.trans (j t).1
  · rcases u.1 with e | e <;> exact nomatch e.symm.trans s
/-- A firm plan has no given factors. -/
theorem no_factors (h : FirmOk y.plan) {i l} (w : y.MayWeigh i l) : False := by
  obtain ⟨-, ⟨l, hl, -⟩, lt, -⟩ := w
  simp [(batch_of h (in_batch h hl)).search.plain.1] at lt
theorem gift_good (G : Good x) (g : Gift x.toParty y) : Good (x.on y) := by
  cases g with
  | give w ring c d v h i t _ => exact good_grows G h.2.2 (grows_points (h.1.2.1 ▸ shape_of_isVec i t) fun _ => h.2.2.2)
  | «show» p c d v h i t => exact good_grows G h.2.2 (grows_publics t fun _ => isK_of_isVec i t)
  | picks p l h => exact good_grows G h.2.2.2 (grows_publics nofun fun r => nomatch h.2.1.2.symm.trans r)
  | enter w ring c d v h i t =>
    have : ∃ r, x.Until r := by
      have := h.2.2; split at this
      exacts [⟨_, this⟩, ⟨_, this⟩, ⟨_, this.2⟩, this.elim]
    exact good_grows G this.choose_spec (grows_values t fun r => isK_of_isVec (h.1.2.1.symm.trans r ▸ i) t)
  | hand p ring c d v h i t => exact good_grows G h.2.2.2.1 (grows_handed t)
  | factors i l h => exact (no_factors G.1.1 h).elim

theorem poured_grows {P : Plan} {σ : ℕ} {y : ℕ → Vec} {g : Prop} (c : g) (put : (ℕ → Vec) → Mem) (pairs : List (Usize × Usize))
    (all : ∀ a ∈ pairs, ∀ v, Grows P σ (put v) (put (update v a.2.val (y a.1.val)))) (s : ℕ → Vec) :
    Grows P σ (put s) (put (pouredOn g pairs y s)) := by
  induction pairs generalizing s with
  | nil => exact .refl _ _
  | cons a t ih =>
    simp only [pouredOn, List.foldl_cons, if_pos c] at ih ⊢
    exact (all a (by simp) _).trans (ih (fun c hc => all c (by simp [hc])) _)
theorem pour_good {t j Q s u} (G : Good x) (S : Stands Q s u) (A : Alike Q x.plan t) : Good (x.pour t j u).2 := by
  unfold Member.pour
  split
  swap
  · exact good_stop G.1
  rename_i n
  refine good_ends (a := (_, { x with mem := pourInto t u x.mem })) G.1 fun _ e => ?_
  have c : AllThere t u := by by_contra c; simp [c] at e
  have g := poured_grows (P := x.plan) (σ := x.done) c (fun v => { pourInto t u x.mem with publics := v }) t.publics.val (fun p hp v => by
    obtain ⟨p1, -, p3⟩ := A.publics p hp
    refine grows_publics (c.2 p hp) fun r => ?_
    have := p3 _ _ (S.publics.2 _ (S.publics.1 ▸ p1))
    exact isK_of_isVec (r ▸ this.isVec (not_picks (by simp [r]))) (c.2 p hp)) x.mem.publics
  have g' := poured_grows (P := x.plan) (σ := x.done) c (fun v => { x.mem with points := v }) t.wires.val (fun w hw v => by
    obtain ⟨w1, ⟨-, w2, -⟩, -⟩ := A.wires w hw
    exact grows_points (w2 ▸ shape_of_isVec (S.points.2 _ (S.points.1 ▸ w1)) (c.1 w hw)) fun _ => n.1.2.trans (Nat.zero_le _)) x.mem.points
  exact good_grows G n.1 (g'.trans g)

theorem reached_good (h : Member.Reached aes x) : Good x := by
  induction h with
  | start k c s q held P coins x out _ h _ _ e => exact start_good h e
  | «open» k id coins names P x _ h e => exact open_good h e
  | grow x k P _ _ h ih => exact grow_good ih h
  | take x k reply a _ _ e ih => exact (take_fine ih _).2 a e
  | send x k a _ _ e ih => exact (send_fine ih).2 a e
  | finish x reply a _ e ih =>
    obtain ⟨b, e', G⟩ := finish_fine ih (bytes reply.val)
    exact Except.ok.inj (e'.symm.trans e) ▸ G
  | settle x _ ih => exact settle_good ih
  | stop x _ ih => exact good_stop ih.1
  | close x _ ih => exact good_close ih
  | openBatch x _ ih => exact openBatch_good ih
  | gift x y _ g ih => exact gift_good ih g
  | pour x t j Q s u _ S A ih => exact pour_good ih S A

end Refine.SeedEngineFirm.Proof.Safe
