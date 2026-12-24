import Graupel.Turns.Whole.Proof.JoinRun
/-! Graupel with tokens, from ideal pads to stored shares: the steps on attempts before the opening. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w : World C S} {r : ℕ} {i : Fin 56}
  {B : Fixed S} {W : Content S} {a : At S}

theorem Evaluated.block (e : G.Evaluated w B) {b} (u : B.block i = some b) : ∃ h : i.val / 7 < B.task.nb + 1,
    b = S.eval G.T (streamsOf G.top B.tau B.task.nb ⟨i / 7, h⟩) := by
  have l : (Fin.ofNat 8 (i.val / 7)).val = i / 7 := Nat.mod_eq_of_lt (by omega)
  rw [Fixed.block] at u; split_ifs at u
  obtain ⟨h, v⟩ := e.2.2.2 _ _ u
  exact ⟨l ▸ h, v.trans (by simp only [l])⟩
theorem asked_of_block {b} (u : B.block i = some b) : i ∈ B.asked := by_contra fun n => by simp [Fixed.block, n] at u
variable (z : G.Inv s w)
include z
theorem Inv.holds (e : Shown w W a) : s.Holds a.run a.party W.toFixed := let ⟨_, u⟩ := e.2.2; (z.padded.sent _ _ _ _ u).2.2.1
theorem kept_ora (x) : G.Kept w s (.ora x) := (sim_ora x).map fun _ _ e _ => e ▸ z
theorem kept_b4 : G.Kept w s (.b4 r i) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next j B R T =>
  split
  swap; · exact .pure fun _ => z
  next b blk =>
  refine (sim_fix _ _).map ?_
  rintro _ _ (⟨rfl, rfl⟩ | ⟨h, c, y, u, e, rfl, rfl⟩) a
  · exact z
  obtain ⟨g, d, f⟩ := grow_seal (st := .w (B.rid G.N) i j) z (later_put (r := r) (i := i)
    (y := .fixed ⟨r, j, i, b, s.toward r⟩ c) (by simp [T, Try.rank])) e
    (f := update w.kept h (some (⟨r, j, i, b, s.toward r⟩, B, y))) (f' := update w.body h y) a.2.1
    fun _ n => by simp [n]
  exact z.quiet g a d (z.ran.put g ⟨rfl, rfl, B, .inl R, blk, h, u, by simp [Commit.State.sealAt], by simp⟩
    (fun _ _ _ _ _ _ => by simp [R]) rfl nofun) f rfl rfl rfl (fun _ _ _ => rfl) rfl rfl rfl rfl z.stored
theorem kept_ready {x} : G.Kept w s (.ready r x) := by
  rw [Kept, answer]
  refine .pure ?_
  split
  swap; · exact fun _ => z
  next j B R =>
  split_ifs with ok <;> intro al
  swap; · exact z
  have next : r < s.next := not_le.1 fun l => by simp [z.ran.fresh r l] at R
  have m := later_run (s := s) (r := r) (R := .ready j B x) (fun k B' u => by
    obtain ⟨rfl, rfl⟩ := holds_same u (.inl R); exact .inr ⟨x, rfl⟩) (by simp [R, Run.task]) s.next s.toward
  refine z.memory m al (z.ran.run (.self m) ⟨z.ran.coined (.inl R), fun i a c e => ?_⟩ nofun ⟨next, le_rfl, z.ran.cap⟩
    (by simp only [R, Run.size]; omega) (.inl (R ▸ rfl)))
  obtain ⟨rfl, rfl, B', u, v⟩ := show G.Trying s w r i (.fixed a c) from e ▸ z.ran.tries r i
  obtain ⟨rfl, rfl⟩ := holds_same u (.inl R)
  obtain ⟨a', c', e', o⟩ := ok _ (asked_of_block v.1)
  cases e.symm.trans e'; exact o
theorem kept_w1 {I D m} : G.Kept w s (.w1 r I D m) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next j B x R =>
  split_ifs with ok
  swap; · exact .pure fun _ => z
  refine (Sim.reads fun _ _ a => Sign.yields_digest (yields_hash a) _ _).map ?_
  rintro _ w' ⟨rfl, hw⟩
  obtain rfl := hw.symm
  set W : Content S := ⟨B, x, I, D, Hops.Core.muOf (hashOf G.top) G.T.pk m⟩
  set f : Fin 56 → Try S := fun i => match s.tries r i with
    | .fixed a c => if i ∈ I then .marked a W m else .fixed a c
    | y => y
  have cases (i) : f i = s.tries r i ∨ ∃ a c, s.tries r i = .fixed a c ∧ i ∈ I ∧ f i = .marked a W m := by
    unfold f; split
    · next a c e => split_ifs with u; exacts [.inr ⟨a, c, e, u, rfl⟩, .inl e.symm]
    · exact .inl rfl
  intro al
  have m : Later s { s with log := (j, W) :: s.log, tries := update s.tries r f } := ⟨fun _ _ _ => id, fun r' i => by
    by_cases u : r' = r
    · subst u; rcases cases i with e | ⟨_, _, e, -, e'⟩ <;> simp [*, Try.rank]
    · simp [u], List.subset_cons_self .., fun _ _ => id⟩
  have g := Grow.self (G := G) (w := w) m
  have some' {a : At S} {B c} (v : G.Awaits w a B c) : a.handle (C := C) ≠ none := by obtain ⟨_, u, -⟩ := v.2; simp [u]
  refine z.memory m al ⟨fun r' => g.running (z.ran.runs r') (fun _ _ _ e => ?_) fun _ _ _ _ i a c e => ?_, fun r' i => ?_,
    z.ran.fresh, z.ran.cap, z.ran.room, z.ran.errors, z.ran.tasks, fun e u => ?_⟩
  · obtain ⟨-, -, h, v, -⟩ := show G.Running s w r' (.sealed ..) from e ▸ z.ran.runs r'
    simp [v]
  · by_cases u : r' = r
    · subst u; rcases cases i with v | ⟨_, _, -, -, v⟩ <;> simp_all
    · simpa [u] using e
  · by_cases u : r' = r
    · subst u
      show G.Trying _ w r' i (update s.tries r' f r' i)
      rw [update_self]
      rcases cases i with v | ⟨a, c, e, mem, v⟩ <;> rw [v]
      · exact g.trying (z.ran.tries r' i) fun _ _ _ _ _ => some'
      · obtain ⟨h1, h2, B', u, v'⟩ := show G.Trying s w r' i (.fixed a c) from e ▸ z.ran.tries r' i
        obtain ⟨rfl, rfl⟩ := holds_same u (.inr ⟨x, R⟩)
        exact ⟨h1, h2, u, ⟨c, (show G.Running s w r' (.ready ..) from R ▸ z.ran.runs r').2 i a c e, v'⟩, rfl,
          List.mem_cons_self, mem⟩
    · show G.Trying _ w r' i (update s.tries r f r' i)
      rw [update_of_ne u]; exact g.trying (z.ran.tries r' i) fun _ _ _ _ _ => some'
  · rcases List.mem_cons.1 u with rfl | u
    · refine ⟨r, .inr ⟨x, R⟩, fun i v => ?_⟩
      obtain ⟨a, c, e⟩ := ok.2 i v
      show 2 ≤ (update s.tries r f r i).rank
      simp only [update_self, f, e, if_pos (show i ∈ I from v), Try.rank, le_refl]
    · exact m.logged (z.ran.logged _ u)
theorem kept_steer (nm : Names) {x} : G.Kept w s (.steer r i x) := by
  rw [Kept, answer]; split
  swap; · exact .pure fun _ => z
  next a W T =>
  refine (sim_tested z _ _ _ _).bind ?_
  rintro (_ | y) w ⟨z, t⟩
  · exact .pure fun _ => z
  refine (Sim.reads fun _ _ a => yields_steer a _ _ _).map ?_
  rintro _ _ ⟨rfl, rfl⟩ al
  obtain ⟨h1, h2, sh⟩ := show G.Trying s _ r i (.opened a W) from T ▸ z.ran.tries r i
  have st : G.Steers _ W i (steerOf G.top G.T.A W.mu
      (widen (Graupel.Turns.Whole.drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2))) :=
    ⟨fun k m => (t _ rfl k (mem_sdiff.1 m).1).1, by
      obtain ⟨_, u⟩ := sh.2.2
      rw [sum_congr rfl fun k m => by
        rw [seen_eq (z.clean_w nm (z.alive.1 _ (h2 ▸ (z.padded.sent _ _ _ _ u).1))), ← (t _ rfl k m).2]]⟩
  generalize steerOf G.top G.T.A W.mu _ = o at st al ⊢
  have m := later_put (s := s) (r := r) (i := i) (y := o.elim .over (.steered a W x)) (by cases o <;> simp [T, Try.rank])
  refine z.memory m al (z.ran.put (.self m) ?_ (fun _ _ e => by cases o <;> cases e) rfl nofun)
  cases o; exacts [trivial, ⟨h1, h2, sh, st⟩]
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
