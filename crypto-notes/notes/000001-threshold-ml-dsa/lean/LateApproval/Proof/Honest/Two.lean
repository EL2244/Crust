import LateApproval.Statement.Honest
import LateApproval.Proof.Honest.TwoPaths
import MoulinTables.Main

/-! # Two rounds: honest parties sign after a late approval, and wait with none -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Two MoulinTables.Two.Honest
open MoulinTables.Honest (only_bind only_call only_forM only_mapM only_pure)
variable {p : Profile} {α : Type} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key}

theorem around_map {β : Type} (f : α → β) (A : Adversary p α) : around C C' Q (f <$> A) = (fun r => (f r.1, r.2)) <$> around C C' Q A := by
  rw [around_eq, around_eq, serve_map]
/-- The late run, without the gate, is the run of the coordinator. -/
theorem run_prompt (v : Choices p) (msg msg' : Bytes) : honestRun C C' Q v H key msg msg' =
    (run C C' Q H key (door.prompt (coordinate C v msg msg'))).map fun r => ((r.1.1.1, r.1.2), r.2) := by
  rw [honestRun, run, ← Threshold.Witness.fixed_map]
  conv_lhs => rw [← transparent _ _ _ _ door (coordinate C v msg msg'), Door.shut, around_map, serve_map]
theorem run_ends {P : (α × Gate p.toProfile) × Book p → Prop} {A : Late p α} (h : Leaves P (around C C' Q (door.gated A))) :
    ∀ r ∈ (run C C' Q H key A).support, P r.1 := Ends.fixed (Ends.served h _ _) H

theorem honest_ends {v : Choices p} {msg msg' : Bytes} {P : Outcome × Book p → Prop} (h : Leaves P (around C C' Q (coordinate C v msg msg'))) :
    ∀ r ∈ (honestRun C C' Q v H key msg msg').support, P r.1 := Ends.fixed (Ends.served h _ _) H

theorem signsLate : SignsLate := by
  intro p C C' Q v H key msg msg' h hC hf r hr
  have e : ((r.1.1.1, r.1.2), r.2) ∈ (honestRun C C' Q v H key msg msg').support := by
    rw [run_prompt]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
  obtain ⟨kept, late⟩ := run_ends (orders p C C' Q _ _ h.1 hC hf) r hr
  have := (coordinate_paths (v := v) (msg := msg) (msg' := msg') h.1 hC hf).plain (Q := Q) h.1 hC hf (.first h.1 hC hf)
  rw [← around_eq] at this
  obtain ⟨neat, a, b⟩ := honest_ends this _ e
  have all {m} (e : Released r.1.2 m) : ∀ ν, Excused C r.1.2 r.1.1.2 m ν
    | .released => e | .signedLate => late m e | .approved => kept.2 m (late m e)
  have old := MoulinTables.Main.signsWhenTwo p C C' Q v H key msg msg' h _ e
  refine ⟨old, fun ν => ⟨fun x => all (a x) ν, fun x => all (b x) ν⟩, fun pl j w x w' y c d => neat.one pl j w x w' y ?_ ?_ (d.trans c.symm)⟩
  · rw [c]; rfl
  · simp [c, Choices.from]

theorem maySignLate : MaySignLate := by
  intro p C C' Q v H key msg msg' i h a b c d e f g
  obtain ⟨r, hr, x⟩ := MoulinTables.Main.maySignTwo p C C' Q v H key msg msg' i h a b c d e f g
  rw [run_prompt] at hr
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨s, hs, x⟩

/-! ## The silent run -/
variable {G : Guide p} {g : Draws p} {s : Book p × Vault p}
/-- The call asks for no Answer. -/
def Early : Bytes ⊕ Call p → Prop | .inr (.step ..) => False | _ => True
/-- A part that asks for no Answer runs behind the gate as it does with no gate. -/
theorem all_hush {m : Adversary p α} {P} (hm : Only Early m) (h : All H key C C' Q G g m s P) (T) :
    All H key C C' Q G g (hush m T) s fun r t => P r.1 t := by
  induction m generalizing s T with
  | ret a => exact .pure (h (a, s) (mem_lawWith_pure.2 rfl))
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hm b hb) (fun y hy => h y ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hy⟩)) T r hr
  | ask x k ih =>
    intro r hr
    have go {T' : Two (fun _ => Out) Call.Reply x → Gate p.toProfile} (hr : r ∈ ((host H key C C' Q G g x s).bind fun z => lawWith (host H key C C' Q G g) (hush (k z.1) (T' z.1)) z.2).support) : P r.1.1 r.2 := by
      obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ih _ (hm.2 _) (fun y hy => h y ((PMF.mem_support_bind_iff _ _ _).2 ⟨z, hz, hy⟩)) _ r hr
    rcases x with z | x
    · exact go (T' := fun _ => T) hr
    · rw [hush_call, door.step_open (by cases x <;> first | exact hm.1.elim | nofun), bind_map_left] at hr
      exact go (T' := fun r => T.join (door.joins x r)) hr
/-- Signed messages stay. -/
theorem all_signed {msg} (h : msg ∈ s.1.signed) (m : Adversary p α) : All H key C C' Q G g m s fun _ t => msg ∈ t.1.signed :=
  lawWith_inv (Inv := fun t : Book p × Vault p => msg ∈ t.1.signed) (fun x t i r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rcases x with z | x
    · exact lawWith_leaves (P := fun o : Out × Book p => msg ∈ o.2.signed) (Ends.fmap _ fun _ => i) _ y hy
    · exact (lawWith_leaves (step_moved C C' Q t.1 x) _ y hy).signed i) m h
theorem key_run (h : MoulinTables.KeyTest key.2) : All H key C C' Q G g (ask .key) ({}, {})
    fun k s => k = some key.pub ∧ s = ({ key := some key.pub, keyed := True }, {}) := fun r hr => by
  rw [MoulinTables.Two.ask, lawWith_call] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [parties, Book.step, if_false] at hz
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hz
  rw [law_vault] at hy
  simp only [steered, Honest.beside, Vault.answer, if_pos h] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact ⟨rfl, rfl⟩
theorem stock_early (v : Choices p) (k : Public) : Only Early (stock C v k) := by
  simp only [stock]
  repeat' first
    | exact only_pure _
    | exact only_call trivial
    | refine only_bind ?_ fun _ => ?_
    | refine only_forM (fun _ => ?_) _
    | refine only_mapM (fun _ => ?_) _
/-- The first list completes with no approval. -/
theorem silent_signed {v : Choices p} (h : Runs C Q v key) (msg msg' : Bytes) :
    All H key C C' Q G g (hush (coordinate C v msg msg') {}) ({}, {}) fun _ t => msg ∈ t.1.signed := by
  rw [coordinate, hush_bind]
  refine (all_hush (m := ask .key) (only_call trivial) (key_run h.2.2.2.2.2.2.2.2) _).bind ?_
  rintro ⟨_, T⟩ _ ⟨rfl, rfl⟩
  have st := (stock_run (w := steered H key G g) (C' := C') (k := key.pub) h.2.2.2.2.2.1 (fun a => (h.2.2.2.2.2.2.2.1 a).1)
    { key := some key.pub, keyed := True } {} ⟨rfl, fun _ _ => ⟨funext fun _ => by simp [free], rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩).2
  dsimp only
  rw [hush_bind]
  refine (all_hush (P := fun sums s => Stocked C v key.pub sums s.1) (stock_early v _) st T).bind ?_
  rintro ⟨sums, T⟩ ⟨B, V⟩ s
  dsimp only
  rw [serveList_eq, LawfulMonad.bind_assoc, hush_bind]
  have round := (list_round (H := H) (G := G) (g := g) (C' := C') (Q := Q) (V := V) (ready_first h s msg)).mono
    (P' := fun _ t => msg ∈ t.1.signed) fun _ _ e => e.2.2.2.2.1
  refine All.bind (all_hush (only_mapM (fun j => show Only Early (ask (.list j _)) from only_call trivial) _) round T) fun _ _ e => ?_
  exact all_signed e _

theorem waits : Waits := by
  intro p C C' Q v H key msg msg' h hC hf r hr
  obtain ⟨kept, late⟩ := run_ends (orders p C C' Q _ _ h.1 hC hf) r hr
  have none : r.1.1.2.given = ∅ := run_ends (P := fun r => r.1.2.given = ∅) (by rw [around_eq]; exact Ends.served (hush_given _ rfl) _ _) r hr
  have no (m) : ¬ r.1.1.2.Approved C m := fun ⟨l, _, a, b, c⟩ => by
    obtain ⟨j, e⟩ := honest_signers h.1 h.2.1 ⟨a, b⟩
    simpa [none] using c j e
  obtain ⟨-, a, -⟩ := run_ends (by
    rw [around_eq]; exact (coordinate_paths (v := v) (msg := msg) (msg' := msg') h.1 hC hf).hushed (Q := Q) h.1 hC hf (.first h.1 hC hf) {}) r hr
  refine ⟨?_, by_contra fun e => no _ (kept.2 _ (late _ (a e))), fun ν m => ?_⟩
  · rw [run, Honest.fixed_serve, around_eq, mem_guided] at hr
    obtain ⟨G, -, hr⟩ := hr
    rw [lawWith_serve, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact silent_signed h msg msg' z hz
  · cases ν
    exacts [fun e => no m (kept.2 m (late m e)), fun e => no m (kept.2 m e), no m]

end LateApproval.Two
