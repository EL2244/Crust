import Graupel.Outside.Witness.GameStep
import Graupel.Witness.Run
/-! Steps P1 and P2 with an honest coordinator -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Graupel.Control hiding round asks Plays Conf Shape Player breaker round_all shape_start runs
variable {Λ : Form} {D : Finset Member} {C : Finset Party} {g : (z : Oracle ⊕ G) → Form.Ans z} {k : Λ.W.Dealt} {K : Dealt} {t : Task}

abbrev testOf (k : Λ.W.Dealt) (i : Party) : Λ.Test → Prop := fun c => Λ.W.test k.1 (k.2.2 i) c.1 i c.2.1 c.2.2
theorem local_eq {i} {u : Λ.State} (e : u.entries = k.1) : local_ g k i u = ψ (left g) k.1 u.base.secrets.keys (testOf k i) := by
  rw [local_, e]
theorem sure_command {k' : Λ.W.Dealt} {i r c x Q} {u : Λ.State} (e' : k' = k) (e : u.entries = k.1) (h : input u.base.secrets (.inl c) = some x)
    (s : Sure (answers (Λ.named k.1) (left g) u.base.secrets.keys) (Graupel.step u.base r x) Q) :
    Sure (local_ g k' i u) (Λ.move i r (.inl c) u) fun z => Q (z.1, z.2.base) ∧ Keeps u z.2 := by
  rw [e', local_eq e, move_command h]; exact sure_asBase s
theorem sure_plain {k' : Λ.W.Dealt} {i r x y Q} {u : Λ.State} (e' : k' = k) (e : u.entries = k.1) (h : input u.base.secrets (.inr x) = some x)
    (h' : i ∈ Λ.light → ¬ Departs Λ (u.base.run r) x)
    (s : Sure (answers (Λ.named k.1) (left g) u.base.secrets.keys) (Graupel.step u.base r x) Q) :
    Sure (local_ g k' i u) (Λ.move i r (.inr (x, y)) u) fun z => Q (z.1, z.2.base) ∧ Keeps u z.2 := by
  rw [e', local_eq e, move_plain h h']; exact sure_asBase s
theorem sure_light {k' : Λ.W.Dealt} {i r x y Q} {u : Λ.State} (e' : k' = k) (e : u.entries = k.1) (h : input u.base.secrets (.inr x) = some x)
    (l : i ∈ Λ.light) (s : Sure (ψ (left g) k.1 u.base.secrets.keys (testOf k i)) (Form.step u r x y) Q) :
    Sure (local_ g k' i u) (Λ.move i r (.inr (x, y)) u) Q := by
  rw [e', local_eq e, move_message h, if_pos l]; exact s
variable (k K t) in
abbrev tidOf : Digest := (Λ.named k.1).hash (.task K.handle t)
variable (k K t) in
/-- Party j has opened its piece of the coin. -/
structure Tossed (L : ByParty Digest) (o : ByParty Opener) (j : Party) (u : Λ.State) : Prop where
  (secrets : u.base.secrets = (K.state Λ.E Λ.T Λ.N j).secrets)
  (run : ∃ string own, u.base.run 0 = .coinOpened t string (tidOf k K t) own L ∧ o j = some own)
  (idle : u.base.run 1 = .idle) (new : ∀ d, u.base.batch d = none) (entries : u.entries = k.1) (took : u.took = [])
theorem plays_tossing (fair : Fair g k K) (many : Λ.T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < Λ.N ∧ j ∉ C) :
    Plays g (tossing Λ D K.table k.1 t) (start D C k K) fun r => Shape K.table C 384 1 r.2.1.log ∧ r.2.1.shared = (k, []) ∧
      (∀ j ∉ t.signers, (r.2.1.state j : Λ.State).took = []) ∧ On (· ∈ t.signers) r.1.2.1 ∧
      (∀ j ∈ t.signers, r.1.1 j = some (left g (.coinCommit (tidOf k K t) j ((r.1.2.1 j).getD 0))).1) ∧
      r.1.2.2 = coinOf (left g) t (tidOf k K t) r.1.1 r.1.2.1 ∧ ∀ j ∈ t.signers, Tossed k K t r.1.1 r.1.2.1 j (r.2.1.state j) := by
  have bad j m := (good j m).2
  unfold tossing
  refine Plays.bind (round_all (m' := 1) (shape_start k K) (by omega) bad (by omega) (by omega) (fun _ _ => le_rfl) fun j m =>
    sure_command (k := k) rfl rfl rfl (step_start (tid := tidOf k K t) rfl ⟨m, many, fun j m => (good j m).1⟩ rfl)) ?_
  rintro ⟨r, w⟩ ⟨sh, shared, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ v : Seed × Opener, let c := (left g (.coinCommit (tidOf k K t) j v.2)).1
      r j = some (.coinCommitment c) ∧ (w.1.state j : Λ.State).base = (K.state Λ.E Λ.T Λ.N j).put 0 (.coinCommitted t v.1 (tidOf k K t) v.2 c) ∧
        (w.1.state j : Λ.State).entries = k.1 ∧ (w.1.state j : Λ.State).took = [] :=
    (yes j m).elim fun _ u => u.2.1.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e), congrArg (·.2) e, u.2.1.2.1, u.2.1.2.2.2⟩
  choose! v hr hw he ht using one
  dsimp only at no sh shared ⊢
  generalize eL : (fun j => commitmentIn (r j)) = L
  have hL j (m : j ∈ t.signers) : L j = some (left g (.coinCommit (tidOf k K t) j (v j).2)).1 := by
    rw [← eL]; exact congrArg commitmentIn (hr j m)
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; exact congrArg commitmentIn (no j m).1
  refine Plays.bind (round_all (m' := 1) sh (by omega) bad le_rfl (by omega) (fun _ u => by cases u) fun j m =>
    sure_plain (k := k) (congrArg (·.1) shared) (he j m) rfl (fun _ => by rw [hw j m]; exact id) (step_commitments (t := t) (string := (v j).1) (tid := tidOf k K t) (o := (v j).2) (by rw [hw j m]; rfl)
      ⟨onL, by rw [hw j m]; exact hL j m⟩)) ?_
  rintro ⟨r', w'⟩ ⟨sh, shared', yes, no', -⟩
  have hr j (m : j ∈ t.signers) : r' j = some (.coinOpener (v j).2) := (yes j m).elim fun _ u => u.1.trans (congrArg (some ·.1) u.2.1.1)
  have hw' j (m : j ∈ t.signers) : (w'.1.state j : Λ.State).base =
      (w.1.state j : Λ.State).base.put 0 (.coinOpened t (v j).1 (tidOf k K t) (v j).2 L) := (yes j m).elim fun _ u => congrArg (·.2) u.2.1.1
  dsimp only at no' sh shared' ⊢
  generalize eo : (fun j => openerIn (r' j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (v j).2 := by rw [← eo]; exact congrArg openerIn (hr j m)
  have fit j (m : j ∈ t.signers) : L j = some (left g (.coinCommit (tidOf k K t) j ((o j).getD 0))).1 := by rw [ho j m]; exact hL j m
  rw [← fair.handle]
  refine Plays.map (Sure.mono (plays_runs (sure_toss fit) w') ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  dsimp only at *
  refine ⟨sh, shared'.trans shared, fun j m => by rw [(no' j m).2, (no j m).2]; rfl,
    on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no' j m).1, fit, rfl, fun j m => ?_⟩
  obtain ⟨_, -, ⟨-, keeps⟩, -⟩ := yes j m
  exact ⟨by rw [hw' j m, hw j m]; rfl, ⟨_, _, by rw [hw' j m]; rfl, ho j m⟩, by rw [hw' j m, hw j m]; rfl,
    fun _ => by rw [hw' j m, hw j m]; rfl, keeps.1.trans (he j m), keeps.2.2.trans (ht j m)⟩
end Graupel.Outside.Control
