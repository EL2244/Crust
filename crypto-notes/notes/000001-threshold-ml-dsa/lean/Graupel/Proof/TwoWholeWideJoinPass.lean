import Graupel.Proof.TwoWholeWideJoinTry
import Graupel.Proof.WholeWideJoinPass
open Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel (Party)
export Graupel.Proof.Up (law_side seals val_route)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (leaves_any leaves_fixed leaves_pure)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (Rosters Values Disks Step Ranged blind handing)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s : Memory S} {w : World C S} {Q σ : Type} {V : Q → Type}

theorem steps_via (R : Rosters S) (read : Offsets.Cell 128 → Prog Q V (S.Share × Values)) (q : Step S) (d : Disks S) :
    R.targets.answer .nothing read (fun _ _ => sample blind) q d =
      (R.targets.answer .nothing call (fun _ _ => sample blind) q d).via (R := fun _ => _) read := by
  have each' (cell : Graupel.Party → Offsets.Cell 128) (p : Graupel.Party → Prop) (known) :
      (Offsets.streams call cell p known).via (R := fun _ => _) read = Offsets.streams read cell p known := by
    unfold Offsets.streams; rw [via_each]; congr; funext k; split_ifs; exacts [bind_pure (read _), rfl]
  cases q <;> simp only [Offsets.Setting.answer]
  case deal | add =>
    split
    · rw [apply_ite (Prog.via read)]; simp only [Hop.via_bind, each', via_sample, Hop.via_pure]
    · rfl
  all_goals rfl
def steps (G : Ground C S) (q : Step S) (d : Disks S) : PMF (q.Reply × Disks S) :=
  fixed (fun c => G.g (.inr (.inl (.inr c)))) (G.R.targets.answer .nothing call (fun _ _ => sample blind) q d)
section
variable {H : (x : Q) → σ → PMF (V x × σ)} {read : Offsets.Cell 128 → Prog Q V (S.Share × Values)}
  (h : ∀ c m, lawWith H (read c) m = .pure (G.g (.inr (.inl (.inr c))), m)) (T up draw)
include h
theorem val_hand (q t d F m) : Hop.val H F (handing G.R C T up read draw (.hand q) (t, d)) m =
    if q.shows then F (none, t, d) m else avg (G.steps q d) fun y => F (some y.1, t, y.2) m := by
  rw [handing]; split_ifs; exacts [val_pure .., (val_map ..).trans (by rw [steps_via]; exact val_route h ..)]
theorem val_list (p ρ t d F m) : Hop.val H F (handing G.R C T up read draw (.list p ρ) (t, d)) m =
    if Ranged ρ then avg (G.steps (.list p (G.R.weights (added T t.e) ρ)) d) fun y =>
      let new := y.1.elim false fun v => decide (d.echo v.1 = none)
      F (y.1, { t with fixed := t.fixed || new, lists := t.lists + new.toNat }, y.2) m else F (none, t, d) m := by
  rw [handing]; split_ifs; exacts [(val_map ..).trans (by rw [steps_via]; exact val_route h ..), val_pure ..]
end
def _root_.Graupel.Proof.Two.Whole.Wide.World.pass (w : World C S) (x : Pass S) (y : x.ask.Reply) (d : Disks S) (n : ℕ) : World C S :=
  let l := w.passed x y; { w with e := l.e, writes := l.writes, written := l.written, disks := d, lists := n }
theorem pass_late (x y d n) : (w.pass x y d n).toLate = w.passed x y := by
  rcases x with e | q | ⟨p, ρ⟩
  · cases y <;> rfl
  · cases q
    case write => rcases y with _ | _ | _ <;> rfl
    all_goals rfl
  · cases y <;> rfl
def Passed (G : Ground C S) (w w' : World C S) : Prop := G.Stored w' ∧ ∀ U k y, w.Has U k y → w'.Has U k y
theorem calm (z : G.Stored w) {w' : World C S} (p x) (n : ∀ ρ i y, x ≠ .listed ρ i y) (e : w'.e = w.e) (e1 : w'.writes = w.writes)
    (e2 : w'.written = w.written) (e3 : w'.disks.disk = w.disks.disk) (e4 : w'.disks.proc = update w.disks.proc p x) :
    G.Passed w w' := ⟨⟨e ▸ z.1, e2 ▸ e3 ▸ z.2.1, fun p' ρ i y u => e1 ▸ z.2.2 p' ρ i y (by
      by_cases c : p' = p
      · exact (n ρ i y (by simpa [e4, c] using u)).elim
      · simpa [e4, c] using u)⟩, fun _ _ _ u => by rwa [World.Has, e3]⟩
theorem passed_hand (z : G.Stored w) (q : Step S) (n : ¬ q.shows) :
    ∀ y ∈ (G.steps q w.disks).support, G.Passed w (w.pass (.hand q) (some y.1) y.2 w.lists) := by
  have same : G.Passed w w := ⟨z, fun _ _ _ => id⟩
  refine leaves_fixed (P := fun y : q.Reply × Disks S => G.Passed w (w.pass (.hand q) (some y.1) y.2 w.lists)) ?_
  cases q <;> simp only [Offsets.Setting.answer]
  case startOld => refine leaves_pure ?_; split; split; exacts [calm z _ _ (by nofun) rfl rfl rfl rfl rfl, same, same]
  case startNew => refine leaves_pure ?_; split; exacts [calm z _ _ (by nofun) rfl rfl rfl rfl rfl, same]
  case deal =>
    split; split
    exacts [leaves_any _ fun _ => leaves_any _ fun _ => calm z _ _ (by nofun) rfl rfl rfl rfl rfl, same, same]
  case add => split; split; exacts [leaves_any _ fun _ => calm z _ _ (by nofun) rfl rfl rfl rfl rfl, same, same]
  case write p name =>
    refine leaves_pure ?_
    split; split; rotate_left; exact same; exact same
    next ρ i x e free =>
    refine ⟨⟨z.1, fun r a k => ?_, fun p' ρ' i' y u => z.2.2 p' ρ' i' y ?_⟩, fun U k y u => (if_neg fun c => ?_).trans u⟩
    · simp only [World.pass, Late.passed, z.2.2 p ρ i x e, Option.elim, List.singleton_append, List.mem_cons, Prod.mk.injEq, or_assoc,
        ← z.2.1]
      split_ifs with c <;> simp [c]
    · by_cases c : p' = p <;> simp_all [World.pass, Offsets.State.put]
    · simp [World.Has, c.1, c.2.1, c.2.2, free] at u
  all_goals exact (n rfl).elim
theorem passed_list (z : G.Stored w) (p ρ v) :
    ∀ y ∈ (G.steps (.list p v) w.disks).support, ∀ n, G.Passed w (w.pass (.list p ρ) y.1 y.2 n) := by
  refine leaves_fixed (P := fun y : _ × Disks S => ∀ n, G.Passed w (w.pass (.list p ρ) y.1 y.2 n)) (leaves_pure ?_)
  split; split; rotate_left
  · exact fun _ => ⟨z, fun _ _ _ => id⟩
  · exact fun _ => ⟨z, fun _ _ _ => id⟩
  refine fun _ => ⟨⟨z.1, z.2.1, fun p' ρ' i' y u => ?_⟩, fun _ _ _ => id⟩
  by_cases c : p' = p
  · subst c; simp_all [World.pass, Late.passed, Offsets.State.put]
  · simpa [World.pass, Late.passed, c] using z.2.2 p' ρ' i' y (by simpa [World.pass, Offsets.State.put, c] using u)
theorem sim_pass (z : G.Stored w) (x : Pass S) (n : ∀ e, x ≠ .add e) : G.Sim w (op (.pass x)) fun y w' =>
    ∃ d n, w' = w.pass x y d n ∧ G.Passed w w' := fun F F' le _ => by
  have left (c m) : lawWith G.PL (Middle.read c) m = .pure (G.g (.inr (.inl (.inr c))), m) := law_side ..
  have right (c m) : lawWith G.PH (call (Sum.inr (Sum.inr c))) m = .pure (G.g (.inr (.inl (.inr c))), m) := law_side ..
  have le (y d n) (p : G.Passed w (w.pass x y d n)) := le y _ ⟨d, n, rfl, p⟩
  simp only [Ground.right, pass_late] at le
  rw [left_op, right_op, waiting, imitating, val_map, val_map, ask_any]
  rcases x with e | q | ⟨p, ρ⟩
  · exact (n e rfl).elim
  · rw [val_hand left, val_hand right]; split_ifs with a
    · exact le none w.disks w.lists ⟨by cases q <;> exact z, fun _ _ _ => id⟩
    · exact avg_le_avg fun y m => le _ _ _ (passed_hand z q a y m)
  · rw [val_list left, val_list right]; split_ifs
    · exact avg_le_avg fun y m => le _ _ _ (passed_list z p ρ _ y m _)
    · exact le none w.disks w.lists ⟨z, fun _ _ _ => id⟩
theorem kept_pass (z : G.Inv s w) (x) : G.Kept w s (.pass x) := by
  have thru (x : Pass S) (n : ∀ e, x ≠ .add e) : G.Sim w (if s.e.isSome then (fun y => (some y, s)) <$> op (.pass x)
      else pure (none, s)) fun r w' => G.Alive r.2 w' → G.Inv r.2 w' := by
    rw [if_pos (by simp [z.ran.errors])]
    refine (sim_pass z.stored x n).map ?_
    rintro y _ ⟨d, n, rfl, p⟩ a
    have g : G.Grow none s s w (w.pass x y d n) := ⟨.refl, .refl, List.Subset.refl _, List.Subset.refl _, fun _ _ _ e => ⟨e, rfl⟩,
      fun _ _ _ _ => id, fun _ _ _ e _ => ⟨e, rfl, rfl⟩, p.2⟩
    have none' {o : Option (Commit.Handle (seals C E))} {P : _ → Prop} (u : ∃ h, o = some h ∧ P h) : o ≠ none := by
      obtain ⟨h, rfl, -⟩ := u; nofun
    exact z.quiet g a (g.sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl)
      ⟨fun r => g.running (z.ran.runs r) (fun _ _ _ e => none' (show G.Running s w r (.sealed ..) from e ▸ z.ran.runs r).2.2)
        fun _ _ _ _ _ _ _ => id, fun r i => g.trying (z.ran.tries r i) fun _ _ _ _ _ v => none' v.2, z.ran.fresh, z.ran.cap,
        z.ran.room, z.ran.errors, z.ran.tasks, z.ran.logged⟩
      (g.based z.sealed z.based rfl rfl rfl fun _ _ => id) rfl rfl rfl (fun _ _ _ => rfl) rfl rfl rfl rfl p.1
  rcases x with e | q | ⟨p, ρ⟩
  exacts [by rw [Kept, answer, if_neg (by simp [z.ran.errors])]; exact .pure fun _ => z, thru (.hand q) nofun,
    thru (.list p ρ) nofun]
end Graupel.Proof.Two.Whole.Wide.Ground
