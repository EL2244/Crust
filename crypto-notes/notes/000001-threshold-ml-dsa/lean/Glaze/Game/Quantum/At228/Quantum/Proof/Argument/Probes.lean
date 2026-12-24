import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Fronts
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.TalliedTools
import Glaze.Game.Quantum.Proof.Argument.Probes
/-! # The measurements of the reduction -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (eight_le)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (first fold_paid paid_zero)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (extractions)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Reduce
export Glaze.Game.Quantum.Argument.Reduce (isQuery paid_all)
end Glaze.Game.At228.Quantum.Argument.Reduce
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument.Host Hybrid Hybrid.Count
open _root_.Quantum.Extract (Call Slot)
open _root_.Quantum (caps_of_skel caps_serve skel_served)
variable {Γ : Setting} {α Z Q : Type} {V : Z → Type} (g : Bench Γ) (C : Finset (Party Γ.ρ))
attribute [local irreducible] each HashTree.grow work
/-- A measurement costs 1. -/
def probe : Call (Cell Γ) (Tag Γ) Q → ℕ | .extract _ => 1 | _ => 0
theorem read_probe (z : Ora₃ Γ) : Paid probe (g.read z) 0 := by
  obtain ⟨c, e, h⟩ | ⟨v, h⟩ | ⟨-, y, e, h⟩ := read_form g z <;> rw [h]
  exacts [map (Count.one _ le_rfl), trivial, map (Count.one _ le_rfl)]
theorem reads_probe (p : Code₃ Γ α) : Paid probe (g.reads p) 0 := via (c := fun _ => 0) (read_probe g) (paid_zero p)
theorem pen_probe (p : Pen Γ α) (toils) : Paid probe (g.pen toils p) 0 := by
  refine serve (c := fun _ => 0) (fun x s => ?_) (paid_zero p) _
  rcases x with z | ⟨z, v⟩ <;> cases z <;> first | trivial | exact map (read_probe ..)
theorem made_probe (r B) : Paid probe (g.made r B) 0 :=
  Count.free (loop_free fun _ => Count.free (draw _) fun _ => Count.free (draw _) fun _ => map (reads_probe g _)) fun _ =>
    Count.free (draw _) fun _ => Count.free (reads_probe g _) fun _ => trivial
theorem look_probe (hK : 8 ≤ Γ.ρ.K) (r) {B} (l : B * Γ.ρ.K < 2 ^ 16) : Paid probe (g.look C r B) (2 ^ 28) := by
  refine elim (map ?_) fun _ => trivial
  split
  swap; · trivial
  refine Count.rest ((loop (a := depth Γ B + (1 + (8191 + 8192)) + (Γ.ρ.K * (depth Γ B + 1) + 0)) fun _ => Count.rest
    (via (c := fun _ => 1) (fun x => Count.one (c := probe) (.extract x) le_rfl) (paid_all (Agree.calls_measure ..))) fun _ => map ?_).mono ?_) fun _ => trivial
  · exact elim trivial fun _ => map (Count.one _ le_rfl)
  have l₁ := Nat.mul_le_mul_left B hK
  have l₂ : depth Γ B ≤ 17 := Nat.clog_le_of_le_pow (by omega)
  calc _ = B * (depth Γ B + 16384) + B * Γ.ρ.K * (depth Γ B + 1) := by ring
    _ ≤ B * 16401 + B * Γ.ρ.K * 18 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := by omega
theorem bench_probe {p : Deep Γ α} {n} (h : Paid probe p n) : Paid probe (bench (V := V) p) n :=
  via (fun x => by cases x <;> exact Count.one _ le_rfl) h
theorem boarded_probe (p : OnBoard Γ α) : Paid probe (boarded (V := V) p) 0 := by
  unfold boarded; refine via (c := fun _ => 0) (fun x => ?_) (paid_zero p); exact ⟨le_rfl, fun _ => trivial⟩
theorem behind_probe (i s x y) : Paid probe (behind (V := V) i s g x y) 0 := by
  cases x <;> cases y <;> first | trivial | skip
  · refine map ?_
    split; exacts [bench_probe (made_probe ..), trivial]
  · exact Count.free (boarded_probe _) fun _ => elim trivial fun _ => bench_probe (elim trivial fun _ => pen_probe ..)
theorem ahead_probe (hN : Γ.ρ.N ≤ 20) (hK : 8 ≤ Γ.ρ.K) (i s os x) : Paid probe (ahead (V := V) C i s os g x) (20 * 2 ^ 28) := by
  have fold {β : Type} {f : β → Party Γ.ρ → OnBench V Γ β} (h : ∀ s x, Paid probe (f s x) (2 ^ 28)) (s) :=
    (fold_paid h (List.finRange Γ.ρ.N) s).mono (Nat.mul_le_mul_right _ (List.length_finRange.trans_le hN))
  cases x with
  | pool2 id lines =>
    refine map (elim trivial fun p => ?_)
    split
    · rename_i small
      refine fold (fun _ _ => ?_) _
      split
      · exact Count.rest (bench_probe (look_probe _ C hK _ ((Nat.div_mul_le_self ..).trans_lt small.2.2))) fun _ =>
          Count.free (boarded_probe _) fun _ => trivial
      · trivial
    · trivial
  | answer id j r =>
    rw [ahead_answer]
    refine map (fold (fun _ _ => Paid.mono (m := 0) ?_ (Nat.zero_le _)) _)
    unfold vetting; split
    · refine Count.free (boarded_probe _) fun _ => ?_
      split
      · refine Count.free (bench_probe (reads_probe ..)) fun _ => ?_
        split
        · exact Count.free (boarded_probe _) fun _ => trivial
        · trivial
      · trivial
    · trivial
  | _ => trivial
omit g
theorem measurer_probe (hN : Γ.ρ.N ≤ 20) (hK : 8 ≤ Γ.ρ.K) (Qa Qs Qr : ℕ) (k x u) :
    Paid probe (measurer (V := V) C Qa Qs Qr k x u) (if isQuery x then 0 else 2 ^ 33) := by
  obtain ⟨w, st, d⟩ := u
  rcases x with x | z
  swap; · exact map (Count.one _ le_rfl)
  cases x with
  | oracle y =>
    rcases y with y | y | y
    exacts [map (boarded_probe _), map (boarded_probe _), map (bench_probe (read_probe ..))]
  | corrupt i => trivial
  | ideal c x => exact (map (boarded_probe _)).mono (Nat.zero_le _)
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · refine Paid.mono (m := 0) (Count.free (boarded_probe _) fun _ => ?_) (Nat.zero_le _)
      split; exacts [Count.free (boarded_probe _) fun _ => trivial, trivial]
    · rw [measurer_step]; split
      · exact seq _ 0 (by simp [Move.isOracle]) (ahead_probe _ C hN hK ..) fun _ => Count.free (boarded_probe _) fun _ =>
          Count.free (boarded_probe _) fun _ => Count.free (boarded_probe _) fun _ => Count.free (behind_probe ..) fun _ => trivial
      · trivial
end Reduce
open Reduce Hybrid Hybrid.Count _root_.Quantum in
theorem measures : Measures := by
  intro Γ C Qa Qs Qr Z V 𝒜 q d h M row cnt x
  refine caps_of_skel (caps_serve (ok' := Extract.Slot isQuery 1) (fun f _ => pure f) (cnt.1.2 _) (fun f s' hf => Extract.slot_front (α := Unit)
    (F := ⟨_, s', measurer C Qa Qs Qr x.1.1, fun f _ => pure f⟩) (fun y s => measurer_answers C Qa Qs Qr _ y s) hf s') _) ?_
  refine calls (c := probe) (fun y => by cases y <;> rfl) ?_
  rw [skel_served]
  refine (Count.rest (f := fun r => pure r.1) (serve (measurer_probe C (rows_le row).1 (At228.Argument.eight_le row) _ _ _ _)
    (two _ _ (cnt.1.2 _).skel (cnt.2 _)) _) fun _ => trivial).mono ?_
  unfold extractions; omega
end Glaze.Game.At228.Quantum.Argument
