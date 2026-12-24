import NistP.Small.Extra.Units
import NistP.Small.Served.X86
/-! # The run that reads eight digests -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86

/-- The run shows addresses only, leaves the constants, changes nothing but slots, digits, scratch and its results, and keeps its promise. -/
def Reads8 (env : Env) (p : Program) (A : Abi) (call : Run → Call) (C : Curve) (X : Format C.p) (D : Dump) : Prop := let g := call (D.run 98)
  ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.secret ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.unwritten p.data.length c ∧ g.narrow p.data.length c ∧
    p.forSecrets g.entry ∧ ∀ x, Promise C D X 98 x (f x)

/-- As `Serves`, in the form of the runs that read a digest. -/
def Serves8 (env : Env) (p : Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) : Prop :=
  ∃ f, Performs env p A (call (D.run 98)) 100 f ∧ ∀ x, Computes C D R X 98 x (f x)

namespace X86
variable {env : Env} {p : Program} {C : Curve} {F : Field} {d : Done} {D : Dump} {vs : List ℕ} {v l : ℕ}

omit rt in
theorem Field.each_sixes {q : List ℕ × ℕ → Bool} (h : ∀ a ∈ [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60], (F.each (List.range' a 6)).all q) : (F.each strides).all q := List.all_eq_true.2 fun _ hx =>
  let ⟨vs, a, b⟩ := List.mem_flatMap.1 hx
  let ⟨i, hi, e⟩ := List.mem_map.1 b
  let ⟨k, hk, m⟩ := (by decide : ∀ i ∈ strides, ∃ a ∈ [0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 60], i ∈ List.range' a 6) i (List.mem_filter.1 hi).1
  List.all_eq_true.1 (h k hk) _ (List.mem_flatMap.2 ⟨vs, a, e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨m, (List.mem_filter.1 hi).2⟩)⟩)

theorem run_strided (D : Dump) (l : ℕ) {i : ℕ} (hi : i ∈ [0, 1, 2, 12]) : (D.strided l).run i = D.run i := by
  have c : Dump.cells { D with stride := l } = D.cells := by funext x; cases x <;> rfl
  have p (r n) : Dump.places { D with stride := l } n r = D.places n r := by induction r generalizing n <;> simp only [Dump.places, *]
  have m (i a b j x y z s) : Dump.make { D with stride := l } i a b j x y z s = D.make i a b j x y z s := by simp only [Dump.make, c, p]; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [Dump.strided, Dump.run, Dump.plain, c, m] <;> rfl

theorem ok_strided {R : ℕ} (h : D.Ok C R) (l) : (D.strided l).Ok C R := by
  simp only [Dump.Ok, Dump.Fine, run_strided D l (i := 0) (by decide), run_strided D l (i := 1) (by decide), run_strided D l (i := 2) (by decide), run_strided D l (i := 12) (by decide),
    show (D.strided l).consts = { D.consts with stride := l } from rfl] at h ⊢
  exact h

theorem eightOk_sound {R : ℕ} {X : Format C.p} (hl : Loaded env p) (P : Planned env p C R X F d) (ok : ((D.strided l).paced v).Ok C R) (h : eightOk p F X.le d D (vs, l)) (hv : v ∈ vs) :
    Reads8 env p sysV (call p F) C X ((D.strided l).paced v) ∧ Serves8 env p sysV (call p F) C ((D.strided l).paced v) R X := by
  obtain ⟨⟨G, hp, g⟩, s⟩ := P
  obtain ⟨f, h⟩ := foundOk_elim h
  rw [Bool.and_eq_true] at h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D.strided l) hv
  obtain ⟨n, c, f', w, k⟩ := wholly_elim (List.all_eq_true.1 h.2 w hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨rfl, u⟩, y⟩ := k
  rw [Dump.run_paced, ← e, ← Dump.run_paced] at w u y
  obtain ⟨a, o, r, M⟩ := Done.whole_sound hl hp g w
  have j := (judged_paced v ..).trans h.1
  exact ⟨⟨c, _, a, rfl, o, r, u, y, s _ rfl, judged_sound ok j M⟩, _, ⟨c, .inr ⟨a, by omega⟩, o, r, fun _ => u⟩, judged_computes (by decide) j M⟩

theorem eightLeft_sound {R : ℕ} {X : Format C.p} (hl : Loaded env p) (P : Planned env p C R X F d) (h : eightLeft p F d D (vs, l)) (hv : v ∈ vs) :
    ∃ f, Settled env p sysV (call p F (((D.strided l).paced v).run 98)) f := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  obtain ⟨f, h⟩ := foundOk_elim h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D.strided l) hv
  have k := List.all_eq_true.1 h w hw
  rw [Dump.run_paced, ← e, ← Dump.run_paced] at k
  exact ⟨_, (leavesOk_sound hl hp g k).1⟩

end X86
end NistP.Small
