import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy.RealD
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Ctx Classical
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type}
variable {D : ((i : ι) → X i) → Digs ℕ (V L)} (hD : RdD D) {n m : ℕ}
theorem band {a b : ((i : ι) → X i) → Bool} (ha : Rd n a) (hb : Rd m b) : Rd (n + m) fun t => a t && b t :=
  Rd.comp₂ (· && ·) ha hb
theorem appAll {β γ : Type} {a : ((i : ι) → X i) → β} (f : ((i : ι) → X i) → β → γ) (ha : Rd n a) (k : ∀ y, Rd m fun t => f t y) :
    Rd (n + m) fun t => f t (a t) := Rd.app f ha fun _ => k _
theorem gate {a : Bool} {f : ((i : ι) → X i) → Bool} (h : a = true → Rd n f) (e : a = false → ∀ t, f t = false) : Rd n f := by
  cases a
  · exact Rd.of_all fun t t' => (e rfl t).trans (e rfl t').symm
  · exact h rfl
theorem lg_le {m : ℕ} (h : m ≤ 128) : Plan.lg m ≤ 7 := by
  unfold Plan.lg
  split
  · omega
  · have : Nat.log2 (m - 1) < 7 := (Nat.log2_lt (by omega)).2 (by omega)
    omega
theorem members_le {s : Sd L} (h : s.n ≤ 128) : s.members.length ≤ 128 :=
  (List.length_filter_le _ _).trans (by simpa [Sid.positions] using h)
include hD
theorem rd_tree : ∀ d ds, Rd (2 ^ d - 1) fun t => tree (D t) d ds
  | 0, _ => Rd.const _
  | d + 1, ds => by
    have := Rd.app (m := 1) (fun t (y : ℕ × ℕ) => (D t).node y.1 y.2)
      ((rd_tree d (ds.take (2 ^ d))).pair (rd_tree d (ds.drop (2 ^ d)))) fun _ => hD.node _ _
    refine this.mono ?_
    have := Nat.one_le_two_pow (n := d)
    rw [pow_succ]; omega
theorem rd_levels : ∀ d ds, Rd (d * 2 ^ d) fun t => levels (D t) d ds
  | 0, _ => Rd.const _
  | d + 1, ds => by
    refine (Rd.comp₂ (fun (a : List ℕ) (b : ℕ) => a ++ [b]) (Rd.comp₂ (· ++ ·) (rd_levels d (ds.take (2 ^ d)))
      (rd_levels d (ds.drop (2 ^ d)))) (rd_tree hD (d + 1) ds)).mono ?_
    have : d * 2 ^ d + d * 2 ^ d + 2 ^ (d + 1) = (d + 1) * 2 ^ (d + 1) := by ring
    rw [← this]; exact Nat.add_le_add_left (Nat.sub_le _ _) _
theorem rd_tree7 {d : ℕ} (h : d ≤ 7) {ds : ((i : ι) → X i) → List ℕ} (hd : Rd n ds) :
    Rd (n + 127) fun t => tree (D t) d (ds t) :=
  Rd.app (fun t z => tree (D t) d z) hd fun _ => (rd_tree hD d _).mono (by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) h; omega)
theorem rd_levels7 {d : ℕ} (h : d ≤ 7) {ds : ((i : ι) → X i) → List ℕ} (hd : Rd n ds) :
    Rd (n + 896) fun t => levels (D t) d (ds t) :=
  Rd.app (fun t z => levels (D t) d z) hd fun _ => (rd_levels hD d _).mono
    (Nat.mul_le_mul h (Nat.pow_le_pow_right (n := 2) (by norm_num) h))
theorem rd_climb : ∀ (ws : List ℕ) v k, Rd ws.length fun t => climb (D t) v k ws
  | [], _, _ => Rd.const _
  | w :: ws, v, k => by
    have := Rd.app (m := ws.length) (fun t z => climb (D t) z (k / 2) ws)
      (a := fun t => if k % 2 = 0 then (D t).node v w else (D t).node w v) (Rd.ite (fun _ => hD.node v w) fun _ => hD.node w v)
      fun _ => rd_climb ws _ _
    rw [List.length_cons, Nat.add_comm]; exact this
theorem rd_stub (lf) : Rd 1 fun t => stub (D t) lf :=
  (hD.list { lf with part := 0 }).comp fun d => ({ lf with b := Nat.pair lf.b d, frag := [] } : Leaf ℕ (V L))
theorem rd_leafDig (lf) : Rd 2 fun t => leafDig (D t) lf :=
  Rd.app (m := 1) (fun t z => stubDig (D t) z) (rd_stub hD lf) fun _ => hD.leaf _ _
theorem rd_last (r : List (Leaf ℕ (V L))) : Rd 1 fun t => r.getLast?.elim 0 ((D t).leaf · 0) := by
  cases r.getLast?
  exacts [Rd.const _, hD.leaf _ _]
theorem rd_rootOn {s : Sd L} (hs : s.n ≤ 128) (b i l) {r : List (Leaf ℕ (V L))} (hr : r.length ≤ 129) :
    Rd 385 fun t => rootOn (D t) s b i l r := by
  have h1 := rd_tree7 hD (lg_le (members_le hs)) (Rd.map (L := r.dropLast) (k := 128) (fun z _ => rd_leafDig hD z) (by simp; omega))
  exact (Rd.app (m := 1) (fun t (y : ℕ × ℕ) => (D t).node y.1 y.2) (h1.pair (rd_last hD r)) fun _ => hD.node _ _).comp
    (Hashed.root s b i l)
theorem rd_totalDigs {zs : List (Leaf ℕ (V L))} (h : zs.length ≤ 128) : Rd 128 fun t => totalDigs (D t) zs :=
  Rd.map (n := 1) (k := 128) (fun z _ => Rd.ite (fun _ => Rd.const _) fun _ => hD.list z) h
variable (c : C L) (way : Way (V L)) {s : Sd L} (hs : s.n ≤ 128)
include hs
theorem rd_rooted (i H l) : Rd 8 fun t => rooted (D t) c way s i H l := by
  refine Rd.ite (fun _ => Rd.const _) fun _ => ?_
  by_cases e : (way.path l).length = Plan.lg s.m
  · have := lg_le (members_le hs)
    refine ((Rd.app (m := 7) (fun t z => climb (D t) z (s.members.idxOf l) (way.path l)) (hD.list (totLeaf s H.b i l (way.total l)))
      fun _ => (rd_climb hD _ _ _).mono (by unfold Sid.m at e; omega)).comp fun z => decide ((way.total l).length = s.f + 1 ∧
        (way.path l).length = Plan.lg s.m ∧ H.roots.getD s.n [] = Hashed.root s H.b i (sumName c s i H.prev H.N) z))
  · exact Rd.of_all fun _ _ => by simp [e]
theorem rd_leads (i H l z) : Rd 9 fun t => leads (D t) way s i H l z := by
  by_cases e : (way.leaf l z.h).length = Plan.lg s.m + 1
  · have := lg_le (members_le hs)
    exact (Rd.app (m := 8) (fun t y => climb (D t) y (s.members.idxOf z.h) (way.leaf l z.h)) (a := fun t => stubDig (D t) z)
      (hD.leaf _ _) fun _ => (rd_climb hD _ _ _).mono (by unfold Sid.m at e; omega)).comp fun y =>
        decide (l ∈ s.members ∧ l ≠ i ∧ z.h ∈ s.members) &&
        decide (z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = l ∧ z.frag = []) &&
        decide ((way.leaf l z.h).length = Plan.lg s.m + 1 ∧ rootOf H l = Hashed.root s H.b i l y)
  · exact Rd.of_all fun _ _ => by simp [leads, e]
end Gyre.Async.Quantum.Lazy.RealD
