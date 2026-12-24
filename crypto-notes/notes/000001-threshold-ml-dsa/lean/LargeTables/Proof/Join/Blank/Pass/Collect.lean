import LargeTables.Proof.Wire.Fixed
import LargeTables.Proof.Join.Blank.Pass.Frame
import LargeTables.Proof.Join.Blank.Forms

/-! # Collected items make the same turns on messages -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Named)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party}

/-- A turn on messages with the points off C' struck. -/
def thin (C' : Finset p.Party) : Wire.Turn F.rings → Wire.Turn F.rings | .hold j y => .hold j (trim C' y) | x => x
theorem lagrange_known {H σ R : Type} [CommRing R] (x : σ ⊕ H → R) (U : Finset σ) (B : Finset H) (m : σ → R) {y y' : H → R} (h : ∀ l ∈ B, y l = y' l) (z : R) :
    lagrange x (U.disjSum B) (Sum.elim m y) z = lagrange x (U.disjSum B) (Sum.elim m y') z := by
  refine sum_congr rfl ?_
  rintro (s | l) hu
  · rfl
  · rw [Sum.elim_inr, Sum.elim_inr, h l (by simpa using hu)]
theorem points_known {H R : Type} [CommRing R] (X : Points H R) (a : R) (B : Finset H) (v : R) {y y' : H → R} (h : ∀ l ∈ B, y l = y' l) :
    X.fill a B v y = X.fill a B v y' := by
  funext j; simp only [Points.fill]; congr 1; exact sum_congr rfl fun l hl => by rw [h l hl]
theorem learn_trim (y : Named F.rings) (s V d) : (trim C' y).learn C' s V d = y.learn C' s V d := by
  funext j m
  cases y with
  | attempt a t x₁ x₂ u y =>
    simp only [trim, Named.learn]
    congr 3
    · funext i; exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by rw [if_pos hl]) j
    · funext i; exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by rw [if_pos hl]) j
    · funext i; exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by rw [if_pos hl]) j
    · funext i; simp only [Wire.bundled]; split_ifs
      exacts [lagrange_known _ _ _ _ (fun l hl => by simp only [if_pos hl]) _, rfl]
    · funext i; exact congrFun (points_known _ _ _ _ fun l hl => by rw [if_pos hl]) j
  | kit k l r y =>
    simp only [trim, Named.learn]
    congr 3
    · exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by simp only [if_pos hl]) j
    · exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => by simp only [if_pos hl]) j
    · funext i; exact congrFun (points_known _ _ _ _ fun l hl => by rw [if_pos hl]) j
  | coin k y =>
    simp only [trim, Named.learn]
    congr 2; exact congrFun (points_known _ _ _ _ fun l hl => by rw [if_pos hl]) j

namespace Case
variable {c : Case} {μ b : Sums} {u v : Right c.F}
theorem wired_thin (l : List (Wire.Turn c.F.rings)) (w) : c.wired (l.map (thin c.C')) w = c.wired l w := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, wired_cons, wired_cons]; simp only [ih]
    cases x with
    | hold j y =>
      have i : (trim c.C' y).item = y.item := by cases y <;> rfl
      have r : (trim c.C' y).fixed = trim c.C' y.fixed := by cases y <;> rfl
      replace i : (trim c.C' y.fixed).item = y.fixed.item := by cases y <;> rfl
      have : c.wiredOne (.hold j (trim c.C' y)) w = c.wiredOne (.hold j y) w := by
        simp only [wiredOne, wiredO, Wire.turn, Wire.Passing, i, r, learn_trim]
        congr
      exact congrArg (PMF.bind · _) this
    | _ => rfl
theorem bare_stored {x y : c.F.Stage} (h : bare x = bare y) {k} (e : x = .stored k) : y = .stored k := by
  subst e; cases y <;> simp_all [bare]
theorem Pair'.holds_thin (h : c.Pair' μ b u v) (j n) : (holds u.1 j n).map (thin c.C') = (holds v.1 j n).map (thin c.C') := by
  have st := h.alike.homes.stage j
  unfold holds
  rw [← h.alike.homes.runs, ← h.alike.funcs.passed]
  cases hr : u.1.1.runs j n with
  | none => rfl
  | some o => cases hg : u.1.2.passed j n with
    | none => rfl
    | some g =>
      by_cases hs : ∃ k, u.1.1.stage j = .stored k
      · obtain ⟨k, hs⟩ := hs
        rw [hs, bare_stored st hs]
        simp only [List.map_append, List.map_flatMap, List.map_map]
        congr 1
        refine List.flatMap_congr fun a _ => List.map_congr_left fun z hz => ?_
        have pa : Passed u.1.2 o g := Holds.passed h.left.1 ⟨n, h.left.2.runs j n o hr, hg⟩
        cases hm : size? o with
        | none => cases o <;> simp_all [size?, Order.items]
        | some m => exact congrArg (Wire.Turn.hold j) (h.alike.items o g m pa hm a z)
      · have hs' : ¬ ∃ k, v.1.1.stage j = .stored k := fun ⟨k, e⟩ => hs ⟨k, bare_stored st.symm e⟩
        cases e : u.1.1.stage j <;> cases e' : v.1.1.stage j <;> first | rfl | exact (hs ⟨_, e⟩).elim | exact (hs' ⟨_, e'⟩).elim
theorem Pair'.wired_holds (h : c.Pair' μ b u v) (j n) : c.wired (holds u.1 j n) u.2 = c.wired (holds v.1 j n) v.2 := by
  rw [← wired_thin, h.holds_thin, wired_thin, h.stock]
end Case

end LargeTables.Run.Blank
