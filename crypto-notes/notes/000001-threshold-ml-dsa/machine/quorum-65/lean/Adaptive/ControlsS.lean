import Adaptive.Controls
import Adaptive.Side
import Moulin.UTest
/-! Controls of the other statements: their events hold at parties that are not corrupted, and no corruption makes one true. -/
namespace Threshold.Moulin.Control
open Skel E2E MM Fields Classical
variable {Q σ τ α : Type} {W : Num → Com} {p : Id} {w : World σ} {t : τ}

theorem mem_left {z} : z ∈ (State.left (W, w, t)).files ↔ z ∈ w.files ∧ Honest W z.1 := by simp [State.left]
theorem mem_stand {h : α → Nat} {l x} : x ∈ State.stand (W, w, t) h l ↔ x ∈ l.take 128 ∧ ∃ P, w.procs[h x]? = some P ∧ Honest W P.who := by
  simp [State.stand, Option.any_eq_true]
theorem left_own {q : Id} (h : q ≠ p) : (State.left (corruption W p, w, t)).files.filter (·.1 = q) = (State.left (W, w, t)).files.filter (·.1 = q) := by
  simp only [State.left, List.filter_filter]
  exact List.filter_congr fun x _ => by by_cases e : x.1 = q <;> simp [e, honest_corruption, h]
theorem left_none : (State.left (corruption W p, w, t)).files.filter (·.1 = p) = [] :=
  List.filter_eq_nil_iff.2 fun _ a b => (honest_corruption.1 (mem_left.1 a).2).2 (of_decide_eq_true b)
/-- The start is sound; two keys under one name at parties that are not corrupted are not. -/
theorem sound_left (m : Machine XQ σ) : Sound m W (State.left (W, start σ, t)) [] [] := sound_start m W
theorem two_left (m : Machine XQ σ) {z z'} (h : z ∈ w.files ∧ Honest W z.1) (h' : z' ∈ w.files ∧ Honest W z'.1) (e : nameIn z = nameIn z')
    (ne : keyIn z ≠ keyIn z') {l : List Mat} (n : l.length = (State.left (W, w, t)).files.length) (past) :
    ¬ Sound m W (State.left (W, w, t)) ((State.left (W, w, t)).files.zip l) past := by
  have k : ∀ y ∈ (State.left (W, w, t)).files, ∃ M, (y, M) ∈ (State.left (W, w, t)).files.zip l := fun y a => by
    rw [← List.map_fst_zip (Nat.le_of_eq n.symm)] at a
    obtain ⟨u, b, rfl⟩ := List.mem_map.1 a
    exact ⟨_, b⟩
  obtain ⟨M, a⟩ := k z (mem_left.2 h)
  obtain ⟨M', a'⟩ := k z' (mem_left.2 h')
  exact two_keys m W _ a a' e ne
/-- The share of a party that is not corrupted is found by its bytes, also on the report of a party that was corrupted; that of a corrupted party is not. -/
theorem found_left (m : Machine Q σ) {l : List (Past σ)} (h : ¬ w.NoGood W) {o : Guess} (ho : Honest W o.1) {z}
    (e : (w.files.filter (·.1 = o.1))[o.2.1]? = some z) {x pk} (hx : x ∈ l) (c : x.P.who.1 = o.1.1) (r : x.Reports m (nameIn z) pk)
    (s : o.2.2.nat = z.2.2.take 5760) : found m W (State.left (W, w, t), l) o := by
  refine found_share m W (State.left (W, w, t)) l h o ?_ hx c r s
  rw [← e, State.left, List.filter_filter]
  exact congrArg (·[o.2.1]?) (List.filter_congr fun x _ => by by_cases a : x.1 = o.1 <;> simp [a, ho])
theorem found_corruption (m : Machine Q σ) {l o} (f : w.flag = false) (h : found m (corruption W p) (State.left (corruption W p, w, t), l) o) :
    o.1 ≠ p ∧ found m W (State.left (W, w, t), l) o := by
  rcases h with h | ⟨a, z, b, c⟩
  · exact absurd (f.symm.trans h) nofun
  · have n : o.1 ≠ p := fun e => by rw [e, left_none] at b; cases b
    exact ⟨n, .inr ⟨fun x => a (noGood_corruption x), z, left_own n ▸ b, c⟩⟩
theorem input_corruption {q : Id} {x y} (h : (State.left (corruption W p, w, t)).input (corruption W p) q .batch 0 x = some y) :
    q ≠ p ∧ (State.left (W, w, t)).input W q .batch 0 x = some y := by
  have k : ∀ v : World σ, ∀ V, v.input V q .batch 0 x = (((v.files.filter (·.1 = q)).find? fun z => z.2.1.take 64 = x.take 64).map (·.2)) := fun v V => by
    simp only [World.input, List.find?_filter]
    congr 2; funext z; simp [and_comm]
  rw [k] at h ⊢
  have n : q ≠ p := fun e => by rw [e, left_none] at h; cases h
  exact ⟨n, left_own n ▸ h⟩
/-- A show on a claim of a party that is not corrupted wins; after its corruption it does not. -/
theorem exposed_corruption {o a} (h : exposed (corruption W p) (State.left (corruption W p, w, t)) o a) : exposed W (State.left (W, w, t)) o a :=
  h.imp id fun ⟨b, c⟩ => ⟨fun x => b (noGood_corruption x), c.imp (fun ⟨c1, c2, c3⟩ => ⟨c1, (honest_corruption.1 c2).1, c3⟩)
    fun ⟨x, y, c1, c2, c3, c4⟩ => ⟨x, y, c1, (input_corruption c2).2, (input_corruption c3).2, c4⟩⟩
def V4 : Num → Com := fun _ => ⟨3, 1, 4, 2, []⟩
theorem fit_v4 (d : Num) : (V4 d).Fit := by unfold Com.Fit V4; decide
theorem whole {P : Proc σ} (e : w.procs = [P]) (h : P.said = P.calls) : ¬ w.NoGood V4 := fun z => by
  obtain ⟨a, a1, b, b1, -, -, -, n⟩ := (needs_honest V4 w fit_v4).2 (by simp [e, h]) z
  rw [e, List.mem_singleton] at a1 b1
  exact n (by rw [a1, b1])
/-- A helper of a batch. -/
def aide : Proc Unit := ⟨(0, 3), ⟨.batch, 0, task4 3, [], []⟩, [⟨.first, 0, [], [], []⟩], [⟨.first, 0, [], [], []⟩], ()⟩
def wA : World Unit := { start Unit with procs := [aide] }
theorem shown_once : exposed V4 (State.left (V4, wA, ())) ((0, 2), inpS, 0) (.seen [.reply [5] []]) ∧
    ¬ exposed (corruption V4 (0, 1)) (State.left (corruption V4 (0, 1), wA, ())) ((0, 2), inpS, 0) (.seen [.reply [5] []]) := by
  have e : inpS.nat.getD 131 0 = 1 := by decide +kernel
  refine ⟨.inr ⟨whole (P := aide) rfl rfl, .inl ⟨by decide +kernel, by dsimp only; rw [e]; exact ⟨by decide, nofun⟩, _, rfl, .inl ⟨([5], []), by simp [replies], by simp⟩⟩⟩, ?_⟩
  rintro (h | ⟨-, ⟨-, h, -⟩ | ⟨x, -, -, h, -⟩⟩)
  · cases h
  · exact (honest_corruption.1 h).2 (by rw [e])
  · cases h
theorem fit_sub {F : Type} [Lean.Grind.Field F] {pt : Place → F} {f s v} {H : List Nat} {d : Num}
    (h : Fit pt f ((H.filter fun i => Honest W (d, i)).map (Fin.ofNat 256)) s v) :
    Fit pt f ((H.filter fun i => Honest (corruption W p) (d, i)).map (Fin.ofNat 256)) s v :=
  let ⟨g, a, b, c⟩ := h; ⟨g, a, fun i z => b i (let ⟨j, u, e⟩ := List.mem_map.1 z; List.mem_map.2 ⟨j, List.mem_filter.2
    ⟨(List.mem_filter.1 u).1, decide_eq_true (honest_corruption.1 (of_decide_eq_true (List.mem_filter.1 u).2)).1⟩, e⟩), c⟩
/-- What fits before a corruption fits after it, on any part of the replies. -/
theorem aligns_corruption {l l' r ns a b} (s : l' ⊆ l) (h : Aligns (σ := σ) W l r ns a b) : Aligns (corruption W p) l' r ns a b :=
  let ⟨n, fam, x, u, v⟩ := h; ⟨n, fam, x, fun j => fit_sub (u j), fun y z => v y (s z)⟩
theorem encResps_corruption {l l' r ns a b} (s : l' ⊆ l) (h : EncResps (σ := σ) W l r ns a b) : EncResps (corruption W p) l' r ns a b :=
  let ⟨fam, x, u, v⟩ := h; ⟨fam, x, fun j => fit_sub (u j), fun y z => v y (s z)⟩
theorem parts_corruption {l l' r ns a b} (s : l' ⊆ l) (h : Parts (σ := σ) W l r ns a b) : Parts (corruption W p) l' r ns a b :=
  let ⟨fam, x, u, v⟩ := h; ⟨fam, x, fit_sub u, fun y z => v y (s z)⟩
theorem fit_nought {F : Type} [Lean.Grind.Field F] (pt : Place → F) (f H) : Fit pt f H (fun _ => 0) 0 := ⟨fun _ => 0, ⟨[], Nat.zero_le _, fun _ => rfl⟩, fun _ _ => rfl, rfl⟩
theorem aide_in : aide.In V4 aide.who (true, 0, 0, task4 3) [] ∧ aide.who.2 ∉ holders (task4 3) := ⟨⟨rfl, rfl, _, rfl, List.take_nil⟩, by decide +kernel⟩
/-- The helper is named while it is not corrupted, and a reply from it wins; after its corruption it is not called, and nothing wins. -/
theorem stand_once (h : α → Nat) (x : α) (e : h x = 0) : State.stand (V4, wA, ()) h [x] = [x] ∧ State.stand (corruption V4 (0, 3), wA, ()) h [x] = [] := by
  have a : Honest V4 aide.who ∧ ¬ Honest (corruption V4 (0, 3)) aide.who := ⟨⟨by decide, nofun⟩, fun z => (honest_corruption.1 z).2 rfl⟩
  simp only [State.stand, List.take, List.filter_cons, e, wA, List.getElem?_cons_zero, Option.any_some, a, decide_true, decide_false]
  exact ⟨rfl, rfl⟩
theorem astray_once : astray V4 wA [(0, [5, 1], [])] [(aide, [5, 1], [([1], [])])] ∧ ¬ astray (corruption V4 (0, 3)) wA [] [] := by
  refine ⟨.inr (.inr ⟨whole rfl rfl, by simp, _, [], 5, .inl fun ⟨_, _, _, _, h⟩ =>
    aide_in.2 (h _ List.mem_cons_self aide_in.1 rfl _ List.mem_cons_self nofun).1⟩), ?_⟩
  rintro (h | ⟨_, h, -⟩ | ⟨-, -, r, ns, a, h⟩)
  · cases h
  · cases h
  · exact h.elim (· ⟨0, _, _, fun _ => fit_nought .., nofun⟩) (· ⟨0, _, _, fun _ => fit_nought .., nofun⟩)
theorem unlocked_once : unlocked (V4, wA, ()) [(aide, (0, [5, 0, 1], [], 0, []), [([1], [])], [])] ∧ ¬ unlocked (corruption V4 (0, 3), wA, ()) [] := by
  refine ⟨.inr (.inr ⟨whole rfl rfl, _, [], 5, 0, fun ⟨_, _, _, h⟩ =>
    aide_in.2 (h _ List.mem_cons_self aide_in.1 rfl rfl _ List.mem_cons_self nofun).1⟩), ?_⟩
  rintro (h | ⟨_, h, -⟩ | ⟨-, r, ns, a, g, h⟩)
  · cases h
  · cases h
  · exact h ⟨_, _, fun _ => fit_nought .., nofun⟩
theorem unparted_once : unparted (V4, wA, ()) [0] [(aide, (0, [5, 2], [], 1, .replicate 10 0), [(.replicate 900 0, [])], .replicate 128 0)] ∧
    ¬ unparted (corruption V4 (0, 3), wA, ()) [] [] := by
  refine ⟨.inr (.inr ⟨whole rfl rfl, by simp, _, [], 5, .inl fun ⟨_, _, _, h⟩ =>
    aide_in.2 (h _ List.mem_cons_self aide_in.1 rfl rfl rfl _ List.mem_cons_self (by decide +kernel) (by decide +kernel)).1⟩), ?_⟩
  rintro (h | ⟨_, h, -⟩ | ⟨-, -, r, ns, a, h⟩)
  · cases h
  · cases h
  · exact h.elim (· ⟨_, _, fit_nought .., nofun⟩) (· ⟨_, _, fit_nought .., nofun⟩)
end Threshold.Moulin.Control
