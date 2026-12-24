import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Join
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Sum
/-! # Reading the rows: the first short reading gives the sum that h reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor FirstDraws Got Quiet)
open Moulin.Engine.Reading (Holds Keeps Keepsake Has start total_some total_isSome rows_agree)
open Graupel.Keygen.Whole (Padded Halves Public lead)
open Graupel.Keygen.Whole.Mirror (map_same of_left)
open Net (Seat Base World)
open scoped ENNReal
variable {N : ℕ} (s : Crs (Base N))

/-! ## The runs keep what the readings need -/
/-- The run a goes on from the first draws x as the code of a party does. -/
def Fine (x : FirstDraws (Base N)) (a : Net.Run N) : Prop :=
  (∀ y ∈ a.wait, ∀ r : Got (Base N), r.g = 0 → Keeps (Keepsake (start s) x) (y.2 r) (r.body :: a.dg.map (·.body))) ∧
    ∀ k ∈ a.kept, Keepsake (start s) x (a.dg.map (·.body)) k
def Sane (w : World N) (f : Firsts N) : Prop := ∀ j, (f j).length = (w.runs j).length ∧
  ∀ (i : ℕ) a x, (w.runs j)[i]? = some a → (f j)[i]? = some (some x) → Fine s x a
variable {s} {w : World N} {f : Firsts N} (e : Sane s w f)
include e
theorem Sane.put {j i a} (o) (fine : ∀ x, (f j)[i]? = some (some x) → Fine s x a) : Sane s (w.put j i a o) f := fun j' => by
  by_cases q : j' = j
  · subst q
    simp only [World.put, update_self, List.length_set]
    refine ⟨(e j').1, fun i' a' x run first => ?_⟩
    by_cases q : i = i'
    · subst q
      rw [List.getElem?_set_self (List.length_set .. ▸ (List.getElem?_eq_some_iff.1 run).1)] at run
      cases run; exact fine x first
    · exact (e j').2 i' a' x (List.getElem?_set_ne q ▸ run) first
  · simp only [World.put, update_of_ne q]; exact e j'
theorem Sane.fresh (j x) : Sane s (w.fresh j) (update f j (f j ++ [x])) := fun j' => by
  by_cases q : j' = j
  · subst q
    simp only [World.fresh, update_self, List.length_append, (e j').1, List.length_singleton, true_and]
    intro i a y run first
    by_cases l : i < (w.runs j').length
    · exact (e j').2 i a y (List.getElem?_append_left l ▸ run) (List.getElem?_append_left ((e j').1 ▸ l) ▸ first)
    · rw [List.getElem?_append_right (not_lt.1 l)] at run
      cases List.mem_singleton.1 (List.mem_of_getElem? run)
      exact ⟨nofun, nofun⟩
  · simp only [World.fresh, update_of_ne q]; exact e j'
theorem Sane.settle {j i d p} (keeps : ∀ x, (f j)[i]? = some (some x) → Keeps (Keepsake (start s) x) p (d.map (·.body))) :
    ∀ r ∈ (settle w j i d p).support, Sane s r.2 f ∧ r.2.passed = w.passed := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have next (x first) := Holds.advance (keeps x first) _ y hy
  have e' : Sane s { w with tape := update w.tape j y.2 } f := e
  obtain ⟨(_ | k) | ⟨m, k⟩, t⟩ := y
  · exact ⟨e'.put _ fun _ _ => ⟨nofun, nofun⟩, rfl⟩
  · exact ⟨e'.put _ fun x first => ⟨nofun, next x first⟩, rfl⟩
  · exact ⟨e'.put _ fun x first => ⟨fun _ q => by cases q; exact next x first, nofun⟩, rfl⟩
attribute [local irreducible] Keeps Moulin.Engine.Scene.party in
theorem Sane.begin (j) : ∀ r ∈ (begin N s j (w.runs j).length (w.fresh j)).support,
    Sane s r.2.2 (update f j (f j ++ [r.1])) ∧ r.2.2.passed = w.passed := fun r hr => by
  obtain ⟨⟨x | y, t⟩, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine Sane.settle (w := { w.fresh j with tape := update (w.fresh j).tape j t }) (e.fresh j (some x)) (fun x' first => ?_) z hz
    rw [update_self, ← (e j).1, List.getElem?_concat_length] at first
    rw [← Option.some.inj (Option.some.inj first)]
    exact Moulin.Engine.Reading.party (start s) j x
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨e.fresh j none, rfl⟩
theorem Sane.engine {Q τ : Type} {R : Q → Type} (g : (x : Q) → τ → PMF (R x × τ)) {n C toss b y t} :
    ∀ r ∈ (lawWith g (Net.engine N n C toss b (fun j i r x a w => sample (goes N j i r x a w)) (.inr y) w) t).support,
      Sane s r.1.2 f ∧ r.1.2.passed = w.passed := fun r hr => by
  obtain ⟨j, i, z, held⟩ := y
  simp only [Net.engine] at hr
  rcases run : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [run] at hr
  · rw [mem_lawWith_pure.1 hr]; exact ⟨e, rfl⟩
  rcases wait : a.wait with _ | y <;> rw [Option.elim_some, wait] at hr
  · rw [mem_lawWith_pure.1 hr]; exact ⟨e, rfl⟩
  rw [Option.elim_some] at hr
  split_ifs at hr
  · obtain ⟨c, -, hr⟩ := mem_lawWith_seq.1 hr
    refine e.settle (fun x first => ?_) _ (mem_lawWith_sample.1 hr).1
    rw [wait]
    exact ((e j).2 i a x (Option.mem_filter_iff.1 run).1 first).1 y wait ⟨z.body, held, 0, c.1, 0, none⟩ rfl
  · rw [mem_lawWith_pure.1 hr]; exact ⟨e.put _ fun _ _ => ⟨nofun, nofun⟩, rfl⟩
/-- If h reads a sum, then the first short reading gives it. -/
theorem Sane.total (ker : Kernel s) {π C d y} {h : Seat N} (q : total s π (· = h) w f C d = some y) :
    total s π (fun _ => True) w f C d = some y := by
  have keep {j x k out} (m : Has w f d j x k out) : Keepsake (start s) x (d.map (·.body)) k ∧ k.out = some out := by
    obtain ⟨a, run, kept, first, o⟩ := m
    have : a.dg = d := of_decide_eq_true (List.findIdx_of_getElem?_eq_some (p := fun x : Net.Run N => decide (x.dg = d)) run)
    exact ⟨this ▸ ((e j).2 _ a x run first).2 k kept, o⟩
  obtain ⟨j, x, k, out, m, -, safe, short, rfl⟩ := total_some q
  obtain ⟨y, q'⟩ := Option.isSome_iff_exists.1 (total_isSome (who := fun _ => True) m trivial safe short)
  obtain ⟨j', x', k', out', m', -, -, short', rfl⟩ := total_some q'
  rw [q', rows_agree ker (keep m).1 (keep m').1 (keep m).2 (keep m').2 short short']
omit e

/-! ## The two runs -/
variable {T : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {P : Public} {d : Keygen.Whole.Drawn}
  {b : Halves} {o : Padded} {π : Trapdoor (Base N)} {τ : Type} {g} {who : Seat N → Prop}
theorem later_keeps {x u t r} (hr : r ∈ (lawWith (σ := τ) g (later T N loads D F P d b o x u) t).support) :
    r.1.2.world = u.world ∧ r.1.2.firsts = u.firsts ∧ r.1.2.lost = u.lost := by
  obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨rfl, rfl, rfl⟩
/-- A move other than the pass keeps the order of the runs and both flags. -/
theorem answer_keeps {x u t} (ne : ∀ y, x ≠ .inl (.pass y)) (e : Sane s u.world u.firsts) :
    ∀ r ∈ (lawWith (σ := τ) g (answer T N loads D F n P d b o s π who x u) t).support,
      Sane s r.1.2.world r.1.2.firsts ∧ r.1.2.world.passed = u.world.passed ∧ r.1.2.lost = u.lost := fun r hr => by
  have same {v : Stage N D} (q : v.world = u.world ∧ v.firsts = u.firsts ∧ v.lost = u.lost) :
      Sane s v.world v.firsts ∧ v.world.passed = u.world.passed ∧ v.lost = u.lost := by rw [q.1, q.2.1]; exact ⟨e, rfl, q.2.2⟩
  rcases x with ((x | z | ⟨i, x, O, p⟩ | i) | j | ⟨j, i, x, c⟩ | ⟨a, y⟩ | y | j) | z
  iterate 3 exact same (later_keeps hr)
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have := later_keeps hy
    have moved : (u.handed N D i).world = u.world ∧ (u.handed N D i).firsts = u.firsts ∧ (u.handed N D i).lost = u.lost := by
      unfold Stage.handed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    dsimp only
    split_ifs
    exacts [same ⟨this.1.trans moved.1, this.2.1.trans moved.2.1, this.2.2.trans moved.2.2⟩, same ⟨rfl, rfl, rfl⟩]
  · simp only [answer] at hr
    split_ifs at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      have := e.begin j _ (mem_lawWith_sample.1 hy).1
      exact ⟨this.1, this.2, rfl⟩
    · rw [mem_lawWith_pure.1 hr]; exact same ⟨rfl, rfl, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    have := e.engine g y hy
    exact ⟨this.1, this.2, rfl⟩
  · simp only [answer] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact same ⟨rfl, rfl, rfl⟩
    · rw [mem_lawWith_pure.1 hr]; exact same ⟨rfl, rfl, rfl⟩
  · exact (ne y rfl).elim
  · rw [mem_lawWith_pure.1 hr]; exact same ⟨rfl, rfl, rfl⟩
  · exact same (later_keeps hr)
theorem answer_who {x u} (ne : ∀ y, x ≠ .inl (.pass y)) (who') :
    answer T N loads D F n P d b o s π who x u = answer T N loads D F n P d b o s π who' x u := by
  rcases x with ((x | z | ⟨i, x, O, p⟩ | i) | j | ⟨j, i, x, c⟩ | ⟨a, y⟩ | y | j) | z <;> first | exact (ne _ rfl).elim | rfl
theorem both_runs (ker : Kernel s) (h : Seat N) {α : Type} (A : Prog _ _ α) (u : Stage N D) (t : τ) (e : Sane s u.world u.firsts) :
    Coupled (fun r r' => r.1.2.lost = true ∨ r = r') 1 0 (lawWith g (A.serve (answer T N loads D F n P d b o s π (· = h)) u) t)
      (lawWith g (A.serve (answer T N loads D F n P d b o s π fun _ => True) u) t) := by
  rw [lawWith_serve, lawWith_serve]
  refine Coupled.map ((Keygen.Whole.Mirror.run
    (Lost := fun v : Stage N D × τ => Sane s v.1.world v.1.firsts ∧ v.1.world.passed = true ∧ v.1.lost = true)
    (Rel := fun v v' => v = v' ∧ Sane s v.1.world v.1.firsts) (fun x v lost r hr => ?_) (fun x v v' q => ?_) A ⟨rfl, e⟩).mono
      (fun r r' q => q.imp (·.2.2) fun q => by rw [q.1, q.2.1]) le_rfl le_rfl)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    by_cases p : ∃ y, x = .inl (.pass y)
    · obtain ⟨z, rfl⟩ := p
      simp only [answer, lost.2.1, not_true_eq_false, false_and, if_false] at hy
      rw [mem_lawWith_pure.1 hy]; exact lost
    · have := answer_keeps (fun y q => p ⟨y, q⟩) lost.1 y hy
      exact ⟨this.1, this.2.1.trans lost.2.1, this.2.2.trans lost.2.2⟩
  obtain ⟨rfl, e⟩ := q
  by_cases p : ∃ y, x = .inl (.pass y)
  · obtain ⟨z, rfl⟩ := p
    refine Coupled.map (Coupled.pure ?_)
    dsimp only
    split_ifs
    · rcases q : total s π (· = h) v.1.world v.1.firsts v.1.desk.fallen z with _ | y
      · exact .inl ⟨e, rfl, rfl⟩
      · rw [e.total ker q]; exact .inr ⟨rfl, rfl, e⟩
    · exact .inr ⟨rfl, rfl, e⟩
  · rw [answer_who (fun y q => p ⟨y, q⟩) fun _ => True]
    exact map_same _ fun y hy => .inr ⟨rfl, rfl, (answer_keeps (fun y q => p ⟨y, q⟩) e y hy).1⟩
theorem widens : Widens := fun T N loads D E F n h A κ U u t s π _ _ _ _ ker => by
  refine (Back.Gather.worth_aside ..).trans_le (le_trans ?_ (Back.Gather.worth_aside ..).ge)
  refine (mean_lawWith_map ..).trans_le (le_trans ?_ (mean_lawWith_map ..).ge)
  refine (mean_lawWith_serve ..).trans_le (le_trans ?_ (mean_lawWith_serve ..).ge)
  iterate 4 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_seq ..).ge)
  iterate 2 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans ?_ (mean_lawWith_seq ..).ge)
  refine (both_runs ker h (A s) _ _ (fun _ => ⟨rfl, fun _ _ _ _ q => by simp at q⟩) _ _ (fun _ => mean_le_one _ fun _ => U.le_one ..) ?_).trans_eq
    (by rw [one_mul, add_zero])
  rintro r _ (lost | rfl)
  · refine (mean_lawWith_pure ..).trans_le ?_
    dsimp only
    rw [if_neg fun q => q.1 lost, U.spoilt]
    exact zero_le
  · exact le_rfl
end Graupel.Adaptive.Keygen.NetBack
