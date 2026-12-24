import Proof.ManyKeys.View
/-! Cells that the answers so far do not depend on. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key
open Scheme
variable {V : Type} {K : Key V}

theorem grind_iff {w : K.World} {k x c y} : grind w k x = some (some c, y) ↔
    (Grinds k ∧ c < K.cap k) ∧ K.accept k (w.H (.ctr k x c)) ∧ w.H (.ctr k x c) = y ∧
      ∀ c' < c, ¬ K.accept k (w.H (.ctr k x c')) := by
  unfold grind
  split_ifs with h
  · have g : ∀ j hj, (List.finRange K.counters)[j]'hj = (⟨j, by simpa using hj⟩ : Fin K.counters) :=
      fun j hj => by simp
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, List.find?_eq_some_iff_getElem, h, true_and]
    constructor
    · rintro ⟨c, ⟨a, i, hi, e, b⟩, rfl, rfl⟩
      simp only [g] at e b
      subst e
      simp only [decide_eq_true_eq] at a
      exact ⟨a.1, a.2, rfl, fun c' l k => by have := b c' l; rw [g] at this; simp [k, lt_trans (Fin.lt_def.1 l) a.1] at this⟩
    · rintro ⟨a', a, rfl, b⟩
      exact ⟨c, ⟨by simp [a, a'], c, by simp, by simp, fun j l => by rw [g]; simp [b ⟨j, l.trans c.2⟩ l]⟩, rfl, rfl⟩
  · simp [h]
theorem grind_congr {w w' : K.World} {k x} (h : ∀ c, w.H (.ctr k x c) = w'.H (.ctr k x c)) : grind w k x = grind w' k x := by
  simp only [grind, h]

namespace Cells
variable [Nonempty K.Draw] {ω : K.Cells} {s : K.Past}
omit [Nonempty K.Draw] in
theorem look_congr {x y : K.Cells} (r : x.roots = y.roots) (w : x.row = y.row) {i} (b : x.bg i = y.bg i) :
    x.look i = y.look i := by
  cases i <;> simp only [look, r, w, b]

def setV (ω : K.Cells) (p : K.Pos) (c : V) : K.Cells := { ω with v := update ω.v p c }
theorem sees_v {p} (h : ¬ ω.Pub p) (c) : Sees s ω (ω.setV p c) := by
  have v : ∀ q, ω.Pub q → ω.val q = (ω.setV p c).val q := fun q k => by
    have : q ≠ p := fun e => h (e ▸ k)
    simp only [val, setV, update_of_ne this]
  refine ⟨rfl, rfl, funext fun k => ?_, v, fun _ _ => rfl, fun _ _ _ => rfl, fun i _ => look_congr
    (Prod.ext (v _ (pub_node K.nodes.1)) (v _ (pub_node K.nodes.2.1))) rfl rfl, fun _ _ _ => rfl⟩
  cases k with
  | inl k => simp only [found, msg, ← v _ (pub_node (K.nodes.2.2 k))]; rfl
  | inr p => rfl

def setSeed (ω : K.Cells) (a : K.Seed) (c : V) : K.Cells := { ω with seed := update ω.seed a c }
theorem sees_seed (a c) : Sees s ω (ω.setSeed a c) :=
  ⟨rfl, rfl, funext fun _ => grind_congr fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩

def setBg (ω : K.Cells) (i : K.In) (c : K.toScheme.Out i) : K.Cells := { ω with bg := update ω.bg i c }
omit [Nonempty K.Draw] in
theorem bg_ne {i j c} (h : j ≠ i) : (ω.setBg i c).bg j = ω.bg j := update_of_ne h ..
theorem sees_bg {i c} (h : ¬ Queried s i) (f : ω.found = (ω.setBg i c).found)
    (n : ∀ k c, ω.Searched k c → .ctr k (ω.msg k) c ≠ i) : Sees s ω (ω.setBg i c) :=
  ⟨rfl, rfl, f, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun j k => look_congr (x := ω) (y := ω.setBg i c) rfl rfl (bg_ne (j := j) (by rintro rfl; exact h k)).symm,
    fun k c e => (bg_ne (n k c e)).symm⟩
omit [Nonempty K.Draw] in
theorem found_bg {i c} (h : ∀ k n, .ctr k (ω.msg k) n ≠ i) : ω.found = (ω.setBg i c).found :=
  funext fun k => grind_congr fun n => (update_of_ne (h k n) ..).symm
omit [Nonempty K.Draw] in
theorem found_ctr {k x n c c₀ y} (h : ω.found k = some (some c₀, y)) (l : x ≠ ω.msg k ∨ c₀ < n) :
    ω.found = (ω.setBg (.ctr k x n) c).found := by
  rcases l with l | l
  · exact found_bg fun k' n' e => by cases e; exact l rfl
  funext k'
  by_cases e : k' = k
  · subst e
    have u : ∀ n' ≤ c₀, (ω.setBg (.ctr k' x n) c).bg (.ctr k' (ω.msg k') n') = ω.bg (.ctr k' (ω.msg k') n') :=
      fun n' l' => bg_ne fun e => by
        injection e with _ _ e
        exact absurd l (not_lt.2 (e ▸ l'))
    obtain ⟨a, b, e, f⟩ := grind_iff.1 h
    refine h.trans (grind_iff.2 ⟨a, ?_, (u _ le_rfl).trans e, fun n' l' => ?_⟩).symm
    · exact (congrArg (K.accept k') (u _ le_rfl)).mpr b
    · exact fun z => f n' l' ((congrArg (K.accept k') (u _ l'.le)).mp z)
  · exact grind_congr fun n' => (update_of_ne (fun e' => by cases e'; exact e rfl) ..).symm

def setRl (ω : K.Cells) (m : K.Msg) (c : K.RL) : K.Cells := { ω with rl := update ω.rl m c }
theorem sees_rl {m} (h : slotL s m = none) (c) : Sees s ω (ω.setRl m c) :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun m' k => (update_of_ne (by rintro rfl; exact k h) ..).symm, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩

def setRf (ω : K.Cells) (p : K.KF) (m : K.Msg) (c : K.RF) : K.Cells :=
  { ω with rf := update ω.rf p (update (ω.rf p) m c) }
theorem sees_rf {p m} (h : ¬ SlotF s p m) (c) : Sees s ω (ω.setRf p m c) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun p' m' k => ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  by_cases e : p' = p
  · subst e; simp only [setRf, update_self]; exact (update_of_ne (by rintro rfl; exact h k) ..).symm
  · simp only [setRf, update_of_ne e]

def setRow (ω : K.Cells) (m : K.Msg) (r : K.RL) (c : K.DL) : K.Cells :=
  { ω with row := update ω.row m (update (ω.row m) r c) }
theorem sees_row {m r} (h : ¬ Queried s (.hashL r (K.bind .hashL ω.roots m))) (c) : Sees s ω (ω.setRow m r c) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun i k => ?_, fun _ _ _ => rfl⟩
  cases i with
  | hashL r' b =>
    by_cases e : ∃ m', b = K.bind .hashL ω.roots m'
    · obtain ⟨m', rfl⟩ := e
      refine (look_hashL r' m').trans (.trans ?_ (look_hashL (ω := ω.setRow m r c) r' m').symm)
      by_cases e : m' = m
      · subst e; simp only [setRow, update_self]; exact (update_of_ne (by rintro rfl; exact h k) ..).symm
      · simp only [setRow, update_of_ne e]
    · exact (dite_eq_right e).trans (Eq.symm (a := (ω.setRow m r c).look (.hashL r' b)) (dite_eq_right e))
  | _ => rfl
end Cells
end Upgrade.ManyKeys.Key
