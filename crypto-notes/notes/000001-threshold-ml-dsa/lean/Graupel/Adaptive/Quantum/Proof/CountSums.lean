import Graupel.Adaptive.Quantum.Proof.CountBase
/-! # The calls of the layer toSign with steady looks -/
noncomputable section
namespace Graupel.Falls.Sums.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_each costs_drawn)
variable {Y : Type} (E : Evaluator) (n d s g e : ℕ)
attribute [local irreducible] each

/-- The unlock strings that entered a sum, of parties that are not corrupted. -/
def strings (t : Tries Y) : ℕ := t.taken.countP fun z => z.u = .unlock ∧ z.j ∉ t.fallen
theorem strings_map (H C : Finset Party) (f : Party → Place) :
    ((H.toList.map f).countP fun z => z.u = .unlock ∧ z.j ∉ C) ≤ 128 :=
  List.countP_le_length.trans (by simpa using card_le_univ H)
theorem strings_none (H C : Finset Party) {f : Party → Place} (h : ∀ j, (f j).u ≠ .unlock) :
    ((H.toList.map f).countP fun z => z.u = .unlock ∧ z.j ∉ C) = 0 := by
  rw [List.countP_eq_zero]
  intro z m; obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; simp [h j]
theorem take_form {t t' : Tries Y} {H f} (h : t.take H f = some t') :
    t' = { t with taken := (f.flatMap fun g => H.toList.map g) ++ t.taken } := by
  unfold Tries.take at h; dsimp only at h; split_ifs at h; exact (Option.some.inj h).symm
theorem take_one {t t' : Tries Y} {H f} (h : t.take H [f] = some t') : strings t' ≤ strings t + 128 := by
  rw [take_form h]; unfold strings
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append]
  have := strings_map H t.fallen f; omega
theorem take_two {t t' : Tries Y} {H f f'} (h : t.take H [f, f'] = some t') (no : ∀ j, (f j).u ≠ .unlock) :
    strings t' ≤ strings t + 128 := by
  rw [take_form h]; unfold strings
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append]
  have := strings_map H t.fallen f'; have := strings_none H t.fallen no; omega
/-- The steps of Sums.toSign in Adaptive/Whole, but for looks and corruptions: what they cost, and how many strings they add. -/
theorem old_step (x : Call) (a : ∀ z, x ≠ .look z) (b : ∀ i, x ≠ .fall i) (y : (Sums.toSign E n).σ) :
    Whole.Costs (sided (Signer.Call.rate d s g) e) ((Sums.toSign E n).host x y) (x.rate d e (35 * d + g)) ∧
    Leaves (fun r => strings r.2.2.1 ≤ strings y.2.1 + x.rate 0 0 128) ((Sums.toSign E n).host x y) := by
  obtain ⟨T, t, h⟩ := y
  have up (T z) : Whole.Costs (sided (Signer.Call.rate d s g) e) ((calling E T).up z) d := costs_call _ le_rfl
  have one (x) (o : Signer.Call.rate d s g x ≤ g) : Whole.Costs (sided (Signer.Call.rate d s g) e) (below x) g := costs_call _ o
  refine ⟨costs_map ?_, Hops.Keygen.leaves_fmap ?_⟩ <;>
    rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;>
    first | exact (a _ rfl).elim | exact (b _ rfl).elim | simp only [Code.serve, Call.rate]
  · exact costs_map (up ..)
  · split_ifs
    swap; · trivial
    refine costs_le (costs_map (one _ le_rfl)) (fun _ => costs_add (up ..) fun _ => costs_map (costs_each fun _ =>
      costs_add (up ..) fun _ => up ..)) ?_
    have := nb.2; nlinarith
  · repeat' split
    any_goals trivial
    refine costs_le (n := g) (costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl))
      (fun _ => costs_add (costs_add (up ..) fun _ => costs_add (up ..) (m := 0) fun _ => trivial) fun _ => costs_add (m := 0)
        (costs_add (costs_each fun _ => up ..) fun _ => costs_map (costs_each fun _ => costs_map (up ..))) fun _ => trivial) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · repeat' split
    any_goals trivial
    exact costs_then (costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl)) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_le (costs_each fun _ => up ..) (fun _ => costs_map (costs_drawn fun _ => costs_add (m := 0) (one _ le_rfl) fun _ =>
      costs_drawn fun _ => costs_drawn fun _ => trivial)) (by omega)
  · exact leaves_map _ fun _ => le_rfl
  · split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => Nat.le_add_right ..,
      Nat.le_add_right ..]
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; swap; · exact Nat.le_add_right ..
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
    exact (take_two u fun _ h => nomatch h :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; · exact Nat.le_add_right ..
    exact leaves_map _ fun _ => (take_one u :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    exact leaves_map _ fun _ => (take_two u fun _ h => nomatch h :)
  · split; swap; · exact Nat.le_add_right ..
    split; swap; · exact Nat.le_add_right ..
    rename_i u
    split_ifs; · exact Nat.le_add_right ..
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => (take_one u :)
theorem costs_fetch (i : Party) : ∀ (l : List Place) (h : Held), Whole.Costs (sided (Signer.Call.rate d s g) e) (l.foldlM (fetch i) h)
    (s * l.countP fun z => z.u = .unlock ∧ z.j = i)
  | [], _ => trivial
  | z :: l, h => by
    rw [List.foldlM_cons, List.countP_cons]
    refine costs_le (n := if z.u = .unlock ∧ z.j = i then s else 0) ?_ (fun h => costs_fetch i l h) (by
      by_cases c : z.u = .unlock ∧ z.j = i <;> simp [c, Nat.mul_add, Nat.add_comm])
    unfold fetch
    split; swap; · trivial
    split_ifs with c u
    exacts [costs_map (costs_call _ le_rfl), absurd ⟨rfl, c⟩ u, trivial, trivial]
theorem strings_fall (t : Tries Y) {i : Party} (h : i ∉ t.fallen) :
    (t.taken.countP fun z => z.u = .unlock ∧ z.j = i) + strings { t with fallen := insert i t.fallen } = strings t := by
  unfold strings; dsimp only
  induction t.taken with
  | nil => rfl
  | cons z l ih =>
    simp only [List.countP_cons]
    by_cases a : z.u = .unlock <;> by_cases b : z.j = i <;> simp [a, b, h] at ih ⊢ <;> omega
theorem funded_toSign : Funded (toSign E n) (Call.rate d e (35 * d + g + 128 * s)) (sided (Signer.Call.rate d s g) e) (fun _ => True)
    (fun y => s * strings y.2.1) (3 * d) 0 := by
  refine ⟨fun i k => ⟨by show d ≤ _; omega, fun _ => ⟨by show d ≤ _ - d; omega, fun _ => ⟨by show d ≤ _ - d - d; omega, fun _ =>
    ⟨trivial, show s * 0 + k ≤ 3 * d + k - d - d - d by omega⟩⟩⟩⟩, fun x y k j _ r => ?_, fun _ _ _ => trivial⟩
  have old (x : Call) (a : ∀ z, x ≠ .look z) (b : ∀ i, x ≠ .fall i) (r : s * strings y.2.1 + k + x.rate d e (35 * d + g + 128 * s) ≤ j) :
      Spent (sided (Signer.Call.rate d s g) e) ((Sums.toSign E n).host x y) j fun r m => True ∧ s * strings r.2.2.1 + k ≤ m := by
    obtain ⟨c, l⟩ := old_step E n d s g e x a b y
    have le : x.rate d e (35 * d + g) + s * x.rate 0 0 128 ≤ x.rate d e (35 * d + g + 128 * s) := by
      cases x <;> first | exact (a _ rfl).elim | simp only [Call.rate]; omega
    exact spent_of c l (by omega) fun r m u v => ⟨trivial, by have := Nat.mul_le_mul_left s u; rw [Nat.mul_add] at this; omega⟩
  cases x
  case look z =>
    refine Spent.map (spent_of (c := e) ?_ (leaves_true _) ((Nat.le_add_left ..).trans r) fun _ m _ (v : j ≤ m + e) =>
      ⟨trivial, show s * strings y.2.1 + k ≤ m by have : s * strings y.2.1 + k + e ≤ j := r; omega⟩)
    exact Whole.costs_ite (fun _ => costs_map (Whole.costs_elim (costs_call _ le_rfl) fun _ => trivial)) trivial
  case fall i =>
    obtain ⟨T, t, h⟩ := y
    have r : s * strings t + k ≤ j := (Nat.le_add_right ..).trans r
    show Spent _ (((fun r => (r.1, T, r.2)) <$> (calling E T).serve E T n (.fall i) (t, h)) >>= _) _ _
    simp only [Code.serve]
    split_ifs with c
    swap; · exact ⟨trivial, r⟩
    have := congrArg (s * ·) (strings_fall t c.1)
    simp only [Nat.mul_add] at this
    exact fun v _ u _ => Spent.map (spent_of (costs_fetch d s g e i t.taken _) (leaves_true _) (by omega) fun _ m _ v =>
      ⟨trivial, show s * strings { t with fallen := insert i t.fallen } + k ≤ m by omega⟩)
  all_goals exact old _ nofun nofun r
theorem profile_toSign : (toSign E n).Profile looks Signer.Call.isOra (max · 1) := by
  rintro x ⟨T, t, h⟩ hx
  cases x <;> try cases hx
  · exact ⟨below (.ora _), Functor.map_map .., fun k => Wide.Steady.weigh_below rfl (le_max_left ..)⟩
  · exact ⟨_, rfl, fun k => Wide.Steady.weigh_ite (Wide.Steady.weigh_map _ (Wide.Steady.weigh_elim
      (Wide.Steady.weigh_cell (le_max_right ..)) fun _ => trivial)) trivial⟩
end Graupel.Falls.Sums.Steady
