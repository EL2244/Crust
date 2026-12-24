import Refine.Yedoma.Proof.Forms.Steps
import Refine.Yedoma.Proof.Forms.Slots
import Refine.Yedoma.Proof.Pieces.Return
/-! # The first powers -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play Classical
open _root_.ExactSeeds (Fp)
open Pieces (number)
open Refine.Yedoma.Proof.Batch (given_eq run_may run_look Still still_count all_some at_range)

/-- new comes from old by writes that S lists, and each place that S names was written. -/
def Wrote (S : ℕ → ℕ → ℕ → Prop) (old new : List (List ℕ)) : Prop := new.length = old.length ∧ ∀ k, new[k]!.length = old[k]!.length ∧
  ∀ i < old[k]!.length, S k i (new[k]!)[i]! ∨ (new[k]!)[i]! = (old[k]!)[i]! ∧ ∀ v, ¬ S k i v
theorem Wrote.refl {S} (h : ∀ k i v, ¬ S k i v) (a) : Wrote S a a := ⟨rfl, fun k => ⟨rfl, fun i _ => .inr ⟨rfl, h k i⟩⟩⟩
theorem Wrote.trans {S T U a b c} (h : Wrote S a b) (g : Wrote T b c) (u : ∀ k i v, U k i v ↔ S k i v ∨ T k i v) : Wrote U a c := by
  refine ⟨g.1.trans h.1, fun k => ⟨(g.2 k).1.trans (h.2 k).1, fun i hi => ?_⟩⟩
  rcases (g.2 k).2 i ((h.2 k).1 ▸ hi) with x | ⟨x, y⟩
  · exact .inl ((u ..).2 (.inr x))
  rcases (h.2 k).2 i hi with z | ⟨z, w⟩
  · exact .inl ((u ..).2 (.inl (x ▸ z)))
  · exact .inr ⟨x.trans z, fun v c => ((u ..).1 c).elim (w v) (y v)⟩
theorem Wrote.congr {S T a b} (h : Wrote S a b) (u : ∀ k i v, T k i v ↔ S k i v) : Wrote T a b :=
  h.trans (T := fun _ _ _ => False) (.refl (fun _ _ _ => id) b) (by simpa using u)
theorem Wrote.one {a : List (List ℕ)} {k i v : ℕ} (hk : k < a.length) (hi : i < a[k].length) :
    Wrote (fun k' i' v' => k' = k ∧ i' = i ∧ v' = v) a (a.modify k (·.set i v)) := by
  refine ⟨by simp, fun j => ?_⟩
  by_cases c : j = k
  · subst c
    have : (a.modify j (·.set i v))[j]! = a[j].set i v := by simp [hk]
    rw [this, getElem!_pos a j hk]
    refine ⟨by simp, fun n hn => ?_⟩
    by_cases d : n = i
    · subst d; simp [hn]
    · exact .inr ⟨by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)], by simp [d]⟩
  · have : (a.modify k (·.set i v))[j]! = a[j]! := by simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
    rw [this]
    exact ⟨rfl, fun n _ => .inr ⟨rfl, by simp [c]⟩⟩
theorem Wrote.fold {α σ : Type} {f : List (List ℕ) → α → Does σ (List (List ℕ))} {S : α → ℕ → ℕ → ℕ → Prop} {s : σ} {l : List α}
    (h : ∀ a ∈ l, ∀ x y t, f x a s = some (y, t) → t = s ∧ Wrote (S a) x y) {x y t} (e : l.foldlM f x s = some (y, t)) :
    t = s ∧ Wrote (fun k i v => ∃ a ∈ l, S a k i v) x y := by
  induction l generalizing x with
  | nil => cases e; exact ⟨rfl, .refl (by simp) _⟩
  | cons a l ih =>
    obtain ⟨z, u, e1, e2⟩ := run_foldlM_cons.1 e
    obtain ⟨rfl, w⟩ := h a (by simp) _ _ _ e1
    obtain ⟨rfl, w'⟩ := ih (fun c m => h c (by simp [m])) e2
    exact ⟨rfl, w.trans w' (by simp)⟩

theorem number_lt {y digits lane k} (e : number y digits lane = some k) : k < 2 ^ digits.length := by
  unfold Pieces.number at e
  split at e
  swap
  · cases e
  simp only [Option.map_eq_map, Option.map_eq_some_iff] at e
  obtain ⟨m, e, rfl⟩ := e
  have all := all_some e
  rw [all.length_eq]
  refine Pieces.digits_lt m fun a ha => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := (List.forall₂_iff_get.1 all).2 i (all.length_eq ▸ hi) hi
  simp only [Option.bind_eq_some_iff] at this
  obtain ⟨l, -, this⟩ := this
  split at this
  · exact (Option.some.inj this).symm.trans_lt (Bool.toNat_lt _)
  · cases this

variable [X : Engine]
theorem still_powers (b : Mind) (i) : Still (b.powersAt i) :=
  (Still.entry _ _).bind fun _ => (Still.entry _ _).bind fun _ => (Still.elim (.pure _) still_count _).bind fun _ => .pure _

theorem digits_given {b : Mind} {r r'} (e : b.digits r = some ((), r')) : ∃ all : List (List ℕ), all.length = 3 * b.p.slots ∧
    (∀ k < all.length, (∃ powers, b.powersAt k r = some ((powers, all[k]!.length), r)) ∧ ∀ place < all[k]!.length,
      b.Digit r k place (all[k]!)[place]! ∨ (all[k]!)[place]! = 0 ∧ ∀ v, ¬ b.Digit r k place v) ∧
    Turns (fun g s t => if g.1 = [] then t = s else ∃ w ∈ (b.layout.powers[g.2 / 3]?.bind (·[g.2 % 3]?)).bind (·[0]?),
      giveResidues w g.1 s = some ((), t)) all.zipIdx.reverse r r' := by
  unfold Mind.digits at e
  obtain ⟨_, e0, e⟩ := Still.shown.run e
  cases e0
  have quiet (i) : Still (do pure (List.replicate (← b.powersAt i).2 0) : Plays (List ℕ)) := (still_powers b i).bind fun _ => .pure _
  obtain ⟨room, e1, e⟩ := (Still.mapM quiet _).run e
  obtain ⟨all, s, e2, e3⟩ := run_bind.1 e
  obtain ⟨len, rooms⟩ := at_range (Still.all quiet e1)
  have key := Wrote.fold (S := fun l k place v => ∃ picked ∈ l.2.picked b.p b.o (replies r), ∃ sums t,
    b.d.mixed l.2.digits r = some (sums, t) ∧ ∃ (g i lane : ℕ), ∃ x ∈ l.2.lots[g]?, i < 2 ∧ ∃ z ∈ x.digits[i]?, ∃ row ∈ picked[g]?.bind (·[i]?),
      ∃ line ∈ row[lane]?, line ≠ noLane ∧ k = b.vectorOf x z lane ∧ z.place[lane]? = some place ∧
        ∃ top ∈ number (replies r) l.2.digitTop line, ∃ rest ∈ number (replies r) z.rest lane, v < 1021 ∧
          (v : Fp) = sums[line]! + b.p.codeOf.offset 10 + 3 - (64 * top + 2 ^ z.bits * rest : ℕ)) ?_ e2
  · obtain ⟨h0, w⟩ := key
    subst h0
    refine ⟨all, w.1.trans len, fun k hk => ?_, turns_for ?_ e3⟩
    · have hk' : k < room.length := w.1 ▸ hk
      obtain ⟨⟨powers, n⟩, e4, e5⟩ := (still_powers b k).run (rooms k hk')
      have e5 : room[k]! = .replicate n 0 := by rw [getElem!_pos room k hk']; exact (Prod.mk.inj (Option.some.inj e5)).1.symm
      have := w.2 k
      rw [e5] at this
      refine ⟨⟨powers, by rw [this.1]; simpa using e4⟩, fun place hp => (this.2 place (this.1 ▸ hp)).imp id fun z => ⟨?_, z.2⟩⟩
      rw [z.1, getElem!_pos _ place (this.1 ▸ hp)]; simp
    · rintro ⟨points, i⟩ - s t e
      dsimp only at e ⊢
      split at e
      · cases e; rw [if_pos ‹_›]
      · rw [if_neg ‹_›]
        simp only [run_bind, run_entry] at e
        obtain ⟨_, _, ⟨h1, e1⟩, _, _, ⟨h2, e2⟩, _, _, ⟨h3, e3⟩, e⟩ := e
        cases e1; cases e2; cases e3
        exact ⟨_, by simp [h1, h2, h3], e⟩
  rintro ⟨_, l⟩ - x y t e
  obtain ⟨picked, e4, e⟩ := (Still.may _).run e
  obtain ⟨sums, e5, e⟩ := (Still.look _).run e
  have e4 := (run_may.1 e4).1
  obtain ⟨u, e5⟩ := (run_look.1 e5).1
  have key := Wrote.fold (S := fun j k place v => ∃ lane : ℕ, ∃ x ∈ l.lots[j / 2]?, ∃ z ∈ x.digits[j % 2]?,
    ∃ row ∈ picked[j / 2]?.bind (·[j % 2]?), ∃ line ∈ row[lane]?, line ≠ noLane ∧ k = b.vectorOf x z lane ∧ z.place[lane]? = some place ∧
      ∃ top ∈ number (replies r) l.digitTop line, ∃ rest ∈ number (replies r) z.rest lane, v < 1021 ∧
        (v : Fp) = sums[line]! + b.p.codeOf.offset 10 + 3 - (64 * top + 2 ^ z.bits * rest : ℕ)) ?_ e
  · refine ⟨key.1, key.2.congr fun k place v => ⟨?_, ?_⟩⟩
    · rintro ⟨p', h1, s', t', h2, g, i, lane, x, h3, hi, z, h4, row, h5, rest⟩
      cases e4.symm.trans h1; cases e5.symm.trans h2
      have hg : g < picked.length := by
        by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h5
      have a : (2 * g + i) / 2 = g := by omega
      have a' : (2 * g + i) % 2 = i := by omega
      exact ⟨2 * g + i, by simp; omega, lane, x, by rwa [a], z, by rwa [a'], row, by rwa [a, a'], rest⟩
    · rintro ⟨j, -, lane, x, h3, z, h4, rest⟩
      exact ⟨picked, e4, sums, u, e5, j / 2, j % 2, lane, x, h3, Nat.mod_lt _ (by omega), z, h4, rest⟩
  rintro j - x y t e
  simp only [run_bind, run_entry] at e
  obtain ⟨_, _, ⟨h1, e1⟩, _, _, ⟨h2, e2⟩, e⟩ := e
  cases e1; cases e2
  generalize hrow : picked[j / 2][j % 2] = row at e
  have hrow : picked[j / 2]?.bind (·[j % 2]?) = some row := by simp [h1, h2, hrow]
  have key := Wrote.fold (S := fun (a : ℕ × ℕ) k place v => ∃ x ∈ l.lots[j / 2]?, ∃ z ∈ x.digits[j % 2]?,
    a.1 ≠ noLane ∧ k = b.vectorOf x z a.2 ∧ z.place[a.2]? = some place ∧
      ∃ top ∈ number (replies r) l.digitTop a.1, ∃ rest ∈ number (replies r) z.rest a.2, v < 1021 ∧
        (v : Fp) = sums[a.1]! + b.p.codeOf.offset 10 + 3 - (64 * top + 2 ^ z.bits * rest : ℕ)) ?_ e
  · refine ⟨key.1, key.2.congr fun k place v => ⟨?_, ?_⟩⟩
    · rintro ⟨lane, x, h3, z, h4, row', h5, line, h6, rest⟩
      cases hrow.symm.trans h5
      exact ⟨(line, lane), List.mem_zipIdx_iff_getElem?.2 h6, x, h3, z, h4, rest⟩
    · rintro ⟨⟨line, lane⟩, m, x, h3, z, h4, rest⟩
      exact ⟨lane, x, h3, z, h4, row, hrow, line, List.mem_zipIdx_iff_getElem?.1 m, rest⟩
  rintro ⟨line, lane⟩ - x y t e
  dsimp only at e ⊢
  split at e
  · cases e
    exact ⟨rfl, .refl (by rintro k i v ⟨_, -, _, -, c, -⟩; contradiction) _⟩
  rename_i ne
  obtain ⟨e, rfl⟩ := run_may.1 e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨lot, g1, z, g2, top, g3, rest, g4, place, g5, v, g6, here, g7, e⟩ := e
  obtain ⟨⟨c1, c2, c3, -, -, c6⟩, rfl⟩ := given_eq.1 e
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 g7
  have small : 64 * top + 2 ^ z.bits * rest < 1024 := by
    have a := (number_lt g3).trans_le (Nat.pow_le_pow_right (by omega) c1)
    have b' : 2 ^ z.bits * rest < 2 ^ z.bits * 2 ^ z.rest.length := Nat.mul_lt_mul_of_pos_left (number_lt g4) (Nat.two_pow_pos _)
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) c3
    rw [pow_add] at this; omega
  have form := digit_form b.p.codeOf v _ small
  have hv : sums[line]! = v := by simp [List.getElem!_eq_getElem?_getD, g6]
  refine ⟨rfl, (Wrote.one hk c6).congr fun k i w => ⟨?_, ?_⟩⟩
  · rintro ⟨x', h1, z', h2, -, rfl, h3, top', h4, rest', h5, lt, h6⟩
    cases g1.symm.trans h1; cases g2.symm.trans h2; cases g3.symm.trans h4; cases g4.symm.trans h5; cases g5.symm.trans h3
    refine ⟨rfl, rfl, ?_⟩
    rw [hv, ← form] at h6
    exact (Nat.mod_eq_of_lt lt).symm.trans (((ZMod.natCast_eq_natCast_iff' _ _ 1021).1 h6).trans (Nat.mod_mod _ _))
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨lot, g1, z, g2, ne, rfl, g5, top, g3, rest, g4, Nat.mod_lt _ (by omega), by rw [hv]; exact form⟩

omit X in
theorem _root_.Refine.Yedoma.Proof.stepForms : StepForms := fun _ _ _ _ => ⟨fun v => differs v, lates, fun _ => gated, digits_given⟩

end Refine.Yedoma.Proof.Forms
