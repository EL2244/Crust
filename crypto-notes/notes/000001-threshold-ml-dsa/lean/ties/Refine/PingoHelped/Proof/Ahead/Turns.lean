import Refine.PingoHelped.Statement.AheadRules
import Refine.Pingo.Proof.Rules
import Refine.Pingo.Proof.Field
/-! # Helpers ahead: steps come in turn, and halvings are complete -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)

theorem blocking_ok (g) (f : Ready → ℕ → Block → P (Bytes × Block)) (r request y s) (h : Holder.blocking g f request (.ready r) = some (y, s)) (hy : y.isOk) :
    (f r (number (request.take 2)) r.x.blocks[number (request.take 2)]! (request.drop 2)).run ≠ some (.error .Refused) := by
  intro e
  simp only [Holder.blocking] at h
  split at h
  · cases h; simp [Except.isOk, Except.toBool] at hy
  · split at h
    · cases h; simp [Except.isOk, Except.toBool] at hy
    · rw [e] at h; cases h; simp [Except.isOk, Except.toBool] at hy
theorem open_plain (Γ : Family) (H : Holder Γ) (O r b p) (hc : H.Z.coin = true) (t) : (H.opening O r b (.proved p) t).run = some (.error .Refused) := by
  simp [Holder.opening, need, hc]
  rfl
theorem inTurn : InTurn := by
  intro Γ H O u own r q y s b i f hf h hy
  simp only [Holder.steps] at hf
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first
    | (simp at hf; done)
    | (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.mem_def, Option.some.injEq] at hf
       subst hf
       have := blocking_ok _ _ _ _ _ _ h hy
       revert this
       show _ → (r.x.blocks[number (q.take 2)]!).rank = _ ∨ _ ∧ _ ∧ (r.x.blocks[number (q.take 2)]!).rank = 4
       cases r.x.blocks[number (q.take 2)]! <;> intro this <;> first
         | exact absurd rfl this
         | exact .inl rfl
         | exact .inr ⟨rfl, Bool.eq_false_iff.2 fun hc => this (open_plain _ _ _ _ _ _ hc _), rfl⟩)
theorem halved_checks (h2 : (2 : F) ≠ 0) (μ : List F) : ∀ (n l : ℕ) (X Y : ℕ → F) (Z : F) (h : Bytes) (pre : List F), pre.length = 2 * l →
    ∑ i ∈ Finset.range (2 ^ n), X i * Y i = Z → checked (pre ++ halved μ n l X Y h) μ 1 n l ⟨X, Y, Z⟩ h = 0
  | 0, l, X, Y, Z, h, pre, hp, hz => by
    have e : (pre ++ [X 0])[2 * l]! = X 0 := by rw [← hp]; simp
    simp only [checked, halved, e]
    simp at hz
    rw [← hz]; ring
  | n + 1, l, X, Y, Z, h, pre, hp, hz => by
    simp only [halved]
    generalize ha : ∑ i ∈ Finset.range (2 ^ n), X i * Y i - μ[2 * l]! = a
    generalize hb : ∑ i ∈ Finset.range (2 ^ n), half (2 ^ n) 2 X i * half (2 ^ n) 2 Y i - μ[2 * l + 1]! = b
    have e0 (r : List F) : (pre ++ a :: b :: r)[2 * l]! = a := by rw [← hp]; simp
    have e1 (r : List F) : (pre ++ a :: b :: r)[2 * l + 1]! = b := by rw [← hp]; simp
    simp only [checked, e0, e1]
    have e2 (r : List F) : pre ++ a :: b :: r = (pre ++ [a, b]) ++ r := by simp
    rw [e2]
    apply halved_checks h2 μ n (l + 1) _ _ _ _ _ (by simp [hp]; ring)
    generalize (level l h a b).2 = t
    rw [pow_succ, mul_two, Finset.sum_range_add] at hz
    rw [← ha, ← hb, ← hz]
    simp only [mul_one, sub_add_cancel, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [half]
    field_simp
    ring
theorem halves : Halves := fun μ n X Y h => halved_checks (by
  intro e
  have : ((2 : ℕ) : F) = 0 := by exact_mod_cast e
  exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).1 this)) (by decide)) μ n 0 X Y _ h [] rfl rfl
theorem set_either {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) : (l.set i x)[j]! = l[j]! ∨ (l.set i x)[j]! = x := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2
  · exact .inr rfl
  · exact .inl (by rw [List.getElem?_eq_none (by omega)])
  · exact .inl rfl
theorem stays : Stays := by
  refine fun Γ H r => ⟨fun n s hs => ?_, fun kid set signers party ctx msg q y s h => ⟨fun k => ?_, fun hy => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp only [Holder.ahead]
      split
      · rename_i l e
        refine ⟨_, rfl, fun a ha => ?_, fun _ => .inl rfl⟩
        have : n ≠ a := fun k => by rw [k, ha] at e; cases e
        simpa [List.getElem?_set, this] using ha
      · exact ⟨_, rfl, fun _ h => h, fun _ => .inl rfl⟩
    · simp only [Holder.close]
      split
      · exact ⟨_, rfl, fun a ha => (set_either ..).elim (·.trans ha) id, fun _ => set_either ..⟩
      · exact ⟨_, rfl, fun _ h => h, fun _ => set_either ..⟩
  · rw [Holder.approve, if_neg k] at h; cases h; exact ⟨rfl, rfl⟩
  · unfold Holder.approve at h
    split at h
    swap
    · cases h; cases hy
    simp only [Holder.blocking] at h
    split_ifs at h
    · cases h; cases hy
    · cases h; cases hy
    obtain ⟨w, e1, e2⟩ := Option.map_eq_some_iff.1 h
    rcases w with _ | w <;> cases e2
    · cases hy
    intro b
    have key : ∀ x, r.x.blocks[b]! = x → Yields (H.reveal r b (muOf H.K.tr ctx msg) x) fun z => ∃ a sd cm mu cms padded, muOf H.K.tr ctx msg = some mu ∧
        x = .committed a sd cm ∧ (cms.drop (64 * H.K.j)).take 64 = cm ∧ z = (sd, .bound a (Refine.Pingo.content r.tr b mu cms (sumName r.x.pid b padded)) mu cms padded) := by
      intro x _
      cases x <;> try exact .throw
      unfold Holder.reveal
      rcases muOf H.K.tr ctx msg with _ | mu
      · exact fun _ _ e => by cases e
      refine .then (R := (· = mu)) (.pure rfl) ?_
      rintro _ rfl
      refine .bind fun cms => .bind fun padded => .bind fun _ => .then (R := fun _ => (cms.drop (64 * H.K.j)).take 64 = _) ?_ fun _ k => .pure ⟨_, _, _, _, _, _, rfl, rfl, k, rfl⟩
      unfold need
      split
      · exact .pure ‹_›
      · exact .throw
    obtain ⟨a, sd, cm, mu, cms, padded, h1, h2, h3, h4⟩ := key _ rfl _ _ e1
    exact ⟨a, sd, cm, mu, cms, padded, h1, h2, h3, by rw [h4], by rw [h4]⟩

end Refine.PingoHelped.Ahead
