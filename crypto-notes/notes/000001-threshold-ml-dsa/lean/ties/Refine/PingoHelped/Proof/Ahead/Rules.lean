import Refine.PingoHelped.Statement.AheadRules
import Refine.Pingo.Proof.Rules
/-! # Helpers ahead: the rules on blocks and series -/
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

variable {Γ : Family}
open Holder (put)

theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) : (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> first | rfl | omega | simp_all
/-- What a step of a block leaves. -/
theorem blocking_cases {g f request r y s} (e : Holder.blocking g f request (.ready r) = some (y, s)) : let b := number (request.take 2)
    s = .ready r ∧ (request.length < 2 ∨ r.x.blocks.length ≤ b) ∧ ¬ y.isOk ∨ 2 ≤ request.length ∧ b < r.x.blocks.length ∧
      ∃ w, s = .ready (put (g r b) b w) ∧ if y.isOk then ∃ t z, (f r b r.x.blocks[b]! t).run = some (.ok z) ∧ z.1.2 = w else w = .used := by
  simp only [Holder.blocking] at e
  split_ifs at e with c1 c2
  · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
  · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
  · obtain ⟨w, e1, e2⟩ := Option.map_eq_some_iff.1 e
    refine .inr ⟨by omega, by omega, ?_⟩
    rcases w with _ | w <;> cases e2
    · exact ⟨_, rfl, by simp [Except.isOk, Except.toBool]⟩
    · exact ⟨_, rfl, by rw [if_pos (by rfl)]; exact ⟨_, _, e1, rfl⟩⟩
theorem spend_facts (H : Holder Γ) (r : Ready) (b : ℕ) : (H.spend r b).x.blocks.length = r.x.blocks.length ∧
    (∀ a : ℕ, (H.spend r b).x.blocks[a]! = r.x.blocks[a]! ∨ (H.spend r b).x.blocks[a]! = .used) ∧
    (∀ n : ℕ, r.x.series[n]! = none → (H.spend r b).x.series[n]! = none) ∧ ((r.x.blocks[b]!).rank = 3 →
      (H.spend r b).x.series[b / H.Z.blocks]! = none ∧ ∀ a, a / H.Z.blocks = b / H.Z.blocks → (H.spend r b).x.blocks[a]! = .used) := by
  unfold Holder.spend
  split
  · have each (a : ℕ) : (r.x.blocks.mapIdx fun i y => if i / H.Z.blocks = b / H.Z.blocks then Block.used else y)[a]! =
        if a / H.Z.blocks = b / H.Z.blocks then .used else r.x.blocks[a]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]
      cases r.x.blocks[a]? <;> split <;> rfl
    refine ⟨by simp, fun a => ?_, fun n h => ?_, fun _ => ⟨?_, fun a h => ?_⟩⟩
    · dsimp only; rw [each]; split <;> simp
    · dsimp only; rw [get_set]; split <;> simp [h]
    · dsimp only; rw [get_set]
      split
      · rfl
      · rename_i h; rw [getElem!_neg _ _ (by simpa using h)]; rfl
    · dsimp only; rw [each, if_pos h]
  · rename_i h
    refine ⟨rfl, fun _ => .inl rfl, fun _ h => h, fun k => ?_⟩
    generalize r.x.blocks[b]! = y at h k
    cases y <;> first | exact absurd rfl (h _ _ _ _) | cases k
theorem prove_yields (H : Holder Γ) (O r b l y) : Yields (H.prove O r b l y) fun z => l ≠ none ∧ y.rank ≤ 3 ∧ 3 < z.2.rank := by
  cases y <;> try exact .throw
  unfold Holder.prove
  cases l
  · exact fun s r e => by cases e
  · repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_
theorem opening_yields (H : Holder Γ) (O r b y) : Yields (H.opening O r b y) fun z => y.rank ≤ 6 ∧ 6 < z.2.rank := by
  unfold Holder.opening
  cases y <;> first
    | exact fun s r e => by cases e
    | (repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)

theorem once : Once := by
  intro Γ H O u own r request y s b i f hf e
  have key {g f'} (e : Holder.blocking g f' request (.ready r) = some (y, s)) (hg : (g r b).x.blocks.length = r.x.blocks.length ∧
      (∀ a : ℕ, (g r b).x.blocks[a]! = r.x.blocks[a]! ∨ (g r b).x.blocks[a]! = .used) ∧ ∀ n : ℕ, r.x.series[n]! = none → (g r b).x.series[n]! = none)
      (h : Yields (f' r b r.x.blocks[b]!) fun z => (r.x.blocks[b]!).rank ≤ i ∧ i < z.2.rank) : ∃ r', s = .ready r' ∧
      (r' = r ∧ (request.length < 2 ∨ r.x.blocks.length ≤ b) ∧ ¬ y.isOk ∨
        if y.isOk then (r.x.blocks[b]!).rank ≤ i ∧ i < (r'.x.blocks[b]!).rank else r'.x.blocks[b]! = .used) ∧
      (∀ a ≠ b, r'.x.blocks[a]! = r.x.blocks[a]! ∨ r'.x.blocks[a]! = .used) ∧ ∀ n : ℕ, r.x.series[n]! = none → r'.x.series[n]! = none := by
    rcases blocking_cases e with ⟨h1, h2⟩ | ⟨-, hb, w, h1, h2⟩
    · exact ⟨r, h1, .inl ⟨rfl, h2⟩, fun _ _ => .inl rfl, fun _ h => h⟩
    have at' : (put (g r b) b w).x.blocks[b]! = w := by rw [put, get_set, if_pos ⟨rfl, hg.1 ▸ hb⟩]
    refine ⟨_, h1, .inr ?_, fun a ha => ?_, hg.2.2⟩
    · rw [at']
      split <;> [rw [if_pos ‹_›] at h2; rwa [if_neg ‹_›] at h2]
      obtain ⟨t, z, e1, rfl⟩ := h2
      exact h _ _ e1
    · rw [put, get_set, if_neg fun k => ha k.1.symm]; exact hg.2.1 a
  have same : r.x.blocks.length = r.x.blocks.length ∧ (∀ a : ℕ, r.x.blocks[a]! = r.x.blocks[a]! ∨ r.x.blocks[a]! = .used) ∧
    ∀ n : ℕ, r.x.series[n]! = none → r.x.series[n]! = none := ⟨rfl, fun _ => .inl rfl, fun _ h => h⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases hf
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.commit; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.reveal; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.score; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · have := spend_facts H r b
    exact key e ⟨this.1, this.2.1, this.2.2.1⟩ fun t z k => (prove_yields H O r b _ _ t z k).2
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.coin; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.second; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · exact key e same (opening_yields H O r b _)
  · refine key e same ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.answer; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)

theorem spends : Spends := by
  intro Γ H O r r' request y b n e
  have f := spend_facts H r b
  rcases blocking_cases e with ⟨h1, h2, h3⟩ | ⟨-, hb, w, h1, h2⟩
  · refine ⟨fun k => absurd k h3, fun l k => ?_⟩
    rw [getElem!_neg _ _ (by omega)] at k
    cases k
  cases h1
  refine ⟨fun k => ?_, fun _ k => ⟨(f.2.2.2 k).1, fun a ha h => ?_⟩⟩
  · rw [if_pos k] at h2
    obtain ⟨t, z, e1, -⟩ := h2
    exact (prove_yields H O r b _ _ t z e1).1
  · rw [put, get_set, if_neg fun k => ha k.1.symm]; exact (f.2.2.2 k).2 a h
theorem next : Next := by
  intro Γ H O u own r request y s b i f hf e hy
  have key {g f'} (e : Holder.blocking g f' request (.ready r) = some (y, s)) (hg : (g r b).x.blocks.length = r.x.blocks.length)
      (h : Yields (f' r b r.x.blocks[b]!) fun z => z.2.rank = i + 1) : 2 ≤ request.length ∧ ∃ r', s = .ready r' ∧ (r'.x.blocks[b]!).rank = i + 1 := by
    rcases blocking_cases e with ⟨-, -, h2⟩ | ⟨h0, hb, w, h1, h2⟩
    · exact absurd hy h2
    have at' : (put (g r b) b w).x.blocks[b]! = w := by rw [put, get_set, if_pos ⟨rfl, hg ▸ hb⟩]
    rw [if_pos hy] at h2
    obtain ⟨t, z, e1, rfl⟩ := h2
    exact ⟨h0, _, h1, by rw [at']; exact h _ _ e1⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases hf
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.commit; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.reveal; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.score; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e (spend_facts H r b).1 ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.prove; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.coin; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.second; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    unfold Holder.opening
    cases r.x.blocks[b]! <;> first
      | exact fun s r e => by cases e
      | (repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · refine key e rfl ?_
    cases r.x.blocks[b]! <;> first | exact .throw | (unfold Holder.answer; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)

end Refine.PingoHelped.Ahead
