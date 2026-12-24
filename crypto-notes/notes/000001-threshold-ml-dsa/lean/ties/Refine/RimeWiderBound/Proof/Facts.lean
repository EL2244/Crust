import Refine.RimeWiderBound.Proof.Run
import Refine.RimeWiderBound.Proof.Xor
import Refine.RimeWider.Proof.Named.Matches
import Refine.RimeWiderBound.Statement
/-! # What the steps of the specification give -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Ends (bind_ok need_ok)
open Session (H_length)

theorem value_map {S : Parties} (f : ℕ → Bytes) {j : ℕ} (h : j ∈ S) : valueOf S ((members S).map f) j = f j := by
  have := List.idxOf_lt_length_of_mem (mem_members.2 h)
  rw [valueOf, getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
theorem part_flat {f : ℕ → Bytes} (hf : ∀ j, (f j).length = 32) : ∀ {l : List ℕ} {j : ℕ}, j ∈ l → part (l.flatMap f) (32 * l.idxOf j) 32 = f j
  | a :: l, j, h => by
    by_cases c : a = j
    · subst c
      rw [List.idxOf_cons_self, List.flatMap_cons]; exact List.take_left' (hf a)
    · rw [List.idxOf_cons_ne _ c, List.flatMap_cons, ← part_flat hf ((List.mem_cons.1 h).resolve_left (Ne.symm c)), part, part,
        show 32 * (l.idxOf j).succ = 32 + 32 * l.idxOf j by omega, ← List.drop_drop, List.drop_left' (hf a)]
theorem uncovers : Uncovers := by
  intro φ S a sd ssid h v j hj
  have first (l) (hl : l ∈ S) : (xorOver S (a l).i (sd l) fun k => cover φ ssid k (a l).i (gate φ ((a l).key k) ssid k (a l).i)).length = 48 :=
    fold_length _ (h l hl).2.1 fun _ _ => H_length ..
  have gates (l) (hl : l ∈ (members S).erase j) : gateIn S v l j = gate φ ((a j).key l) ssid l j := by
    have ⟨ne, hl⟩ := (Sets.members_nodup S).mem_erase_iff.1 hl
    replace hl := mem_members.1 hl
    rw [gateIn, value_map _ hl, covered, part, ← List.drop_drop, List.drop_left' (first l hl), (h l hl).1, (h j hj).2.2 l hl]
    exact part_flat (fun _ => H_length ..) ((Sets.members_nodup S).mem_erase_iff.2 ⟨ne.symm, mem_members.2 hj⟩)
  refine ⟨?_, ?_⟩
  · rw [seedIn, value_map _ hj, covered, List.take_left' (first j hj), (h j hj).1, xorOver, xorOver,
      List.foldl_ext _ (fun y l => xorBytes y (cover φ ssid l j (gate φ ((a j).key l) ssid l j))) _ fun y l hl => by rw [gates l hl]]
    exact fold_twice _ (h j hj).2.1 fun _ _ => H_length ..
  · rw [gatesIn, toward, (h j hj).1, xorOver, xorOver]
    exact List.foldl_ext _ _ _ fun y l hl => by rw [gates l hl]
theorem taken_ok {τ : Type} {p : Prop} {h x : Bytes} {f : Bytes → Except Why τ} {z}
    (e : taken p h (h ++ x) f = .ok (.done z)) : f x = .ok z := by
  unfold taken at e
  split at e
  · rw [List.drop_left] at e
    generalize f x = y at e
    cases y <;> cases e
    rfl
  · cases e
theorem fit : Matches := by
  refine fun φ a => ⟨fun serves S nm v n q o fresh l x m sub ln e k => ?_, fun n n' l ctx msg q r m d hd eg ld ln eS eh e k => ?_⟩
  · iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    have k' := taken_ok k
    clear k
    obtain ⟨z, k, e⟩ := Ends.bind_ok k'
    clear k'
    cases e
    iterate 6 obtain ⟨_, -, k⟩ := Ends.bind_ok k
    cases k
    refine ⟨?_, List.drop_left' (le_length ..)⟩
    show setOf (num _ 0 8) = S
    rw [num, part, List.drop_zero, List.take_left' (le_length ..), number_le,
      Nat.mod_eq_of_lt (show _ < 256 ^ 8 from bitset_lt sub), setOf_bitset sub]
  · obtain ⟨d', e0, e⟩ := bind_ok e
    rw [(hd : n.d = some d)] at e0
    cases e0
    obtain ⟨z, ez, e⟩ := bind_ok e
    obtain ⟨_, rd, ez⟩ := bind_ok ez
    obtain ⟨mu, em, ez⟩ := bind_ok ez
    cases ez
    cases e
    have k' := taken_ok k
    clear k
    obtain ⟨z, k, e⟩ := Ends.bind_ok k'
    clear k'
    cases e
    iterate 3 obtain ⟨_, -, k⟩ := Ends.bind_ok k
    obtain ⟨mu', em', k⟩ := Ends.bind_ok k
    cases em.symm.trans em'
    cases k
    show ssidOf φ (a.g.gid φ) mu l.S _ _ l.hds = ssidOf φ n.gid mu n.S d.digests d.sum n.hds
    rw [List.take_left' ld, List.drop_left' ld, eS, eh, eg, (need_ok rd).1]
theorem blamed {l : List ℕ} {p : ℕ → Prop} {j} (h : blame l p = .error (.party j)) : j ∈ l ∧ ¬ p j := by
  unfold blame at h
  split at h <;> cases h
  rename_i e
  exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem bind_err {α β : Type} {x : Except Why α} {f : α → Except Why β} {w} (h : (x >>= f) = .error w) :
    x = .error w ∨ ∃ a, x = .ok a ∧ f a = .error w := by
  cases x
  exacts [.inl (by cases h; rfl), .inr ⟨_, rfl, h⟩]
theorem need_err {p : Prop} {w w'} (h : need p w = .error w') : w = w' := by
  unfold need at h
  split at h <;> cases h
  rfl
theorem gated : Gated := by
  refine ⟨fun φ a r b => ⟨fun j => ⟨fun h => ?_, fun Λ h => ?_⟩, fun c inner inner' => ?_⟩, fun φ n g v j h => ?_⟩
  · iterate 3 obtain h | ⟨_, -, h⟩ := bind_err h; · cases need_err h
    exact Heads.flag_names_none _ _ _ _ _ h
  · iterate 3 obtain h | ⟨_, -, h⟩ := bind_err h; · cases need_err h
    exact Heads.flagIn_names_none _ _ _ _ _ _ h
  · unfold flag
    rw [Keys.need_neg c]
    exact ⟨rfl, fun z h => by iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
                              cases h⟩
  · obtain h | ⟨d, -, h⟩ := bind_err h
    · generalize n.d = o at h
      cases o <;> cases h
    obtain h | ⟨_, -, h⟩ := bind_err h
    · cases need_err h
    obtain h | ⟨w, e, h⟩ := bind_err h
    · obtain h | ⟨_, -, h⟩ := bind_err h
      · cases need_err h
      obtain h | ⟨_, -, h⟩ := bind_err h
      · have := (blamed h).2; omega
      · cases h
    obtain h | ⟨_, -, h⟩ := bind_err h
    · have k := (blamed h).2
      iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
      cases e
      refine fun c => k ?_
      unfold valueOf at c ⊢
      generalize (members n.S).idxOf j = m at c ⊢
      have hm : m < v.length := by
        by_contra q
        rw [getElem!_neg v m q] at c
        exact absurd c (by show ¬ 0 = _; omega)
      rw [getElem!_pos v m hm] at c
      rw [getElem!_pos _ m (by simpa using hm), List.getElem_map, List.length_drop]; omega
    obtain h | ⟨_, -, h⟩ := bind_err h
    · generalize d.revealed φ g _ = y at h
      cases y <;> cases h
    · cases h
theorem apart : Apart := by
  have low {b : Bytes} {ρ} (h : Row.named (b.take 5) = some ρ) : ¬ ∃ x ∈ b.head?, 128 ≤ x.val := by
    rintro ⟨x, hx, k⟩
    have t := (named_some h).2
    have : ∀ ρ ∈ nine, ∀ x ∈ ρ.title.head?, x.val < 128 := by decide +kernel
    cases b <;> cases hx
    exact absurd (this ρ (named_nine h) x (by rw [t]; rfl)) (by omega)
  refine fun φ b => ⟨fun ρ h => ?_, fun ρ h => ?_⟩
  · obtain ⟨_, k, -⟩ := bind_ok h
    rcases e : Row.named (b.take 5) with _ | σ
    · unfold Group.read Description.read
      rw [e]
      refine ⟨rfl, by unfold need; split <;> rfl, fun σ hσ o => ?_⟩
      unfold Group.comesFrom
      dsimp only
      rw [Keys.need_neg fun c => by rw [c.2.1, (tame (nine_rows hσ)).title.2 hσ] at e; cases e]; rfl
    · exact absurd (need_ok k) (low e)
  · refine ⟨?_, ?_, fun σ hσ o => ?_⟩
    iterate 2 (simp only [readGroup, read, rowOf]; rw [Keys.need_neg (low h)]; rfl)
    have high : ∀ ρ ∈ nine, ∃ x ∈ ρ.mark.title.head?, 128 ≤ x.val := by decide +kernel
    unfold Group.comesFrom
    dsimp only
    rw [Keys.need_neg fun c => low h (by
      obtain ⟨x, hx, k⟩ := high σ hσ
      rw [← c.2.1] at hx
      exact ⟨x, by cases b <;> exact hx, k⟩)]; rfl
end Refine.RimeWider.Bound
