import MoulinHelped.Adaptive.Proof.MoreLagAct
/-! # Single calls keep the count of spent attempts -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l l' l₁ l₁' : List KeyState} {τ : Calls} {S Sp : ℕ → Fin 4 → Prop} {α : Type}
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {key b m : ℕ} {i : Fin 4} {u : IdealSigner.Use} {y : Try} {x : Box.Stage} {mu : Option Bytes}

/-- The number of spent attempts. -/
def spentIn (bl : List (ℕ × (Fin 4 → Attempt))) : ℕ := (bl.map fun b => #{i : Fin 4 | (b.2 i).stage ≠ .made}).sum
theorem tame_iff : Tame Sp l ↔ Signer l ∧ (∀ k ∈ l, (k.tries.blocks.map (·.1)).Nodup ∧ k.tries.mus.length = spentIn k.tries.blocks) ∧
    ∀ key b i, ∀ y ∈ tryAt l key b i, y.2.2.2.stage ≠ .made → Sp b i :=
  ⟨fun h => ⟨h.signer, h.keys, h.spent⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
theorem spentIn_put {bl : List (ℕ × (Fin 4 → Attempt))} {f} {T : Attempt} (nd : (bl.map (·.1)).Nodup) (h : bl.lookup b = some f) (ne : T.stage ≠ .made) :
    spentIn (bl.map fun c => if c.1 = b then (b, update c.2 i T) else c) = spentIn bl + if (f i).stage = .made then 1 else 0 := by
  induction bl with
  | nil => cases h
  | cons c bl ih =>
    obtain ⟨n, f'⟩ := c
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : n = b
    · subst e
      obtain rfl : f' = f := by simpa using h
      have rest : (bl.map fun c => if c.1 = n then (n, update c.2 i T) else c) = bl :=
        (List.map_congr_left fun c hc => if_neg fun q : c.1 = n => nd.1 (List.mem_map.2 ⟨c, hc, q⟩)).trans (List.map_id' _)
      simp only [spentIn, List.map_cons, List.sum_cons, if_true] at rest ⊢
      rw [rest, add_right_comm]
      congr 1
      have s : univ.filter (fun k : Fin 4 => (update f' i T k).stage ≠ .made) = insert i (univ.filter fun k : Fin 4 => (f' k).stage ≠ .made) := by
        ext k
        by_cases q : k = i
        · subst q; simp [ne]
        · simp [q]
      rw [s]
      split_ifs with q
      · exact card_insert_of_notMem (by simp [q])
      · exact congrArg _ (insert_eq_of_mem (by simp [q]))
    · rw [List.lookup_cons, beq_false_of_ne (Ne.symm e)] at h
      have := ih nd.2 h
      simp only [spentIn, List.map_cons, List.sum_cons, if_neg e] at this ⊢
      rw [this, add_assoc]
theorem spentIn_set (bl : List (ℕ × (Fin 4 → Attempt))) (nd : (bl.map (·.1)).Nodup) :
    ∃ O : Finset (ℕ × Fin 4), #O = spentIn bl ∧ ∀ x ∈ O, ∃ f, bl.lookup x.1 = some f ∧ (f x.2).stage ≠ .made := by
  induction bl with
  | nil => exact ⟨∅, rfl, nofun⟩
  | cons c bl ih =>
    obtain ⟨n, f⟩ := c
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨O, card, mem⟩ := ih nd.2
    have far (x) (hx : x ∈ O) : x.1 ≠ n := fun q => by
      obtain ⟨f', e, -⟩ := mem x hx
      obtain ⟨c, hc, e'⟩ := List.lookup_isSome_iff.1 (show (bl.lookup x.1).isSome by rw [e]; rfl)
      exact nd.1 (q ▸ beq_iff_eq.1 e' ▸ List.mem_map_of_mem hc)
    refine ⟨({k : Fin 4 | (f k).stage ≠ .made} : Finset _).map ⟨(n, ·), fun _ _ e => (Prod.mk.inj e).2⟩ ∪ O, ?_, fun x hx => ?_⟩
    · rw [card_union_of_disjoint, card_map, card]
      · rfl
      · refine disjoint_left.2 fun x hx hx' => far x hx' ?_
        obtain ⟨k, -, rfl⟩ := mem_map.1 hx; rfl
    · rcases mem_union.1 hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := mem_map.1 hx
        exact ⟨f, List.lookup_cons_self .., (mem_filter.1 hk).2⟩
      · rw [List.lookup_cons, beq_false_of_ne (far x hx)]; exact mem x hx
theorem tame_nil : Tame Sp [] := tame_iff.2 ⟨nofun, nofun, fun _ _ _ _ h => by simp [tryAt] at h⟩
/-- An attempt that is not spent and meets Sp has room under the cap. -/
theorem Tame.room (tame : Tame Sp l) (few : Few G Sp) (h : tryAt l key b i = some y) (made : y.2.2.2.stage = .made) (sp : Sp b i) :
    (musAt l key).length < G.maxAttempts := by
  obtain ⟨-, keys, spent⟩ := tame_iff.1 tame
  obtain ⟨k, T₀, hk, hl, hT, -⟩ := tryAt_some.1 h
  obtain ⟨nd, len⟩ := keys k (List.mem_of_getElem? hk)
  obtain ⟨O, card, mem⟩ := spentIn_set _ nd
  have out : (b, i) ∉ O := fun q => by
    obtain ⟨f, e, ne⟩ := mem _ q
    rw [Attempts.get, e] at hT
    exact ne ((congrArg Attempt.stage (Option.some.inj hT)).trans made)
  have := few (insert (b, i) O) fun x hx => (mem_insert.1 hx).elim (fun e => e ▸ sp) fun hx => by
    obtain ⟨f, e, ne⟩ := mem x hx
    exact spent key x.1 x.2 (k.cls.row, k.s, y.2.2.1, f x.2) (tryAt_some.2 ⟨k, T₀, hk, hl, by rw [Attempts.get, e]; rfl, rfl, rfl⟩) ne
  rw [card_insert_of_notMem out, card, ← len] at this
  rw [musAt, hk]; exact this
theorem Tame.put (tame : Tame Sp l) (h : tryAt l key b i = some y) (ne : x ≠ .made) (spends : mu.isSome ↔ y.2.2.2.stage = .made) (sp : Sp b i) :
    Tame Sp (putAt l key b i x mu) := by
  obtain ⟨sg, keys, spent⟩ := tame_iff.1 tame
  obtain ⟨k, T₀, hk, hl, hT, -⟩ := tryAt_some.1 h
  have mem (k') (h' : k' ∈ putAt l key b i x mu) : k' ∈ l ∨ k' = putKey b i x mu k := by
    rw [putAt, List.modify_eq_set_getElem?, hk] at h'
    exact List.mem_or_eq_of_mem_set h'
  have hk' := List.mem_of_getElem? hk
  refine tame_iff.2 ⟨fun k' h' => (mem k' h').elim (sg k') ?_, fun k' h' => (mem k' h').elim (keys k') ?_, fun key' b' i' y' hy => ?_⟩
  · rintro rfl
    simp only [putKey, hT, Option.elim_some]
    exact ⟨(sg k hk').1, fun e => by rw [hl] at e; cases e⟩
  · rintro rfl
    obtain ⟨nd, len⟩ := keys k hk'
    obtain ⟨f, hf, e⟩ := Option.map_eq_some_iff.1 hT
    simp only [putKey, hT, Option.elim_some, Attempts.put]
    refine ⟨?_, ?_⟩
    · rw [List.map_map, List.map_congr_left (g := (·.1)) fun c _ => by simp only [Function.comp]; split_ifs with q; exacts [q.symm, rfl]]
      exact nd
    · rw [spentIn_put nd hf ne, List.length_append, len, add_comm, e]
      congr 1
      cases mu <;> simp_all
  · rw [Option.mem_def, tryAt_put h] at hy
    split_ifs at hy with q
    · exact fun _ => q.2.1 ▸ q.2.2 ▸ sp
    · exact spent key' b' i' y' hy
/-- The forms of a call on an attempt. -/
theorem act_cases {a} (e : spot u = some (b, i, m)) (h : (a, l₁) ∈ (box G g (.under key (.use u)) l).support) :
    a = none ∧ l₁ = l ∨ ∃ y v, tryAt l key b i = some y ∧ act g u y = some v ∧ a = some v.1 ∧ l₁ = putAt l key b i v.2.1 v.2.2 := by
  rw [box_act e, PMF.mem_support_pure_iff] at h
  split_ifs at h
  · exact .inl (Prod.mk.inj h)
  rcases q : (tryAt l key b i).bind (act g u) with _ | v <;> rw [q] at h
  · exact .inl (Prod.mk.inj h)
  · obtain ⟨y, hy, hv⟩ := Option.bind_eq_some_iff.1 q
    exact .inr ⟨y, v, hy, hv, Prod.mk.inj h⟩
/-- The three kinds of calls. -/
theorem call_kinds (c : IdealSigner.Call) : (∃ z, c = .ora z) ∨ (∃ key u b i m, c = .under key (.use u) ∧ spot u = some (b, i, m) ∧
    Quiet c ∧ ∀ S, Touch S c ↔ S b i) ∨ ¬ Quiet c := by
  rcases c with z | cls | ⟨key, _ | _ | _ | _ | u⟩
  · exact .inl ⟨z, rfl⟩
  any_goals exact .inr (.inr id)
  cases u
  · exact .inr (.inr id)
  all_goals exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, trivial, fun _ => Iff.rfl⟩)
theorem ora_same {z a} (h : (a, l₁) ∈ (box G g (.ora z) l).support) : l₁ = l ∧ ∀ l', (a, l') ∈ (box G g (.ora z) l').support := by
  simp only [box, IdealSigner.answer, fixed_map, PMF.mem_support_map_iff, Prod.mk.injEq] at h ⊢
  obtain ⟨v, hv, rfl, rfl⟩ := h
  exact ⟨rfl, fun _ => ⟨_, hv, rfl, trivial⟩⟩
end MoulinHelped.Adaptive.More
