import Rime.Proof.Shake.Plan
import Rime.Proof.Shake.Relabel
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Encoding
variable {G : Setting} {T : Signer G} {C : Whole.Coding T} {τ : Equiv.Perm G.W.identity.VK} {p q : Description G} {y : Bytes}
theorem code_params (p : Description G) : C.code (.h (.description p)) = padded "rime/keygen/description" ++ (le64 (paramsBytes C.w p).length ++ paramsBytes C.w p) := by
  show frame _ _ = _
  rw [frame_eq]; simp
theorem padded_params : (padded "rime/keygen/description").length = 64 := by decide
theorem code_describe (p : Description G) : C.code (.h (.description p)) = describe C p.name ((parties G).map fun j => C.w.vk (p.keys j)) := rfl
theorem chunks {m : ℕ} : ∀ {keys : List Bytes}, (∀ k ∈ keys, k.length = m) →
    (List.range keys.length).map (fun j => (keys.flatten.drop (m * j)).take m) = keys
  | [], _ => rfl
  | k :: keys, h => by
    have l := h k List.mem_cons_self
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, Nat.mul_zero, List.drop_zero,
      List.take_left' l]
    refine congrArg _ (Eq.trans (List.map_congr_left fun j _ => ?_) (chunks fun x hx => h x (List.mem_cons_of_mem _ hx)))
    rw [comp, Nat.succ_eq_add_one, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' l]
section
variable {name name' : Bytes} {keys keys' : List Bytes}
theorem describe_eq : ∃ a : Bytes, a.length = 76 ∧ a.take 64 = padded "rime/keygen/description" ∧
    describe C name keys = a ++ .ofNat 256 name.length :: (C.w.attemptBytes ++ (name ++ keys.flatten)) :=
  ⟨padded "rime/keygen/description" ++ (le64 (5 + C.w.attemptBytes.length + name.length + keys.flatten.length) ++ [1, C.w.suite, .ofNat 256 G.t, .ofNat 256 G.n]),
    by simp only [List.length_append, padded_params, le64_length]; rfl, List.take_left' padded_params, by
      rw [describe, frame_eq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, List.length_append]
      congr 3; omega⟩
theorem parse (hn : name.length < 256) (hl : keys.length = G.n) (hk : ∀ k ∈ keys, k.length = 2592) :
    nameIn C.w.attemptBytes.length (describe C name keys) = name ∧ keysIn C.w.attemptBytes.length G.n (describe C name keys) = keys := by
  obtain ⟨a, l, -, e⟩ := describe_eq (C := C) (name := name) (keys := keys)
  have v : ((describe C name keys).getD 76 0).val = name.length := by
    rw [e, List.getD_append_right _ _ _ _ l.le, l]; simpa using hn
  have d : (describe C name keys).drop (77 + C.w.attemptBytes.length) = name ++ keys.flatten := by
    rw [e, ← List.drop_drop, show 77 = 76 + 1 from rfl, ← List.drop_drop, List.drop_left' l]; exact List.drop_left
  refine ⟨by rw [nameIn, v, d, List.take_left], Eq.trans ?_ (chunks hk)⟩
  rw [keysIn, v, hl]
  refine List.map_congr_left fun j _ => ?_
  rw [Nat.add_assoc, ← List.drop_drop, d, ← List.drop_drop, List.drop_left]
theorem onKeys_describe (f : Bytes → Bytes) (hn : name.length < 256) (hl : keys.length = G.n) (hk : ∀ k ∈ keys, k.length = 2592) :
    onKeys C f (describe C name keys) = describe C name (keys.map f) := by
  obtain ⟨a, b⟩ := parse (C := C) hn hl hk
  simp only [onKeys]; rw [a, b, if_pos ⟨rfl, hk⟩]
end
theorem onKeys_off (f : Bytes → Bytes) (h : ¬ Described C y) : onKeys C f y = y :=
  if_neg fun c => h ⟨_, _, (List.length_take_le ..).trans_lt (Fin.is_lt _), by simp [keysIn], c.2, c.1⟩
theorem described_code (f : C.w.Fits) (hp : p.name.length < 256) : Described C (C.code (.h (.description p))) :=
  ⟨p.name, _, hp, by simp [parties], by simp [f.vkLen], (code_describe p).symm⟩
theorem described_iff (f : C.w.Fits) (onto : ∀ k : Bytes, k.length = 2592 → ∃ x, C.w.vk x = k) :
    Described C y ↔ ∃ p : Description G, p.name.length < 256 ∧ C.code (.h (.description p)) = y := by
  refine ⟨fun ⟨name, keys, hn, hl, hk, e⟩ => ?_, fun ⟨p, hp, e⟩ => e ▸ described_code f hp⟩
  choose x hx using fun j : Party G => onto (keys[j.val]'(j.2.trans_eq hl.symm)) (hk _ (List.getElem_mem _))
  refine ⟨⟨name, x⟩, hn, (code_describe _).trans (Eq.trans (congrArg _ ?_) e)⟩
  exact List.ext_getElem (by simp [parties, hl]) fun j _ _ => by simp [parties, hx]
theorem spread_length (f : C.w.Fits) {k : Bytes} (h : k.length = 2592) : (extend C.w.vk (C.w.vk ∘ τ) id k).length = 2592 := by
  by_cases c : ∃ x, C.w.vk x = k
  · obtain ⟨x, rfl⟩ := c; rw [f.vk.extend_apply]; exact f.vkLen _
  · rwa [extend_apply' _ _ _ c]
theorem spread_inj (f : C.w.Fits) : Injective (extend C.w.vk (C.w.vk ∘ τ) id) := fun a b e => by
  by_cases c : ∃ x, C.w.vk x = a <;> by_cases d : ∃ x, C.w.vk x = b
  · obtain ⟨x, rfl⟩ := c; obtain ⟨x', rfl⟩ := d
    rw [f.vk.extend_apply, f.vk.extend_apply] at e
    rw [τ.injective (f.vk e)]
  · obtain ⟨x, rfl⟩ := c
    rw [f.vk.extend_apply, extend_apply' _ _ _ d] at e
    exact (d ⟨_, e⟩).elim
  · obtain ⟨x, rfl⟩ := d
    rw [f.vk.extend_apply, extend_apply' _ _ _ c] at e
    exact (c ⟨_, e.symm⟩).elim
  · rwa [extend_apply' _ _ _ c, extend_apply' _ _ _ d] at e
theorem moveString_code (f : C.w.Fits) (hp : p.name.length < 256) :
    moveString C τ (C.code (.h (.description p))) = C.code (.h (.description (turn τ p))) := by
  rw [code_describe, code_describe, moveString, onKeys_describe _ hp (by simp [parties]) (by simp [f.vkLen]), List.map_map]
  exact congrArg _ (List.map_congr_left fun j _ => f.vk.extend_apply ..)
theorem moveString_off (h : ¬ Described C y) : moveString C τ y = y := onKeys_off _ h
theorem described_move (f : C.w.Fits) : Described C (moveString C τ y) ↔ Described C y := by
  by_cases h : Described C y
  · refine iff_of_true ?_ h
    obtain ⟨name, keys, hn, hl, hk, rfl⟩ := h
    rw [moveString, onKeys_describe _ hn hl hk]
    exact ⟨name, _, hn, by simpa using hl, List.forall_mem_map.2 fun k u => spread_length f (hk k u), rfl⟩
  · rw [moveString_off h]
theorem moveString_length (f : C.w.Fits) : (moveString C τ y).length = y.length := by
  by_cases h : Described C y
  · obtain ⟨name, keys, hn, hl, hk, rfl⟩ := h
    have : (keys.map (extend C.w.vk (C.w.vk ∘ τ) id)).flatten.length = keys.flatten.length := by
      rw [List.length_flatten, List.length_flatten, List.map_map]
      exact congrArg _ (List.map_congr_left fun k u => (spread_length f (hk k u)).trans (hk k u).symm)
    rw [moveString, onKeys_describe _ hn hl hk, describe, describe, frame_eq, frame_eq]
    simp only [List.flatMap_cons, List.length_append, le64_length, this]
  · rw [moveString_off h]
theorem moveString_one (f : C.w.Fits) : moveString C 1 y = y := by
  by_cases h : Described C y
  · obtain ⟨name, keys, hn, hl, hk, rfl⟩ := h
    rw [moveString, onKeys_describe _ hn hl hk, show extend C.w.vk (C.w.vk ∘ (1 : Equiv.Perm G.W.identity.VK)) id = id from
      (carryCode_eq f.vk []).symm, List.map_id]
  · exact moveString_off h
theorem turn_inj : Injective (turn (G := G) τ) := fun p q e => by
  cases p; cases q; simp only [turn, Description.mk.injEq] at e ⊢
  exact ⟨e.1, funext fun j => τ.injective (congrFun e.2 j)⟩
theorem moveString_inj (f : C.w.Fits) : Injective (moveString C τ) := fun y y' e => by
  by_cases h : Described C y
  · have h' : Described C y' := (described_move f).1 (e ▸ (described_move f).2 h)
    obtain ⟨name, keys, hn, hl, hk, rfl⟩ := h; obtain ⟨name', keys', hn', hl', hk', rfl⟩ := h'
    rw [moveString, onKeys_describe _ hn hl hk, onKeys_describe _ hn' hl' hk'] at e
    have a := parse (C := C) hn (by simpa using hl) (List.forall_mem_map.2 fun k u => spread_length (τ := τ) f (hk k u))
    have b := parse (C := C) hn' (by simpa using hl') (List.forall_mem_map.2 fun k u => spread_length (τ := τ) f (hk' k u))
    rw [e] at a
    rw [a.1.symm.trans b.1, (List.map_injective_iff.2 (spread_inj f)) (a.2.symm.trans b.2)]
  · have h' : ¬ Described C y' := fun c => h ((described_move f).1 (e ▸ (described_move f).2 c))
    rwa [moveString_off h, moveString_off h'] at e
theorem described_take (h : Described C y) : y.take 64 = padded "rime/keygen/description" := by
  obtain ⟨name, keys, -, -, -, rfl⟩ := h
  obtain ⟨a, l, t, e⟩ := describe_eq (C := C) (name := name) (keys := keys)
  rw [e, List.take_append_of_le_length (by omega), t]
theorem described_long (_ : C.w.Fits) (n : 0 < G.n) (h : Described C y) : 2592 ≤ y.length := by
  obtain ⟨name, keys, -, hl, hk, rfl⟩ := h
  obtain ⟨a, -, -, e⟩ := describe_eq (C := C) (name := name) (keys := keys)
  obtain ⟨k, keys, rfl⟩ := List.exists_cons_of_length_pos (hl ▸ n)
  have := hk k List.mem_cons_self
  rw [e]; simp only [List.length_append, List.length_cons, List.flatten_cons]; omega
theorem not_described_head {k : ℕ} (hk : k < 71) (k1 : k ≠ 1) (l : List Bytes) : ¬ Described C (frame (head k) l) := by
  rintro ⟨name, keys, -, -, -, e⟩
  exact k1 (same_head (i := 1) (by omega) hk e).symm
section
variable {ρ : Row} {W : World ρ.n} {w : Wire (setting ρ W)}
theorem not_described_h (pre : MaskedForm w.pre) (x : Point (setting ρ W)) (a : ∀ p, x ≠ .description p) (b : ∀ z, x ≠ .other z) :
    ¬ Described (code w) ((code w).code (.h x)) := by
  obtain ⟨h, l, e⟩ := framedMasked pre x b
  have : (code w).code (.h x) = frame (head (no (role w.pre) x)) l := e
  rw [this]
  refine not_described_head (by omega) ?_ l
  have lo := role_ge w.pre
  cases x <;> first | exact absurd rfl (a _) | (simp only [no]; omega)
theorem not_described_s (pre : MaskedForm w.pre) (x : Masked.Point ρ W) : ¬ Described (code w) ((code w).code (.s x)) := by
  obtain ⟨h, l, e⟩ := sessionMasked pre x
  have : (code w).code (.s x) = frame (head (noMasked (sess w.pre) x)) l := e
  rw [this]
  exact not_described_head (by omega) (by omega) l
end
end Rime.Shake
