import Refine.RimeEarned.Statement.KeysApart
import Refine.RimeEarned.Proof.Apart
/-! # The hash inputs of key generation, deals and the key check lie apart -/
noncomputable section
namespace Refine.RimeEarned.Keys
open Classical Rust Fips204 RimeCapped Answered Apart
open Rime (ascii xorBytes)
variable {φ : Fns}

theorem same : ∀ {a b : List Bytes}, a.map List.length = b.map List.length → ∀ {x y : Bytes}, a.flatten ++ x = b.flatten ++ y → a = b ∧ x = y
  | [], [], _, _, _, e => ⟨rfl, by simpa using e⟩
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h
  | u :: a, v :: b, h, x, y, e => by
    simp only [List.map_cons, List.cons.injEq, List.flatten_cons, List.append_assoc] at h e
    obtain ⟨rfl, e'⟩ := List.append_inj e h.1
    obtain ⟨rfl, rfl⟩ := same h.2 e'
    exact ⟨rfl, rfl⟩
theorem cut {p : List Bytes} {m n} (h : p.length = m + 1 + n) : p = p.take m ++ p[m]'(by omega) :: p.drop (m + 1) := by
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]
theorem parts {l p p'} (h : Fits l p) (h' : Fits l p') (e : p.flatten = p'.flatten) : p = p' := by
  obtain ⟨s, k, n, a, b⟩ := h
  obtain ⟨s', k', n', a', b'⟩ := h'
  obtain rfl : s = s' := Option.some.inj (k.symm.trans k')
  rw [cut n, cut n'] at e ⊢
  simp only [List.flatten_append, List.flatten_cons] at e
  obtain ⟨e₁, e⟩ := same (a.trans a'.symm) e
  have t : (p.drop (s.1.length + 1)).flatten.length = (p'.drop (s.1.length + 1)).flatten.length := by
    rw [List.length_flatten, List.length_flatten, b, b']
  obtain ⟨e₂, e₃⟩ := List.append_inj' e t
  have := (same (x := []) (y := []) (b.trans b'.symm) (by simpa using e₃)).1
  rw [e₁, e₂, this]
theorem padded : (heads.map pad).Nodup ∧ ∀ s ∈ heads, (pad s).length = 64 := by decide +kernel
theorem parted : Parted := by
  refine ⟨padded.1.of_map _, by decide +kernel, by decide +kernel, fun s m s' m' p p' k k' e => ?_, fun _ _ _ => parts, by decide +kernel, by decide +kernel, ?_⟩
  · obtain ⟨a, b⟩ := List.append_inj e ((padded.2 s m).trans (padded.2 s' m').symm)
    exact ⟨List.inj_on_of_nodup_map padded.1 m m' a, frames _ _ k k' b⟩
  · intro titles t m t' m' n n' e
    have key : ∀ t ∈ titles, ∀ t' ∈ titles, ascii t = ascii t' → t = t' := by decide +kernel
    obtain ⟨a, b⟩ := List.append_inj' e (by simp)
    exact ⟨key t m t' m' a, b⟩
theorem hk {tag p n} (h : "rime/keygen/" ++ tag ∈ heads := by decide +kernel) : IsHK φ (φ.HK tag p n) tag p n := ⟨rfl, h⟩
theorem hr {P tag p n} (h : "rime/earned-65/" ++ tag ∈ heads ∧ "rime/earned-87/" ++ tag ∈ heads := by decide +kernel) : IsHR φ P (φ.HR P tag p n) tag p n :=
  ⟨rfl, by unfold form; split_ifs; exacts [h.1, h.2]⟩
theorem he {tag p n} (h : tag ∈ tags := by decide +kernel) : IsH φ (φ.H tag p n) tag p n := ⟨rfl, h⟩
theorem hw {tag p n} (h : Fits tag p) : IsHW φ (φ.HW tag p n) tag p n := ⟨_, ⟨rfl, h⟩, rfl⟩
theorem fits {l} (s) (h : shapes.lookup l = some s) {p : List Bytes} (k : p.length = s.1.length + 1 + s.2.length ∧
    (p.take s.1.length).map List.length = s.1 ∧ (p.drop (s.1.length + 1)).map List.length = s.2) : Fits l p := ⟨s, h, k⟩
@[simp] theorem sized (l p n) : (φ.HW l p n).length = n := by simp [Fns.HW, first]
theorem sampled : Sampled := fun _ _ _ _ _ => ⟨_, he, rfl⟩
theorem fixed : FixedSet.Apart := by
  refine fun φ => ⟨fun _ => hk, fun _ => ⟨_, hk, fun vk h => ?_, fun _ _ _ => rfl⟩, fun _ _ _ => ⟨_, hk, hk⟩, fun _ _ _ => hk, fun _ _ _ _ => ⟨_, _, hk, hk, rfl⟩, fun _ _ _ _ _ => hk, fun _ _ => ⟨hk, _, hk, hr⟩,
    fun _ _ _ _ => hr, fun _ _ => ⟨_, hr, rfl⟩, fun _ _ _ _ _ => ⟨_, hr, rfl⟩, fun _ _ _ _ _ => ⟨_, hr, rfl⟩,
    fun t => ⟨fun _ _ => hr, fun _ _ => hr, fun _ _ => ⟨_, hk, hk⟩, fun _ _ => hr, fun l t' h => ?_⟩, fun seed d fresh p h => ?_,
    fun u => ⟨fun _ _ _ => hk, fun _ _ _ => hr, rfl, rfl, he, fun p h => ?_, fun m b h => ?_, fun r x p h => ?_⟩, fun _ => hr⟩
  · iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    refine ⟨_, _, _, rfl, fun _ => hk, hk, rfl, fun e => ?_⟩
    simp only [if_pos e, List.take_append_drop]; exact hr
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    exact ⟨hk, rfl, List.prefix_append _ _⟩
  · obtain ⟨sig, e, h⟩ := bind_ok h
    cases h; exact ⟨rfl, sig, e, rfl⟩
  · iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨_, List.prefix_append _ _⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨rfl, (List.prefix_append _ _).trans (List.prefix_append _ _)⟩
open Pieces in
@[simp] theorem did_size (d : Pieces.Description) : (d.did φ).length = 64 := sized ..
open Pieces in
theorem entered {u u' : Pieces.Run} {b m} (h : u.entry φ b = .ok (u', m)) : u' = { u with mine := b } := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
open Pieces in
theorem pieces : Pieces.Apart := by
  refine fun φ => ⟨fun _ _ _ _ a b => ⟨_, ⟨rfl, fits ([32, 64], []) (by decide +kernel) (by simp [a, b])⟩, rfl⟩, fun _ _ _ => hw (fits ([8], []) (by decide +kernel) (by simp)),
    fun _ _ _ _ b => ⟨_, ⟨rfl, fits ([32, 64], []) (by decide +kernel) (by simp [groupKey, b])⟩, rfl⟩, fun ρ gid salt i seeds s h => ?_, fun _ _ => he, fun _ _ _ _ _ => ⟨_, _, he, he, rfl⟩,
    fun _ h => ⟨hw (fits ([64], []) (by decide +kernel) (by simp [h])), hw (fits ([64], []) (by decide +kernel) (by simp [h]))⟩,
    fun d => ⟨hw (fits ([], []) (by decide +kernel) (by simp)), fun _ _ _ _ h => hw (fits ([64, 64, 1, 2], []) (by decide +kernel) (by simp [h])),
      fun _ _ h => ⟨_, hw (fits ([], []) (by decide +kernel) (by simp)), hw (fits ([64, 64], [64]) (by decide +kernel) (by simp [h]))⟩, fun x g h => ?_⟩,
    fun t => ⟨fun k => hw (fits ([64, 64], []) (by decide +kernel) (by simp [k])), fun _ _ k r h => (h.2 r).1 ▸ hw (fits ([64, 64, 2], []) (by decide +kernel) (by simp [k])), fun b e t' k h => ?_⟩,
    fun seed d fresh u m k h => ?_, fun u k v => ⟨fun _ _ => ⟨_, ⟨rfl, fits ([64], []) (by decide +kernel) (by simp [k])⟩, by simp [Pieces.Run.draw, Fns.HW, Fns.flow]⟩,
      fun _ _ _ => ⟨_, hw (fits ([], [8]) (by decide +kernel) (by simp)), rfl⟩,
      fun j => ⟨_, rfl, fun a b => hw (fits ([64, 64, 2, 2], [32]) (by decide +kernel) (by split_ifs <;> simp [a, b, v]))⟩,
      ⟨_, fun _ => hw (fits ([64, 64, 8], []) (by decide +kernel) (by simp [v])), rfl⟩, fun u' b v h => ?_⟩⟩
  · iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨he, fun _ => he⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact hw (fits ([], []) (by decide +kernel) (by simp))
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨_, hw (fits ([64, 1], []) (by decide +kernel) (by simp [k])), rfl⟩
  · iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    obtain rfl := entered h
    exact ⟨hw (fits ([], [64, 32]) (by decide +kernel) (by simp [k])), rfl, fun _ => rfl, _, hw (fits ([64, 2], [32]) (by decide +kernel) (by simp [Pieces.Run.draw])), rfl⟩
  · obtain ⟨x, e, h⟩ := bind_ok h
    obtain ⟨A, e', h⟩ := bind_ok h
    cases h
    exact ⟨hw (fits ([64, 64, 2], []) (by decide +kernel) (by simp [v])), x, A, _, must_ok e, e', fun _ => hw (fits ([], [64]) (by decide +kernel) (by simp [Pieces.Board.salt, Pieces.Board.toss])), rfl⟩
theorem summed {o : Option (List (ℕ → ℤ))} {w s} (e : List.sum <$> must w o = .ok s) : ∃ l, o = some l ∧ s = l.sum := by
  cases o <;> cases e; exact ⟨_, rfl, rfl⟩
open Groups in
theorem dealt : Groups.Apart := by
  refine fun φ => ⟨fun _ _ => ⟨fun _ => he, fun _ _ => he, fun _ _ _ => he⟩, fun _ _ _ => ⟨_, he, rfl⟩, fun _ _ _ _ => rfl, fun ρ key i => ⟨?_, rfl, fun _ => rfl⟩,
    fun seed d asks fresh u h => ?_, fun _ _ _ => rfl, fun seed d fresh u m h => ?_, fun _ _ _ => ⟨_, he, rfl⟩⟩
  · have n : (Groups.draw key 0 0 160).length = 160 := by simp [Groups.draw, first]
    unfold sidOf saltOf rhoOf part
    generalize Groups.draw key 0 0 160 = x at n
    rw [List.drop_zero, List.take_of_length_le (l := x.drop 128) (by simp [n]), show x.drop 128 = (x.drop 64).drop 64 by simp, List.append_assoc, List.take_append_drop,
      List.take_append_drop]
  · obtain ⟨d', o, h⟩ := bind_ok h
    obtain ⟨s, e, h⟩ := bind_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    obtain ⟨l, e', rfl⟩ := summed e
    exact ⟨d', l, o, rfl, e', rfl⟩
  · iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact ⟨_, he, rfl⟩
end Refine.RimeEarned.Keys
