import Refine.MoulinHelped.Join.StartOpenEnc
open Rust
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup} (k : Kit G) (ch : Pick)

def encKey (s : Wires G) (sf : Safe G) (i : Party G) : Bytes := if i ∈ G.corrupt then committeeKey s i else sf.pk (k.host i)

theorem encFold_list (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).1 = xs.mapIdx fun c i =>
      (i, (k.K.enc (encKey k s sf i) ((sf.u.read (sf.pos + 32 * c) 32).getD · 0)).1, sf.kems.length + c) := by
  induction xs generalizing sf rg f with
  | nil => rfl
  | cons i xs ih =>
    simp only [encFold, List.mapIdx_cons]
    split_ifs with hC <;>
    · rw [ih]
      simp only [encKey, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_singleton, List.cons.injEq]
      refine ⟨by simp [hC], ?_⟩
      congr 1; funext c i'
      simp only [Prod.mk.injEq, true_and]
      refine ⟨?_, by omega⟩
      rw [show sf.pos + 32 + 32 * c = sf.pos + 32 * (c + 1) by omega]

theorem encFold_kems (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).2.1.kems = sf.kems ++ xs.mapIdx fun c i =>
      List.ofFn (k.K.enc (encKey k s sf i) ((sf.u.read (sf.pos + 32 * c) 32).getD · 0)).2 := by
  induction xs generalizing sf rg f with
  | nil => simp [encFold]
  | cons i xs ih =>
    simp only [encFold, List.mapIdx_cons]
    split_ifs with hC <;>
    · rw [ih]
      simp only [encKey, Nat.mul_zero, Nat.add_zero, List.append_assoc, List.singleton_append]
      congr 1
      refine congrArg₂ List.cons (by simp [hC]) ?_
      congr 1; funext c i'
      rw [show sf.pos + 32 + 32 * c = sf.pos + 32 * (c + 1) by omega]

theorem setupFold (K : Kem) (kf : Party G → Bytes) (u : MoulinHelped.Stream) (xs : List (Party G)) (A : List (Party G × Bytes × Coins)) (p : ℕ) :
    xs.foldl (fun (accept : List (Party G × Bytes × Coins) × ℕ) i =>
      (accept.1 ++ [(i, (K.enc (kf i) (fix 32 (u.read accept.2 32))).1, (K.enc (kf i) (fix 32 (u.read accept.2 32))).2)], accept.2 + 32)) (A, p) =
      (A ++ xs.mapIdx (fun c i => (i, (K.enc (kf i) (fix 32 (u.read (p + 32 * c) 32))).1, (K.enc (kf i) (fix 32 (u.read (p + 32 * c) 32))).2)),
        p + 32 * xs.length) := by
  induction xs generalizing A p with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mapIdx_cons, Nat.mul_zero, Nat.add_zero, List.append_assoc, List.singleton_append, List.length_cons,
      Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    congr 2; congr 1; funext c i'
    rw [show p + 32 + 32 * c = p + 32 * (c + 1) by omega]

def firstIdx {α : Type} [DecidableEq α] : List α → α → Option ℕ
  | [], _ => none
  | i :: xs, j => if i = j then some 0 else (firstIdx xs j).map (· + 1)

theorem lookup_mapIdx {α β : Type} [DecidableEq α] (xs : List α) (F : ℕ → α → β) (j : α) :
    (xs.mapIdx fun c i => (i, F c i)).lookup j = (firstIdx xs j).map (fun c => F c j) := by
  induction xs generalizing F with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mapIdx_cons, List.lookup, firstIdx]
    by_cases h : i = j
    · subst h; simp
    · have : (j == i) = false := by simp [Ne.symm h]
      simp only [this, if_neg h, ih, Option.map_map]
      rfl

theorem find_mapIdx {α β : Type} [DecidableEq α] (xs : List α) (F : ℕ → α → β) (j : α) :
    ((xs.mapIdx fun c i => (i, F c i)).find? (·.1 = j)).map (·.2) = (firstIdx xs j).map (fun c => F c j) := by
  induction xs generalizing F with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mapIdx_cons, List.find?_cons, firstIdx]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, decide_false, if_false]
      rw [ih (fun c => F (c + 1)), Option.map_map]
      rfl

theorem firstIdx_get {α : Type} [DecidableEq α] (xs : List α) (j : α) (c : ℕ) (h : firstIdx xs j = some c) :
    xs[c]? = some j := by
  induction xs generalizing c with
  | nil => simp [firstIdx] at h
  | cons i xs ih =>
    simp only [firstIdx] at h
    split_ifs at h with hi
    · cases h; simp [hi]
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using ih c' hc'

theorem sent_agree (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) (kf : Party G → Bytes)
    (hk : ∀ i ∈ xs, kf i = encKey k s sf i) (i : Party G) :
    let E := (encFold k ch s xs (sf, rg, f)).1
    let L := xs.mapIdx (fun c i => (i, (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).1,
      (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).2))
    let sw := (E.lookup i).getD ([], 0)
    let sl := ((L.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
    sw.1 = sl.1 ∧ ((encFold k ch s xs (sf, rg, f)).2.1.kems.getD sw.2 [] = List.ofFn sl.2 ∨ sw = ([], 0) ∧ sl = ([], 0)) := by
  intro E L sw sl
  have hE : E.lookup i = (firstIdx xs i).map fun c =>
      ((k.K.enc (encKey k s sf i) ((sf.u.read (sf.pos + 32 * c) 32).getD · 0)).1, sf.kems.length + c) := by
    simp only [E, encFold_list]; exact lookup_mapIdx xs _ i
  have hL : (L.find? (·.1 = i)).map (·.2) = (firstIdx xs i).map fun c =>
      ((k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).1, (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).2) := by
    simp only [L]; exact find_mapIdx xs _ i
  have hL' : (L.find? (·.1 = i)).map (fun x => (x.2.1, x.2.2)) = (L.find? (·.1 = i)).map (·.2) := by
    cases L.find? (·.1 = i) <;> rfl
  cases hc : firstIdx xs i with
  | none =>
    have hsw : sw = ([], 0) := by simp only [sw, hE, hc, Option.map_none, Option.getD_none]
    have hsl : sl = ([], 0) := by simp only [sl, hL', hL, hc, Option.map_none, Option.getD_none]
    exact ⟨by rw [hsw, hsl], Or.inr ⟨hsw, hsl⟩⟩
  | some c =>
    have hx := firstIdx_get xs i c hc
    have hlt : c < xs.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; exact absurd hx (by simp)
    have hki : kf i = encKey k s sf i := hk i (List.mem_of_getElem? hx)
    simp only [sw, sl, hE, hL', hL, hc, Option.map_some, Option.getD_some, hki]
    refine ⟨by first | trivial | rfl, Or.inl ?_⟩
    rw [encFold_kems, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_mapIdx, hx]
    rfl
theorem firstIdx_mem {α : Type} [DecidableEq α] (xs : List α) (j : α) (h : j ∈ xs) : ∃ c, firstIdx xs j = some c := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    simp only [firstIdx]
    by_cases hi : i = j
    · exact ⟨0, by simp [hi]⟩
    · obtain ⟨c, hc⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm hi))
      exact ⟨c + 1, by simp [hi, hc]⟩

theorem sent_agree_in (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) (kf : Party G → Bytes)
    (hk : ∀ i ∈ xs, kf i = encKey k s sf i) (i : Party G) (hi : i ∈ xs) :
    let E := (encFold k ch s xs (sf, rg, f)).1
    let L := xs.mapIdx (fun c i => (i, (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).1,
      (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).2))
    let sw := (E.lookup i).getD ([], 0)
    let sl := ((L.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
    (encFold k ch s xs (sf, rg, f)).2.1.kems.getD sw.2 [] = List.ofFn sl.2 := by
  intro E L sw sl
  have hE : E.lookup i = (firstIdx xs i).map fun c =>
      ((k.K.enc (encKey k s sf i) ((sf.u.read (sf.pos + 32 * c) 32).getD · 0)).1, sf.kems.length + c) := by
    simp only [E, encFold_list]; exact lookup_mapIdx xs _ i
  have hL : (L.find? (·.1 = i)).map (·.2) = (firstIdx xs i).map fun c =>
      ((k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).1, (k.K.enc (kf i) (fix 32 (sf.u.read (sf.pos + 32 * c) 32))).2) := by
    simp only [L]; exact find_mapIdx xs _ i
  have hL' : (L.find? (·.1 = i)).map (fun x => (x.2.1, x.2.2)) = (L.find? (·.1 = i)).map (·.2) := by
    cases L.find? (·.1 = i) <;> rfl
  obtain ⟨c, hc⟩ := firstIdx_mem xs i hi
  have hx := firstIdx_get xs i c hc
  have hlt : c < xs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; exact absurd hx (by simp)
  have hki : kf i = encKey k s sf i := hk i (List.mem_of_getElem? hx)
  simp only [sw, sl, hE, hL', hL, hc, Option.map_some, Option.getD_some, hki]
  rw [encFold_kems, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_mapIdx, hx]
  rfl
end Refine.Helped
