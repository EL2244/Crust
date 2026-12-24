import Refine.OgiveGame.Proof.Holds
/-! # The public functions of the text on notes -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Function Common
open Common.Hop (eval)
open Single
variable (K : Keeper) (b id : Bytes)

@[simp] theorem bare_s_g : (bare K).s.g = K.s.g := rfl
@[simp] theorem bare_s_i : (bare K).s.i = K.s.i := rfl
@[simp] theorem bare_pools : (bare K).pools = K.pools.map bareP := rfl
@[simp] theorem bare_blocks : (bare K).blocks = K.blocks.map bareB := rfl
@[simp] theorem bare_free : (bare K).free = K.free.map bareA := rfl
@[simp] theorem bare_lists : (bare K).lists = K.lists.map bareL := rfl
@[simp] theorem bare_named : (bare K).named = K.named := rfl
theorem bare_at (n : ℕ) : (bare K).pools[n]! = bareP K.pools[n]! := by
  simp only [bare_pools, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases K.pools[n]? <;> rfl
theorem bare_pool : (bare K).pool id = K.pool id := by simp only [Keeper.pool, bare_pools, List.findIdx?_map]; rfl
theorem bare_load : (bare K).load = K.load := by simp [Keeper.load, Function.comp_def, bareB, bareL]
theorem bare_admits : (bare K).admits b = K.admits b := by
  simp only [Keeper.admits, bare_pool, bare_at, bare_load, bare_blocks, List.length_map]; rfl
theorem bare_pidIn : pidIn (bare K) id = pidIn K id := by
  simp only [pidIn, bare_pools, List.find?_map]
  rw [show ((fun x : Pool => decide (x.id = id)) ∘ bareP) = fun x => decide (x.id = id) from rfl]
  cases K.pools.find? _ <;> rfl
theorem bare_new (s : Signer) : bare (.new s) = .new { s with piece := fun _ => 0 } := rfl
theorem bare_keep (a : Pool) : (bare K).keep (bareP a) = (bare (K.keep a).1, (K.keep a).2) := by
  unfold Keeper.keep
  by_cases c : a.gid = K.s.g.gid ∧ a.i = K.s.i ∧ a.id ∉ K.named ∧ K.pools.length < 16 ∧ K.named.length < 2 ^ 16
  · rw [if_pos c, if_pos (by rw [bare_pools, List.length_map]; exact c)]; simp [bare]; rfl
  · rw [if_neg c, if_neg (by rw [bare_pools, List.length_map]; exact c)]
theorem reads_bare (l : Listing) : (bareL l).Reads id ↔ l.Reads id := by simp [Listing.Reads, bareL, bareA]
theorem bare_forget : (bare K).forget id = bare (K.forget id) := by
  simp only [Keeper.forget, bare, List.eraseP_map, List.filter_map, Function.comp_def, reads_bare]; rfl
theorem bare_close : (bare K).close id = bare (K.close id) := by simp only [Keeper.close, bare, List.eraseP_map]; rfl
theorem bare_dropBlocks : (bare K).dropBlocks = bare K.dropBlocks := rfl
theorem lessNamed_bare (free : List Attempt) (S named) : lessNamed (free.map bareA) S named = (lessNamed free S named).map bareA := by
  induction named generalizing free with
  | nil => rfl
  | cons x l ih => simp only [lessNamed, List.foldl_cons, List.eraseP_map] at ih ⊢; exact ih _
theorem find_bare (free : List Attempt) (S y) : (free.map bareA).find? (Names S y ·) = (free.find? (Names S y ·)).map bareA := List.find?_map ..
theorem bare_decline : (bare K).decline b = (bare (K.decline b).1, (K.decline b).2) := by
  unfold Keeper.decline
  cases readList b with
  | error w => rfl
  | ok x => simp only [bare_free, lessNamed_bare]; rfl
theorem takeOut_map {α β : Type} (k : α → β) (l : List α) (p : β → Prop) :
    takeOut (l.map k) p = (takeOut l (p <| k ·)).map (Prod.map k (List.map k)) := by
  simp only [takeOut, List.find?_map, List.eraseP_map, Option.map_map]; rfl
theorem bare_listOf : (bare K).listOf b = (K.listOf b).map bareL := by
  simp only [Keeper.listOf, bare_lists, takeOut_map, Option.map_map]; rfl

/-- A step on a block finds none, in the text and in the notes, or it runs on one block with the rest left. -/
theorem onBlock_bare : (∃ w, (∀ {α : Type} (step : Keeper → Block → ℕ → Step (Keeper × α)), K.onBlock b step = (K, .error w)) ∧
      ∀ {α : Type} (step : Keeper → Block → ℕ → Step (Keeper × α)), (bare K).onBlock b step = (bare K, .error w)) ∨
    ∃ y rest, let left := { K with blocks := rest }
      19 ≤ b.length ∧ K.blocks.Perm (y :: rest) ∧ rest.Sublist K.blocks ∧ y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1 ∧
      (∀ {α : Type} (step : Keeper → Block → ℕ → Step (Keeper × α)), K.onBlock b step = left.unlessRefused (K.pool y.pool >>= step left y)) ∧
      ∀ {α : Type} (step : Keeper → Block → ℕ → Step (Keeper × α)),
        (bare K).onBlock b step = (bare left).unlessRefused (K.pool y.pool >>= step (bare left) (bareB y)) := by
  by_cases l : b.length < 19
  · exact .inl ⟨_, fun _ => if_pos l, fun _ => if_pos l⟩
  have m := takeOut_map bareB K.blocks fun y => y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1
  cases e : takeOut K.blocks fun y => y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1 with
  | none =>
    rw [show (takeOut K.blocks fun y => (bareB y).pool = _ ∧ (bareB y).first = _) = none from e] at m
    exact .inl ⟨.refused, fun _ => by rw [Keeper.onBlock, if_neg l, e], fun _ => by rw [Keeper.onBlock, if_neg l, bare_blocks, m]; rfl⟩
  | some y =>
    obtain ⟨y, rest⟩ := y
    rw [show (takeOut K.blocks fun y => (bareB y).pool = _ ∧ (bareB y).first = _) = some (y, rest) from e] at m
    obtain ⟨-, er, -, p, perm⟩ := takeOut_some e
    refine .inr ⟨y, rest, by omega, perm, er ▸ List.eraseP_sublist, p.1, p.2, fun step => ?_, fun step => ?_⟩
    · rw [Keeper.onBlock, if_neg l, e, p.1]
      dsimp only
      rw [show Keeper.pool { K with blocks := rest } (readHead b).1 = K.pool (readHead b).1 from rfl]
      rcases K.pool _ >>= step _ y with _ | ⟨_, _⟩ <;> rfl
    · rw [Keeper.onBlock, if_neg l, bare_blocks, m, p.1, ← bare_pool]
      dsimp only [Option.map, Prod.map]
      rw [show Keeper.pool { bare K with blocks := rest.map bareB } (readHead b).1 = (bare K).pool (readHead b).1 from rfl,
        show ({ bare K with blocks := rest.map bareB } : Keeper) = bare { K with blocks := rest } from rfl]
      rcases (bare K).pool _ >>= step _ _ with _ | ⟨_, _⟩ <;> rfl
/-- The same for a step on a list. -/
theorem onList_bare : (∃ w, (∀ {α : Type} (step : Keeper → Listing → Step (Keeper × α)), K.onList b step = (K, .error w)) ∧
      ∀ {α : Type} (step : Keeper → Listing → Step (Keeper × α)), (bare K).onList b step = (bare K, .error w)) ∨
    ∃ l rest, let left := { K with lists := rest }
      16 ≤ b.length ∧ K.lists.Perm (l :: rest) ∧ rest.Sublist K.lists ∧ l.id = b.take 16 ∧ K.listOf b = some l ∧
      (∀ {α : Type} (step : Keeper → Listing → Step (Keeper × α)), K.onList b step = left.unlessRefused (step left l)) ∧
      ∀ {α : Type} (step : Keeper → Listing → Step (Keeper × α)),
        (bare K).onList b step = (bare left).unlessRefused (step (bare left) (bareL l)) := by
  by_cases n : b.length < 16
  · exact .inl ⟨_, fun _ => if_pos n, fun _ => if_pos n⟩
  have m := takeOut_map bareL K.lists (·.id = b.take 16)
  cases e : takeOut K.lists (·.id = b.take 16) with
  | none =>
    rw [show (takeOut K.lists fun y => (bareL y).id = _) = none from e] at m
    exact .inl ⟨.refused, fun _ => by rw [Keeper.onList, if_neg n, e], fun _ => by rw [Keeper.onList, if_neg n, bare_lists, m]; rfl⟩
  | some y =>
    obtain ⟨y, rest⟩ := y
    rw [show (takeOut K.lists fun y => (bareL y).id = _) = some (y, rest) from e] at m
    obtain ⟨-, er, -, p, perm⟩ := takeOut_some e
    refine .inr ⟨y, rest, by omega, perm, er ▸ List.eraseP_sublist, p, by rw [Keeper.listOf, e]; rfl, fun step => ?_, fun step => ?_⟩
    · rw [Keeper.onList, if_neg n, e]
      dsimp only
      rcases step _ y with _ | ⟨_, _⟩ <;> rfl
    · rw [Keeper.onList, if_neg n, bare_lists, m]
      dsimp only [Option.map, Prod.map]
      rw [show ({ bare K with lists := rest.map bareL } : Keeper) = bare { K with lists := rest } from rfl]
      rcases step _ _ with _ | ⟨_, _⟩ <;> rfl
@[simp] theorem unless_ok {α : Type} (K' : Keeper) (y : α) : K.unlessRefused (.ok (K', y)) = (K', .ok y) := rfl
@[simp] theorem unless_error {α : Type} (w) : K.unlessRefused (.error w : Step (Keeper × α)) = (K, .error w) := rfl
end Refine.Ogive.Play
