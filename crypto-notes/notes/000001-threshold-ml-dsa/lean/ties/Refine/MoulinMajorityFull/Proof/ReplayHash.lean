import Refine.MoulinMajorityFull.Proof.CoordinatorLateRest
import Refine.MoulinMajorityFull.Proof.PortBytes
import Refine.MoulinMajorityFull.Proof.ReplayBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
variable {α β ι : Type} {X : Tables} {log : List Point} {z : Point}

def Asks (X : Tables) (p : Prg α) (z : Point) : Prop := z ∈ asked X p.run (taped [])
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Computes.left {p : Prg α} {f : α → Prg β} {a} (h : Computes X p a) (u : Asks X p z) : Asks X (p >>= f) z := by
  rw [Asks, h.asked_bind]; exact List.mem_append_right _ u
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Computes.right {p : Prg α} {f : α → Prg β} {a} (h : Computes X p a) (u : Asks X (f a) z) : Asks X (p >>= f) z := by
  rw [Asks, h.asked_bind]; exact List.mem_append_left _ u
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Computes.asks_map {p : Prg α} {f : α → β} {a} (h : Computes X p a) (u : Asks X p z) : Asks X (f <$> p) z := by
  rw [← bind_pure_comp]; exact h.left u
theorem asks_fn (f : Fun) : Asks X (query (.fn f)) (.inr f) := List.mem_singleton_self _
theorem asks_ora (y) : Asks X (query (.ora y)) (.inl y) := List.mem_singleton_self _
theorem asks_mapM {f : ι → Prg α} {v : ι → α} : ∀ L : List ι, (∀ i ∈ L, Computes X (f i) (v i)) → ∀ i ∈ L, Asks X (f i) z → Asks X (L.mapM f) z
  | j :: L, h, i, hi, u => by
    rw [List.mapM_cons]
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (h _ (by simp)).left u
    · have h' := fun j hj => h j (List.mem_cons_of_mem _ hj)
      exact (h _ (by simp)).right ((computes_mapM L h').left (asks_mapM L h' i hi u))
theorem asks_each : ∀ (n : ℕ) (f : Fin n → Prg α) (v : Fin n → α), (∀ i, Computes X (f i) (v i)) → ∀ i, Asks X (f i) z → Asks X (each n f) z
  | n + 1, f, v, h, i, u => by
    rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
    · exact (h 0).left u
    · exact (h 0).right ((computes_each n _ _ fun i => h i.succ).left (asks_each n _ _ (fun i => h i.succ) j u))

def laneIn (y : Bytes) (l : ℕ) : Bytes := (List.range (y.length / 544)).flatMap fun r => (y.drop (136 * (4 * r + l))).take 136
def lanesOf (o : Fin 4 → Out) : Bytes := (List.range 32).flatMap fun j => ((List.ofFn (o (.ofNat 4 j))).drop (8 * (j / 4))).take 8
def longParts (X : Tables) (y : Bytes) : List Bytes := [lanesOf fun l => X.ora (.h (laneIn y l)), y.drop (544 * (y.length / 544))]
theorem longHash_eq (y : Bytes) : longHash y = each 4 (fun l => query (.ora (.h (laneIn y l)))) >>= fun o =>
    hashAt "message" [lanesOf o, y.drop (544 * (y.length / 544))] := rfl
theorem computes_lanes (y : Bytes) : Computes X (each 4 fun l => query (.ora (.h (laneIn y l)))) fun l => X.ora (.h (laneIn y l)) :=
  computes_each 4 _ _ fun _ => computes_ora _
theorem computes_long (y : Bytes) : Computes X (longHash y) (X.hashed "message" (longParts X y)) := by
  rw [longHash_eq]; exact (computes_lanes y).bind (computes_hash _ _)
theorem asks_lane (y : Bytes) (l : Fin 4) : Asks X (longHash y) (.inl (.h (laneIn y l))) := by
  rw [longHash_eq]; exact (computes_lanes y).left (asks_each 4 _ _ (fun _ => computes_ora _) l (asks_ora _))
theorem asks_long (y : Bytes) : Asks X (longHash y) (.inr (.hash (encode (label "message" :: longParts X y)))) := by
  rw [longHash_eq]; exact (computes_lanes y).right ((computes_fn _).asks_map (asks_fn _))
theorem flatMap_inj {f g : ι → Bytes} : ∀ L : List ι, (∀ i ∈ L, (f i).length = (g i).length) → L.flatMap f = L.flatMap g → ∀ i ∈ L, f i = g i
  | [], _, _ => nofun
  | j :: L, h, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    have := List.append_inj e (h j (by simp))
    exact List.forall_mem_cons.2 ⟨this.1, flatMap_inj L (fun i hi => h i (by simp [hi])) this.2⟩
theorem lanes_inj {o o' : Fin 4 → Out} (h : lanesOf o = lanesOf o') (l : Fin 4) : take 64 (o l) = take 64 (o' l) := by
  have := flatMap_inj _ (fun j _ => by simp only [List.length_take, List.length_drop, List.length_ofFn]) h
  refine List.ext_getElem? fun k => ?_
  simp only [take, List.getElem?_take]
  split_ifs with k64
  · have e := congrArg (·[k % 8]?) (this (4 * (k / 8) + l) (List.mem_range.2 (by omega)))
    have a : Fin.ofNat 4 (4 * (k / 8) + l) = l := Fin.ext (by simp [Fin.ofNat])
    have b : (4 * (k / 8) + l.val) / 4 = k / 8 := by omega
    have c : 8 * (k / 8) + k % 8 = k := by omega
    simpa only [a, b, List.getElem?_take, List.getElem?_drop, c, Nat.mod_lt k (show 0 < 8 by decide), if_true] using e
  · rfl
theorem laneIn_length (y : Bytes) (l : Fin 4) : (laneIn y l).length = 136 * (y.length / 544) := by
  rw [laneIn, List.length_flatMap, List.map_congr_left (g := fun _ => 136) fun r hr => ?_]
  · simp [mul_comm]
  · have := List.mem_range.1 hr
    simp only [List.length_take, List.length_drop]; omega
theorem lanes_tail {y y' : Bytes} (h : ∀ l : Fin 4, laneIn y l = laneIn y' l)
    (u : y.drop (544 * (y.length / 544)) = y'.drop (544 * (y'.length / 544))) : y = y' := by
  have r : y.length / 544 = y'.length / 544 := by have := congrArg List.length (h 0); rw [laneIn_length, laneIn_length] at this; omega
  rw [← r] at u
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 544 * (y.length / 544)
  · have := h ⟨k % 544 / 136, by omega⟩
    rw [laneIn, laneIn, ← r] at this
    have := flatMap_inj _ (fun q hq => by have := List.mem_range.1 hq; simp only [List.length_take, List.length_drop]; omega) this
      (k / 544) (List.mem_range.2 (by omega))
    have e := congrArg (·[k % 136]?) this
    simp only [List.getElem?_take, List.getElem?_drop, Nat.mod_lt k (show 0 < 136 by decide), if_true] at e
    rwa [show 136 * (4 * (k / 544) + k % 544 / 136) + k % 136 = k by omega] at e
  · have e := congrArg (·[k - 544 * (y.length / 544)]?) u
    simp only [List.getElem?_drop] at e
    rwa [show 544 * (y.length / 544) + (k - 544 * (y.length / 544)) = k by omega] at e
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Hashed.mono {l y d} (h : Hashed X log y d) (s : log <:+ l) : Hashed X l y d := ⟨h.1, List.Subset.trans h.2 s.subset⟩
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Hashed.inj {y y' d} (h : Hashed X log y d) (h' : Hashed X log y' d) : y = y' ∨ Clash X log := by
  have e : X.hashed "message" (longParts X y) = X.hashed "message" (longParts X y') :=
    ((computes_long y).unique h.1).trans (h'.1.unique (computes_long y'))
  by_cases a : encode (label "message" :: longParts X y) = encode (label "message" :: longParts X y')
  · have a := Byte.encode_inj _ _ (Exec.HubEq.encode_short (by
      simp only [longParts, List.forall_mem_cons, List.length_drop, lanesOf, List.length_flatMap]
      refine ⟨by decide, le_trans (List.sum_le_card_nsmul _ 8 ?_) (by rw [List.length_map, List.length_range]; decide), by omega, nofun⟩
      simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact List.length_take_le ..) (by simp [longParts])) a
    simp only [longParts, List.cons.injEq, true_and, and_true] at a
    by_cases b : ∀ l : Fin 4, laneIn y l = laneIn y' l
    · exact .inl (lanes_tail b a.2)
    · obtain ⟨l, b⟩ := not_forall.1 b
      exact .inr ⟨_, _, b, .inr (.inl ⟨h.2 (asks_lane y l), h'.2 (asks_lane y' l), lanes_inj a.1 l⟩)⟩
  · exact .inr ⟨_, _, a, .inl ⟨h.2 (asks_long y), h'.2 (asks_long y'), List.ofFn_injective e⟩⟩
theorem lead_long (y : Bytes) : Lead X log (compute (longHash y)) fun l d => Hashed X l y d :=
  lead_compute (computes_long y) ⟨computes_long y, List.subset_append_left ..⟩
end Refine.MoulinMajorityFull.Coordinator.Again
