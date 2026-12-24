import Rime.Estimates.Repair.Witness.Live.MoveRun
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (honest vk0 mem_honest goes_one)
variable [M : Caps] {y : Toy} (T : Signer y.G)
def signers0 (y : Toy) : List (Group y.G × Held y.G) := (honest y).map fun i => (group0 y, held0 y i)
def homes0 (y : Toy) : List (Home y.G) := (signers0 y).map fun x => .inl x.2.i
def gifts0 (q : Party y.G) (l : List (Party y.G)) : List (Gift y.G) := l.map fun j => (.inl j, 0, j, q, ())
def gives (q : Party y.G) (l : List (Party y.G)) : KPlay T := l.map fun j => ⟨.give ((honest y).idxOf j) q (), some (parcelOf j q)⟩
def helps (q : Party y.G) (J : List (Party y.G)) : List (Party y.G × Parcel y.G) := J.map fun j => (j, parcelOf j q)
def movePlay (q q₂ : Party y.G) (J : List (Party y.G)) : KPlay T :=
  ⟨.publish 0 (rec0 y) q, some ()⟩ :: gives T q (J.filter fun j => decide (Honest j)) ++
  [⟨.take 0 (rec0 y) q (helps q J), (some (cert0 y q).1, (offer q (helps q J)).map fun z => okv z.2, [])⟩,
   ⟨.reload 0 (rec0 y) q (cert0 y q).1, (true, [])⟩, ⟨.publish 0 (rec0 y) q₂, some ()⟩,
   ⟨.give (honest y).length q₂ (), some (parcelOf q q₂)⟩]
def moveState (q q₂ : Party y.G) (J : List (Party y.G)) : State T :=
  mst T (signers0 y ++ [(group0 y, held0 y q)]) (homes0 y ++ [.inr 0]) [(0, 0, q), (0, 0, q₂)] [(0, q₂, ()), (0, q, ())]
    (gifts0 q (J.filter fun j => decide (Honest j)) ++ [(.inr 0, 0, q, q₂, ())]) 1
variable {T} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
theorem keyState_eq : keyState T = mst T (signers0 y) (homes0 y) [] [] [] 0 := rfl
omit M in
theorem common_ne (hn : y.t + 1 ≤ y.n) {j q : Party y.G} (h : j ≠ q) : common j q ≠ [] := by
  have hc : y.G.t - 1 ≤ #(((univ : Finset (Party y.G)).erase j).erase q) := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm h, mem_univ q⟩), card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    change y.t - 1 ≤ y.n - 1 - 1; omega
  obtain ⟨D, sub, e⟩ := exists_subset_card_eq hc
  have hD : (⟨D, e⟩ : PieceSet y.G) ∈ common j q := by
    simp only [common, held, List.mem_filter, mem_parts, true_and, decide_eq_true_eq]
    exact ⟨fun m => by have := sub m; simp at this, fun m => by have := sub m; simp at this⟩
  exact List.ne_nil_of_mem hD
omit M in
theorem zip_rep {α β : Type} (l : List α) (b : β) : l.zip (List.replicate l.length b) = l.map fun a => (a, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]
omit M in
theorem offer_helps (q : Party y.G) (J : List (Party y.G)) :
    offer q (helps q J) = J.flatMap fun j => (common j q).map fun C => (C, (0 : Key)) := by
  unfold offer helps
  rw [List.filter_eq_self.2 fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; simp [parcelOf]]
  simp only [List.flatMap_map, parcelOf, hide_const (common_le _ q), xor_self', zip_rep]
theorem goes_gives (hy : y.Fit) (hn : y.t + 1 ≤ y.n) (q : Party y.G) (hq : Honest q) (l₁ l₂ : List (Party y.G))
    (nd : (l₁ ++ l₂).Nodup) (hh : ∀ j ∈ l₂, Honest j ∧ j ≠ q) (hg : (l₁ ++ l₂).length ≤ M.messages) (hb : (l₁ ++ l₂).length ≤ M.perKey)
    (pr sh) (hsh : (0, q, ()) ∈ sh) (tk) :
    Goes (toyTable T sess fips) answer (mst T (signers0 y) (homes0 y) pr sh (gifts0 q l₁) tk) (gives T q l₂)
      (mst T (signers0 y) (homes0 y) pr sh (gifts0 q (l₁ ++ l₂)) tk) := by
  induction l₂ generalizing l₁ with
  | nil => simp only [List.append_nil]; exact .nil _
  | cons j l ih =>
    have := ih (l₁ ++ [j]) (by simpa using nd) (fun x hx => hh x (by simp [hx])) (by simpa using hg) (by simpa using hb)
    rw [List.append_assoc, List.singleton_append] at this
    refine goes_one ?_ this
    have hj := hh j (by simp)
    have hji : j ∉ l₁ := fun m => by
      have := List.nodup_append.1 nd; exact this.2.2 j m j (by simp) rfl
    have hx : ((Sum.inl j : Home y.G), (0 : Dig), j, q, ()) ∉ gifts0 q l₁ := fun m => by
      obtain ⟨a, ha, e⟩ := List.mem_map.1 m; simp only [Prod.mk.injEq, Sum.inl.injEq] at e; exact hji (e.1 ▸ ha)
    have hlen : l₁.length < M.messages ∧ l₁.length < M.perKey := by simp at hg hb; omega
    have hadd : addGift (gifts0 q l₁) ((Sum.inl j : Home y.G), (0 : Dig), j, q, ()) = some (gifts0 q (l₁ ++ [j])) := by
      unfold addGift within
      rw [if_neg hx, if_pos ⟨by simpa [gifts0] using hlen.1, by
        rw [List.countP_eq_length.2 fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; simp]
        simpa [gifts0] using hlen.2⟩]; simp [gifts0]
    have e₁ : (signers0 y)[(honest y).idxOf j]? = some (group0 y, held0 y j) := by
      simp only [signers0, List.getElem?_map, List.getElem?_idxOf (mem_honest.2 hj.1), Option.map_some]
    have e₂ : (homes0 y)[(honest y).idxOf j]? = some (.inl j) := by
      simp only [homes0, signers0, List.map_map, List.getElem?_map, List.getElem?_idxOf (mem_honest.2 hj.1), Option.map_some]; rfl
    exact ev_give hy _ q hq (held0 y j) (.inl j) e₁ e₂ hsh hadd rfl (common_ne hn hj.2)
theorem goes_move (hy : y.Fit) (hn : y.t + 1 ≤ y.n) (hr : ∀ i, Honest i → Ready T sess i) (hM : Roomy M y.t)
    (q q₂ : Party y.G) (hq : Honest q) (hq₂ : Honest q₂) (ne : q₂ ≠ q) (J : List (Party y.G)) (nd : J.Nodup) (hJ : J.length = y.t)
    (hqJ : q ∉ J) :
    Goes (toyTable T sess fips) answer (keyState T) (movePlay T q q₂ J) (moveState T q q₂ J) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM
  have hJh : (J.filter fun j => decide (Honest j)).length ≤ y.t := (List.length_filter_le _ _).trans hJ.le
  rw [keyState_eq, movePlay, moveState]
  refine goes_one (ev_publish 0 q (by omega) hq (pr := []) (pr' := [(0, 0, q)])
    (by simp [addPair, within]; omega) _ _ _ _ _) ?_
  refine (goes_gives hy hn q hq [] (J.filter fun j => decide (Honest j)) (by simpa using nd.filter _)
    (fun j hj => ⟨by simpa using (List.mem_filter.1 hj).2, fun e => hqJ (e ▸ (List.mem_filter.1 hj).1)⟩)
    (by simp only [List.nil_append]; omega) (by simp only [List.nil_append]; omega) _ _ (by simp) 0).append ?_
  simp only [List.nil_append]
  have hoff := offer_helps q J
  have hz : ∀ x ∈ offer q (helps q J), x.2 = 0 := fun x hx => by
    rw [hoff] at hx; obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx; obtain ⟨C, -, rfl⟩ := List.mem_map.1 hx; rfl
  have hp : passed (offer q (helps q J)) ((offer q (helps q J)).map fun z => okv z.2) = offer q (helps q J) := by
    rw [passed_map, List.filter_eq_self.2 fun x hx => by rw [hz x hx]; exact okv_zero]
  have hf : found q (offer q (helps q J)) = some ((held q).map fun _ => 0) := found_zeros q _ hz fun C hC => by
    obtain ⟨j, hj, hc⟩ := covered hy q J nd hJ C hC
    exact ⟨(C, 0), by rw [hoff]; exact List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨C, hc, rfl⟩⟩, rfl⟩
  have et := ev_take (T := T) (sess := sess) (fips := fips) hy 0 q (helps q J) (by omega) hq
    (by simp [helps, hJ]; exact hy.le) (b := signers0 y) (h := homes0 y) (sh := [(0, q, ())])
    (gf := gifts0 q (J.filter fun j => decide (Honest j))) (tk := 0) (by omega) (pr := [(0, 0, q)]) (pr' := [(0, 0, q)])
    (by simp [addPair, within])
  rw [hp, hf] at et
  simp only [val_rebox hy _ _ q (hr q hq), Option.isSome_some, if_true, Nat.zero_add] at et
  refine goes_one et ?_
  refine goes_one (ev_reload hy 0 q (by omega) hq (hr q hq)) ?_
  refine goes_one (ev_publish 0 q₂ (by omega) hq₂ (pr := [(0, 0, q)]) (pr' := [(0, 0, q), (0, 0, q₂)])
    (by simp [addPair, within, ne]; omega) _ _ _ _ _) ?_
  have hl : (signers0 y).length = (honest y).length := List.length_map _
  have e₁ : (signers0 y ++ [(group0 y, held0 y q)])[(honest y).length]? = some (group0 y, held0 y q) := by
    rw [List.getElem?_append_right (by omega), ← hl, Nat.sub_self]; rfl
  have e₂ : (homes0 y ++ [.inr 0])[(honest y).length]? = some (.inr 0) := by
    rw [List.getElem?_append_right (by simp [homes0, hl]), show (honest y).length - (homes0 y).length = 0 by simp [homes0, hl]]; rfl
  have hadd : addGift (gifts0 q (J.filter fun j => decide (Honest j))) ((Sum.inr 0 : Home y.G), (0 : Dig), (held0 y q).i, q₂, ()) =
      some (gifts0 q (J.filter fun j => decide (Honest j)) ++ [(.inr 0, 0, q, q₂, ())]) := by
    unfold addGift within
    rw [if_neg (by simp [gifts0]), if_pos ⟨by simp [gifts0]; omega, by
      rw [List.countP_eq_zero.2 fun z hz => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; simp [Ne.symm ne]]
      have := hy.one; omega⟩]; rfl
  exact goes_one (ev_give hy _ q₂ hq₂ (held0 y q) (.inr 0) e₁ e₂ (by simp) hadd rfl (common_ne hn (Ne.symm ne))) (.nil _)
end Rime.Estimates.Repair.Live
