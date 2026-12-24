import Refine.Yedoma.Proof.Layout.RepliesShape
/-! # The replies are read once they stand -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std
variable {y : Replies} {n : Net} {done : ℕ}

theorem opt_mapM_returns {α β : Type} {f : α → Option β} {L : List α} (h : ∀ x ∈ L, ∃ b, f x = some b) : ∃ m, L.mapM f = some m := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x L ih =>
    obtain ⟨b, e⟩ := h x (by simp)
    obtain ⟨m, r⟩ := ih fun z m => h z (by simp [m])
    exact ⟨b :: m, by simp [List.mapM_cons, e, r]⟩
theorem number_returns (hy : y.Stand n done) {top : List Usize} {c r k : ℕ} (hl : top.length ≤ 32) (h : ∀ u ∈ top, n.Replied c r u)
    (hr : r ≤ done) (hk : k < c) : ∃ v, Pieces.number y top k = some v := by
  unfold Pieces.number
  rw [if_pos hl]
  obtain ⟨m, e⟩ := opt_mapM_returns (L := top) (f := fun p =>
      (y.bits p).bind fun l => if k / 64 < l.length then some (SeedEngine.bit l k).toNat else none) fun u hu => by
    obtain ⟨x, ex, h1, h2, h3, h4, h5⟩ := h u hu
    obtain ⟨l, el, hf⟩ := (hy u x ex h4 (h5.trans hr) (h2 ▸ h3)).1 h1
    exact ⟨_, by rw [Option.mem_def.1 el, Option.bind_some, if_pos (by rw [hf.1, h2]; omega)]⟩
  exact ⟨_, by rw [e]; rfl⟩
theorem forall₂_of {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : b.length = a.length)
    (h' : ∀ (i : ℕ) x z, a[i]? = some x → b[i]? = some z → R x z) : List.Forall₂ R a b :=
  List.forall₂_of_length_eq_of_get h.symm fun i h1 h2 => h' i _ _ (by simp [h1]) (by simp [h2])

variable {L : Layout} {U carried}
theorem places_return (h : L.Stands n U carried) (hy : y.Stand n done) {l} (hl : l ∈ L.slots) (hr : L.rounds[0]! ≤ done) :
    ∃ x, l.2.places y = some x := by
  obtain ⟨counts, hs, -⟩ := h.slots.2
  have hf := (h.formed.1.2.2 l hl).1
  have hn := (hs l hl).nonces
  rw [places_eq]
  refine opt_foldlM_returns (fun x m a => ?_) _
  have hi := List.snd_lt_of_mem_zipIdx m
  obtain ⟨out, e⟩ := kept_returns (y := y) (top := l.2.top) (pool := x.2) (count := placesOf l.2.lots x.1) hf.pools.1
    (by rw [← hf.pools.2.1]; simpa using hi) fun k hk =>
      number_returns hy (by rw [(hn.2.1 (Nat.pos_of_ne_zero fun e => by simp [Deal.Lines.count, e] at hk)).2]; omega) hn.2.2 hr hk
  exact ⟨_, by rw [placesStep, e]; rfl⟩
theorem picked_return (h : L.Stands n U carried) (hy : y.Stand n done) {l} (hl : l ∈ L.slots) (hr : L.rounds[2]! ≤ done) :
    ∃ x, l.2.picked L.profile L.order y = some x := by
  obtain ⟨counts, hs, -⟩ := h.slots.2
  have hf := (h.formed.1.2.2 l hl).1
  have hn := (hs l hl).digits
  rw [picked_eq]
  refine opt_foldlM_returns (fun r m a => ?_) _
  obtain ⟨out, e⟩ := kept_returns (y := y) (top := l.2.digitTop) (pool := r) (count := 2 * (needs L.profile L.order l.2.lots r).length)
    hf.digits.1 (by rw [hf.digits.2]; exact List.mem_range.1 m) fun k hk => number_returns hy (by rw [hn.2.1]; omega) hn.2.2 hr hk
  exact ⟨_, by simp only [pickedStep, e]; rfl⟩

theorem Proof.repliesReturn : RepliesReturn := by
  intro L n U carried y done h hy
  refine ⟨fun l hl => ⟨fun hr => ?_, fun hr => ?_⟩, fun hr => ?_⟩
  · obtain ⟨x, e⟩ := places_return h hy hl hr
    have hx := places_rows (h.formed.1.2.2 l hl).1 e
    obtain ⟨counts, hs, -⟩ := h.slots.2
    refine ⟨x, e, forall₂_of (by simpa using congrArg List.length hx.1) fun i z row ez er => ⟨?_, hx.2 row (List.mem_of_getElem? er)⟩⟩
    have hz := ((hs l hl).lots.2 z (List.mem_of_getElem? ez)).1
    rw [← hx.length er]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, ez, Option.map_some, Option.getD_some, roomOf]
    split at hz
    · simp [*]
    · obtain ⟨u, eu, -⟩ := hz
      simp [Option.mem_def.1 eu, *]
  · obtain ⟨x, e⟩ := picked_return h hy hl hr
    have hx := picked_pairs (h.formed.1.2.2 l hl).1 e
    refine ⟨x, e, forall₂_of hx.1 fun i z rows ez er => ?_⟩
    have hr := hx.2 i rows er
    have : l.2.lots[i]! = z := by simp [ez]
    rw [this] at hr
    refine ⟨by simpa using congrArg List.length hr.1, fun row m => ⟨?_, hr.2 row m⟩⟩
    have : row.length ∈ rows.map List.length := List.mem_map_of_mem m
    simpa [hr.1] using this
  · obtain ⟨all, e⟩ := opt_mapM_returns (L := L.slots) (f := slotRead L y) fun l hl => by
      obtain ⟨a, ea⟩ := places_return h hy hl (h.rounds.2.2.2.1.trans hr)
      obtain ⟨b, eb⟩ := picked_return h hy hl (h.rounds.2.2.2.2.1.trans hr)
      exact ⟨_, by rw [slotRead, ea, eb]; rfl⟩
    exact ⟨wholeOf L.order all, by rw [whole_eq, e]; rfl, by simp [wholeOf], by simp [wholeOf], by simp [wholeOf]⟩

end Refine.Yedoma
