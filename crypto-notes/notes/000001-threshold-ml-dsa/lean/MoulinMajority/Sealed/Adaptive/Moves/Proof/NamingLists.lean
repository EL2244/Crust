import MoulinMajority.Sealed.Adaptive.Moves.Proof.NamingBase
/-! # Names: the lists of the two hosts

The shelf keeps names with their values, and the host of Hide keeps numbers alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {M : ℕ}

structure Pub.Sound (u : Pub G) : Prop where
  (rids : u.rids.Nodup) (sown : u.sown.Nodup) (apart : ∀ x ∈ u.sown, ∀ y ∈ u.sown, (x.i, x.s, x.th) = (y.i, y.s, y.th) → x = y)
/-- The shelf w holds the values of the names f that the public state u numbers. -/
structure Like (f : Names G M) (u : Pub G) (w : Shelf G) : Prop where
  (released : w.released = u.released) (listed : w.listed = u.listed) (fallen : w.fallen = u.fallen) (sound : u.Sound)
  keys : ∀ z ∈ w.keys, (z.1, z.2.1) ∈ u.shown ∧ Within u.listed z.1 z.2.1 ∧ ∃ k : Fin M, u.rids[k.1]? = some z.1 ∧ z.2.2 = f (.inl (k, z.2.1))
  shown : ∀ y ∈ u.shown, ∃ n, (y.1, y.2, n) ∈ w.keys
  seeds : ∀ z ∈ w.sown, ∃ k : Fin M, u.sown[k.1]? = some z.1 ∧ z.2 = fun c => f (.inr (k, z.1.i, c))
  held : ∀ x ∈ u.sown, ∃ y, (x, y) ∈ w.sown
variable {f : Names G M} {u : Pub G} {w : Shelf G} (h : Like f u w)
include h
theorem Like.lookup (x : Sown G) : w.sown.lookup x = (num M u.sown x).map fun k c => f (.inr (k, x.i, c)) := by
  cases e : w.sown.lookup x with
  | some y => obtain ⟨k, a, b⟩ := h.seeds _ (lookup_mem e); rw [num_of_get h.sound.sown a]; exact congrArg _ b
  | none =>
    cases e' : num M u.sown x with
    | none => rfl
    | some k => obtain ⟨y, m⟩ := h.held x (List.mem_of_getElem? (num_get e')); exact absurd m (lookup_none e y)
theorem Like.free (x : Sown G) : w.Free x ↔ u.Free x :=
  ⟨fun a z m => let ⟨_, m'⟩ := h.held z m; a _ m', fun a z m => let ⟨_, m', _⟩ := h.seeds z m; a _ (List.mem_of_getElem? m')⟩
theorem Like.list (rid : Dig) (S : Finset (Party G)) :
    Like f { u with rids := enter M u.rids rid, listed := listing u.listed u.fallen rid S } { w with listed := listing u.listed u.fallen rid S } :=
  ⟨h.released, rfl, h.fallen, ⟨enter_nodup h.sound.rids _, h.sound.sown, h.sound.apart⟩,
    fun z m => let ⟨a, b, k, c, d⟩ := h.keys z m; ⟨a, b.listing, k, enter_get c, d⟩, h.shown, h.seeds, h.held⟩
theorem Like.show {rid p} {k : Fin M} (s : Within u.listed rid p) (e : num M u.rids rid = some k) :
    Like f { u with shown := (rid, p) :: u.shown } { w with keys := w.keys ++ [(rid, p, f (.inl (k, p)))] } := by
  refine ⟨h.released, h.listed, h.fallen, ⟨h.sound.rids, h.sound.sown, h.sound.apart⟩, fun z m => ?_, fun y m => ?_, h.seeds, h.held⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨a, b⟩ := h.keys z m; exact ⟨.tail _ a, b⟩
    · cases List.mem_singleton.1 m; exact ⟨.head _, s, k, num_get e, rfl⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, List.mem_append_right _ (.head _)⟩
    · obtain ⟨n, a⟩ := h.shown y m; exact ⟨n, List.mem_append_left _ a⟩
theorem Like.sow {x} {k : Fin M} (s : u.Free x) (e : num M (enter M u.sown x) x = some k) :
    Like f { u with sown := enter M u.sown x } { w with sown := w.sown ++ [(x, fun c => f (.inr (k, x.i, c)))] } := by
  refine ⟨h.released, h.listed, h.fallen, ⟨h.sound.rids, enter_nodup h.sound.sown _, fun a m b m' t => ?_⟩, h.keys, h.shown, fun z m => ?_, fun y m => ?_⟩
  · rcases mem_enter m with v | v <;> rcases mem_enter m' with v' | v'
    exacts [h.sound.apart a v b v' t, (s a v (v' ▸ t)).trans v'.symm, v.trans (s b v' (v ▸ t.symm)).symm, v.trans v'.symm]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨k, a, b⟩ := h.seeds z m; exact ⟨k, enter_get a, b⟩
    · cases List.mem_singleton.1 m; exact ⟨k, num_get e, rfl⟩
  · rcases mem_enter m with m | rfl
    · obtain ⟨n, a⟩ := h.held y m; exact ⟨n, List.mem_append_left _ a⟩
    · exact ⟨_, List.mem_append_right _ (.head _)⟩
theorem Like.release (y) : Like f { u with released := y :: u.released } { w with released := y :: w.released } :=
  ⟨congrArg _ h.released, h.listed, h.fallen, ⟨h.sound.rids, h.sound.sown, h.sound.apart⟩, h.keys, h.shown, h.seeds, h.held⟩
theorem Like.fall (j) : Like f { u with fallen := u.fallen ++ [j] } { w with fallen := u.fallen ++ [j] } :=
  ⟨h.released, h.listed, rfl, ⟨h.sound.rids, h.sound.sown, h.sound.apart⟩, h.keys, h.shown, h.seeds, h.held⟩
/-- The shelf holds the run keys that were shown. -/
theorem Like.runKey (rid p) : (w.keys.find? fun z => (z.1, z.2.1) = (rid, p)).elim 0 (·.2.2) =
    if (rid, p) ∈ u.shown then (num M u.rids rid).elim 0 fun k => f (.inl (k, p)) else 0 := by
  cases e : w.keys.find? fun z => (z.1, z.2.1) = (rid, p) with
  | none =>
    rw [if_neg fun m => ?_]; · rfl
    obtain ⟨n, a⟩ := h.shown _ m
    exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e _ a)
  | some z =>
    obtain ⟨a, -, k, b, c⟩ := h.keys _ (List.mem_of_find?_eq_some e)
    have v := List.find?_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true v)
    rw [if_pos a, num_of_get h.sound.rids b]; exact c
omit h
theorem sound_nil : ({} : Pub G).Sound := ⟨.nil, .nil, fun _ m => by cases m⟩
theorem like_nil (f : Names G M) : Like f {} {} :=
  ⟨rfl, rfl, rfl, sound_nil, fun _ m => (by cases m), fun _ m => (by cases m), fun _ m => (by cases m), fun _ m => by cases m⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Naming
