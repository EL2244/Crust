import Refine.Frazil.Statement.Party
/-! # What a sealed signer does not read -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical
open Common (Bytes)

namespace Hedging
theorem foldlM_on {m} [Monad m] {α β} (f g : β → α → m β) (l : List α) (h : ∀ x ∈ l, ∀ b, f b x = g b x) (b) : l.foldlM f b = l.foldlM g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldlM_cons, h x (by simp)]
    congr 1; funext y; exact ih (fun z hz => h z (by simp [hz])) y
theorem mapM_on {α β} (f g : α → Option β) (l : List α) (h : ∀ x ∈ l, f x = g x) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, h x (by simp), ih fun z hz => h z (by simp [hz])]
theorem mapM_map {α β γ} (f : α → Option β) (g : β → γ) (l : List α) : (l.mapM fun x => (f x).map g) = (l.mapM f).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, List.mapM_cons, ih]; cases f x <;> cases l.mapM f <;> rfl

theorem fresh_unread (aes) (s : list.Signer) (made : items.Made) (f f' : Bytes) {z} (e : s.keys.«seal» = some z)
    (len : made.nonces.val.length = made.order.attempts.val) : committed aes s made f = committed aes s made f' := by
  have all (own) : ∀ x ∈ (seeded s.share own made).nonces.val, x.seed.isSome := by
    intro x hx
    simp only [seeded, alloc.vec.Vec.from_val, List.mem_mapIdx] at hx
    obtain ⟨i, _, rfl⟩ := hx; rfl
  have one (l : List items.Nonce) (hl : ∀ x ∈ l, x.seed.isSome) (layer g) :
      commitMessage s.share layer g f l = commitMessage s.share layer g f' l := by
    unfold commitMessage
    refine congrArg (Option.map _) (foldlM_on _ _ _ (fun x hx b => ?_) _)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hl x.1 (List.fst_mem_of_mem_zipIdx hx))
    simp only [hy, Option.elim_some]
  have two (M : items.Made) (hM : ∀ x ∈ M.nonces.val, x.seed.isSome) (hl : M.nonces.val.length = M.order.attempts.val) (layer σ) :
      Garbling.message ⟨s.share, layer, σ, M, f⟩ = Garbling.message ⟨s.share, layer, σ, M, f'⟩ := by
    unfold Garbling.message
    refine congrArg (Option.map _) (mapM_on _ _ _ fun a ha => ?_)
    have ha : a < M.nonces.val.length := by simpa [hl] using ha
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hM _ (List.getElem_mem ha))
    have t : Garbling.ownTables ⟨s.share, layer, σ, M, f⟩ a = Garbling.ownTables ⟨s.share, layer, σ, M, f'⟩ a := by
      unfold Garbling.ownTables
      simp only [List.getElem?_eq_getElem ha, Option.bind_some, hy, Option.elim_some]
      rfl
    unfold Garbling.sent
    rw [t]; rfl
  unfold committed
  simp only [ownOf, e, Option.map_some, Option.elim_some]
  rw [one _ (all _), two _ (all _) (by simpa [seeded] using len)]
  rfl

/-- The streams of a batch under another seal. -/
def under (x : Option seed_engine.sealed.Hedge) (σ : Source) : Source := { σ with keys := { σ.keys with «seal» := x } }
theorem under_reads (x σ) : (under x σ).pointK = σ.pointK ∧ (under x σ).ownK = σ.ownK ∧ (under x σ).pointSix = σ.pointSix ∧
    (under x σ).ownSix = σ.ownSix := ⟨rfl, rfl, rfl, rfl⟩
/-- The signers differ in what no message reads. -/
structure Alike (x : Option seed_engine.sealed.Hedge) (s s' : list.Signer) : Prop where
  share : s'.share = s.share
  working : working s' = working s
  layer : layerKeys s'.keys = layerKeys s.keys
  source : ∀ aes rid, ofBatch aes (seedKeys s') rid = under x (ofBatch aes (seedKeys s) rid)
abbrev moved (x : Option seed_engine.sealed.Hedge) (w : Waiting) : Waiting := { w with σ := under x w.σ }

variable {x} {s s' : list.Signer} (h : Alike x s s') (aes : Cipher) (m : Store)
include h
theorem pads (o : Opened) : o.pads s' = o.pads s := by funext u i; simp only [Opened.pads, h.share, h.layer]
theorem weights (o : Opened) : o.weightK s' = o.weightK s ∧ o.weightP s' = o.weightP s :=
  ⟨by funext i; simp only [Opened.weightK, h.share], by simp only [Opened.weightP, h.share]⟩
theorem tag (o : Opened) : o.tag s' = o.tag s := by funext a b; simp only [Opened.tag, h.share, h.layer]
theorem «sealed» (o : Opened) : o.sealed s' = o.sealed s := by funext a t r c; simp only [Opened.sealed, h.share, h.working]
theorem pickAt : Opened.pickAt s' m = Opened.pickAt s m := by funext o i; simp only [Opened.pickAt, h.share, h.working]
theorem bodyTwo (o : Opened) : o.bodyTwo s' m = o.bodyTwo s m := by simp only [Opened.bodyTwo, h.share, pads h, «sealed» h]
omit h in
theorem must_some {α β : Type} (a : α) (f : α → Try β) : (must .Used (some a) >>= f) = f a := (rfl)
omit h in
theorem must_none {α β : Type} (f g : α → Try β) : (must .Used none >>= f) = (must .Used none >>= g) := (rfl)
theorem release (o : Opened) (told) : o.release aes s' m told = o.release aes s m told := by
  have wait : o.waiting aes s' m told = (o.waiting aes s m told).map (List.map (moved x)) := by
    simp only [Opened.waiting, ← mapM_map, Option.map_map, h.source]; rfl
  have three (o : Opened) (w) : o.bodyThree s' m (moved x w) = o.bodyThree s m w := by
    simp only [Opened.bodyThree, h.share, pads h, «sealed» h, (weights h _).1, under_reads]
  have keep (w l) : o.keepers s' (moved x w) (l.map (moved x)) = o.keepers s w l := by
    simp only [Opened.keepers, h.share, pads h, (weights h _).2, under_reads, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id]
  unfold Opened.release
  rw [wait]
  have turn (o : Opened) (l : List Waiting) : o.inTurn (Opened.bodyThree s' m) (l.map (moved x)) = o.inTurn (Opened.bodyThree s m) l := by
    simp only [Opened.inTurn, List.foldlM_map, three]
  rcases o.waiting aes s m told with _ | _ | ⟨w, l⟩
  · exact must_none ..
  · simp only [Option.map_some, List.map_nil, must_some]
  · have a := keep w (w :: l)
    have c := fun o => turn o (w :: l)
    simp only [List.map_cons] at a c
    simp only [Option.map_some, List.map_cons, must_some, a, c]
theorem step (o : Opened) (c r) : o.step aes s' m c r = o.step aes s m c r := by
  simp only [Opened.step, Opened.coinKeys, Opened.tagged, Opened.masks, h.share, pads h, (weights h _).1, (weights h _).2, tag h, pickAt h, bodyTwo h,
    release h]
theorem sign (m : Memory) (A b w) : m.sign aes s' A b w = m.sign aes s A b w := by
  have start (S μ coin rid l d w i) : starts aes s' S μ coin rid l d w i = starts aes s S μ coin rid l d w i := by
    simp only [starts, h.share, h.source, under_reads, pads h, (weights h _).1]
  simp only [Memory.sign, Memory.advance, Memory.rest, Memory.start, h.share, step h, start]
end Hedging

theorem hedged_holds : Hedged := by
  intro aes s z e
  refine ⟨fun made f f' fit => Hedging.fresh_unread aes s made f f' e fit.nonces.1, fun c => ?_⟩
  intro s'
  have e : s.keys.«seal» = some z := e
  have a : Hedging.Alike (seedKeys s).«seal» s' s := by
    refine ⟨rfl, rfl, ?_, fun aes rid => ?_⟩
    · funext kid; simp only [layerKeys, tape, markOf, s', e, Option.elim_some]; rfl
    · unfold seedKeys; dsimp only [s']; cases s.second <;> rfl
  refine ⟨fun made fresh => ?_, fun m A b w => (Hedging.sign a aes m A b w).symm⟩
  have own : ownOf s'.share s'.keys = ownOf s.share s.keys := by simp only [ownOf, s', e, Option.map_some]; rfl
  simp only [committed, own, ← a.layer, a.source]
  rfl

end Refine.Frazil.Holder
