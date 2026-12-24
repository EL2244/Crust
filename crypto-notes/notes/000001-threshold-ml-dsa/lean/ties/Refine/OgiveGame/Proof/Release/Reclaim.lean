import Refine.OgiveGame.Proof.Release.Tools
import Refine.OgiveGame.Proof.Frame
/-! # Reclaim -/
noncomputable section
namespace Refine.Ogive.Play.Release
open Classical Function Common
open Common.Hop
open _root_.Ogive (Hash Key)
open Single

/-- The outcome of a step on the named list. -/
def outcome {α : Type} (left : Keeper) : Step (Keeper × α) → Keeper × Step α | .ok (K', y) => (K', .ok y) | .error w => (left, .error w)
theorem both_split (α β : Type) (T : Keeper) (b : Bytes) :
    ((∀ step : Keeper → Listing → Step (Keeper × α), ∃ w, T.onList b step = (T, .error w)) ∧
      ∀ step : Keeper → Listing → Step (Keeper × β), ∃ w, (bare T).onList b step = (bare T, .error w)) ∨
    16 ≤ b.length ∧ ∃ l rest, takeOut T.lists (·.id = b.take 16) = some (l, rest) ∧
      (∀ step : Keeper → Listing → Step (Keeper × α),
        T.onList b step = outcome { T with lists := rest } (step { T with lists := rest } l)) ∧
      ∀ step : Keeper → Listing → Step (Keeper × β),
        (bare T).onList b step = outcome (bare { T with lists := rest }) (step (bare { T with lists := rest }) (bareL l)) := by
  by_cases s : b.length < 16
  · exact .inl ⟨fun _ => ⟨_, if_pos s⟩, fun _ => ⟨_, if_pos s⟩⟩
  have e' := takeOut_bare T.lists (b.take 16)
  cases e : takeOut T.lists (·.id = b.take 16) with
  | none =>
    rw [e] at e'
    exact .inl ⟨fun _ => ⟨.refused, by rw [Keeper.onList, if_neg s, e]⟩, fun _ => ⟨.refused, by rw [Keeper.onList, if_neg s]; erw [e']; rfl⟩⟩
  | some x =>
    rw [e] at e'
    refine .inr ⟨by omega, x.1, x.2, rfl, fun step => ?_, fun step => ?_⟩
    · rw [Keeper.onList, if_neg s, e]; dsimp only; split <;> simp only [outcome, *]
    · rw [Keeper.onList, if_neg s]; erw [e']; dsimp only [Option.map]
      split <;> (rename_i q; erw [q]; rfl)

/-- A step that passes only under c refuses without it. -/
theorem refuses {α : Type} {left : Keeper} {z : Step (Keeper × α)} (h : ∀ y, z ≠ .ok y) : ∃ w, outcome left z = (left, .error w) := by
  cases z with
  | ok y => exact absurd rfl (h y)
  | error w => exact ⟨w, rfl⟩

namespace Three
open Play.Three
/-- The end of a step: the model's state σ' is σ, or σ with another keeper at i. -/
theorem ends {Y : Play.Three.Setup} {K : Calls Y} {g a fit drawn s n σ i} (R : Rel K g a fit drawn s n σ) (r : Request) {z o T σ'}
    (ey : @Request.run (shake g) (K.φ g) (s.keepers i) r = (o, T)) (ez : z = ((o, bare T), σ'))
    (h : σ' = σ ∧ Holds R.world i T (σ.keepers i) ∨ ∃ k, σ' = { σ with keepers := update σ.keepers i k } ∧ Holds R.world i T k) :
    z.1.1 = (@Request.run (shake g) (K.φ g) (s.keepers i) r).1 ∧ Rel K g a fit drawn
      { s with keepers := update s.keepers i (@Request.run (shake g) (K.φ g) (s.keepers i) r).2
               log := (r.answered (@Request.run (shake g) (K.φ g) (s.keepers i) r)).map (i, ·) ++ s.log }
      { n with keepers := update n.keepers i z.1.2 } z.2 := by
  subst ez
  rcases h with ⟨rfl, h⟩ | ⟨k, rfl, h⟩
  · exact ⟨by rw [ey], R.still r (by rw [ey]) (by rwa [ey])⟩
  · exact ⟨by rw [ey], R.at r (by rw [ey]) (by rwa [ey])⟩
variable {Y : Play.Three.Setup} {i : Y.Party} {W : World Y} {T : Keeper} {k : Kept Y} {l : Listing} {rest : List Listing} {b : Bytes}
theorem reclaim_step (h : Holds W i T k) (t : Tidy T) {id} (e : takeOut T.lists (·.id = id) = some (l, rest)) (hb : 16 ≤ b.length) {v : Key}
    (hv : b.drop 16 = bits v) : let r := Ogive.Three.reclaim k (hashOf l.d1) v
    (r.1 = none ∧ ¬ (b.length = 48 ∧ l.last = .released ∧ b.drop 16 = l.stage.sealed) ∧ Holds W i { T with lists := rest } r.2) ∨
    (r.1 = some () ∧ (b.length = 48 ∧ l.last = .released ∧ b.drop 16 = l.stage.sealed) ∧
      Holds W i { T with lists := rest, free := T.free ++ l.attempts.drop (l.stage.called + 1) } r.2) := by
  obtain ⟨m, sub, ne, -⟩ := taken t e
  obtain ⟨d, L, P, e1, e2, e3, -, -, -, -, att, -, -, -, more⟩ := h.lists l m
  have gone := rest_holds h sub (d := d) (fun y my => e2 ▸ ne y my) none
  have len : b.length = 48 := by have := congrArg List.length hv; rw [List.length_drop, bits_length] at this; omega
  rw [e1, hashOf_bits]
  obtain ⟨pid, mu, places, pb, phase⟩ := L
  cases phase with
  | listed => exact .inl ⟨by simp only [Ogive.Three.reclaim, e3], by rw [more.1]; simp, by simp only [Ogive.Three.reclaim, e3]; exact gone⟩
  | scored => exact .inl ⟨by simp only [Ogive.Three.reclaim, e3], by rw [more.1]; simp, by simp only [Ogive.Three.reclaim, e3]; exact gone⟩
  | released sealed called =>
    obtain ⟨m1, m2, m3, -⟩ := more
    by_cases c : v = sealed
    · refine .inr ⟨by simp only [Ogive.Three.reclaim, e3, if_pos c], ⟨len, m1, by rw [hv, m2, c]⟩, ?_⟩
      simp only [Ogive.Three.reclaim, e3, if_pos c]
      rw [m3]
      exact release_holds gone (List.forall₂_drop _ att) (apart t m (by rw [Listing.ids, if_pos m1, m3]))
    · exact .inl ⟨by simp only [Ogive.Three.reclaim, e3, if_neg c], fun q => c (bits_inj (by rw [← hv, q.2.2, m2])),
        by simp only [Ogive.Three.reclaim, e3, if_neg c]; exact gone⟩
theorem same_reclaim (b : Bytes) : Play.Three.Same (.reclaim b) := by
  intro Y K g a x fit drawn s n σ i R hi z y
  have h := R.holds i hi
  have t := R.tidy i
  have ey {r} (p : (s.keepers i).reclaim b = r) : @Request.run (shake g) (K.φ g) (s.keepers i) (.reclaim b) = done r := congrArg done p
  have ez : z = eval g ((after a n.t i (bare (s.keepers i)) (.reclaim b)).serve (handler a x) σ) := by rw [← R.notes i]; rfl
  simp only [after] at ez
  rcases both_split Unit (Listing × Key) (s.keepers i) b with ⟨p, q⟩ | ⟨hb, l, rest, e, p, q⟩
  · obtain ⟨w, p⟩ : ∃ w, (s.keepers i).reclaim b = (_, .error w) := p _
    obtain ⟨w', q⟩ := q _
    exact ends R _ (ey p) (by rw [ez, q]; rfl) (.inl ⟨rfl, h⟩)
  have no (c : ¬ (b.length = 48 ∧ l.last = .released ∧ b.drop 16 = l.stage.sealed)) :
      ∃ w, (s.keepers i).reclaim b = ({ s.keepers i with lists := rest }, .error w) := by
    rw [Keeper.reclaim, p]
    exact refuses fun y k => c (by simp only [bind_ok, need_ok] at k; exact k.elim fun _ k => ⟨k.1, k.2.elim fun _ k => ⟨k.1, k.2.elim fun _ k => k.1⟩⟩)
  rw [q] at ez
  cases c : anyOf fun v : Key => b.drop 16 = bits v with
  | none =>
    obtain ⟨w, p⟩ := no fun k => (bits_of (b := b.drop 16) (n := 256) (by rw [List.length_drop]; omega)).elim (anyOf_none c)
    exact ends R _ (ey p) (by rw [ez, c]; rfl) (.inl ⟨rfl, less_holds h (taken t e).2.1⟩)
  | some v =>
    have r := ev_reply g (handler a x) (bare { s.keepers i with lists := rest }) (.reclaim i (hashOf l.d1) v) id
      (fun _ => let N := bare { s.keepers i with lists := rest }; ([], { N with free := N.free ++ (bareL l).attempts.drop (l.stage.called + 1) })) σ
      (move (.reclaim i (hashOf l.d1) v)) (ev_send ..)
    rw [show eval g (handler a x (.inr (.reclaim i (hashOf l.d1) v)) σ) = (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 }))
      (Ogive.Three.reclaim (σ.keepers i) (hashOf l.d1) v) from rfl] at r
    rw [c] at ez
    replace ez := ez.trans r
    simp only [bare_free, id] at ez
    rcases reclaim_step h t e hb (anyOf_some (p := fun v : Key => b.drop 16 = bits v) c) with ⟨u, k, hh⟩ | ⟨u, k, hh⟩
    · obtain ⟨w, p⟩ := no k
      rw [u] at ez
      exact ends R _ (ey p) ez (.inr ⟨_, rfl, hh⟩)
    · have p : (s.keepers i).reclaim b =
          ({ s.keepers i with lists := rest, free := (s.keepers i).free ++ l.attempts.drop (l.stage.called + 1) }, .ok ()) := by
        rw [Keeper.reclaim, p]; simp only [need, if_pos k.1, if_pos k.2.1, if_pos k.2.2]; rfl
      rw [u] at ez
      exact ends R _ (ey p) ez (.inr ⟨_, rfl, hh⟩)
end Three
end Refine.Ogive.Play.Release
