import Graupel.Adaptive.Keygen.Proof.Plays.OwnParts
import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # The layer that plays all parties but h: a reply to h keeps the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (View Reply Point)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Whole.Mirror (bind_same)
open Graupel.Release (Entry)
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}
  {ω : Party → D.Ω} {s : Run} {g g' : Config (scheme F T N)} {l l' : List Entry} {k : Desk D} {K K' : Party × Party → Key}
  {z : Solo} {y : Party → Point} {a pad : Moulin.F} {x : Reply} {O : Finset Party} {v' : View} {t : Answers}

/-- With the answers in the table, the step of h in the game with one party draws nothing. -/
theorem law_reply (sync : Sync h s z) (e : Takes (part t) (s.view h) (s.round h) x v') (last : s.round h ≠ 31) (u : Run) :
    lawWith (ro dist) ((ask T N F (.reply (valued u O x))).serve (alone T N h F c) (K, z, g', l')) t =
      let r := One.after T N h (fallen T N F g') z (valued u O x) (revalued u O (s.round h) v'); .pure ((r.1, K, r.2, g', l'), t) := by
  have r := e.range
  have round : z.round = s.round h := sync.round (by omega) (by omega)
  have view : z.view = s.view h := by unfold Solo.view Run.view; rw [round, sync.sent _ last]
  have e' := takes_valued e u O
  rw [← view, ← round] at e'
  obtain ⟨p, hp, -⟩ := e'.reads
  rw [serve_reply, One.step_some (round ▸ last) hp, lawWith_map, lawWith_map, One.law_of_takes e' hp, PMF.pure_map, PMF.pure_map, round]

/-- After the reply has moved the view of h, below round 31. -/
theorem sent_alike (fit : Fit T N h) (o : Tied T N h D F (ω, s, g, l) k (K, z, g', l')) (cover : Cover h s y a)
    (fetched : s.round h = 28 → ∀ v, s.sent h 28 = some v → v.list (y h) = v.list (s.given h h))
    (e : Takes (part t) (s.view h) (s.round h) x v') (last : s.round h ≠ 31) :
    let u := after T N (fallen T N F g) loads pad s h x O v'
    ∃ w, lawWith (ro dist) ((finish T N h F (masked h s y K' a) h x O
        (after T N (fallen T N F g) loads pad (masked h s y K' a) h (undealt x) O v')).serve (alone T N h F c) (K, z, g', l')) t = .pure (w, t) ∧
      Alike T N h D F ((u.1.bind Sum.getLeft?, ω, u.2, stores g h u.1, l), t) (((w.1.1, { k with run := w.1.2 }), w.2), t) := by
  intro u
  have r := e.range
  have safe : h ∉ fallen T N F g := o.safe
  have hh := lead_honest fit safe
  have iff := passes_own (loads := loads) (K := K') fit safe cover o.sync O (masked h s y K' a) v'
  have sync : Sync h s z := o.sync
  have round : z.round = s.round h := sync.round (by omega) (by omega)
  by_cases p : (masked h s y K' a).Passes T N (fallen T N F g) loads h O (s.view h) v' (s.round h)
  swap
  · rw [after_fail (s := masked h s y K' a) p, show u = _ from after_fail fun q => p (iff.1 q).1]
    exact ⟨_, rfl, .inr ⟨rfl, rfl, tied_fail o cover r (.inl rfl)⟩⟩
  rw [after_send (s := masked h s y K' a) p last, finish, if_neg (not_not.2 rfl), serve_map, lawWith_map, law_reply o.sync e last,
    fallen_eq o.games.log, One.after, round]
  dsimp only
  by_cases q : z.Passes T (revalued (masked h s y K' a) O (s.round h) v') (s.round h)
  swap
  · rw [if_neg q, PMF.pure_map, show u = _ from after_fail fun p' => q (iff.1 p').2]
    exact ⟨_, rfl, .inr ⟨rfl, rfl, tied_fail o cover r (.inr ⟨rfl, last, rfl⟩)⟩⟩
  have real := iff.2 ⟨p, q⟩
  have list := list_own e O fit safe real fetched
  rw [if_pos q, PMF.pure_map, show u = _ from after_send real last]
  refine ⟨_, rfl, .inr ⟨congrArg some ?_, rfl, safe, o.fallen, o.coins, o.record, o.order.moved e last hh real,
    ⟨y, K', _, ?_, cover_own e last O o.order cover o.sync (masked h s y K' a) list⟩, sync_own e last O o.order o.sync cover real,
    Games.moved e last o.order o.games hh⟩⟩
  · refine (message_own (K := K') (a := a) e O fit o.sync (masked h s y K' a) list).trans ?_
    rw [← masked_note e last O o.order cover]
    rfl
  · show (if (moved T N _ pad (masked h s y K' a) h O (undealt x) v').round h = 31 then _ else _) = _
    rw [moved_round_self, masked_round, moved, masked_round, masked_note e last O o.order cover, masked_send]
    by_cases n : s.round h + 1 = 31
    · simp only [if_pos n, if_neg (show ¬ s.round h + 1 = 30 by omega), masked, update_idem, update_self]
    · simp only [if_neg n]

theorem own : Own := by
  rintro T N h loads D E F c x O pad fit ⟨ω, s, g, l⟩ ⟨coins, run, C⟩ ⟨K, z, g', l'⟩ t o
  obtain ⟨y₀, K', a, rfl, cover₀⟩ := o.cover
  have hh := lead_honest fit o.safe
  obtain ⟨y, fetch, cover, fetched⟩ := fetch_eq (T := T) (N := N) (F := F) (c := c) (K := K') cover₀ o.sync h K g' l'
  obtain rfl : C = fallen T N F g := o.fallen
  dsimp only at cover fetch fetched hh o
  rw [answer_reply]
  erw [played_reply]
  dsimp only
  rw [if_neg (not_not.2 hh), if_neg (not_not.2 hh), fetch, pure_bind, if_pos rfl]
  dsimp only
  rcases e : (s.view h).take (s.round h) x with _ | p
  · rw [step_none O e, step_none (s := masked h s y K' a) O ((take_undealt ..).trans e)]
    exact Coupled.pure (.inr ⟨rfl, rfl, o.covered cover⟩)
  rw [step_some O e, step_some (s := masked h s y K' a) O ((take_undealt ..).trans e), Functor.map_map, bind_map_left]
  erw [lawWith_map, lawWith_seq]
  refine bind_same _ fun r hr => ?_
  have takes := One.takes_of_mem e hr
  erw [lawWith_map]
  by_cases last : s.round h = 31
  · obtain ⟨same, handle, keys, rfl⟩ := (last ▸ takes).last
    obtain ⟨w, e', alike⟩ := store_alike (pad := pad) (loads := loads) (c := c) (K' := K') fit o hh cover last handle keys O r.2
    rw [same, show undealt (.store handle keys) = .store handle keys from rfl, e', lawWith_pure, PMF.pure_map]
    rw [← same] at alike
    exact Coupled.pure alike
  · obtain ⟨w, e', alike⟩ := sent_alike (pad := pad) (loads := loads) (c := c) (K' := K') (O := O) fit o cover fetched takes last
    rw [e', PMF.pure_map]
    exact Coupled.pure alike
end Graupel.Adaptive.Keygen.Plays
