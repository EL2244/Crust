import Refine.SeedEngine.Proof.After.Rounds
import Refine.SeedEngine.Proof.Run
/-! # A run after the message: the calls below it do their part -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {P : Plan} {r : run.Run} {x : Online}

theorem serves (W : Words64) (A : Aes X aes) (L : Aligns X) (F : Either k) (h : Running P) : Serves X aes k P := by
  refine ⟨fun s x u i a b id ht _ hb S => ?_, fun c hc f hf s x S => ?_, fun r rings b hr hb => ?_⟩
  · refine spec_mono (drawsAmong_holds W X aes A L P k s x u i a b id h.draw.1 F.keyed ht S hb fun r _ hr _ w => ?_) fun s' hs => ?_
    · have := h.draw.2 (region P r) (by rw [region, getElem!_pos P.regions.val _ (by omega)]; exact List.getElem_mem _)
      rcases w.1 with ⟨_, _, e, -⟩ | e | e | e | e <;> simp [e] at this
    · convert hs using 2
      funext r
      simp only [Among, UScalar.eq_equiv]
  · exact checked_holds W P h.plain.1 h.check f (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hf⟩)) s x S
  · exact (covers_holds W).2 rings b (fun _ g => h.plain.1.ringsIn_check (hr ▸ g))
      (hr ▸ (h.plain.1.ringsIn_le _).trans_lt (by rw [cap_eq]; norm_num)) (hr ▸ hb)

theorem servesRounds (W : Words64) (F : Either k) (h : Running P) : ServesRounds k P := by
  refine ⟨fun r j h1 h2 hj => replied_spec W P r j h.plain.1 h1 h2 hj, ?_, ?_, ?_, ?_⟩
  · rintro r x reply n rfl R hd hl
    exact unsealed_spec W h.plain.1 (core R) R.seals.2.2 hd reply hl
  · rintro r x out rfl R fit hd lo
    refine spec_mono (seal_spec W h.plain.1 (core R) R.seals.2.2 F fit hd out (by omega)) fun ⟨r', o⟩ ⟨e, h1, h2⟩ => ⟨h1, ?_⟩
    rw [e, seal_frame]
    exact ⟨R.fixed, R.view, R.store, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.pending, R.seals.1, R.seals.2.1, h2⟩
  · rintro r x reply c n g rfl R U hs hl hc
    exact take_places_spec W h.plain.1 (core R) (U.2.2.2 hs).1 (U.2.2.2 hs).2 reply hl c hc
  · rintro r x a rfl R fit - hd e
    refine spec_mono (Write.places_core others W h.plain.1 (core R) (by rw [Powers, if_pos h.bits]; exact R.unused.2.2.2.2) F fit hd e) ?_
    rintro ⟨o, r'⟩ ⟨f, g⟩
    obtain ⟨u, z⟩ := a
    have put {m l} (C : Core r' { x.toParty with mem := m, lists := l }) : Drives r' { x with mem := m, lists := l } := by
      rw [f]
      exact ⟨R.fixed, ⟨R.view.1, R.view.2.1, R.view.2.2.1, R.view.2.2.2.1, C.view.2.2⟩, C.store, R.coins, R.waiting, R.tables, C.panels,
        R.bounds, R.unused, R.names, R.pending, R.seals⟩
    dsimp only at f g ⊢
    cases o <;> cases u <;> simp only [Write.Placed] at g ⊢
    · obtain ⟨g1, g2, g3, C, e⟩ := g
      rw [e] at C ⊢
      exact ⟨g1, by omega, g3, put C⟩
    · obtain ⟨g1, -, m, e, C⟩ := g
      refine ⟨g1, spec_mono (stop_spec (put (l := x.lists) C)) fun r'' D => ?_⟩
      simpa only [Online.stop, Party.stop, e] using D

theorem startsRuns_holds : StartsRuns := fun W _ _ A L _ _ F h =>
  ⟨open_spec W F h (serves W A L F h), fun _ _ h0 R => grow_spec W h (serves W A L F h) h0 R⟩
theorem runsRounds_holds : RunsRounds := fun W _ _ A L _ r x F h => rounds_of W r x F h (serves W A L F h) (servesRounds W F h)

end Refine.SeedEngine.Batch.Proof.After
