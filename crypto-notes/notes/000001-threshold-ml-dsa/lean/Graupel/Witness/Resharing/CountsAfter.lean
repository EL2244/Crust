import Graupel.Witness.Resharing.After
import Graupel.Witness.Resharing.Counts
import Graupel.Witness.Resharing.CountsR
/-! # Graupel across resharing: a committee with corrupt members, reached by a move, and the rule on released messages -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings Model.game

theorem countsAfter : CountsAfter := fun E L kem F C S r t I msg opened ⟨h, most, many, good, any, has⟩ tr passes => by
  have hl {k κ a} : ∀ s ∈ C, (fun s => (shown C (start F C k κ a).state s).getD (dflt F κ.table)) s = (start F C k κ a).state s :=
    fun s m => by simp [shown, m]
  have nonempty : t.signers.Nonempty := card_pos.1 ((h.pos r).trans_le many)
  refine ⟨game_ge' opened fun g k κ a m short => ?_, fun j mj => chance_one _ fun g => sure_game' opened fun k κ a m opens => ?_⟩
  · refine Plays.bind (Sure.and (plays_movingL h m 0 hl) movingL_later) ?_
    rintro ⟨loc', w⟩ ⟨⟨sh, u, e⟩, free⟩
    let s : Scene F := ⟨k, κ, a, S, r, u⟩
    have hold i (m : i ∈ t.signers) := e.holds h (.inl short) most i (good i m).1 (good i m).2
    let l := marked (·.val < L.n r) fun j => s.list g (point j)
    let sec (i : Party) : Secrets := ⟨i, L.t r, L.n r, κ.table, s.name l, (s.total (point i)).1, 0⟩
    have fr : Fresh (C := C) w r t sec (s.name l) κ.table := ⟨fun i m => holding_self (hold i m).2.1,
      fun i m => ⟨rfl, many, fun j n => (good j n).1⟩, fun _ _ => rfl, fun _ _ => rfl, fun i m => (good i m).2,
      fun i m => ⟨free _ 0, free _ 1⟩, nonempty, fun i m => (hold i m).2.2.1, fun i m => (hold i m).2.2.2.1⟩
    refine Plays.bind (Sure.and (Sure.and (plays_requestedAt fr sh (by norm_num) (fun _ => passes ..) any has (Subset.refl _))
      requested_events) requested_grow) ?_
    rintro ⟨⟨⟨rid, x⟩, rr⟩, w'⟩ ⟨⟨⟨-, -, view, hop⟩, ev⟩, grow⟩
    dsimp only at hop ev grow ⊢
    refine Sure.mono (sure_excusedAt (pub := (κ.table, k.1)) (h' := ⟨κ.table.pk, committee r⟩) ?_ ?_) fun _ u => sure_map.2 u
    · obtain ⟨i, mi⟩ := nonempty
      have up {c run x} (z : w.log.Started c run x) : w'.log.Started c run x := z.imp fun _ z => z.imp fun _ z => grow z
      refine .next .first ⟨.inr (S, first F κ.table), h.many.trans (card_le_card_of_injOn (Prod.mk 0) (fun j v => mem_coe.2
        (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (h.old j v).1⟩, .inl ⟨_, rfl, 0, up ?_⟩⟩)) fun _ _ _ _ x => congrArg (·.2) x)⟩
        (c' := (r, i)) (mem_filter.2 ⟨mem_univ _, rfl, (good i mi).1⟩) ⟨_, rfl, 0, .inr (S, first F κ.table), up ?_, ?_⟩
      · exact seat_old (q := s.q) j ▸ e.started _ (.inl (old_iff.2 v)) (by rw [seat_old]; exact (h.old j v).2)
      · exact seat_new (q := s.q) i ▸ e.started _ (.inr (new_iff.2 (good i mi).1)) (by rw [seat_new]; exact (good i mi).2)
      · obtain ⟨_, _, _, z, n⟩ := (hold i mi).1
        exact ⟨_, _, _, grow z, n⟩
    · refine ⟨view, requestAt κ.table.pk r t rid I msg, ⟨rfl, rfl⟩, many.trans (card_le_card_of_injOn (Prod.mk r) (fun j m =>
        mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (good j m).1⟩, .inl ?_⟩)) fun _ _ _ _ e => congrArg Prod.snd e),
        fun c' m' _ => ?_, ?_⟩
      · obtain ⟨_, _, -, o⟩ := hop j m
        exact o.released
      · obtain ⟨j, m, rfl⟩ := mem_image.1 m'
        obtain ⟨_, _, -, o⟩ := hop j m
        exact o.released
      · rintro - c' - ⟨y', i, rfl, run, ⟨o, n, z⟩, -⟩
        refine ⟨?_, nofun⟩
        rcases ev _ z with z | ⟨_, _, _, _, e, no⟩ | ⟨s', ms, _, _, e⟩
        · exact nomatch sh.started _ _ _ ⟨_, _, z⟩
        · cases e; exact (no _ rfl).elim
        · obtain ⟨e1, mj⟩ := mem_seatsOf.1 ms
          cases e
          exact mem_image.2 ⟨_, mem_toList.1 mj, Prod.ext e1.symm rfl⟩
  · refine Plays.bind (plays_movingL h m 0 hl) ?_
    rintro ⟨loc', w⟩ ⟨sh, -⟩
    refine Plays.bind (Sure.and (requested_shape sh) requested_events) ?_
    rintro ⟨⟨⟨rid, x⟩, rr⟩, w'⟩ ⟨sh', ev⟩
    dsimp only at sh sh' ev ⊢
    have only {i run} {r' : Common.Threshold.Request (types L kem.EK)} (z : w'.log.Started i run (.sign r')) :
        r' = requestAt κ.table.pk r t rid I msg ∧ i.2 ∈ t.signers.erase j := by
      obtain ⟨o, n, z⟩ := z
      rcases ev _ z with z | ⟨_, _, _, _, e, no⟩ | ⟨s', ms, _, _, e⟩
      · exact nomatch sh.started _ _ _ ⟨_, _, z⟩
      · cases e; exact (no _ rfl).elim
      · obtain ⟨-, mj⟩ := mem_seatsOf.1 ms
        cases e
        exact ⟨rfl, mem_toList.1 mj⟩
    refine sure_wins_gen (pub := (κ.table, k.1)) sh' opens (listed_moved (table := κ.table) (S := S) sh' (fun c' u _ _ _ e => ?_)
      ((card_filter_le ..).trans_lt h.fits.1) tr) fun i run r' z _ => ?_
    · rcases u with (u | u) | u
      · exact u
      all_goals cases e.symm.trans u
    · obtain ⟨rfl, -⟩ := only z
      refine ⟨(r, j), mem_image.2 ⟨j, mj, rfl⟩, (good j mj).2, fun y ⟨i', e, run', z', _⟩ => ?_⟩
      have n := (only z').2
      rw [show i' = (r, j) from e] at n
      exact notMem_erase j _ n
end Graupel.Reshare.Control
