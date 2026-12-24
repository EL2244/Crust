import Rime.BoundSessions.Witness.Base.Steer
import Rime.BoundSessions.Witness.KeyRun
import Rime.BoundSessions.Witness.Sessions.Sess
import Rime.BoundSessions.Witness.SureCtl
open Common Rime.BoundSessions.Model.Honest
namespace Rime.BoundSessions.Live
export Rime.Live (Sign.ev Sign.ev_bind Sign.ev_call Sign.ev_each Sign.ev_mu Sign.ev_pure Sign.hash Sign.liftF Sign.modq_zero Sign.scale_zero Sign.use_coins accept_zero ev ev_bind ev_call ev_pure group0 mem_bind scale_zero shareOf_zero toyF)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Rowed W0 encoded ev_point ev_steer group0 hinted hinted_none hinted_one mu pick0 pts rowed shift_small u v0 zero_small)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Model.Wit.Act

end Rime.BoundSessions.Model.Wit.Act
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Common Rime.BoundSessions.Live Rime.BoundSessions.Masked
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live.Sign (chal byte msgOf mem_ev)
open Rime.Live.Sign.M (F)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n}
export Rime.Witness (W0 u v0 pts Rowed rowed mu pick0 ev_steer hinted ev_point hinted_none hinted_one encoded shift_small zero_small plain_hash plain_zero)
abbrev τ0 (C : Finset (Fin ρ.n)) (h : Fin ρ.n) : Table ρ (W0 C h) := tab sess Sign.hash
variable (i : Fin ρ.n)
abbrev Step (s : Store ρ (W0 C h)) (c : Act ρ (W0 C h)) (s' : Store ρ (W0 C h)) : Prop :=
  (c.o, s', c.n) ∈ (fixed (hand (W := W0 C h)) (session (group0 C h _) (_root_.Rime.BoundSessions.Model.Wit.held0 C h _ i).toShare c.y s)).support
theorem step_offer (s : Store ρ (W0 C h)) (f) : Step i s (offers f) { s with offered := update s.offered (u f) true } := by
  simp only [Step, offers, session, Masked.step]
  rw [if_pos (show free.offer = true from rfl)]
  exact mem_bind (mem_bind (draw_mem f) (mem_ev rfl)) (mem_ev rfl)
theorem ev_tags (S : SignerSet (setting ρ (W0 C h))) (c lab) : Sign.ev (hand (W := W0 C h)) (tags pair i S c lab) = 0 := by
  have e : hand (W := W0 C h) = Honest.hand (τ0 C h) (_root_.Rime.BoundSessions.Model.Wit.held0 C h _ i) := funext fun z => by cases z <;> rfl
  funext j
  by_cases m : j ∈ S.1.erase i
  · rw [e]
    refine (Honest.ev_tags (τ0 C h) (_root_.Rime.BoundSessions.Model.Wit.held0 C h _ i) S c lab j m).trans (funext fun p => ?_)
    simp [Sign.liftF, toyF, Block.cut]
  · simp only [tags, Sign.ev_each, if_neg m]; rfl
variable (hρ : Rowed ρ)
include hρ
theorem step_commit {s : Store ρ (W0 C h)} {f S} (f') (e : s.offered (u f)) (m : i ∈ S.1) : Step i s (commits f f' S)
    ⟨update (update s.offered (u f) false) (u f') true, update s.committed (u f) (some (v0 ρ, S, fun _ => u f)), s.revealed⟩ := by
  have z : (fun k : Fin ρ.K => (cellOf (Common.image (group0 C h (F ρ)).A (((v0 ρ).nonce k).getD 0))).wrap + (v0 ρ).pad k) = (0 : Wraps ρ) := by
    funext k p; simp [v0, group0, cellOf, High.wrap]
  simp only [Step, commits, session, Masked.step]
  rw [if_pos ⟨⟨e, m, trivial⟩, rfl, rfl⟩]
  refine mem_bind (draw_mem f') (mem_bind (mem_ev (ev_values hρ ..)) ?_)
  rw [if_pos (show ∀ k, ((v0 ρ).nonce k).isSome from fun _ => rfl), z]
  exact mem_ev rfl
omit hρ in
theorem step_reveal {s : Store ρ (W0 C h)} {f S hds} (b cms) (e : s.committed (u f) = some (v0 ρ, S, hds)) (m : i ∈ S.1) (l : cms i = 0) :
    Step i s (reveals f S b cms) ⟨s.offered, update s.committed (u f) none,
      update s.revealed (u f) (some (v0 ρ, cont S b cms hds))⟩ := by
  refine mem_ev ?_
  simp only [reveals, session, Masked.step, e]
  rw [if_pos ⟨trivial, m, by decide⟩, if_pos (show cms (_root_.Rime.BoundSessions.Model.Wit.held0 C h (F ρ) i).i = (v0 ρ).commit from l), Sign.ev_bind, Sign.ev_mu _ _ (fun _ => rfl),
    Sign.ev_bind, if_pos (show free.bind _ = true from rfl), Sign.ev_bind, Sign.ev_bind]
  erw [ev_tags, ev_tags]
  rw [Sign.ev_pure, show gated (v0 ρ).sd (0 : Fin ρ.n → B 80) = 0 from gated_zero]
  rfl
theorem ev_share (S X k c) : Sign.ev (hand (W := W0 C h)) (share (_root_.Rime.BoundSessions.Model.Wit.held0 C h _ i).toShare S (v0 ρ) X k c) = some 0 := by
  have e (lab) : (fun j : Fin 64 => hand (W := W0 C h) (.own (.coins lab)) (.ofNat _ j)) = 0 := by
    funext j; simp only [hand, Sign.use_coins]; rfl
  have m (j n lab) : maskOf (hand (W := W0 C h) (.pair j (.mask n lab))) = 0 := by
    funext p; simp [maskOf, hand, Prf.use, Sign.liftF, toyF, le, B.slice]
  have k (a lab) : Sign.ev (hand (W := W0 C h)) (masks a S lab) = 0 := by
    have (j : Fin ρ.n) : Sign.ev (hand (W := W0 C h)) (if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab))
        else pure 0) = 0 := by
      split
      · exact m ..
      · rfl
    simp only [masks, Sign.ev_bind, Sign.ev_each, this, Sign.ev_pure, neg_zero, ite_self, sum_const_zero]
  simp only [share, Sign.ev_bind, own, Sign.ev_call, e, _root_.Rime.BoundSessions.Model.Wit.held0, shareOf_zero, v0, Option.getD_some, accept_zero ρ hρ.mem, if_true, Sign.ev_pure,
    k, Prod.fst_zero, Sign.modq_zero, smul_zero,
    Sign.scale_zero, add_zero]
theorem step_sign {s : Store ρ (W0 C h)} {f S b cms hds} (sd) (e : s.revealed (u f) = some (v0 ρ, cont S b cms hds))
    (l : ∀ j ∈ S.1, u (sd j) = cms j) :
    Step i s (signs f b sd) { s with revealed := update s.revealed (u f) none } := by
  have o : Sign.ev (hand (W := W0 C h)) (each ρ.n fun j => if j ∈ S.1 then Masked.H (.commit 0 j (sd j)) else pure (cms j, 0)) =
      fun j => (cms j, 0) := by
    rw [Sign.ev_each]; funext j; split
    · next m => exact Prod.ext (l j m) rfl
    · rfl
  have p : Sign.ev (hand (W := W0 C h)) (picks (group0 C h _) fips (cont S b cms hds) (∑ j : Fin ρ.n, 0)) = fun _ => some (pick0 b) := by
    have k : (group0 C h (F ρ)).key = 0 := by simp [Group.key, group0]
    have d (k) : openSum ρ.t ((cont S b cms hds).sum k - (∑ j : Fin ρ.n, (0 : Wraps ρ)) k) = openSum ρ.t 0 := by
      funext p; simp [openSum, cont]
    simp only [picks, Sign.ev_each, k, d]; funext _; exact ev_steer _ _ (fun _ => rfl) hρ.hidden hρ.five b
  refine mem_ev ?_
  simp only [signs, session, Masked.step, e, Sign.ev_bind]
  erw [o]
  rw [if_pos (by exact fun _ => rfl), Sign.ev_bind]
  erw [ev_tags]
  rw [if_pos (by exact fun j _ => (take_tag j).symm), Sign.ev_bind]
  erw [p]
  rw [if_pos (by exact ⟨⟨0, hρ.pos⟩, rfl⟩)]
  simp only [Sign.ev_bind, Sign.ev_each, Option.elim_some, ev_share i hρ, Sign.ev_pure, Option.bind_some, Option.map_some, List.filterMap_eq_map']
  rfl
end Rime.BoundSessions.Model.Wit
