import KeyMoves.Proof.StepsRuns
import KeyMoves.Proof.StepsRows
import KeyMoves.Proof.StepsLoads

/-! # Each step that passes is one of the listed changes of the state -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {x : Act T} {o : List (Val T)}

theorem Can.did (h : Can (step D C k x st) (o, st')) : Did D C k st x st' := by
  cases x with
  | enter => exact did_enter h
  | bear => exact did_bear h
  | keepFirst => exact did_keepFirst h
  | badPoint => exact did_badPoint h
  | publish => exact did_publish h
  | takeGenesis => exact did_takeGenesis h
  | invite => exact did_invite h
  | hear => exact did_hear h
  | openCoins => exact did_openCoins h
  | takeTask => exact did_takeTask h
  | disclose => exact did_disclose h
  | complain => exact did_complain h
  | send => exact did_send h
  | roots => exact did_roots h
  | accept => exact did_accept h
  | admit => exact did_admit h
  | dropSetup => exact did_dropSetup h
  | deal => exact did_deal h
  | bind => exact did_bind h
  | openCoin => exact did_openCoin h
  | combine => exact did_combine h
  | commit => exact did_commit h
  | openShare => exact did_openShare h
  | echoShare => exact did_echoShare h
  | passOffset => exact did_passOffset h
  | confirm => exact did_confirm h
  | store => exact did_store h
  | ask => exact did_ask h
  | answer => exact did_answer h
  | file => exact did_file h
  | testCell => exact did_testCell h
  | mend => exact did_mend h
  | bare => exact did_bare h
  | vouch => exact did_vouch h
  | holdBare => exact did_holdBare h
  | drawSalt => exact did_drawSalt h
  | sendTerm => exact did_sendTerm h
  | sendVerdict => exact did_sendVerdict h
  | testVerdict => exact did_testVerdict h
  | holdPadded => exact did_holdPadded h
  | grow => exact did_grow h
  | see => exact did_see h
  | erase => exact did_erase h
  | restart => rw [Can.last h]; exact .restart
  | lose => obtain ⟨-, h⟩ := Can.guard h; rw [h.last]; exact .lose
  | look => obtain ⟨g, h⟩ := Can.guard h; obtain ⟨_, -, h⟩ := h.bind; rw [h.last]; exact .look g.1 (by rintro _ rfl; exact nomatch g.2)
  | openSeal => obtain ⟨g, h⟩ := Can.guard h; rw [h.last]; exact .openSeal g
  | weights => obtain ⟨g, h⟩ := Can.guard h; obtain ⟨_, -, h⟩ := h.bind; rw [h.last]; exact .weights g
  | showSeed =>
    obtain ⟨⟨s, y⟩, b, h⟩ := Can.bind h; obtain ⟨g, h⟩ := h.guard
    obtain ⟨j, b, e, c, d⟩ := b.seed
    rw [h.last]; exact .showSeed b (e ▸ c) d g
  | unwrap => obtain ⟨g, h⟩ := Can.guard h; rw [h.last]; exact .unwrap g.1 g.2
  | sign => obtain ⟨⟨K, j⟩, a, h⟩ := Can.bind h; rw [h.last]; exact .sign a.seat
  | point => obtain ⟨⟨K, j, G⟩, a, h⟩ := Can.bind h; obtain ⟨row, b, h⟩ := h.some; rw [h.last]; exact .point a.member b
  | piece =>
    obtain ⟨w, a, h⟩ := Can.some h; obtain ⟨⟨s, y⟩, b, h⟩ := h.bind; obtain ⟨_, -, h⟩ := h.bind
    obtain ⟨j, b, e, c, d⟩ := b.seed
    rw [h.last]; exact .piece a b (e ▸ c) d
  | stream =>
    obtain ⟨⟨s, y⟩, b, h⟩ := Can.bind h; obtain ⟨g, h⟩ := h.guard; obtain ⟨_, -, h⟩ := h.bind
    obtain ⟨j, b, e, c, d⟩ := b.seed
    rw [h.last]; exact .stream b (e ▸ c) d g
  | link =>
    obtain ⟨⟨s, j, y⟩, b, h⟩ := Can.bind h; obtain ⟨g, h⟩ := h.guard; obtain ⟨_, -, h⟩ := h.bind
    rw [h.last]; exact .link b.admitted.1 g
theorem Did.of_val {t} (h : val t (step D C k x st) = some (o, st')) : Did D C k st x st' := (Can.of_val h).did

end KeyMoves
