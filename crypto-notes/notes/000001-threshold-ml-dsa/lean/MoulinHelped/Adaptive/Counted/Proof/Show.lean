import MoulinHelped.Adaptive.Counted.Proof.ShowSaid
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatParts
/-! # The reply to a move as the adversary reads it -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinHelped.Adaptive.Counted
variable {G : Setup} {E : Library} {v w : Val} {c : Code} {m n β : ℕ}
attribute [local irreducible] Counted.tabulated Counted.vec Counted.strands Counted.first

namespace Words
theorem logged_sized {l : List (Tag G)} (h : logged β n l w) : sized (n * (tagBits β + 1) + 1) (l.map Counted.tagged) w :=
  ⟨h.1, h.1 ▸ (list_size (l := l.map Counted.tagged) (List.forall_mem_map.2 h.2.2)).trans (by simpa using h.2.1)⟩
theorem watch_made : Made 7000 fun c => ∀ (G : Setup) E β n (i : ℕ) (y : List (Tag G) × List Step × List (Party G × KeyInfo)) u w, cnt i u →
    watched β n y w → Ev E (pair u w) (code (y.1.map Counted.tagged, y.2.1.length, y.2.1[i]?.map Counted.stepped, y.2.2))
      (sized (replyBits β n)) c (2 ^ 32) :=
  ⟨_, fun G E β n i y u w h h' => by
    have I : Ev E (pair u w) i cnt .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have Y := ev_snd (E := E) (v := u) h'
    have L := Y.place 1 (y := y.2.1.length) (r' := cnt) fun _ p => p.2.1
    have S : Ev E (pair u w) (y.2.1[i]?.map Counted.stepped) (sized (2 ^ 31 + 9)) _ _ :=
      (inferInstance : Ev E _ (i < y.2.1.length) (sized 2) _ _).branch (fun _ => test_zero)
        (fun e => by
          rw [List.getElem?_eq_getElem e]
          exact codeSome (h := ((Y.place 2 (y := ()) (r' := fun _ t => step y.2.1[i] (t.get (code i).path)) fun _ p =>
            p.2.2.1 i _ (List.getElem?_eq_getElem e)).op (k := 602) .get I fun _ _ p q =>
              ⟨q.1 ▸ p, Nat.mul_le_mul_left 2 q.2⟩).comp fun t p => stepped_made.spec E ⟨_, t, p⟩))
        fun e => by rw [List.getElem?_eq_none (not_lt.1 e)]; exact ⟨_, 1, (rfl : run E (.num 0) _ = _), ⟨rfl, by decide⟩, le_rfl⟩
    exact ev_val (codePair (h := Y.place 0 fun _ p => logged_sized p.1) (h' := codePair (h := L) (h' := codePair (h := S)
      (h' := Y.place 3 (r' := sized _) fun _ p => p.2.2.2)))) (by unfold replyBits tagBits; ring_nf; omega) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem said_masked (i : ℕ) (z : Stand G) (y : Response G) (s) (e : s = (Stored.begun z)[i]?.elim [] fun x => Counted.participants x.2) :
    Counted.said [] s y = Counted.said [] s (masked (.abort i) (z.w, z.s) y) := by
  cases y with
  | disclosed f d =>
    refine congrArg (fun l => code (3, l, Counted.first 64 d)) (List.map_congr_left fun j h => ?_)
    rw [e, Stored.begun, List.getElem?_map] at h
    cases g : z.w.runs[i]? <;> rw [g] at h
    exacts [List.not_mem_nil h |>.elim, congrArg _ (if_pos ⟨_, rfl, h⟩).symm]
  | _ => rfl
theorem crew_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] n (i : ℕ) (z : Stand G) u w, cnt i u → stand β n z w →
    Ev E (pair u w) ((Stored.begun z)[i]?.elim [] fun x => Counted.participants x.2) (many seat 256) c (2 ^ 15 + 2 * π) :=
  ⟨_, fun E β π _ n i z u w h h' => by
    rw [Stored.begun, List.getElem?_map]
    have A := ev_earlyAt (l := z.w.runs) ((stand_world (ev_snd (E := E) (v := u) h')).place 0 fun _ p => p.2.1)
      (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) i cnt .fst 1)
    have S (a : Held (earlyRun (G := G) β)) := (seats_made G).ev (((ev_snd (E := E) (v := pair u w) a.ok).place 1 (r' := digest β)
      fun _ p => p.2.2.1).place 0 (r' := task) fun _ p => p.1)
    exact (Ev.caseOption (fun o : Option (PrepRun G) => (o.map fun a : PrepRun G => (a.party, a.transcript.task)).elim [] fun x => Counted.participants x.2)
      A evNil S).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
end Words

open Words in
theorem shown (k : Kit G) : Shows k := by
  let S (c : Code) : Code := .comp said_made.code (.pair (placeCode 1) (.pair (.comp c .fst) (.num 0)))
  let l₄ : Code := .comp (.comp .snd .snd) (.comp .snd .snd)
  let F : Code := .comp said_made.code (.pair (placeCode 1) (.pair (.num 0) (.num 0)))
  refine ⟨Cost.pick (.comp .fst .fst) ([.id, S (.comp .snd (.comp .snd .snd)), S l₄, .comp said_made.code (.pair (placeCode 1) (.pair (.num 0)
      (.comp (crew_made k).code (.pair (.comp .snd .fst) (placeCode 2))))), .pair (.comp .fst (placeCode 1)) (.comp .snd (placeCode 1)),
      .comp watch_made.code (.pair (.comp .snd .fst) (placeCode 1)), S l₄, S l₄] ++ List.replicate 20 .id ++
      [F, F, .comp stepped_made.code (placeCode 1)]) 0, fun E β π L n z x r wr wz hn o t hz h => ?_,
    by simp only [S, l₄, F, List.reduceReplicate, List.cons_append, List.nil_append]; exact Sized.out.trans (by decide +kernel)⟩
  have say {y : Response G} {l s : List (Party G)} {c c' m m'} (h : said y wr) (p : Ev E (tuple [code x, wr, wz]) l (many seat 256) c m)
      (p' : Ev E (tuple [code x, wr, wz]) s (many seat 256) c' m') : Ev E (tuple [code x, wr, wz]) (Counted.said l s y) (shownIn (2 ^ 44))
        (.comp said_made.code (.pair (placeCode 1) (.pair c c'))) (m + m' + 2 ^ 44) :=
    (((⟨_, _, rfl, h, le_rfl⟩ : Ev E (tuple [code x, wr, wz]) y said (placeCode 1) 3).two (p.two p')).comp (by
      rintro _ ⟨_, _, rfl, g, _, _, rfl, q, q'⟩; exact said_made.spec G E y l s _ _ _ g q q')).mono (fun _ => sized_le (by decide)) (by omega)
  cases x with
  | h | a | tie => exact absurd rfl o
  | fall => exact h.elim
  | start j t' l => exact (ev_pick (k := 1) rfl rfl rfl (say h ⟨_, 7, rfl, many_seats t.2, le_rfl⟩ evNil)).le (by omega)
  | reply c r' p l => exact (ev_pick (k := 2) rfl rfl rfl (say h ⟨_, 9, rfl, many_seats t.2.2.2, le_rfl⟩ evNil)).le (by omega)
  | next c r' p l => exact (ev_pick (k := 6) rfl rfl rfl (say h ⟨_, 9, rfl, many_seats t.2.2.2, le_rfl⟩ evNil)).le (by omega)
  | sign c r' p l => exact (ev_pick (k := 7) rfl rfl rfl (say h ⟨_, 9, rfl, many_seats t.2.2.2, le_rfl⟩ evNil)).le (by omega)
  | fastSign => exact (ev_pick (k := 28) rfl rfl rfl (say h evNil evNil)).le (by omega)
  | fastNext => exact (ev_pick (k := 29) rfl rfl rfl (say h evNil evNil)).le (by omega)
  | peek =>
    exact (ev_pick (k := 30) rfl rfl rfl (Ev.comp (r := step) (m := 3) ⟨_, _, rfl, h, le_rfl⟩ fun u p => stepped_made.spec E ⟨r, u, p⟩)).mono
      (fun _ => sized_le (by decide)) (by omega)
  | abort c =>
    rw [Counted.Call.shown, said_masked c z r _ rfl]
    exact (ev_pick (k := 3) rfl rfl rfl (say h evNil (use2 (r := cnt) (m := 3) (m' := 5) ⟨_, _, rfl, ⟨rfl, size_le_of_lt (t.trans (by decide))⟩, le_rfl⟩
      ⟨_, _, rfl, hz, le_rfl⟩ ((crew_made k).spec E β π n c z)))).le (by omega)
  | look =>
    exact (ev_pick (k := 4) rfl rfl rfl (ev_val (n := 11) (codePair (m := 5) (m' := 5) (h := ⟨_, _, rfl, logged_sized h.1, le_rfl⟩) (h' := ⟨_, _, rfl, h.2, le_rfl⟩))
      (by unfold replyBits tagBits; ring_nf; omega) le_rfl)).le (by omega)
  | watch c =>
    exact (ev_pick (k := 5) rfl rfl rfl (use2 (r := cnt) (m := 3) (m' := 3) ⟨_, _, rfl, ⟨rfl, size_le_of_lt (t.trans (by decide))⟩, le_rfl⟩
      ⟨_, _, rfl, h, le_rfl⟩ (watch_made.spec G E β n c r))).le (by omega)
end MoulinHelped.Adaptive.Code
