import Refine.MoulinBlock.Proof.ShorterEngineParty
import Refine.MoulinBlock.Proof.Shorter
import MoulinUnaided.Programs.Main
/-! # A run of the steps of key sessions is a run of the party with blocks -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function Common _root_.Moulin _root_.MoulinBlock.Engine
open _root_.Block.Joined.Layout (kindOf)
variable {G : Setup}

open _root_.Refine.MoulinUnaided.Engine in
/-- The steps keep the task and the layout. -/
theorem ran_keeps {H j} {D : Moulin.Engine.Scene G} {f l a t r weigh s₃ s₅ b shares} (h : Ran H j D f l a t r weigh s₃ s₅ b shares) :
    s₃.D.back j = D.back j := by
  have third (s : Held G) (l a t f y) (h : s.multiply H j l a t f = .ok y) : y.1.D.back j = s.D.back j := by
    obtain ⟨-, h⟩ := ok_of h
    obtain ⟨-, h⟩ := ok_of h
    cases h
    rfl
  obtain ⟨-, -, -, _, _, h3, -⟩ := h
  exact third _ _ _ _ _ _ h3
theorem on_path : OnPath := by
  intro G End H j D L' x r f l a t weigh s₃ s₅ b shares D' r' W hx ran
  have A := W.1.toAlike
  obtain ⟨σ, m', h0, hs, b1, b2, b3, b6, b8, path⟩ := MoulinUnaided.Engine.on_path G H j D' f l a t r' weigh s₃ s₅ b shares ran
  rw [← hx] at h0 path
  refine ⟨σ, fun k c => (h0 k c).trans (congrArg (cell · c) rfl), ?_, fun between' kept' rs hb er => ?_⟩
  · rw [hs, ran_keeps ran, length_down A]
    exact congrArg _ (funext₂ fun p c => by rw [back_down A])
  obtain ⟨u, _, hp, e1, e2, q, ⟨hk⟩⟩ := shadows_party W x (MoulinUnaided.Engine.Sampled H (MoulinUnaided.Engine.keysOf f)) (fun _ _ h => .inl h) _ _ (path between' kept' hb) ([r 1, r 2, r 3] ++ rs ++ [r 6, r 7, r 8])
    (by simp only [List.map_append, er]; rfl)
  obtain ⟨u', w, rfl, e1, e6⟩ := List.map_eq_append_iff.1 e1
  obtain ⟨v, between, rfl, e1, eb⟩ := List.map_eq_append_iff.1 e1
  rcases v with _ | ⟨⟨m1, _⟩, _ | ⟨⟨m2, _⟩, _ | ⟨⟨m3, _⟩, _ | _⟩⟩⟩ <;> cases e1
  rcases w with _ | ⟨⟨m6, _⟩, _ | ⟨⟨m7, _⟩, _ | ⟨⟨m8, _⟩, _ | _⟩⟩⟩ <;> cases e6
  have len : (between.map fun y => sentDown y.1).length = (between'.map Prod.fst).length := by
    rw [List.length_map, List.length_map, ← List.length_map Prod.snd, eb, ← List.length_map gotDown, er, List.length_map]
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at e2
  obtain ⟨s1, s2, s3, e2⟩ := e2
  obtain ⟨e2, e3⟩ := List.append_inj e2 len
  simp only [List.cons.injEq, and_true] at e3
  obtain ⟨s6, -, s8⟩ := e3
  refine ⟨fun | 1 => m1 | 2 => m2 | 3 => m3 | 6 => m6 | 7 => m7 | _ => m8, between, _, hp, b1.trans (by rw [← s1]; rfl),
    b2.trans (by rw [← s2]; rfl), b3.trans (by rw [← s3]; rfl), b6.trans (by rw [← s6]; rfl), b8.trans (by rw [← s8]; rfl), fun n hn => ?_,
    eb, e2, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  refine q (_, r n) ?_
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_append, List.mem_cons, true_or, or_true]

/-! ## The key sessions of the game with blocks -/
theorem within_any {β} {ok} (F : Moulin.Engine.Rounds G β) : ∀ n, F.Within ok n → F.Within (fun _ => True) n := by
  induction F with
  | done => exact fun _ _ => trivial
  | step _ _ v k ih => exact fun n h => ⟨h.1, fun _ _ => trivial, fun y => ih y _ (h.2.2 y)⟩
theorem placed : Placed := by
  intro _ Z C R D ok deals e
  have kind : (narrowTask D.t).Ok ∧ _root_.MoulinUnaided.Layout.kindOf (narrowTask D.t) = kindDown (kindOf D.t) := by
    generalize D.t = t at ok deals
    obtain ⟨_ | _ | _⟩ := t
    exacts [⟨ok, rfl⟩, deals.elim nofun nofun, ⟨ok, rfl⟩]
  have fits := _root_.MoulinUnaided.layouts_fit _ (narrowTask D.t) (_root_.MoulinUnaided.Joined.rowOf .large) kind.1
  rw [kind.2, to_down] at fits
  refine ⟨_, ⟨?_, fun cells g => within_any _ _ (fits.within cells g)⟩, fun j σ few sg pl => ?_⟩
  · rw [e, programs.2.1 Z C R D.t deals]; exact programs.1 _ _ _ _ deals
  · have same {L'} : MoulinUnaided.Engine.signers (sceneDown D L') = Engine.signers D := by
      rw [MoulinUnaided.Engine.signers, old_scene]; rfl
    exact ⟨⟨_, _, rfl⟩, ⟨by rw [same]; exact sg, T_down ▸ few⟩, by rw [same]; exact pl⟩
end Refine.MoulinBlock.Shorter
