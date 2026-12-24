import Refine.PingoHelped.Proof.Honest.Pool
import Refine.PingoHelped.Witness.Replies
/-! # The premises on honest replies can be met -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open List (ofFn)

/-- One crew on teams, with an approver outside the signer set, meets the premises on Name, Toss, Commit, Reveal and the opening. -/
theorem honestMet : ∃ (Γ : Family) (C : Crew Γ) (O : Place Γ → Outside) (D : Desk), let K := C.K
    (Γ.row ∈ rows ∧ Counts Γ.places ∧ K.online ∧ K.blocks = 1 ∧ K.size = 1 ∧ D.coins.length = K.blocks * K.size) ∧
    (∃ (fresh out : Place Γ → Bytes) (x : Place Γ → Pool) (t : Place Γ → Bytes),
      ∀ p, ((C.at p).plant (O p) D.pid (D.coins, D.digest) (fresh p) []).run = some (.ok ((out p, .rooted (x p) (out p)), t p))) ∧
    (∃ (fresh seed : Slot Γ → Bytes) (t : Slot Γ → List (Attempt × List ℕ)), ∀ a, ((C.at (K.seat 0 a)).part (K.turn 0)).isSome ∧
      (C.at (K.seat 0 a)).tries (O (K.seat 0 a)) D.pid D.tr 0 (fresh a) (seed a) = some (t a) ∧ ((t a).flatMap (·.2)).length = K.size * 1536) ∧
    ∃ (X : Summed) (V : ℕ) (s : Asked) (q : List Bytes) (x : Place Γ → Pool) (sd : Slot Γ → Bytes), X.b = 0 ∧ K.Owns D X ∧
      X.cms.length = 64 * Γ.row.active ∧ X.padded.length = K.size * 1920 ∧ K.asks D X V [] [] = .ok (s, q) ∧
      (∃ i, V.testBit i ∧ i ∉ K.signers) ∧ (K.parties 0).Pairwise (· < ·) ∧ (∀ p, (x p).pid = D.pid ∧ (x p).blocks.length = K.blocks) ∧
      (∀ p, ¬ K.Active 0 p → (x p).blocks[0]! = .idle) ∧ ∀ a, (sd a).length = 48 ∧
        (x (K.seat 0 a)).blocks[0]! = .committed [] [] (sd a) ((X.cms.drop (64 * a)).take 64) ∧
        commitment (input D.pid [0, K.party (K.seat 0 a)]) (sd a) = (X.cms.drop (64 * a)).take 64 := by
  obtain ⟨π, hπ⟩ := exists_places (T := 9) (by norm_num)
  let Γ := familyOn rows[17] π
  have hr : Γ.row ∈ rows := List.getElem_mem _
  let K : Signer Γ := { signer (Γ := Γ) (Fin.castLEEmb (show 9 ≤ 25 by norm_num)) (0 : Fin 9) (fun _ => []) true 5 with blocks := 1, size := 1 }
  let C : Crew Γ := ⟨K, fun _ _ => [], fun _ _ => rfl, fun p n => some (0, fun t => -value (without p (K.kappaPieces [] n p t)))⟩
  let O := constant ⟨fun _ _ _ => none, fun _ _ => none, fun _ => false, fun _ _ => True⟩ fun _ _ => none
  have fx (p pid b seed) : (C.at p).fixes O pid b seed = some [(fixed₀, Mldsa.read ((C.at p).draws pid b 4 seed) 0 32)] := rfl
  have inj (a : Fin 6) : K.party (K.seat 0 a) = a := by
    show (K.turn 0 % _ + a.val) % 9 = a.val
    rw [show K.turn 0 = 0 from rfl, Nat.zero_mod]; omega
  let sd : Bytes := .replicate 48 0
  let cm (a : Slot Γ) := commitment (input [] [0, K.party (K.seat 0 a)]) sd
  have lc : ∀ y ∈ ofFn cm, y.length = 64 := fun y h => by obtain ⟨a, rfl⟩ := (List.mem_ofFn' ..).1 h; exact Po.read_len ..
  have ec (a : Slot Γ) : ((ofFn cm).flatten.drop (64 * a)).take 64 = cm a := (Po.chunk 64 _ lc a (by simp)).trans (by simp)
  have ad : K.Admits 535 := admits (n := 25) (by norm_num) (fun i hi => hi) (show _ = 5 by decide)
  obtain ⟨pad, lp⟩ : ∃ pad : Bytes, pad.length = 1 * 1920 := ⟨.replicate _ 0, List.length_replicate⟩
  let D : Desk := ⟨[], [], [], [], [0], none⟩
  obtain ⟨y, ask⟩ : ∃ y, K.asks D ⟨[], 0, (ofFn cm).flatten, pad⟩ 535 [] [] = .ok y := by
    unfold Signer.asks
    rw [show muOf K.tr [] [] = some _ from if_pos (by simp)]
    exact ⟨_, if_pos ⟨⟨rfl, Nat.one_pos⟩, ad⟩⟩
  refine ⟨Γ, C, fun _ => O, D, ⟨hr, hπ, rfl, rfl, rfl, rfl⟩, ?_,
    ⟨fun _ => [], fun _ => [], fun a => [(⟨fixed₀, Mldsa.read ((C.at (K.seat 0 a)).draws [] 0 4 []) 0 32, false, latent₀, 0⟩, .replicate 1536 0)],
      fun a => ⟨rfl, by rw [Signer.tries, fx]; rfl, by
        rw [List.flatMap_singleton, show C.K.size = 1 from rfl, Nat.one_mul]; dsimp only; rw [List.length_replicate]⟩⟩,
    ⟨[], 0, (ofFn cm).flatten, pad⟩, 535, y.1, y.2,
    fun p => ⟨[], [], [], [((C.at p).slot 0).elim .idle fun a => .committed [] [] sd (cm a)], []⟩, fun _ => sd, rfl, ⟨rfl, Nat.one_pos⟩,
    by rw [Po.flat_len 64 _ lc, List.length_ofFn], lp, ask, ⟨9, by decide, fun h => ?_⟩, ?_, fun _ => ⟨rfl, rfl⟩,
    fun p h => by dsimp only; rw [Ho.slot_idle C 0 p h]; rfl, fun a => ⟨List.length_replicate, by dsimp only; rw [Ho.slot_seat C hr, ec]; rfl, (ec a).symm⟩⟩
  · have one (p : Place Γ) : ∃ o x, Eats ((C.at p).plant O [] ([0], []) []) [] (o, .rooted x o) := by
      unfold Signer.plant
      rw [show min (C.at p).blocks (C.at p).turns = 1 from rfl, show (C.at p).blocks = 1 from rfl]
      simp only [List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
      split
      · simp only [bind_assoc, pure_bind]
        exact ⟨_, _, (Eats.orElse rfl).bind0 ((Eats.need fun t => by
          rw [show (C.at p).kappaPieces [] 0 (C.at p).j t = K.kappaPieces [] 0 p t from rfl]
          show Relation.Fits _ (-value (without p _) + value (without p _))
          rw [neg_add_cancel]; exact ⟨by simp, by positivity⟩).bind0 ((Eats.ends (fx ..)).bind0 (.pure _)))⟩
      · simp only [pure_bind]
        exact ⟨_, _, .pure _⟩
    choose o x h using one
    exact ⟨fun _ => [], o, x, fun _ => [], fun p => h p []⟩
  · obtain ⟨p, e⟩ := (mem_signers 9).1 h
    have : p.val = 9 := e
    have : p.val < 9 := p.2
    omega
  · rw [show C.K.parties 0 = ofFn fun a : Fin 6 => a.val from congrArg ofFn (funext inj)]
    decide

end Refine.PingoHelped.Witness
