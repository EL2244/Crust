import MoulinMajority.Adaptive.Counted.Proof.PatchFalls
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsShown
/-! # A fall: the test, the patches, what it shows and the state without the party -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Acts
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} (k : Kit G)

theorem falls (hP : Patches k) (hW : Without k) : Made (2 ^ 29) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G) (j : Party G) wz,
    n < 2 ^ 299 → z.Tidy → stand β n z wz → Cost.Ex E δ (notePort β φ) (pair (code j) wz) (Stored.answer (.fall j) z)
      (Cost.both (maybe (OnBytes.Code.shown (2 ^ 38 * (n + 1)))) (stand β n)) c (fallFee π φ z j) := by
  obtain ⟨cP, hP, sP⟩ := hP; obtain ⟨cW, hW, sW⟩ := hW
  have : Sized cP (2 ^ 28) := ⟨sP⟩; have : Sized cW (2 ^ 20) := ⟨sW⟩
  exact ⟨_, fun E β π _ δ φ n z j wz hn ht hz => by
    obtain ⟨lt, g₀⟩ := (due_made k).spec E β π n z j wz _ hn hz rfl
    let I : Cost.Rep (Stand G) := fun y w => stand β n y w ∧ y.Tidy ∧ Stored.Framed z y
    have own (w u : Val) : Ev E (pair (pair (pair (code j) wz) w) u) () (same (code j)) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₂ (may : z.May j) := ex_foldSum (δ := δ) (J := notePort β φ) (f := Stored.patch j)
      (fun x => patchFee π φ + visits z j x * handFee π + 14) I g₀ (ev_snd ⟨hz, ht, .refl z⟩) fun x e y w u p q => (ex_leaves (exUse3 (own w u) (Ev.soFar p.1) (ev_snd q)
      fun _ _ _ (e₀ : _ = _) p' q' => e₀ ▸ hP E β π δ φ n y j x _ _ hn p.2.1 (p.2.2.may.2 may) p' q' (p.2.2.committed ▸ e)) (Stored.patch_kept p.2.1 x)).mono
      (fun _ _ g => ⟨g.1, g.2.1, p.2.2.trans g.2.2⟩) (by rw [p.2.2.visits]; omega)
    have g₃ (may : z.May j) (y : Held I) : Ev E (pair (pair (code j) wz) y.w) (some (y.a.history j), y.a.without j)
        (Cost.both (maybe (OnBytes.Code.shown (2 ^ 38 * (n + 1)))) (stand β n)) _ _ :=
      have e : Ev E (pair (pair (code j) wz) y.w) () (same (pair (code j) y.w)) (.pair (.comp .fst .fst) .snd) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
      e.comp fun _ e => (show _ = _ from e) ▸ ((shows_framed y.ok.2.2 ▸ (shown_made k).spec E β π n y.a j y.w hn y.ok.2.1 y.ok.1).some.two
        (shows_framed y.ok.2.2 ▸ hW E β π n y.a j y.w hn y.ok.2.1 (y.ok.2.2.may.2 may) y.ok.1)).as (by rintro _ ⟨_, _, rfl, p⟩; exact p)
    rw [Stored.answer]
    refine (ex_either ((may_made k).spec E β π n z j wz ht hz) (fun may => Safe.exMap (g₂ may) (g₃ may))
      fun _ => Safe.exPure ((evEnd.two (ev_snd hz)).as (by rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨rfl, p⟩))).mono (fun _ _ => id) ?_
    unfold fallFee showFee
    split_ifs
    · generalize Stored.due z.w.committed (G.committee j) = l at *
      have := Nat.size_le.2 lt
      have e := List.sum_le_sum (l := l) (f := fun x => patchFee π φ + visits z j x * handFee π + 14 + l.length.size + 23 + 327)
        (g := fun x => patchFee π φ + 2 ^ 10 + visits z j x * handFee π) fun _ _ => by omega
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul] at e
      simp only [Nat.mul_add (_ + 1), Nat.mul_add (shows z j), Nat.succ_mul, Nat.mul_left_comm (shows z j) _ π]
      omega
    · omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Acts
