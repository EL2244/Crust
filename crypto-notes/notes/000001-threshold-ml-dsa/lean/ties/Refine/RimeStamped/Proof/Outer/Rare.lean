import Refine.RimeStamped.Proof.Outer.Face
import Rime.Mldsa87.Proof.Game.MassMark
import Rime.Mldsa87.Proof.Game.MassWork
import Rime.Mldsa87.Proof.Game.RareOf
/-! # The checks on zero outputs change the game only at a rare answer of the hash -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Shared.Games Shared.GamesRime Common Common.Hop Rime.Mldsa87.Encoding Rime.Mldsa87.Keygen
open MaskedForm.Model hiding setting signer identitySign round1 round Message setup answer final game chance State Move reads both_marks zero
  cost_sign cost_round1 cost_one cost_two cost_three cost_four cost_round spent_held hosts Wired
open MaskedForm.Model.Rarely hiding near_two near_four near_round alike read_few

/-! ## A zero output lies in a rare set of its cell -/
section
variable {G : Setting} {T : Signer G}
theorem reads (C : Whole.Coding T) (pre : C.w.pre = "rime/stamped-87/") (z : Ora T) : (∀ r, ¬ Zero z r) ∨
    ∃ x, z = .h x ∧ ∀ o : B C.L, Zero z (C.reading (Whole.stream o) z) → o ∈ rareAt G C.L (C.code z) := by
  rcases z with x | _ | _ | _
  · cases x
    case pad p =>
      refine .inr ⟨_, rfl, fun o ⟨k, a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length]; decide)]
      refine head_of (m := 32) (fun i _ => ?_) le_rfl
      simpa [Whole.Coding.reading, Encoding.read, a] using congrFun b i
    case dealDraw a x =>
      cases x <;> try exact .inl fun _ => id
      refine .inr ⟨_, rfl, fun o b => ?_⟩
      rw [rareAt, if_neg (by
        (simp [Whole.Coding.code, input, frame, ascii, le64_length, dealParts, pre]; decide))]
      exact head_of (m := 48) (fun i _ => congrFun b i) (by omega)
    case image V i si =>
      refine .inr ⟨_, rfl, fun o ⟨k, b⟩ => ?_⟩
      rw [rareAt, if_pos (by
        (simp [Whole.Coding.code, input, frame, ascii, le64_length, le16, pre]; decide))]
      exact ⟨⟨k, k.2.trans_le (List.length_filter_le ..)⟩, b⟩
    case box a b =>
      refine .inr ⟨_, rfl, fun o ⟨a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length]; decide)]
      exact head_of b (by omega)
    all_goals exact .inl fun _ => id
  all_goals exact .inl fun _ => id
section
variable (C : Whole.Coding T) (pre : C.w.pre = "rime/stamped-87/") (h : (pieceSets G).length ≤ 256) (l : 64 + 5888 * (pieceSets G).length ≤ C.L)
include pre h l
theorem both_marks (whole : Bool) : (both C whole).Marks (fun | .inr (.o _) => true | _ => false)
    fun | .inr (.o y) => rareAt G C.L y | _ => ∅ where
  mass | .inr (.o y), _ => rareAt_mass h l y | .inr (.a _), e => nomatch e | .inl _, e => nomatch e
  count z := by
    cases z
    case a rho =>
      exact calls_le (m := 0) (calls_each (n := 7 * 0) fun _ => calls_each fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (fun _ => trivial) (by omega)
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  link z := (reads C pre z).imp_right fun ⟨x, e, u⟩ => by
    subst e; exact ⟨.inr (.o (C.code (.h x))), fun o => C.reading (Whole.stream o) (.h x), rfl, rfl, u⟩
end
end
variable {ρ : Row} {W : World ρ.n}
theorem marked (hn : ρ.n ≤ 8) {w : Wire (setting ρ W)} (hw : Wired w) (whole) : ∃ watch rare, (shakes w whole).Marks watch rare := by
  have h : (pieceSets (setting ρ W)).length ≤ 256 := (List.length_filterMap_le ..).trans (by
    rw [List.length_range]; exact Nat.pow_le_pow_right (n := 2) (j := 8) (by omega) hn)
  have l : 64 + 5888 * (pieceSets (setting ρ W)).length ≤ (Joined.code w).L := by
    show _ ≤ 1000 + 5888 * (pieceSets (setting ρ W)).length + _ + _; omega
  exact ⟨_, _, both_marks _ hw.2.2.1 h l whole⟩

/-! ## The calls of the hashes that one move makes -/
section
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
theorem cost_sign (c m rnd) : Cost 1 (identitySign (W := W) seed c m rnd) := Cost.bind (cost_H _) fun _ => cost_need _
theorem cost_round1 : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round1 p seed i) := by
  unfold round1
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_one (a b c e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.one a b c) (.one e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_two (a b c d f e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.two a b c d f) (.two e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_three (a b c d f g h k l e q) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.three a b c d f g h k l) (.three e q)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_four (a b c d f g h k l m e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.four a b c d f g h k l m) (.four e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_round (a r) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i a r) := by
  cases a <;> cases r <;>
    first | exact Cost.fail | exact cost_one .. | exact cost_two .. | exact cost_three .. | exact cost_four ..
end
theorem work_setup : Spent (work (setting ρ W) (signerWork ρ)) (setup (W := W)) := by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  unfold work
  refine Spent.mono (Spent.bind (spent_sample _) fun _ => .bind (.each fun _ => .ite (cost_H _) (.pure0 _)) fun _ => .pure0 _) ?_
  omega
theorem spent_held {α : Type} {n : ℕ} (a : Held (setting ρ W)) {p : Prog (Ask (setting ρ W) (signer ρ W).P) (Ask.Reply (signer ρ W).A) α}
    (h : Spent n p) : Spent n (p.via (a.answer (T := signer ρ W))) :=
  Law.calls_mono (calls_via (k := 1) h fun | .h _ | .f _ => calls_one _ | .own _ | .pair .. => trivial) (by omega)
theorem work_answer (wk : Works W) (x y s) : Spent (work (setting ρ W) (signerWork ρ)) (answer (W := W) x y s) := by
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  unfold work
  cases y <;> simp only [answer] <;> (try split) <;> (try split) <;> (try exact trivial)
  · exact Spent.mono (Spent.bind (cost_round1 ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (cost_round ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (cost_recover ..) fun _ => .pure0 _) (by dsimp only [setting] at *; omega)
  · exact Spent.mono (Spent.bind (spent_sample _) fun _ => .map (cost_sign ..)) (by omega)
  · exact Spent.mono (Spent.map (spent_held _ (Spent.map (wk ..)))) (by omega)
theorem work_final (k least c f s) : Spent (work (setting ρ W) (signerWork ρ)) (final (W := W) k least c f s) := by
  have big : 200 * ((setting ρ W).width + 1) ≤ 200 * ((setting ρ W).width + 1) ^ 2 := by nlinarith
  unfold work final
  refine Spent.mono (Spent.elim (.pure0 _) fun _ => .bind (cost_check ..) fun _ => .elim (.pure0 _) fun _ =>
    .bind (n := 7) (MaskedForm.Core.calls_pointOf (fun _ => calls_one _) ..) fun _ => .pure0 _) ?_
  dsimp only [setting] at *; omega

/-! ## The two games -/
theorem near_two (e p seed i a b c d f r) :
    Near (round (W := W) ⟨false, e⟩ p seed i (.two a b c d f) (.two r)) (round ⟨true, e⟩ p seed i (.two a b c d f) (.two r)) := by
  rw [round, round]
  iterate 6 refine near_then fun _ => ?_
  refine near_then fun ⟨rho, sid⟩ => near_then fun _ => near_then fun _ => Near.bind (near_mapM (fun j => ?_) _) fun _ => ?_
  · refine near_then fun m => ?_
    rcases W.kem.enc (r j).1.ek m with ⟨enc, key⟩
    exact near_then fun _ => near_then fun y => near_H fun _ n => near_test nofun (fun _ => hide_ne y n) (Near.refl _)
  · refine near_then fun _ => near_then fun _ => near_then fun _ => near_ite (Near.refl _) ?_
    exact near_H fun _ n => near_H fun ⟨_, _⟩ n' => near_test nofun (fun _ => ⟨n, fun k z => n' ⟨k, z⟩⟩) (Near.refl _)
theorem near_four (e p seed i a b c d f g j k l m r) : Near (round (W := W) ⟨false, e⟩ p seed i (.four a b c d f g j k l m) (.four r))
    (round ⟨true, e⟩ p seed i (.four a b c d f g j k l m) (.four r)) := by
  rw [round, round]
  iterate 11 refine near_then fun _ => ?_
  exact near_H fun _ n => near_then fun _ => near_then fun _ => near_test nofun (fun _ => box_ne _ _ n) (Near.refl _)
theorem near_round (e p seed i a r) : Near (round (W := W) ⟨false, e⟩ p seed i a r) (round ⟨true, e⟩ p seed i a r) := by
  cases a <;> cases r <;> first | exact near_two .. | exact near_four .. | exact Near.refl _
theorem alike (y s) : Until Zero (answer (W := W) ⟨false, true⟩ y s) (answer strict y s) := by
  cases y with
  | deliver m r =>
    rw [answer.eq_def, answer.eq_def]
    dsimp only
    split
    · exact Until.bind (near_round ..) fun _ => Until.refl _
    · exact Until.refl _
  | _ => exact Until.refl _
theorem read_few {Φ : Face (signer ρ W)} {watch rare n} (m : Φ.Marks watch rare) {β : Type} {p : X (signer ρ W) β}
    (h : Spent n p) : Law.Calls watch (p.via Φ.text) n := by
  simpa using calls_via (k := 1) h fun z => by simpa using m.count z
theorem rare (hn : ρ.n ≤ 8) (wk : Works W) {w : Wire (setting ρ W)} (hw : Wired w) {whole} (k least c) (A : Adversary w whole) {v : Gains} {N}
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance ⟨false, true⟩ _ k least c A ≤ chance strict _ k least c A + zero W v N := by
  obtain ⟨watch, rare, m⟩ := marked hn hw whole
  have := (steady w whole).1
  unfold chance game
  refine (until_le watch rare (o := Sum.isLeft) _ (fun x s h => ?_) (fun x s h => ?_) _ _ A).trans (add_le_add le_rfl
    (seldom (by positivity) m.mass (fun x h => ?_) (read_few m work_setup) (fun x s h => ?_)
      (fun a s => read_few m (work_final ..)) b n))
  all_goals rcases x with o | y
  · rfl
  · exact nomatch h
  · exact (h rfl).elim
  · exact Until.via (fun z => (m.link z).imp_right fun ⟨y, u, a, c, d⟩ => ⟨y, u, a, fun r z => ⟨c, d r z⟩⟩) (alike y s)
  · exact hosts w whole _ k least c o
  · exact nomatch h
  · exact (h rfl).elim
  · exact read_few m (work_answer wk _ y s)
end Rime.Mldsa87.StampedTie.Model
