import Refine.RimeStamped.Proof.Outer.MoveAgree
import Rime.Mldsa87.Proof.Game.MoveTop
import Rime.Mldsa87.Proof.HashBytes.OnceCode
/-! # The move to the party h: some honest party made the fewest runs -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Mldsa87.Encoding
open MaskedForm.Model.Moves (named serve_named map_then lazy_union)
open Joined (code)
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n) (w : Wire (setting ρ W))

theorem code_mv (z : Ora (signer ρ W)) : (code (moveWire h w)).code (mvOra h z) = (code w).code z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem sized_mv (x : Point (setting ρ W)) : Encoding.Sized (mvPt h x) ↔ Encoding.Sized x := by
  cases x <;> first | exact Iff.rfl | (rename_i u; cases u <;> exact Iff.rfl)
theorem own_mv (z : Ora (signer ρ W)) : (code (moveWire h w)).Own (mvOra h z) ↔ (code w).Own z := by
  have e := code_mv h w z
  rcases z with x | r | x | y
  · exact and_congr (sized_mv h x) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
  · exact and_congr (by cases x <;> exact Iff.rfl) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
theorem reading_mv (o : Encoding.Stream) (z : Ora (signer ρ W)) :
    backOra h z ((code (moveWire h w)).reading o (mvOra h z)) = (code w).reading o z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem packing_mv (z : Ora (signer ρ W)) (a) : (code (moveWire h w)).packing (mvOra h z) a = (code w).packing z (backOra h z a) := by
  revert a
  rcases z with x | r | x | y
  · cases x <;> first | exact fun _ => rfl | (rename_i u; cases u <;> exact fun _ => rfl)
  · exact fun _ => rfl
  · cases x <;> exact fun _ => rfl
  · exact fun _ => rfl
theorem owned_mv (y : Bytes) :
    (∃ z, (code (moveWire h w)).Own z ∧ (code (moveWire h w)).code z = y) ↔ ∃ z, (code w).Own z ∧ (code w).code z = y :=
  ⟨fun ⟨z, a, b⟩ => ⟨mvOra (W := counting W h) W.h z, (own_mv (W := counting W h) W.h (moveWire h w) z).2 a,
    (code_mv (W := counting W h) W.h (moveWire h w) z).trans b⟩,
  fun ⟨z, a, b⟩ => ⟨mvOra h z, (own_mv h w z).2 a, (code_mv h w z).trans b⟩⟩
theorem wired_mv (hw : Wired w) : Wired (moveWire h w) := ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, hw.2.2⟩
theorem own_one (hρ : ρ.Sizes) (hw : Wired w) {z z' : Ora (signer ρ W)} (a : (code w).Own z) (b : (code w).Own z')
    (e : (code w).code z = (code w).code z') : z = z' := by
  exact (Joined.sound hρ hw).one a b e
variable {w}
theorem sort_mv (hρ : ρ.Sizes) (hw : Wired w) (y : Bytes) : (code (moveWire h w)).sort y = mvOra h ((code w).sort y) := by
  have o := owned_mv h w y
  unfold Whole.Coding.sort Whole.Coding.Rooted
  by_cases e : ∃ z, (code w).Own z ∧ (code w).code z = y
  · rw [dif_pos e, dif_pos (o.2 e)]
    exact own_one _ hρ (wired_mv h w hw) (o.2 e).choose_spec.1 ((own_mv h w _).2 e.choose_spec.1)
      ((o.2 e).choose_spec.2.trans ((code_mv h w _).trans e.choose_spec.2).symm)
  · rw [dif_neg e, dif_neg (mt o.1 e)]
    simp only [e, mt o.1 e, not_false_eq_true, and_true]
    split <;> rfl
theorem shown_false (hρ : ρ.Sizes) (hw : Wired w) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (moveWire h w)) false y o = Whole.shown (code w) false y o := by
  show (code (moveWire h w)).fill _ ((code (moveWire h w)).reading _ ((code (moveWire h w)).sort y)) 0 = (code w).fill _ _ 0
  rw [sort_mv h hρ hw]
  funext i
  unfold Whole.Coding.fill
  rw [packing_mv, reading_mv]
  rfl
theorem shown_mv (hρ : ρ.Sizes) (hw : Wired w) (whole : Bool) (y : Bytes) (o : B (code w).L) :
    Whole.shown (code (moveWire h w)) whole y o = Whole.shown (code w) whole y o := by
  cases whole
  · exact shown_false h hρ hw y o
  · rfl
theorem face_shown (hρ : ρ.Sizes) (hw : Wired w) (whole : Bool) (o : (both (code w) whole).O) :
    (both (code (moveWire h w)) whole).shown o = (both (code w) whole).shown o := by
  rcases o with p | y
  · rfl
  · exact congrArg (· <$> Wide.bytes (code w) (.o y)) (funext (shown_mv h hρ hw whole y))
theorem text_at (whole : Bool) (z : Ora (signer ρ W)) (hz : ∀ r, z ≠ .a r) : (both (code w) whole).text z =
    .ask (.inr (.o ((code w).code z))) fun o : B (code w).L => .ret ((code w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
theorem face_text (whole : Bool) (z : Ora (signer ρ W)) :
    (ren h z).via (both (code (moveWire h w)) whole).text = (both (code w) whole).text z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show ((both (code (moveWire h w)) whole).text (mvOra h z)).bind (fun a => .ret (backOra h z a)) = _
    rw [text_at whole z hz, text_at whole (mvOra h z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv h w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv h w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    exact bind_pure ((both (code w) whole).text (.a r))
section
variable {O : Type} {Rep : O → Type}
def mvCall : O ⊕ Move ρ W → O ⊕ Move ρ (counting W h) := Sum.map id (moveMove h)
def backCall : (y : O ⊕ Move ρ W) → Upper ρ (counting W h) Rep (mvCall h y) → Upper ρ W Rep y
  | .inl _, r => r | .inr y, r => backReply h y r
theorem move_named (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) :
    move h A = named (mvCall h) (backCall h) (mvOut h) A := funext fun vk =>
  congrArg (fun g => mvOut h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem left_mv (y : O ⊕ Move ρ W) : (mvCall h y).isLeft = y.isLeft := by cases y <;> rfl
end

theorem final_core (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (s : State ρ W) :
    final k least weak f s = (fun b => decide (b ∧ Within k least s)) <$> core weak f s := by
  unfold final core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => simp only [Option.elim_some, map_then, map_pure, and_assoc]
def run (x : Tests) (Φ : Face (signer ρ W)) (weak : Bool) (A : Player Φ (Output ρ W)) : Prog Φ.Z Φ.V (Prop × State ρ W) :=
  play (setup.via Φ.text) (host x Φ) (fun f s => (·, s) <$> (core weak f s).via Φ.text) A
theorem chance_run (x : Tests) (Φ : Face (signer ρ W)) (k least weak) (A : Player Φ (Output ρ W)) : chance x Φ k least weak A =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k least r.2)) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, map_then, final_core, Hop.via_map, Functor.map_map]
abbrev twin (Φ : Face (signer ρ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ρ (counting W h))) → Prog Φ.Z Φ.V z.Ans) : Face (signer ρ (counting W h)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem run_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (x weak) (A : Player Φ (Output ρ W)) :
    run x (twin h Φ sh t) weak (move h A) = (fun r => (r.1, mvState h r.2)) <$> run x Φ weak A := by
  have via_face {β : Type} (p : X (signer ρ W) β) : (p.via (ren h)).via t = p.via Φ.text :=
    (MaskedForm.Model.Moves.via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (setup (W := counting W h)).via t = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via Φ.text := by
    rw [opening_up, Hop.via_map, via_face]
  have two (y s) : (fun r => (backCall h y r.1, r.2)) <$> host x (twin h Φ sh t) (mvCall h y) (mvState h s) =
      (fun r => (r.1, mvState h r.2)) <$> host x Φ y s := by
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (answer_up h x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (via_face _)
  rw [move_named]
  refine (congrArg (· >>= _) one).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut h) (mvState h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  show _ <$> (core weak (mvOut h r.1) (mvState h r.2)).via t = _
  rw [core_up, via_face, Functor.map_map]
theorem chance_over (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (x k weak) (A : Player Φ (Output ρ W)) : chance x (twin h Φ sh t) k False weak (move h A) =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k False (mvState h r.2))) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  rw [chance_run, run_over h Φ sh t hs ht, Functor.map_map]

theorem within_mv {k : Counts} {s : State ρ W} (c : Within k True s) :
    ∃ j ∈ univ \ W.C, Within k False (mvState j s) := by
  obtain ⟨a, ⟨j, hj, -, b⟩, c, d⟩ := c
  refine ⟨j, by simpa using hj, by simpa [mvState] using a, ⟨j, hj, .inr rfl, ?_⟩, ?_, fun gid => ?_⟩
  · simpa only [mvState, List.countP_map, Function.comp_def] using b
  · refine le_of_eq_of_le ?_ c
    simp only [mvState, mvLog, List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, _, n⟩ => by cases n <;> rfl)
  · show (under (G := setting ρ (counting W j)) (mvLog j s.log) gid).countP _ ≤ _ ∧
      #(sessionIds (under (G := setting ρ (counting W j)) (mvLog j s.log) gid)) ≤ _
    rw [under_log]
    refine ⟨le_of_eq_of_le ?_ (d gid).1, le_of_eq_of_le (congrArg _ ?_) (d gid).2⟩
    · rw [List.countP_map]
      exact congrArg (List.countP · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
    · unfold sessionIds
      rw [List.filterMap_map]
      exact congrArg (fun g => (List.filterMap g _).toFinset) (funext fun ⟨_, n⟩ => by cases n <;> rfl)

theorem least (hρ : ρ.Sizes) (hw : Wired w) {whole} (A : Adversary w whole) (x k pair) :
    chance x _ k True pair A ≤ ∑ h ∈ univ \ W.C, chance x _ k False pair (moved h A) := by
  have e (h) : chance x _ k False pair (moved h A) = (lazy (shakes w whole).ν ((fun r => decide (r.1 ∧
      Within k False (mvState h r.2))) <$> run x _ pair A) (fun _ => none) true).toReal :=
    chance_over h (shakes w whole) (shakes (moveWire h w) whole).shown (shakes (moveWire h w) whole).text
      (face_shown h hρ hw whole) (face_text h whole) x k pair A
  simp only [e]
  rw [chance_run]
  exact lazy_union _ _ _ (fun r : Prop × State ρ W => r.1 ∧ Within k True r.2) _
    (fun h r => r.1 ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩
end Rime.Mldsa87.StampedTie.Model.Moves
