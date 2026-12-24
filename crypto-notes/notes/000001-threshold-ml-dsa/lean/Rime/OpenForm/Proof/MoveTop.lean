import Rime.OpenForm.Proof.MoveAgree
import Rime.Proof.Game.MoveTop
/-! # The move to the party h: some honest party made the fewest runs -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop
open Rime.Open (setting signer Req Token Content Link)
open Model (Face Counts both)
open Rime.Model.Moves (fm_bind fm_pure fm_ite fm_left bind_eq pm_bind pm_pure pm_ite update_map named named_bounds named_sends serve_named map_then)
open Rime.Encoding
open Whole (codeOpen Wired)
variable {ℓ : Line} {W : World ℓ.n} (h : Fin ℓ.n) (w : Wire (setting ℓ W))

theorem code_mv (z : Ora (signer ℓ W)) : (codeOpen (moveWire h w)).code (mvOra h z) = (codeOpen w).code z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem sized_mv (x : Point (setting ℓ W)) : Sized (mvPt h x) ↔ Sized x := by
  cases x <;> first | exact Iff.rfl | (rename_i u; cases u <;> exact Iff.rfl)
theorem own_mv (z : Ora (signer ℓ W)) : (codeOpen (moveWire h w)).Own (mvOra h z) ↔ (codeOpen w).Own z := by
  have e := code_mv h w z
  rcases z with x | r | x | y
  · exact and_congr (sized_mv h x) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
  · exact and_congr (by cases x <;> exact Iff.rfl) (iff_of_eq (congrArg (fun y : Bytes => y.length < 2 ^ 64) e))
  · exact Iff.rfl
theorem reading_mv (o : Encoding.Stream) (z : Ora (signer ℓ W)) :
    backOra h z ((codeOpen (moveWire h w)).reading o (mvOra h z)) = (codeOpen w).reading o z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem packing_mv (z : Ora (signer ℓ W)) (a) : (codeOpen (moveWire h w)).packing (mvOra h z) a = (codeOpen w).packing z (backOra h z a) := by
  revert a
  rcases z with x | r | x | y
  · cases x <;> first | exact fun _ => rfl | (rename_i u; cases u <;> exact fun _ => rfl)
  · exact fun _ => rfl
  · cases x <;> exact fun _ => rfl
  · exact fun _ => rfl
theorem owned_mv (y : Bytes) :
    (∃ z, (codeOpen (moveWire h w)).Own z ∧ (codeOpen (moveWire h w)).code z = y) ↔ ∃ z, (codeOpen w).Own z ∧ (codeOpen w).code z = y :=
  ⟨fun ⟨z, a, b⟩ => ⟨mvOra (W := counting W h) W.h z, (own_mv (W := counting W h) W.h (moveWire h w) z).2 a,
    (code_mv (W := counting W h) W.h (moveWire h w) z).trans b⟩,
  fun ⟨z, a, b⟩ => ⟨mvOra h z, (own_mv h w z).2 a, (code_mv h w z).trans b⟩⟩
theorem wired_mv (hw : Wired w "rime/open-65/") : Wired (moveWire h w) "rime/open-65/" := ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, hw.2.2⟩
theorem own_one (hℓ : ℓ ∈ lines) (hw : Wired w "rime/open-65/") {z z' : Ora (signer ℓ W)} (a : (codeOpen w).Own z) (b : (codeOpen w).Own z')
    (e : (codeOpen w).code z = (codeOpen w).code z') : z = z' := by
  have one := oneOpen ℓ hℓ W w hw.1 hw.2.2
  rcases z with x | r | x | y <;> (try exact a.elim) <;> rcases z' with x' | r | x' | y <;> (try exact b.elim)
  · exact congrArg _ (Sum.inl.inj (one (x₁ := .inl x) a (x₂ := .inl x') b e))
  · exact nomatch one (x₁ := .inl x) a (x₂ := .inr x') b e
  · exact nomatch one (x₁ := .inr x) a (x₂ := .inl x') b e
  · exact congrArg _ (Sum.inr.inj (one (x₁ := .inr x) a (x₂ := .inr x') b e))
variable {w}
theorem sort_mv (hℓ : ℓ ∈ lines) (hw : Wired w "rime/open-65/") (y : Bytes) : (codeOpen (moveWire h w)).sort y = mvOra h ((codeOpen w).sort y) := by
  have o := owned_mv h w y
  unfold Whole.Coding.sort Whole.Coding.Rooted
  by_cases e : ∃ z, (codeOpen w).Own z ∧ (codeOpen w).code z = y
  · rw [dif_pos e, dif_pos (o.2 e)]
    exact own_one _ hℓ (wired_mv h w hw) (o.2 e).choose_spec.1 ((own_mv h w _).2 e.choose_spec.1)
      ((o.2 e).choose_spec.2.trans ((code_mv h w _).trans e.choose_spec.2).symm)
  · rw [dif_neg e, dif_neg (mt o.1 e)]
    simp only [e, mt o.1 e, not_false_eq_true, and_true]
    split <;> rfl
theorem shown_mv (hℓ : ℓ ∈ lines) (hw : Wired w "rime/open-65/") (y : Bytes) (o : B (codeOpen w).L) :
    Whole.shown (codeOpen (moveWire h w)) false y o = Whole.shown (codeOpen w) false y o := by
  show (codeOpen (moveWire h w)).fill _ ((codeOpen (moveWire h w)).reading _ ((codeOpen (moveWire h w)).sort y)) 0 = (codeOpen w).fill _ _ 0
  rw [sort_mv h hℓ hw]
  funext i
  unfold Whole.Coding.fill
  rw [packing_mv, reading_mv]
  rfl
theorem face_shown (hℓ : ℓ ∈ lines) (hw : Wired w "rime/open-65/") (o : (both (codeOpen w)).O) :
    (both (codeOpen (moveWire h w))).shown o = (both (codeOpen w)).shown o := by
  rcases o with p | y
  · rfl
  · exact congrArg (· <$> Wide.bytes (codeOpen w) (.o y)) (funext (shown_mv h hℓ hw y))
theorem text_at (z : Ora (signer ℓ W)) (hz : ∀ r, z ≠ .a r) : (both (codeOpen w)).text z =
    .ask (.inr (.o ((codeOpen w).code z))) fun o : B (codeOpen w).L => .ret ((codeOpen w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
theorem face_text (z : Ora (signer ℓ W)) : (ren h z).via (both (codeOpen (moveWire h w))).text = (both (codeOpen w)).text z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show ((both (codeOpen (moveWire h w))).text (mvOra h z)).bind (fun a => .ret (backOra h z a)) = _
    rw [text_at z hz, text_at (mvOra h z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv h w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv h w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    exact bind_pure ((both (codeOpen w)).text (.a r))
section
variable {O : Type} {Rep : O → Type}
def mvCall : O ⊕ Move ℓ W → O ⊕ Move ℓ (counting W h) := Sum.map id (moveMove h)
def backCall : (y : O ⊕ Move ℓ W) → Upper ℓ (counting W h) Rep (mvCall h y) → Upper ℓ W Rep y
  | .inl _, r => r | .inr y, r => backReply h y r
theorem move_named (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) :
    move h A = named (mvCall h) (backCall h) (mvOut h) A := funext fun vk =>
  congrArg (fun g => mvOut h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem left_mv (y : O ⊕ Move ℓ W) : (mvCall h y).isLeft = y.isLeft := by cases y <;> rfl
theorem move_bounds (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) (v : Gains)
    (hv : v.Bounds Sum.isLeft A) : v.Bounds Sum.isLeft (move h A) :=
  move_named h A ▸ named_bounds _ _ _ (left_mv h) A v hv
theorem move_sends (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) (N : ℕ)
    (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (move h A) N :=
  move_named h A ▸ named_sends _ _ _ (left_mv h) A N hN
end

theorem final_core (k : Counts) (least : Prop) (c : Win) (f : Forgery (setting ℓ W)) (s : State ℓ W) :
    final k least c f s = (fun b => decide (b = true ∧ Within k least s)) <$> core c f s := by
  unfold final core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => exact congrArg (· <$> _) (funext fun b => by cases b <;> simp)
def run (x : Bool) (Φ : Face (signer ℓ W)) (c : Win) (A : Player Φ (Forgery (setting ℓ W))) : Prog Φ.Z Φ.V (Bool × State ℓ W) :=
  play (setup.via Φ.text) (host x Φ) (fun f s => (·, s) <$> (core c f s).via Φ.text) A
theorem chance_run (Φ : Face (signer ℓ W)) (k least c) (A : Player Φ (Forgery (setting ℓ W))) : chance Φ k least c A =
    (lazy Φ.ν ((fun r => decide (r.1 = true ∧ Within k least r.2)) <$> run false Φ c A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, map_then, final_core, Hop.via_map, Functor.map_map]
abbrev twin (Φ : Face (signer ℓ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ℓ (counting W h))) → Prog Φ.Z Φ.V z.Ans) : Face (signer ℓ (counting W h)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem run_over (Φ : Face (signer ℓ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (x weak) (A : Player Φ (Forgery (setting ℓ W))) :
    run x (twin h Φ sh t) weak (move h A) = (fun r => (r.1, mvState h r.2)) <$> run x Φ weak A := by
  have via_face {β : Type} (p : X (signer ℓ W) β) : (p.via (ren h)).via t = p.via Φ.text :=
    (Model.Moves.via_via ..).trans (congrArg (p.via ·) (funext ht))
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
theorem chance_over (Φ : Face (signer ℓ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (k weak) (A : Player Φ (Forgery (setting ℓ W))) : chance (twin h Φ sh t) k False weak (move h A) =
    (lazy Φ.ν ((fun r => decide (r.1 = true ∧ Within k False (mvState h r.2))) <$> run false Φ weak A) (fun _ => none) true).toReal := by
  rw [chance_run, run_over h Φ sh t hs ht, Functor.map_map]

theorem within_mv {k : Counts} {s : State ℓ W} (c : Within k True s) :
    ∃ j ∈ univ \ W.C, Within k False (mvState j s) := by
  obtain ⟨a, ⟨j, hj, -, b⟩, c, d⟩ := c
  refine ⟨j, by simpa using hj, by simpa [mvState] using a, ⟨j, hj, .inr rfl, ?_⟩, ?_, fun gid => ?_⟩
  · simpa only [mvState, List.countP_map, Function.comp_def] using b
  · refine le_of_eq_of_le ?_ c
    simp only [mvState, mvLog, List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, _, n⟩ => by cases n <;> rfl)
  · show (under (G := setting ℓ (counting W j)) (mvLog j s.log) gid).countP _ ≤ _ ∧
      #(sessionIds (under (G := setting ℓ (counting W j)) (mvLog j s.log) gid)) ≤ _
    rw [under_log]
    refine ⟨le_of_eq_of_le ?_ (d gid).1, le_of_eq_of_le (congrArg _ ?_) (d gid).2⟩
    · rw [List.countP_map]
      exact congrArg (List.countP · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
    · unfold sessionIds
      rw [List.filterMap_map]
      exact congrArg (fun g => (List.filterMap g _).toFinset) (funext fun ⟨_, n⟩ => by cases n <;> rfl)

end Rime.Tie.OpenTie.Outer.Moves
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Common Moves
open Rime.Model.Moves (lazy_union)
theorem least : Least := fun ℓ hℓ W w A hw =>
  ⟨fun k c => by
    have e (h) : chance _ k False c (moved h A) = (lazy (shakes w).ν ((fun r => decide (r.1 = true ∧
        Within k False (mvState h r.2))) <$> run false _ c A) (fun _ => none) true).toReal :=
      chance_over h (shakes w) (shakes (moveWire h w)).shown (shakes (moveWire h w)).text (face_shown h hℓ hw) (face_text h) k c A
    simp only [e]
    rw [chance_run]
    exact lazy_union _ _ _ (fun r : Bool × State ℓ W => r.1 = true ∧ Within k True r.2) _
      (fun h r => r.1 = true ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w hw, move_bounds h A, move_sends h A⟩⟩
end Rime.Tie.OpenTie.Outer
