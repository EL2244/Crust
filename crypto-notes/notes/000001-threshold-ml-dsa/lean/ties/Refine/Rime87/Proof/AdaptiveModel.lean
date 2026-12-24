import Refine.Rime87.Statement.Adaptive
import Refine.Rime87.Proof.GameTop
/-! # The model's adaptive game at fixed tables -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Adaptive
variable [Form]
attribute [local instance] Adaptive.streams
set_option linter.unusedSectionVars false
open Classical Function Rime.Mldsa87.MaskedForm.Masked Common.Hop
open Common hiding drawn
open Model.Adaptive (drawn coin Side)
variable {Z α β δ : Type} {V : Z → Type}

/-! ## Drawn bytes -/
theorem coin_B {n : ℕ} (b : B n) : coin b = b.bytes := by
  have h : ∃ m, B n = B m := ⟨n, rfl⟩
  have (m : ℕ) (e : B n = B m) : B.bytes (cast e b) = b.bytes := by
    obtain rfl : n = m := by
      have := Fintype.card_congr (Equiv.cast e)
      simpa using this
    rfl
  rw [coin, dif_pos h, this]
/-- The bytes that a program draws on the answers g and the draw v. -/
def coins (g : (z : Z) → V z) (v : δ) (p : Prog Z V α) : List Bytes := (value g v (drawn p)).2
variable (g : (z : Z) → V z) (v : δ)
theorem value_drawn : ∀ p : Prog Z V α, value g v (drawn p) = (value g v p, coins g v p)
  | .ret _ => rfl
  | .ask z k => value_drawn (k (g z))
  | .draw _ k => Prod.ext (by simp only [drawn, value, value_map, value_drawn (k _)]) rfl
theorem coins_still : ∀ p : Prog Z V α, NoDraw p → coins g v p = []
  | .ret _, _ => rfl
  | .ask z k, h => coins_still (k (g z)) (h _)
theorem coins_bind : ∀ (p : Prog Z V α) (k : α → Prog Z V β), coins g v (p >>= k) = coins g v p ++ coins g v (k (value g v p))
  | .ret _, _ => rfl
  | .ask z f, k => coins_bind (f (g z)) k
  | .draw (β := γ) q f, k => by
    have := coins_bind (f (if h : δ = γ then h ▸ v else q.support_nonempty.some)) k
    show (value g v (drawn (.draw q fun b => f b >>= k))).2 = (value g v (drawn (.draw q f))).2 ++ _
    simp only [drawn, value, value_map, List.cons_append]; exact congrArg _ this
theorem coins_sample (p : PMF δ) : coins g v (sample p : Prog Z V δ) = [coin v] := by
  show (value g v (drawn (.draw p .ret))).2 = _
  simp only [drawn, value, value_map, dif_pos]
theorem coins_via {Q : Type} {R : Q → Type} (τ : (x : Q) → Prog Z V (R x)) (hτ : ∀ x, NoDraw (τ x)) :
    ∀ p : Prog Q R α, coins g v (p.via τ) = coins (fun x => value g v (τ x)) v p
  | .ret _ => rfl
  | .ask x k => (coins_bind g v (τ x) fun r => (k r).via τ).trans (by rw [coins_still g v _ (hτ x)]; exact coins_via τ hτ _)
  | .draw (β := γ) q k => by
    have := coins_via τ hτ (k (if h : δ = γ then h ▸ v else q.support_nonempty.some))
    show (value g v (drawn (.draw q fun b => (k b).via τ))).2 = (value _ v (drawn (.draw q k))).2
    simp only [drawn, value, value_map]; exact congrArg _ this
theorem still_drawn : ∀ p : Prog Z V α, NoDraw p → NoDraw (drawn p)
  | .ret _, _ => trivial
  | .ask _ k, h => fun r => still_drawn (k r) (h r)
theorem once_drawn [Fintype δ] [Nonempty δ] : ∀ p : Prog Z V α, Once δ p → Once δ (drawn p)
  | .ret _, _ => trivial
  | .ask _ k, h => fun r => once_drawn (k r) (h r)
  | .draw _ k, h => ⟨h.1, fun b => noDraw_map _ (still_drawn (k b) (h.2 b))⟩

theorem coins_first [Fintype δ] [Nonempty δ] {z} (k : V z → δ → Prog Z V α) (h : Once δ (.ask z fun r => .draw (unif δ) (k r))) :
    coins g v (.ask z fun r => .draw (unif δ) (k r)) = [coin v] := by
  show (value g v (drawn (.draw (unif δ) (k (g z))))).2 = _
  simp only [drawn, value, value_map, dif_pos]
  exact congrArg _ (coins_still _ _ _ ((h _).2 _))

/-! ## Moves of honest parties -/
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}
theorem note_nil (B : Side ρ) (o : Option (Fin ρ.n)) : o.elim B (B.note · []) = B := by
  cases o <;> simp [Side.note]
/-- The party whose code a move runs. -/
def owner (m : Model.State ρ (φ.world87 κ)) : Model.Move ρ (φ.world87 κ) → Option (Fin ρ.n)
  | .name _ => none | .start i | .recover i _ | .ack i _ => i | .deliver n _ => (m.runs[n]?).map (·.1)
  | .request n _ => (m.processes[n]?).map (·.2.i)
/-- The bytes that a move draws. -/
def spent (τ : Key × Seed) (m : Model.State ρ (φ.world87 κ)) : (y : Model.Move ρ (φ.world87 κ)) → y.Reply → List Bytes
  | .start _, _ => if m.description.isSome then [τ.1.bytes] else []
  | .ack .., _ => [τ.1.bytes]
  | .request _ .offer, o | .request _ (.commit ..), o => if o.isSome then [τ.2.bytes] else []
  | _, _ => []
theorem coins_session (O : Oracles φ κ) (τ : Key × Seed) (m n) (g' : Group (G φ κ)) (a : Held (G φ κ)) (y st) :
    coins (oracle O) τ.2 ((Model.session g' a.toShare y st).via (a.answer (T := T φ κ))) =
      spent τ m (.request n y) (step O g' a τ.2 y st).1 := by
  have q (x) : NoDraw (a.answer (T := T φ κ) x) := by cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
  have o (h) : coins h τ.2 (Masked.offer (ρ := ρ) (W := φ.world87 κ)) = [τ.2.bytes] := by
    rw [Masked.offer, coins_bind, coins_sample, coin_B]; rfl
  cases y with
  | offer => rw [coins_via _ _ _ q, step_offer]; simp only [Model.session, coins_bind, o]; rfl
  | commit hd salt =>
    rw [coins_via _ _ _ q, step_commit]; simp only [Model.session]
    split
    · rw [coins_bind, coins_still _ _ _ (still_values g' a.toShare hd salt), ← value_via,
        show value (oracle O) τ.2 _ = valuesAt O g' a hd salt from runAs_values ..]
      split
      · rw [coins_bind, o]; rfl
      · rfl
    · rfl
  | reveal => exact coins_still _ _ _ (noDraw_via (still_session _ _ _ (by simp)) q)
  | sign => exact coins_still _ _ _ (noDraw_via (still_session _ _ _ (by simp)) q)
variable (t : Tables φ κ) (hC : κ.C = ∅) (m : Model.State ρ (φ.world87 κ)) (B : Side ρ)
include hC in
theorem answer_law (y : Model.Move ρ (φ.world87 κ)) (hn : ∀ p, y ≠ .name p) (h : ∀ j ∈ owner m y, j ∉ B.bad) :
    fixed t ((Model.Adaptive.answer tests (.move y) (m, B)).via (face φ κ).text) = (unif (Key × Seed)).map fun τ =>
      ((answerAt t.oracles τ y m).1, (answerAt t.oracles τ y m).2, (owner m y).elim B (B.note · (spent τ m y (answerAt t.oracles τ y m).1))) := by
  have c (i : Fin ρ.n) : i ∉ κ.C := by simp [hC]
  have k (o : Once Key (Model.Adaptive.answer tests (.move y) (m, B))) : fixed t ((Model.Adaptive.answer tests (.move y) (m, B)).via
      (face φ κ).text) = (unif (Key × Seed)).map fun τ => value (oracle t.oracles) τ.1 (Model.Adaptive.answer tests (.move y) (m, B)) := by
    rw [law_once t o, ← unif_fst, PMF.map_comp]; rfl
  cases y with
  | «name» p => exact absurd rfl (hn p)
  | start i =>
    have h := h i rfl
    rw [k (by simp only [Model.Adaptive.answer]; repeat' split
              all_goals first | exact once_map (once_drawn _ (once_round1 _ _ _)) | trivial)]
    congr 1; funext τ
    rw [at_start]; simp only [Model.Adaptive.answer, owner, spent, Option.elim_some]
    cases e : m.description with
    | none => exact congrArg (fun x => (none, m, x)) (note_nil B (some i)).symm
    | some p =>
      have : coins (oracle t.oracles) τ.1 (Model.round1 p (m.seed i) i).run = [τ.1.bytes] := by
        exact (coins_first _ _ (fun _ => _) (once_round1 p (m.seed i) i)).trans (congrArg (· :: []) (coin_B _))
      simp only [h, c, not_false_iff, if_true, if_false, value_map, value_drawn, this, Option.elim_some, Option.isSome_some]; rfl
  | deliver n r =>
    rw [k (by simp only [Model.Adaptive.answer]; repeat' split
              all_goals first | exact once_of_still (noDraw_map _ (still_drawn _ (calm_round ..).still)) | trivial)]
    congr 1; funext τ
    simp only [spent, note_nil, Model.Adaptive.answer]
    split
    · rename_i p j a e1 e2
      rw [at_deliver _ _ _ n r p j a e1 e2, if_pos (h j (by simp [owner, e2])), value_map, value_drawn,
        coins_still _ _ _ (calm_round ..).still, ← run_still t.oracles τ.1 (calm_round ..)]
      simp only [show B.note j [] = B from note_nil B (some j)]; rfl
    · rename_i no
      simp only [answerAt, Model.answer]; rfl
  | recover i r =>
    have h := h i rfl
    rw [k (by simp only [Model.Adaptive.answer]; repeat' split
              all_goals first | exact once_of_still (noDraw_map _ (still_drawn _ (calm_recover ..).still)) | trivial)]
    congr 1; funext τ
    simp only [spent, note_nil, Model.Adaptive.answer]
    cases e : m.description with
    | none => simp only [answerAt, Model.answer, e]; rfl
    | some p =>
      rw [at_recover _ _ _ i r p e, if_neg (c i)]
      simp only [h, not_false_iff, if_true, value_map, value_drawn, coins_still _ _ _ (calm_recover ..).still,
        ← run_still t.oracles τ.1 (calm_recover ..), e, show B.note i [] = B from note_nil B (some i)]
      rfl
  | ack i gid =>
    have h := h i rfl
    rw [k (by simp only [Model.Adaptive.answer]; split
              all_goals first | exact once_map (once_drawn _ (once_early once_sample fun _ => (calm_sign ..).still)) | trivial)]
    congr 1; funext τ
    rw [at_ack, if_neg (c i)]
    simp only [Model.Adaptive.answer, h, not_false_iff, if_true, value_map, value_drawn, coins_bind, coins_sample, coin_B, value_bind,
      value_sample, coins_still _ _ _ (calm_sign ..).still, ← run_still t.oracles τ.1 (calm_sign ..)]
    rfl
  | request n y =>
    have o : Once Seed (Model.Adaptive.answer tests (.move (.request n y)) (m, B)) := by
      simp only [Model.Adaptive.answer]; repeat' split
      all_goals first
        | exact once_map (once_drawn _ (once_via (fun x => by cases x <;> first | exact noDraw_call _ | exact noDraw_pure _) (once_session _ _ _ _)))
        | trivial
    rw [law_once t o, ← unif_snd, PMF.map_comp]
    congr 1; funext τ
    cases e : m.processes[n]? with
    | none => rw [at_request_none _ _ _ n y e]; simp only [Model.Adaptive.answer, owner, e, comp_def]; rfl
    | some x =>
      rw [at_request _ _ _ n y x.1 x.2 e]
      simp only [Model.Adaptive.answer, owner, e, comp_def, h x.2.i (by simp [owner, e]), not_false_iff, if_true, value_map, value_drawn,
        coins_session t.oracles τ m n]
      rfl
end Rime.Mldsa87.MaskedForm.Tie.Adaptive
