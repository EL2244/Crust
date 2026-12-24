import Glaze.Finer.Game.Proof.Generated.WireSealsFoldsWork
import Glaze.Finer.Game.Proof.Generated.WireSealsBase
import Glaze.Finer.Game.Proof.Generated.WireSealsStock
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFolds` for cells of 11 bits and more signers.
/-! # The last mode of the desk is the simulator beside the inner game -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
open Gyre.Links (dist)
namespace Fold
variable {Γ : Setting} {α β : Type} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z : Stock π R₀} {test : Pair → Prop} {n : Numbers} {Qr : ℕ}
variable {d : Desk π test} {F : Firsts Γ}

variable (C) in
/-- The relation after a move. -/
def Over (a : (α × Desk π test) × Tabs Γ) (r : (α × Log (scheme₆ π test) × Bench π) × Config (scheme₅ Γ test) × Tab (Hashes₅ Γ)) : Prop :=
  a.1.2.clash ∨ ∃ F, r = ((a.1.1, a.1.2.log, bench a.1.2 a.2.six F), a.1.2.game, a.2.five) ∧ Bad C a.1.2.game.log ∧ Fits C a.1.2.first F a.1.2.seen
theorem desk_sim (h : Fits C d.first F d.seen) (b : Bad C d.game.log) (x t) :
    Sim C z (desk C n Qr 2 z x d) t (lawWith (inner R₀ test n Qr) (wirer R₀ C test n Qr z x (d.log, bench d t.six F)) (d.game, t.five)) (Over C) := by
  have pub (y : Ora₆ Γ.ρ) {s} (h : Fits C d.first F s) (t : Tabs Γ) : Sim C z ((·, { d with seen := s }) <$> ask (.pub y)) t
      (lawWith (inner R₀ test n Qr) ((fun r => (r.1, d.log, r.2)) <$> (bench d t.six F).read y) (d.game, t.five)) (Over C) := by
    rw [lawWith_map]
    refine .map ((read_sim y t _ (lawWith_call ..)).mono ?_)
    rintro a _ ⟨rfl, e⟩; exact .inr ⟨F, by rw [← e]; rfl, b, h⟩
  rcases x with (y | ⟨v, a, a', lo, hi⟩ | ⟨κ, U⟩ | ⟨κ, v, a, a'⟩) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · refine .of_law (l := ro laws₅ y t.five) (f := fun r => ((r.1, d), { t with five := r.2 }))
      (g := fun r => ((r.1, d.log, bench d t.six F), d.game, r.2)) ?_ ?_ fun _ => .inr ⟨F, rfl, b, h⟩
    · simp only [desk, lawWith_map, ask, lawWith_call, low, PMF.map_comp]; rfl
    · simp only [wirer, lawWith_map, lawWith_call, Common.under, Model.answer, PMF.map_comp]; rfl
  · exact pub _ h t
  · exact pub _ h t
  · unfold desk wirer
    dsimp only
    generalize (if a ∈ C then (a', a) else (a, a')) = p
    obtain ⟨i, l⟩ := p
    dsimp only
    have h' : Fits C d.first F (insert (i, (v i).digest) d.seen) := ⟨h.some, h.none, h.once, fun _ _ _ g => mem_insert_of_mem (h.seen _ _ _ g)⟩
    split
    next c =>
      rw [lawWith_seq]
      refine (mixed_sim h c.2.1 c.2.2 v t _).bind ?_
      rintro ⟨κ', t'⟩ _ ⟨rfl, e⟩
      dsimp only at e ⊢
      rw [← e]
      by_cases q : κ' = some κ
      · rw [if_pos ⟨le_rfl, q⟩, if_pos q, lawWith_map, askAs, lawWith_call, law_askAs b (by simpa using c.2.2), PMF.map_comp]
        exact .of_law (law_ideal ..) rfl fun _ => .inr ⟨F, rfl, b, h'⟩
      · rw [if_neg (fun g => q g.2), if_neg q]; exact pub _ h' t'
    · simp only [pure_bind, reduceCtorEq, and_false, if_false]; exact pub _ h' t
  · unfold desk wirer
    dsimp only
    split
    next c =>
      rw [if_pos (by exact c), lawWith_map]
      refine .map ((working_sim h b c.1 run x t).mono ?_)
      rintro a _ (g | ⟨F', rfl, g⟩)
      · exact .inl g
      · exact .inr ⟨F', rfl, g⟩
    next c => rw [if_neg (by exact c)]; exact .pure (.inr ⟨F, rfl, b, h⟩)
  · exact .pure (.inr ⟨F, rfl, b, h⟩)
  · unfold desk wirer
    dsimp only
    split
    next hc =>
      have own (x : Ask₆ π) : Sim C z ((fun r => (some r.1, { d with register := r.2 })) <$> register (· ∈ C) c x d.register) t
          (lawWith (inner R₀ test n Qr) ((fun r => (some r.1, d.log, { bench d t.six F with register := r.2 })) <$> register (· ∈ C) c x d.register)
            (d.game, t.five)) (Over C) :=
        .of_law (l := dist (register (· ∈ C) c x d.register)) (by rw [lawWith_map, law_register, PMF.map_comp]) (by rw [lawWith_map, law_register, PMF.map_comp]; rfl)
          fun _ => .inr ⟨F, rfl, b, h⟩
      cases x with
      | coins a y =>
        dsimp only
        split
        next m =>
          rw [if_pos (by exact m), lawWith_map, lawWith_call, law_askAs b hc, PMF.map_comp]
          exact .of_law ((lawWith_map ..).trans (by rw [law_ideal]; exact PMF.map_comp ..)) rfl fun _ => .inr ⟨F, rfl, b, h⟩
        next m => rw [if_neg (by exact m)]; exact own _
      | _ => exact own _
    · exact .pure (.inr ⟨F, rfl, b, h⟩)
theorem Sim.of_leaves {p : OnChan Γ α} {t} {μ : PMF β} {P : α × Tabs Γ → β → Prop} {S : α → Prop} (h : Leaves S p) (i : ∀ a b, S a.1 → P a b) :
    Sim C z p t μ P := fun _ _ _ l => mean_le _ fun a m => le_mean _ fun b _ => l a b (i a b (lawWith_leaves h t a m))
theorem serve_sim (p : Prog (Move (scheme₆ π test)) Move.Reply α) (h : Fits C d.first F d.seen) (b : Bad C d.game.log) (t) :
    Sim C z (p.serve (desk C n Qr 2 z) d) t (lawWith (inner R₀ test n Qr) (p.serve (wirer R₀ C test n Qr z) (d.log, bench d t.six F)) (d.game, t.five))
      (Over C) := by
  induction p using Prog.induction_do generalizing d F t with
  | hp a => exact .pure (.inr ⟨F, rfl, b, h⟩)
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    refine Sim.bind (P := fun a r => a = (r, t)) (.of_law (l := l) rfl (PMF.map_id l).symm fun _ => rfl) ?_
    rintro _ r rfl; exact ih r h b t
  | hc x k ih =>
    simp only [serve_seq, serve_call, lawWith_seq]
    refine (desk_sim h b x t).bind ?_
    rintro a _ (g | ⟨F', rfl, g⟩)
    · exact .of_leaves (serve_clash C n Qr 2 z _ g) fun _ _ => .inl
    · exact ih _ g.2 g.1 _
theorem hash_sim (p : Prog (Hash₅ Γ) (Hashes₅ Γ) α) (t : Tabs Γ) :
    Sim C z (p.via fun y => ask (.hash y)) t (lawWith (ro laws₅) p t.five) fun a r => a.1 = r.1 := by
  induction p using Prog.induction_do generalizing t with
  | hp a => exact .pure rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample]
    refine Sim.bind (P := fun a r => a = (r, t)) (.of_law (l := l) rfl (PMF.map_id l).symm fun _ => rfl) ?_
    rintro _ r rfl; exact ih r t
  | hc x k ih =>
    rw [via_bind, via_call, lawWith_call_seq]
    refine Sim.bind (P := fun a r => a = (r.1, { t with five := r.2 })) (.of_law (lawWith_call ..) (PMF.map_id _).symm fun _ => rfl) ?_
    rintro _ r rfl; exact ih r.1 { t with five := r.2 }

variable (C n Qr z) in
/-- The simulator on the stock `z`. -/
def wiringOn (A : Adversary (scheme₆ π test) (Claimed π)) : On₅ Γ test (Ident Γ.ρ × Bytes × Sig) := do
  let ((x, _, M, σ), _) ← (A (given₆ C test z)).serve (wirer R₀ C test n Qr z) (⟨(), C.toList.map .corrupt⟩, { register := { keys := z.public } })
  let _ ← forMembers C none fun l => askAs l (.sign (.inr x))
  pure (x, M, σ)
theorem run_le (R : ℕ) (A : Adversary (scheme₆ π test) (Claimed π)) :
    mean (lawWith (low C 4 z) (run C n Qr R A 2 z fun won clash _ => won ∧ ¬ clash) {}) (fun r => ind r.1) ≤
    mean (lawWith (inner R₀ test n Qr) (wiringOn C z n Qr A) ((start C z).game, fun _ => none)) fun r =>
      mean (lawWith (ro laws₅) (forged R r.1 r.2.1) r.2.2) fun r => ind r.1 := by
  rw [← mean_bind]
  refine (?_ : Sim C z _ _ _ fun a r => a.1 → r.1) _ _ (fun a y t => mean_const _ (ind a)) fun _ _ => ind_mono
  unfold run wiringOn
  rw [lawWith_seq, PMF.bind_bind]
  have b : Bad C (start (test := test) C z).game.log := by funext l; simp [start, Log.Corrupt]
  refine (serve_sim (d := start C z) (F := fun _ => none) _ ⟨nofun, fun _ _ => rfl, nofun, nofun⟩ b {}).bind ?_
  rintro ⟨⟨⟨x, sigs, M, σ⟩, d⟩, t⟩ _ (g | ⟨F, rfl, b, -⟩)
  · exact .of_leaves (S := Not) (WireService.leaves_bind (WireService.leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ c => c.2 g)
      fun _ _ c a => (c a).elim
  obtain ⟨v, e⟩ := law_enter (R₀ := R₀) (n := n) (Qr := Qr) b (fun _ => .inr x) t.five
  dsimp only
  rw [lawWith_seq, e, PMF.pure_bind, lawWith_pure, PMF.pure_bind]
  unfold forged
  dsimp only
  rw [lawWith_seq]
  have s := hash_sim (C := C) (z := z) (onOracles (Ans := Ora₅.Ans) (accepts (world₃ Γ).hash 55 x.k.pk M σ)) t
  rw [onOracles, via_via] at s
  erw [via_accepts'] at s
  refine s.bind ?_
  rintro ⟨ok, t'⟩ ⟨_, _⟩ rfl
  refine .pure fun ⟨⟨w₁, w₂, w₃⟩, _⟩ => ⟨w₁, fun l => ?_, w₃⟩
  show _ ∈ ite _ _ _
  split
  · exact Set.mem_insert ..
  next c => exact w₂ l c
end Fold

theorem folds : Folds := fun Γ π test C n Qr R R₀ A _ _ => by
  have e : (world₃ Γ).env = Env.random fun y => laws₅ (.inl y) := congrArg Env.random (by funext y; rcases y with _ | (_ | _) | _ <;> rfl)
  beta_reduce
  unfold generated World.Pr Env.Pr
  rw [← mean_ind_true, e]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (le_trans ?_ (Fold.mean_aside laws₅ _ ind).ge)
  simp only [Model.game, Model.play, pure_bind, mean_lawWith_seq, mean_lawWith_serve]
  show _ ≤ mean (lawWith (Fold.inner R₀ test n Qr) (closed (stock π R₀) >>= fun z => Fold.wiringOn C z n Qr A) _) _
  rw [mean_lawWith_seq, Fold.law_closed, mean_map, ← stocks_eq, mean_stocks]
  exact mean_mono _ fun z _ => mean_mono _ fun u _ => Fold.run_le (z := rekey z u) R A

end Glaze.Game.Generated.Seal
