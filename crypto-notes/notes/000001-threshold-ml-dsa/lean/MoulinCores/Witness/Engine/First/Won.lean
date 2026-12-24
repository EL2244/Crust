import MoulinCores.Witness.Engine.Runs.Won
import MoulinCores.Statement.Engine.First.Translator

/-! # The games of the first kind can be won -/
noncomputable section
namespace MoulinCores.Run.First.Won
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First MoulinCores.Witness
open Run.Honest (answered of_aside aside_sample)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
variable (F β B) in
/-- The forger that asks for the key and searches for its secret. -/
def thief : Player F Z β B (Bytes × Sig) := do
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B))
  match (← ask (.inr (.key ⟨{}, 0, 0, 0⟩)) : Option Public) with
  | some k => steal (fun x => ask (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)

theorem thief_wins (panel) (N : Counts) (ν) (E : First.Ports F C C' Q A Z β B) {Y : Type} (show' : Vec 5 ℤ → PMF Y) (W : Env Q A) :
    0.6 ≤ W.Pr (play panel N ν E show' fun _ => thief F β B) := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (hk : KeyTest key.2.1) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (aside (fun _ => unif Out) (aside Table.law (do
        let w ← sample (show' key.2.1)
        let ((msg, σ), s) ← ((fun _ => thief F β B) w).serve (σ := Home F C C') (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N ν E key x s) {}
        pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ s.base.desk.book.key ≠ none ∧ msg ∉ s.base.desk.book.signed)))) u).support) : r.1 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    rw [aside_sample, aside_sample, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨w, -, hr⟩ := hr
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via] at hr
    have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
      ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
    have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
    have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
    simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
    simp only [thief, serve_seq, serve_call, turn, common, Frame.turnWith, Frame.turn, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind, via_map,
      LawfulMonad.bind_assoc, pure_bind, via_pure, bind_map_left, _root_.map_bind, map_pure] at hr
    obtain ⟨x₀, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨x₁, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨x₂, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨x₃, -, hr⟩ := mem_lawWith_seq.1 hr
    simp only [via_accepts', outer, via_call, answered, accepts, verify_fixed, pure_bind] at hr
    simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure, outer,
      via_call, answered, map_pure] at hr
    rw [mem_lawWith_pure.1 hr]
    set_option maxRecDepth 20000 in exact ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩
  have e : (W.law (play panel N ν E show' fun _ => thief F β B)) True = mean (W.law (play panel N ν E show' fun _ => thief F β B)) ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 (keysPass.trans ?_)
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_mono _ fun u _ => ?_
  rw [mean_map, play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s.1)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2.1) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_mono _ fun key hs => ?_
  by_cases hk : KeyTest key.2.1
  · rw [ind_pos hk]; exact ((mean_congr _ fun r hr => ind_pos (one key hs hk u r hr)).trans (mean_const _ _)).ge
  · rw [ind_neg hk]; exact zero_le
/-- **Control.** Both games of the first kind can be won, for each sampler and each value shown first. -/
theorem both_won (panel) (N : Counts) (ν) (X : F.Rules C C') {Y : Type} (show' : Vec 5 ℤ → PMF Y) :
    0.6 ≤ onMessages panel N ν X show' (fun _ => thief F _ _) ∧ 0.6 ≤ onRuns panel N ν X show' (fun _ => thief F _ _) :=
  ⟨thief_wins .., thief_wins ..⟩

end MoulinCores.Run.First.Won
