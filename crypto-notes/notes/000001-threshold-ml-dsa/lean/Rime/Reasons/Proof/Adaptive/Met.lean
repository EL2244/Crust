import Rime.Reasons.Proof.Adaptive.Seize
import Rime.Reasons.Witness.Frame
import Rime.Reasons.Witness.Met
import Rime.Witness.Adaptive.Met
open Common.Hop Rime.Model Rime.Model.Adaptive Rime.Reasons.Witness Rime.Witness
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
open Rime.Model.Adaptive (Act)
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {α : Type}

theorem take_calls (l : List (Fin ρ.n)) : Law.Calls Sum.isLeft (takeAll (Φ := Φ) l) 0 ∧
    Law.Calls (!Sum.isLeft ·) (takeAll (Φ := Φ) l) l.length := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons j l ih => exact ⟨⟨le_rfl, fun _ => ih.1⟩, ⟨Nat.succ_pos _, fun _ => ih.2⟩⟩
theorem seize_calls {B : Reasons.Player Φ (Option Why) α} {q} (c : ∀ i, Law.Calls Sum.isLeft (B i) q) (i) :
    Law.Calls Sum.isLeft (seize B i) q :=
  calls_le (take_calls _).1 (fun _ => calls_via (k := 1) (c _) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem seize_sends {B : Reasons.Player Φ (Option Why) α} {N} (c : Sends Sum.isLeft B N) :
    Sends Sum.isLeft (seize B) (W.C.toList.length + N) := fun _ =>
  calls_le (take_calls _).2 (fun _ => calls_via (k := 1) (c _) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem seize_foe (F : Reasons.QuantumAdversary Φ (Option Why)) {q d h} (c : F.Caps Sum.isLeft 1 q d h) :
    ∃ F' : QuantumAdversary Φ, F'.shadow = seize F.shadow ∧ F'.Caps Sum.isLeft 1 q d h ∧ ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) (W.C.toList.length + N) := by
  let g : (y : Φ.O ⊕ Move ρ W) → Unit → Prog (Φ.O ⊕ Adaptive.Act ρ W) (Replies Φ) (Reasons.Replies Φ (Option Why) y × Unit) :=
    fun y s => (·, s) <$> pass y
  have ora : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Replies Φ z → Reasons.Replies Φ (Option Why) y, Sum.isLeft z ∧
      g y s = .ask z fun r => .ret (m r, s) := by
    rintro (o | y) s u
    exacts [⟨.inl o, id, rfl, rfl⟩, by cases u]
  refine ⟨⟨F.S, F.start, fun vk => _root_.Quantum.after (takeAll W.C.toList) fun _ =>
    Hosted.tree g (fun a _ => .ret a) (F.tree fun j => if j ∈ W.C then none else vk j) ()⟩, funext fun vk => ?_, ⟨c.1, fun vk => ?_⟩,
    fun N hN vk => ?_⟩
  · refine (Hosted.after_shadow ..).trans (congrArg _ (funext fun _ => (Hosted.tree_shadow ..).trans ?_))
    rw [Hosted.serve_unit, map_bind']
    exact bind_pure _
  · refine Hosted.after_caps (take_calls _).1 fun _ => Hosted.tree_caps g (fun a _ => .ret a) ora ?_ (fun _ _ => trivial)
      (fun f s u => Hosted.plain_kept g ora f s 1 u) _ _ _ _ _ (c.2 _)
    rintro (o | y) s u
    exacts [(u rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  · show Law.Calls _ (_root_.Quantum.Tree.skel (_root_.Quantum.after ..)) _
    rw [_root_.Quantum.skel_after]
    refine calls_add (p := takeAll W.C.toList) (take_calls _).2 fun _ => Law.calls_mono (Lifting.under_skel g id
      (c := (!Sum.isLeft ·)) (a := 0) (w := 1) ?_ ?_
      (fun f s k => (Hosted.plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ ora f s 1 k).1) _ _ _ _ _ N (c.2 _) (hN _)) (by omega)
    all_goals rintro (z | y) s u <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact absurd rfl u | cases u
theorem uncut (x c) (k : Model.Counts) (least weak) (A : Player Φ (Output ρ W)) (hA : ∀ vk, Law.Calls Sum.isLeft (A vk) k.qH) :
    chance Φ x c k least weak A ≤ printed Φ x c k least weak A := by
  let Γ : Game (Model.Keys ρ W) (Replies Φ) (Output ρ W × ℕ) := Game.on Φ.ν (opening.via Φ.text) (host Φ x) fun f s =>
    (· && decide (f.2 ≤ k.qH)) <$> (Adaptive.final c k least weak f.1 s).via Φ.text
  have e : chance Φ x c k least weak A = Γ.chance fun vk => (·, 0) <$> A vk := by
    unfold chance game Γ
    rw [chance_on, chance_on]
    simp only [play, Adaptive.serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W) (n : ℕ) (s : State ρ W × Tab Φ.V) : Γ.fin (a, n) s =
      avg (lazy Φ.ν ((Adaptive.final c k least weak a s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, Γ, Game.on, raise_lower]
    rw [lazy_map, map_true]
  show _ ≤ Γ.chance _
  rw [e, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), valued, valued]
  refine avg_le_avg fun y _ => Adaptive.Meeting.val_uncut (p := Sum.isLeft) (N := k.qH) ?_ (A y.1.1) k.qH 0 _ (hA _) (by omega)
  intro a n (s : State ρ W × Tab Φ.V) l
  exact (fin a 0 s).le.trans (le_of_eq_of_le (by simp [l]) (fin a n s).ge)
theorem met : Met := by
  refine ⟨Witness.met.1, fun ρ hρ => ⟨Witness.met.2.1 ρ hρ, fun C h hc hh => ?_⟩⟩
  obtain ⟨W, hC, hW, -, -, ⟨C', ld, f⟩, hU, hw, hF⟩ := Witness.each_of (P := fun ρ W Φ x => #W.C < ρ.t →
      (∃ d, (Notion.hedged 0 d : Notion W.identity).Ok) ∧ ∀ least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧
      Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧ (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧
      (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧ 0 < chance Φ x ρ.t (counts ρ) least weak F.shadow ∧
      0 < printed Φ x ρ.t (counts ρ) least weak F.shadow) (fun ρ hρ C h _ hh Φ g st fo _ x few =>
    ⟨hedged_toy C h, fun least weak => by
      obtain ⟨F, N, caps, n, sk, q, p, pos, -⟩ := met_of st (met_toy hρ hh Φ g fo x least weak)
      obtain ⟨F', e, caps', sk'⟩ := seize_foe F caps
      have q' := seize_calls q
      have pos' := pos.trans_le (stronger ρ _ _ x ρ.t _ least weak _ st few)
      refine ⟨F', _, caps', e ▸ seize_sends n, sk' N sk, ?_⟩
      rw [e]
      exact ⟨q', ⟨p.1, (Pass.meets _ _ _ _ _).1 _ 1 q'⟩, pos', pos'.trans_le (uncut x _ _ least weak _ q')⟩⟩) ρ hρ C h hc hh
  have few : #W.C < ρ.t := hC ▸ hc
  exact ⟨W, _, hC, hW, hU, (hF.1 noTests few).1, hw, fitting ρ (Live.live_listed hρ) W f.sound f.small,
    fun x => (hF.1 x few).2, fun w u => ⟨fun whole x => ((hF.2 w u).1 whole x few).2, fun x => ((hF.2 w u).2.1 x few).2,
      fun x => ((hF.2 w u).2.2 x few).2⟩⟩
end Rime.Reasons.Adaptive
