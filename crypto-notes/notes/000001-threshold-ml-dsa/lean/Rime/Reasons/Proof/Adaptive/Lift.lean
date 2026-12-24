import Rime.Proof.Adaptive.CostFaces
import Rime.Proof.Adaptive.GuessBase
import Rime.Proof.Adaptive.LiftTree
import Rime.Proof.Game.Face
import Rime.Reasons.Proof.Adaptive.Cost
import Rime.Reasons.Statement.AdaptiveClaims
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Function Shared.Games Shared.GamesRime Common Quantum Rime.Model.Hosted
open Rime.Model.Adaptive (Act Kept seenCall maskWhole toFull maskFull)
open Rime.Model.Adaptive.Cost (perStep typed_one bytes_one full_thirty)
open Rime.Model.Adaptive.Lifting (under_skel under_bare under_live)
variable {ρ : Row} {W : World ρ.n}

theorem hosts : Host := by
  refine fun ρ W => ⟨fun x c k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun x c k least weak o => ?_,
    fun x c k least weak o => ?_, fun x c k least weak o => ⟨o, id, fun _ => rfl⟩, fun x c k least weak o => ?_⟩⟩
  · rcases o with y | rho
    exacts [⟨.o y, Whole.shown _ true y, fun _ => rfl⟩, ⟨.a rho, id, fun _ => rfl⟩]
  · rcases o with y | rho
    exacts [⟨.o y, Whole.shown _ false y, fun _ => rfl⟩, ⟨.a rho, id, fun _ => rfl⟩]
  · rcases o with p | y
    exacts [⟨.inl p, id, fun _ => rfl⟩, ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩]

theorem lifted_of (V : View ρ W) (e : ∀ cs, V.face.O → (V.low cs).O) (back : ∀ cs z, (V.low cs).Rep (e cs z) → V.face.Rep z)
    (tr : ∀ cs (z : Ora (signer ρ (recast W cs))), Prog (V.low cs).O (V.low cs).Rep z.Ans)
    (htr : ∀ cs z, Law.Calls (fun _ => true) (tr cs z) V.reads)
    (E : ∀ cs, V.face.O ⊕ Act ρ W → (V.low cs).O ⊕ Act ρ (recast W cs))
    (B : ∀ cs y, Replies (V.low cs) (E cs y) → Replies V.face y)
    (run : ∀ x cs A, V.reduce x cs A = guess (tr cs) x fun vk =>
      Moves.mvOut cs <$> (A vk).via fun y => .ask (E cs y) fun r => .ret (B cs y r))
    (ora : ∀ x cs z k, (fun r => (B cs (.inl z) r.1, r.2)) <$> reach (tr cs) x (E cs (.inl z)) k =
      .ask (.inl (e cs z)) fun r => .ret (back cs z r, k))
    (msg : ∀ cs y, ∃ y', E cs (.inr y) = .inr y') : Lifted V e back := by
  intro x cs
  let h : (y : V.face.O ⊕ Act ρ W) → Adaptive.Kept ρ (recast W cs) →
      Prog ((V.low cs).O ⊕ Move ρ (recast W cs)) (Reasons.Replies (V.low cs) (Option Why)) (Replies V.face y × Adaptive.Kept ρ (recast W cs)) :=
    fun y k => (fun r => (B cs y r.1, r.2)) <$> reach (tr cs) x (E cs y) k
  have one : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Reasons.Replies (V.low cs) (Option Why) z → Replies V.face y,
      Sum.isLeft z ∧ h y s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s u
    exacts [⟨.inl (e cs z), back cs z, rfl, ora x cs z s⟩, by cases u]
  have cost {m : _ → Bool} {a b : Bool} (ha : ∀ o, m (.inl o) = a) (hb : ∀ y, m (.inr y) = b) :
      (∀ y s, Sum.isLeft y → Law.Calls m (h y s) a.toNat) ∧
      ∀ y s, ¬ Sum.isLeft y → Law.Calls m (h y s) (a.toNat * (V.reads * perStep ρ (recast W cs)) + b.toNat) := by
    constructor
    · intro y s u
      obtain ⟨z | z, g, l, q⟩ := one y s u
      · rw [q]; exact ⟨by rw [ha], fun _ => trivial⟩
      · cases l
    · rintro (z | y) s u
      · exact (u rfl).elim
      · obtain ⟨y', q⟩ := msg cs y
        refine Law.calls_map.2 ?_
        have all (v) (q : v = Sum.inr y') : Law.Calls m (reach (tr cs) x v s)
            (a.toNat * (V.reads * perStep ρ (recast W cs)) + b.toNat) := q ▸ reach_calls x (htr cs) ha hb y' s
        exact all _ q
  have left := cost (m := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := cost (m := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  have first (vk) := start_calls (htr cs) (c := Sum.isLeft) (a := true) (fun _ => rfl) vk
  have quiet (vk) := start_calls (htr cs) (c := (!Sum.isLeft ·)) (a := false) (fun _ => rfl) vk
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right first quiet
  have runs (A : Player V.face (Output ρ W)) (vk) : V.reduce x cs A vk =
      start (tr cs) vk >>= fun z => (A z.1).serve h z.2 >>= fun r => .ret (Moves.mvOut cs r.1) := by
    rw [run]
    symm
    refine congrArg _ (funext fun z => ?_)
    rw [Adaptive.serve_map, Small.serve_renamed, map_map']
    rfl
  refine ⟨_, start (tr cs), h, fun a _ => .ret (Moves.mvOut cs a), runs, pointwise_one h one, fun F q d n c => ?_⟩
  have plain f s (u : Law.Plain Sum.isLeft f 1) := plain_kept (γ := F.S.V) (o := Sum.isLeft) (o' := Sum.isLeft) h one f s 1 u
  have own (N) : V.reads * perStep ρ (recast W cs) + (1 * n + V.reads * perStep ρ (recast W cs) * N) ≤ n + V.own N := by
    show _ ≤ n + V.reads * (perStep ρ (recast W cs) * (N + 2))
    ring_nf; omega
  let t (vk : Model.Keys ρ (recast W cs)) := _root_.Quantum.after (S := F.S) (start (tr cs) vk) fun z => Lifting.under h (Moves.mvOut cs) (F.tree z.1) z.2
  have calls (N) (hN : Sends Sum.isLeft (fun i => (F.tree i).skel) N) (i) : Law.Calls Sum.isLeft (t i).skel (n + V.own N) := by
    rw [skel_after]
    exact calls_le (first i) (fun z => under_skel h _ left.1 left.2 (fun f s u => (plain f s u).1) _ z.2 q d n N (c.2 _) (hN _))
      (own N)
  have bare (i) : (t i).Caps (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 :=
    caps_after_none fun z => under_bare h _ plain _ _ _ _ _ (c.2 _)
  refine ⟨funext fun i => ?_, ⟨c.1, bare⟩, fun N hN i => ?_, fun N hN => ⟨fun i => ?_, ⟨c.1, fun i => caps_of_skel (bare i) (calls N hN i)⟩,
    fun enc enc' code u => ⟨u.1, fun i => caps_of_skel (m := 0) (o := fun _ => false)
      (caps_after_none fun z => under_bare h _ (fun f s k => ?_) _ _ _ _ _ (u.2 _)) (calls N hN i)⟩⟩⟩
  · exact (after_shadow ..).trans ((congrArg _ (funext fun z => tree_shadow ..)).trans (runs F.shadow i).symm)
  · refine Tree.Live.mono (live_after (e := 1 * n + V.reads * perStep ρ (recast W cs) * N)
      (Law.spends_of_calls (first i) le_rfl fun z m _ => ?_)) (own N)
    exact (under_live h _ left.1 left.2 (fun f s u => (plain f s u).1) _ z.2 q d n N _ (c.2 _) (hN _)).mono (Nat.le_add_left ..)
  · show Law.Calls _ (t i).skel N
    rw [skel_after]
    exact calls_le (quiet i) (fun z => under_skel h _ right.1 right.2 (fun f s u => (plain f s u).1) _ z.2 q d n N (c.2 _) (hN _))
      (by omega)
  · obtain ⟨z | y, k, rfl⟩ := k
    · have : (Prog.ask (R := Replies V.face) (.inl z) fun r => .ret (enc (.inl z) r)).serve h s =
          .ask (.inl (e cs z)) fun r => .ret (enc (.inl z) (back cs z r), s) := by
        rw [Prog.serve, show h (.inl z) s = _ from ora x cs z s]; rfl
      unfold Hosted.Kept; rw [this]
      exact ⟨rfl, .inl (e cs z), rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
    · cases k

theorem carry_seen {O O' : Type} {Rep : O → Type} {Rep' : O' → Type} (e : O → O') (back : (o : O) → Rep' (e o) → Rep o) (cs)
    (A : Model.Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) (Output ρ W)) :
    carry cs (seenBy e back A) = fun vk => Moves.mvOut cs <$> (A vk).via fun y =>
      .ask (Moves.carryCall cs (seenCall e y)) fun r => .ret (seenBack e back y (carryBack cs _ r)) :=
  funext fun _ => congrArg (Moves.mvOut cs <$> ·) (Small.via_via ..)

theorem lifts : Lifts := fun _ _ =>
  ⟨lifted_of _ _ _ (fun _ z => call z) (fun _ => typed_one) (fun cs => Moves.mvCall cs) (fun cs => backCall cs)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => ⟨_, rfl⟩,
  fun w => ⟨lifted_of (strings w) _ _ (fun cs => (code (Moves.wire cs w)).text) (fun _ => bytes_one _)
      (fun cs => Moves.carryCall cs) (fun cs => carryBack cs) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => ⟨_, rfl⟩,
    lifted_of (cutStrings w) _ _ (fun cs => (code (Moves.wire cs w)).text) (fun _ => bytes_one _)
      (fun cs y => Moves.carryCall cs (seenCall id y)) (fun cs y r => seenBack id (maskWhole (code w)) y (carryBack cs _ r))
      (fun x cs A => congrArg (guess (Φ := bytes _ true) _ x) (carry_seen id (maskWhole (code w)) cs A))
      (fun _ _ _ _ => rfl) fun _ _ => ⟨_, rfl⟩,
    lifted_of (streams w) _ _ (fun cs => Shake.text (code (Moves.wire cs w))) (fun _ => full_thirty _)
      (fun cs => Moves.carryCall cs) (fun cs => carryBack cs) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => ⟨_, rfl⟩,
    lifted_of (cutStreams w) _ _ (fun cs => Shake.text (code (Moves.wire cs w))) (fun _ => full_thirty _)
      (fun cs y => Moves.carryCall cs (seenCall toFull y))
      (fun cs y r => seenBack toFull (maskFull (code w)) y (carryBack cs _ r))
      (fun x cs A => congrArg (guess (Φ := Shake.full _) _ x) (carry_seen toFull (maskFull (code w)) cs A))
      (fun _ _ _ _ => rfl) fun _ _ => ⟨_, rfl⟩⟩⟩
end Rime.Reasons.Adaptive
