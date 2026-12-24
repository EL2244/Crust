import Glaze.Finer.Game.Proof.Generated.WireSealsUnfoldsStep
-- A copy of `Glaze.Game.Proof.Generated.WireSealsUnfolds` for cells of 11 bits and more signers.
/-! # The client over the ideal service, written flat -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed closed_serve pr_closed)
open WireService
open Common.Subgaussian (pi)
open scoped ENNReal
namespace Unfold
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {z z' : Stock π R₀}
  {list : Party Γ.ρ → π.sig.PK × π.kem.EK → π.sig.PK × π.kem.EK} (n : Numbers) (Qr R : ℕ)

/-- The state of the flat game. -/
def flat (u : Config (remote R₀ test C list) × Texts Γ) : Real π test := ⟨logOf u.1.log, fun i => (u.1.state i).2, u.1.shared, u.2⟩
variable (C) in
/-- The flat game, with the empty draw of each step. -/
def slow (z : Stock π R₀) : (x : Move (scheme₆ π test)) → Real π test → On₆ Γ (x.Reply × Real π test)
  | .step i run x, g => if Admits C test n Qr R₀ g.log i run x then sample (pure ()) >>= fun _ => really C test n Qr z (.step i run x) g else pure (none, g)
  | x, g => really C test n Qr z x g
theorem slow_same (x : Move (scheme₆ π test)) (g) : (slow C n Qr z x g).Same (really C test n Qr z x g) := by
  cases x with
  | step i run x =>
    simp only [slow]; split
    · exact .sample_const _ _
    next k => exact .of_eq (by simp only [really, if_neg k])
  | _ => exact .of_eq rfl
theorem slow_keeps (x : Move (scheme₆ π test)) (g : Real π test) (h : ∀ i, g.log.Corrupt i ↔ i ∈ C) :
    Leaves (fun r => ∀ i, r.2.log.Corrupt i ↔ i ∈ C) (slow C n Qr z x g) := by
  cases x with
  | oracle y => exact leaves_map (leaves_all _ fun _ => h)
  | corrupt i => exact h
  | ideal c y =>
    simp only [slow, really]; split
    · exact leaves_map (leaves_all _ fun _ => h)
    · exact h
  | step i run y =>
    simp only [slow, really]; split
    · exact fun _ => leaves_map (leaves_all _ fun _ l => by simpa [Log.Corrupt, Log.add] using h l)
    · exact h
theorem answer_flat (a : Agree C z z') (x : Move (scheme₆ π test)) (u : Config (remote R₀ test C list) × Texts Γ)
    (h : ∀ i, (flat u).log.Corrupt i ↔ i ∈ C) :
    (fun r => (r.1, flat r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C list x).serve
      (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2) = slow C n Qr z' x (flat u) := by
  have e : u.1.log.Corrupt = (· ∈ C) := funext fun i => propext (by rw [← corrupt_logOf]; exact h i)
  cases x with
  | oracle y => simp only [relayed, serve_call, Model.answer, serve_map, ideal, beneath, Functor.map_map, slow, really]
  | corrupt i => simp only [relayed, serve_call, Model.answer, modelOn, Model.static, false_and, if_false]; rfl
  | ideal c y =>
    simp only [relayed, serve_call, Model.answer, e, slow, really]; split
    · simp only [serve_map, serve_register, Functor.map_map]; rfl
    · rfl
  | step i run y =>
    have adm : Admits C test n Qr R₀ (flat u).log i run y ↔ i ∉ C ∧ (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).allows u.1.log i run y ∧
        (y.isLeft → ∀ t, ¬ u.1.log.Started i run t) := by simp only [Admits, flat, allows_logOf, started_logOf]
    simp only [relayed, serve_call, Model.answer, e, slow, really]
    by_cases k : Admits C test n Qr R₀ (flat u).log i run y
    · rw [if_pos (adm.1 k), if_pos k, if_pos k]
      simp only [serve_seq, serve_sample, bind_map_left, map_bind]
      refine congrArg _ (funext fun v => ?_)
      erw [step_eq a k.1]
      simp only [bind_map_left, serve_pure, map_pure, bind_pure_comp, Functor.map_map]
      congr 1; funext r
      simp only [flat]
      congr 2
      funext l
      by_cases c : l = i
      · subst c; simp
      · simp [c]
    · rw [if_neg fun c => k (adm.2 c), if_neg k]; rfl
/-- The goal, as the client reads it. -/
def goal (z : Stock π R₀) (a : Claimed π) (g : Real π test) : On₆ Γ Prop := do
  pure ((← accepts (fun b => call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))) 55 a.1.k.pk a.2.2.1 a.2.2.2) ∧
    (∀ l, if l ∈ C then π.checks (g.register.keys l).1 (π.text (l, .inr a.1)) (a.2.1 l) else
      π.checks (z.id l).1 (π.text (l, .inr a.1)) (a.2.1 l) ∧ (l, π.text (l, .inr a.1)) ∈ g.signed) ∧ #(numbered (unsigned g.log)) ≤ R ∧
    ∀ i run r, g.log.Started i run (.sign r) → (plainRequest r).share = holding a.1.k → r.msg ≠ a.2.2.1)
theorem goal_flat (a : Agree C z z') (y : Claimed π) (u : Config (remote R₀ test C list) × Texts Γ) :
    Prod.fst <$> (forgedOn (checkBy C) R y u.1).serve (ideal C z) u.2 = goal (C := C) R z' y (flat u) := by
  obtain ⟨x, sigs, M, σ⟩ := y
  have e : accepts (fun b => passed (π := π) R₀ (.inl (.inl (.inl b)))) 55 x.k.pk M σ =
      (accepts (fun b => call (R := Hashes₆ Γ) (.inl (.inl (.inl b)))) 55 x.k.pk M σ).via (passed R₀) := by
    simp only [via_accepts', via_call]
  simp only [forgedOn, serve_seq, serve_each_pure fun l => check_eq a l _ _ _ _, pure_bind, e, goal, flat, unsigned_logOf, started_logOf]
  erw [passed_beneath]
  simp only [bind_map_left, serve_pure, map_bind, map_pure]
theorem started_unsigned {w : Log (scheme₆ π test)} {i run t} (h : (unsigned w).Started i run t) : w.Started i run t := by
  obtain ⟨o, notes, h⟩ := h
  obtain ⟨e, h, he⟩ := List.mem_map.1 h
  rcases e with ⟨l, run', t' | y, out, notes'⟩ | l
  · cases he; exact ⟨_, _, h⟩
  · cases y <;> cases he
  · cases he
variable (A : Adversary (scheme₆ π test) (Claimed π))
/-- The client over the service is the flat game on the keys that it draws for corrupt parties. -/
theorem client_flat (z : Stock π R₀) : Prod.fst <$> ((modelOn test (passed R₀) (byService C) (fun i k => if i ∈ C then k else z.public i) R₀ n.Qa n.Qs Qr).game C
      (forgedOn (checkBy C) R) fun x => (A x).via (relayed R₀ test C _)).serve (ideal C z) [] = (do
    let id ← closed (each _ fun _ => π.sig.keygen); let kem ← closed (each _ fun _ => π.kem.keygen)
    let y := (((), fun i => (((id i).2, (kem i).2), (fun _ => (none, {}), fun _ => none), fun _ => {}, 0),
      { keys i := if i ∈ C then ((id i).1, (kem i).1) else z.public i }) : Unit × (Party Γ.ρ → (scheme₆ π test).State) × Register π)
    (A ((), fun i => if i ∈ C then some (y.2.1 i) else none)).serve (fun x (u : Config (remote R₀ test C fun i k => if i ∈ C then k else z.public i) × Texts Γ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C _ x).serve (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2)
      (⟨⟨(), C.toList.map .corrupt⟩, y.2.1, y.2.2⟩, []) >>= fun r => Prod.fst <$> (forgedOn (checkBy C) R r.1 r.2.1).serve (ideal C z) r.2.2) := by
  have cl {β : Type} (p : Prog Empty Nil β) : (each Γ.ρ.N fun _ => (closed p : OnService π R₀ β)) = closed (each _ fun _ => p) := by
    simp only [closed, via_each]
  simp only [Model.game, Model.play, bind_assoc, pure_bind, cl, serve_seq, closed_serve, bind_map_left, map_bind, serve_via]
  refine congrArg _ (funext fun id => congrArg _ (funext fun kem => ?_))
  rw [serve_serve_pair, bind_map_left]
theorem played_below (a : Agree C z z') {id : Party Γ.ρ → π.sig.PK × π.sig.SK} {kem : Party Γ.ρ → π.kem.EK × π.kem.DK}
    (hi : ∀ i ∈ C, z'.id i = id i) (hk : ∀ i ∈ C, z'.kem i = kem i) :
    let y := (((), fun i => (((id i).2, (kem i).2), (fun _ => (none, {}), fun _ => none), fun _ => {}, 0),
      { keys i := if i ∈ C then ((id i).1, (kem i).1) else z.public i }) : Unit × (Party Γ.ρ → (scheme₆ π test).State) × Register π)
    ((A ((), fun i => if i ∈ C then some (y.2.1 i) else none)).serve (fun x (u : Config (remote R₀ test C fun i k => if i ∈ C then k else z.public i) × Texts Γ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((relayed R₀ test C _ x).serve (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).answer u.1).serve (ideal C z) u.2)
      (⟨⟨(), C.toList.map .corrupt⟩, y.2.1, y.2.2⟩, []) >>= fun r => Prod.fst <$> (forgedOn (checkBy C) R r.1 r.2.1).serve (ideal C z) r.2.2).Below
    (real C test n Qr R A z') := by
  intro y
  rw [serve_abs_inv flat (I := fun g => ∀ i, g.log.Corrupt i ↔ i ∈ C) (answer_flat n Qr a) (slow_keeps n Qr)
    (f' := fun r => goal (C := C) R z' r.1 r.2) (fun y u _ => goal_flat R a y u) _ (fun i => by simp [flat, logOf, Log.Corrupt])]
  have e₁ : (((), fun i => if i ∈ C then some (y.2.1 i) else none) : Unit × (Party Γ.ρ → Option (scheme₆ π test).State)) = given₆ C test z' := by
    unfold given₆; congr 1; funext i
    by_cases c : i ∈ C
    · simp only [if_pos c, hi i c, hk i c, y]
    · simp only [if_neg c]
  have e₂ : y.2.2 = { keys := z'.public } := by
    simp only [y]; congr 1; funext i
    by_cases c : i ∈ C
    · simp only [if_pos c, Stock.public, hi i c, hk i c]
    · simp only [if_neg c, Stock.public, a.id i c, a.kem i c]
  rw [e₁, e₂]
  refine (Prog.Below.of_same ((Prog.Same.serve_host (A _) (slow_same n Qr) _).left _)).trans ?_
  simp only [flat, logOf, List.map_map]
  refine Prog.Below.right _ fun r => Prog.Below.right _ fun ok => Prog.Below.pure fun h => ⟨h.1, fun l hl => ?_, h.2.2.1, fun i run t s => h.2.2.2 i run t (started_unsigned s)⟩
  have := h.2.1 l
  rw [if_neg hl] at this; exact this.2
end Unfold

theorem unfolds : Unfolds := by
  intro Γ π test C n Qr R R₀ A _ _
  let F (z : Stock π R₀) := mean (lawWith (ro laws₆) (real C test n Qr R A z) fun _ => none) fun r => ind r.1
  have draw {β : Type} (p : Prog Empty Nil β) (f : β → On₆ Γ Prop) :
      (Env.random laws₆).law (closed p >>= f) = (dist p).bind fun a => (Env.random laws₆).law (f a) :=
    (((closed_same p).left f).env_law _).trans (Env.law_sample_seq ..)
  have one : realChance R₀ C test n Qr R A ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _
  rw [served, pr_closed]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top one) ?_
  rw [realChance, ← mean_stocks F, stocks_eq, dist_bind, mean_bind]
  let merge (z : Stock π R₀) (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) (link : Link Γ R₀ → π.kem.CT × Shared32) :
      Stock π R₀ := ⟨fun i => if i ∈ C then id i else z.id i, fun i => if i ∈ C then kem i else z.kem i, fun x => if x.2.2 ∈ C then link x else z.link x,
        fun x => if x.2.2 ∈ C ∧ ¬ x.2.1 < x.2.2 then (link x).2 else z.key x⟩
  have step (z : Stock π R₀) : mean (dist (Prod.fst <$> (client R₀ C test n Qr R A z.public).serve
      (serving C True True z (fun i m => π.sig.sign (z.id i).2 m) fun l c => pure (π.opens (z.kem l).2 c)) [])) ind ≤
      mean (each _ fun _ => dist π.sig.keygen) fun id => mean (each _ fun _ => dist π.kem.keygen) fun kem =>
        mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem x.2.2 else z.kem x.2.2).1)) fun link => F (merge z id kem link) := by
    rw [client_eq, Unfold.dist_aside_serve]
    erw [Unfold.client_flat]
    simp only [draw, mean_bind, dist_each]
    refine mean_mono _ fun id _ => mean_mono _ fun kem _ => le_mean _ fun link _ => ?_
    rw [Env.mean_law]
    refine (mean_pure _ _).le.trans (Unfold.played_below n Qr R A (z' := merge z id kem link)
      ⟨fun i c => if_neg c, fun i c => if_neg c, fun x c => if_neg c, fun x c => if_neg fun h => c h.1⟩ (fun i c => if_pos c) (fun i c => if_pos c) _ _ _)
  refine (mean_mono _ fun z _ => step z).trans (le_of_eq ?_)
  simp only [stock, dist_bind, mean_bind, dist_pure, mean_pure, dist_sample, dist_each, dist_across]
  let G (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) :=
    mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (kem x.2.2).1)) fun link => mean (Common.unif (Link Γ R₀ → Shared32)) fun u =>
      F ⟨id, kem, link, fun x => if x.2.1 < x.2.2 then u x else (link x).2⟩
  have inner (id kem id' kem') : (mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (kem x.2.2).1)) fun link => mean (Common.unif (Link Γ R₀ → Shared32)) fun u =>
      mean (pi fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1)) fun link' =>
        F (merge ⟨id, kem, link, fun x => if x.2.1 < x.2.2 then u x else (link x).2⟩ id' kem' link')) =
      G (fun i => if i ∈ C then id' i else id i) fun i => if i ∈ C then kem' i else kem i := by
    have e : (fun x : Link Γ R₀ => dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1)) = fun x : Link Γ R₀ => if x.2.2 ∈ C then
        dist (π.kem.encaps (if x.2.2 ∈ C then kem' x.2.2 else kem x.2.2).1) else dist (π.kem.encaps (kem x.2.2).1) := by
      funext x; split <;> rfl
    simp only [G]
    conv_rhs => rw [e, mean_pi_merge, mean_comm]
    refine congrArg _ (funext fun link => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun link' => congrArg _ (funext fun u => congrArg F ?_))
    simp only [merge]
    congr 1; funext x
    by_cases a : x.2.2 ∈ C <;> by_cases b : x.2.1 < x.2.2 <;> simp only [a, b, if_true, if_false, not_true, not_false_eq_true, and_true, and_false]
  calc _ = mean (each _ fun _ => dist π.sig.keygen) fun id => mean (each _ fun _ => dist π.sig.keygen) fun id' =>
        mean (each _ fun _ => dist π.kem.keygen) fun kem => mean (each _ fun _ => dist π.kem.keygen) fun kem' =>
          G (fun i => if i ∈ C then id' i else id i) fun i => if i ∈ C then kem' i else kem i := by
        refine congrArg _ (funext fun id => ?_)
        simp only [← inner, mean_comm (Common.unif (Link Γ R₀ → Shared32)) (each _ fun _ => dist π.sig.keygen),
          mean_comm (Common.unif (Link Γ R₀ → Shared32)) (each _ fun _ => dist π.kem.keygen)]
        refine Eq.trans (congrArg _ (funext fun kem => ?_)) (mean_comm _ _ _)
        refine (mean_comm _ _ _).trans (congrArg _ (funext fun id' => mean_comm _ _ _))
    _ = _ := by
        have mix {β : Type} (p : PMF β) (g : (Party Γ.ρ → β) → ℝ≥0∞) : (mean (each _ fun _ => p) fun u => mean (each _ fun _ => p) fun v =>
            g fun i => if i ∈ C then v i else u i) = mean (each _ fun _ => p) g := by convert mean_each_mix (fun _ => p) (· ∈ C) g
        exact (congrArg _ (funext fun a => congrArg _ (funext fun b => mix _ (G _)))).trans
          (mix _ fun i => mean (each _ fun _ => dist π.kem.keygen) (G i))

end Glaze.Game.Generated.Seal
