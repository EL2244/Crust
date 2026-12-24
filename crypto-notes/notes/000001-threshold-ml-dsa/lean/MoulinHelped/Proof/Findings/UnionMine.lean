import Moulin.Proof.Layer.Prim.Law
import MoulinHelped.Proof.Findings.Fail
import MoulinHelped.Proof.Findings.Late
open Common.Hop
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {α β : Type} {U : Above G} {μ : Mode G (Laws U)}

def MineOk (m : CoordRuns G) (w : World G) : Prop := ∀ c ∈ m.prep, c < w.runs.length

theorem mineOk_grows {m : CoordRuns G} {w w' : World G} (h : MineOk m w) (g : w.Grows w') : MineOk m w' :=
  fun c hc => lt_of_lt_of_le (h c hc) (grows_length g)

variable (μ) in
def KeepsMine (p : Coordinator G α) : Prop := ∀ (m : CoordRuns G) (z : St U), z.1.Sane Task.plan → MineOk m z.1 →
  Gives μ p m z fun _ m' z' => MineOk m' z'.1

variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ

omit hG hρ in
theorem keepsMine_pure (a : α) : KeepsMine μ (pure a : Coordinator G α) := fun _ _ _ h => Gives.pure h

theorem keepsMine_bind {p : Coordinator G α} {f : α → Coordinator G β} (hp : KeepsMine μ p) (hf : ∀ a, KeepsMine μ (f a)) :
    KeepsMine μ (p >>= f) := fun m z hs h =>
  Gives.bind ((hp m z hs h).both (sane_steady hG hρ) hs fun a m' z' hs' h' => hf a m' z' hs' h')

theorem keepsMine_move (x : Move G) : KeepsMine μ (move x) := fun _ _ hs h =>
  Gives.move fun _ hr => mineOk_grows h (grows_step hG hρ hs hr)

theorem free_grows {m : CoordRuns G} {z z' : St U} (hf : Free μ m z z') (hs : z.1.Sane Task.plan) :
    z'.1.Sane Task.plan ∧ z.1.Grows z'.1 := by
  induction hf with
  | refl => exact ⟨hs, World.Grows.refl _⟩
  | tail _ st ih =>
    obtain ⟨x, -, y, hy⟩ := st
    exact ⟨sane_steady hG hρ x _ ih.1 _ hy, ih.2.trans (grows_step hG hρ ih.1 hy)⟩

theorem keepsMine_hear (v : View G) : KeepsMine μ (askCorrupt v) := fun _ _ hs h =>
  Gives.hear fun _ _ hf => mineOk_grows h (free_grows hG hρ hf hs).2

omit hG hρ in
theorem keepsMine_drawn (p : PMF α) : KeepsMine μ (drawn p : Coordinator G α) := fun _ _ _ h => Gives.drawn fun _ => h

omit hG hρ in
theorem keepsMine_oracles (p : Box.X α) : KeepsMine μ (oracles p : Coordinator G α) := fun _ _ _ h =>
  Gives.oracles fun _ _ e => by rw [MineOk, e]; exact h

theorem keepsMine_visit {x : Coordinator G (Response G)} (hx : KeepsMine μ x) : KeepsMine μ (visit x) := by
  intro m z hs h
  refine Gives.visit fun z₁ n e => ?_
  have hs₁ : z₁.1.Sane Task.plan := by rw [e]; exact hs
  have h₁ : MineOk m z₁.1 := by unfold MineOk; rw [e]; exact h
  refine (hx m z₁ hs₁ h₁).both (sane_steady hG hρ) hs₁ fun w m₁ z₂ _ h₂ => fun z₃ n' e' => ?_
  intro c hc
  unfold MineOk at h₂
  rw [e']
  rcases List.mem_append.1 hc with hc | hc
  · exact h₂ c hc
  · exact (List.Ico.mem.1 hc).2

theorem keepsMine_gather (t : Task G) (v : View G) (opens : Bool) {x : Party G → Coordinator G (Response G)} (hx : ∀ j, KeepsMine μ (x j)) :
    KeepsMine μ (gather t v opens x) := by
  intro m z hs h
  refine Gives.bind ((Gives.each (f := fun j => if j ∈ t.parties \ G.corrupt then visit (x j) else Pure.pure (.quiet, 0))
    (fun m' z' => z'.1.Sane Task.plan ∧ MineOk m' z'.1) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun j m₁ z₁ h₁ _ => ?_) ⟨hs, h⟩ fun _ => trivial).mono fun y m₁ z₁ h₁ => Gives.bind (Gives.hear fun a z₂ hf =>
      Gives.bind (Gives.modify (Gives.pure ?_))))
  · split_ifs
    · exact ((keepsMine_visit hG hρ (hx j)) m₁ z₁ h₁.1 h₁.2).both (sane_steady hG hρ) h₁.1 fun _ _ _ hs' h' =>
        ⟨⟨hs', h'⟩, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩
    · exact Gives.pure ⟨h₁, trivial, fun _ _ => ⟨id, fun _ => id⟩⟩
  · exact mineOk_grows h₁.1.2 (free_grows hG hρ hf h₁.1.1).2

theorem keepsMine_late (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (due : Option MoulinMajority.Vals), (∀ j, KeepsMine μ (x j)) → KeepsMine μ (coordAfterCommit t i S p v x new opens c due) := by
  intro p
  induction p with
  | done b =>
    intro v x new opens c due hx
    simp only [coordAfterCommit]
    exact keepsMine_bind hG hρ (keepsMine_gather hG hρ t v false hx) fun y => by
      obtain ⟨a, w, at'⟩ := y; exact keepsMine_pure _
  | fail =>
    intro v x new opens c due hx
    simp only [coordAfterCommit]
    exact keepsMine_bind hG hρ (keepsMine_gather hG hρ t v false hx) fun y => by
      obtain ⟨a, w, at'⟩ := y; exact keepsMine_pure _
  | ask q k ih =>
    intro v x new opens c due hx
    simp only [coordAfterCommit]
    exact keepsMine_bind hG hρ (keepsMine_oracles _) fun y => ih _ _ _ _ _ _ _ hx
  | send s k ih =>
    intro v x new opens c due hx
    simp only [coordAfterCommit]
    refine keepsMine_bind hG hρ (keepsMine_gather hG hρ t v opens hx) fun y => ?_
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    split_ifs <;> (try split) <;>
      first
      | exact ih _ _ _ _ _ _ _ _ fun j => keepsMine_move hG hρ _
      | exact keepsMine_pure _

theorem keepsMine_brief (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G))
    (new : Bool) (c : Party G → ℕ), (∀ j, KeepsMine μ (x j)) → KeepsMine μ (fastSession t i S p v x new c) := by
  intro p
  induction p with
  | done b =>
    intro v x new c hx
    simp only [fastSession]
    exact keepsMine_bind hG hρ (keepsMine_gather hG hρ _ v false hx) fun y => by
      obtain ⟨a, w, at'⟩ := y; exact keepsMine_pure _
  | fail =>
    intro v x new c hx
    simp only [fastSession]
    exact keepsMine_bind hG hρ (keepsMine_gather hG hρ _ v false hx) fun y => by
      obtain ⟨a, w, at'⟩ := y; exact keepsMine_pure _
  | ask q k ih =>
    intro v x new c hx
    simp only [fastSession]
    exact keepsMine_bind hG hρ (keepsMine_oracles _) fun y => ih _ _ _ _ _ hx
  | send s k ih =>
    intro v x new c hx
    simp only [fastSession]
    refine keepsMine_bind hG hρ (keepsMine_gather hG hρ _ v new hx) fun y => ?_
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    split_ifs <;> (try split) <;>
      first
      | exact ih _ _ _ _ _ _ fun j => keepsMine_move hG hρ _
      | exact keepsMine_pure _

theorem keepsMine_waves (t : Task G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ∀ (n : ℕ) (p : ReadyBatch) (signed : Bool),
    KeepsMine μ (signingSessions t i S c n p signed) := by
  intro n
  induction n with
  | zero => intro p signed; exact keepsMine_pure _
  | succ n ih =>
    intro p signed
    simp only [signingSessions]
    refine keepsMine_bind hG hρ (keepsMine_hear hG hρ _) fun a => ?_
    split
    · refine keepsMine_bind hG hρ ?_ fun r => ?_
      · split_ifs
        · rw [map_eq_pure_bind]
          exact keepsMine_bind hG hρ (keepsMine_brief hG hρ t i S _ _ _ _ _ fun j => keepsMine_move hG hρ _) fun _ => keepsMine_pure _
        · exact keepsMine_late hG hρ t i S _ _ _ _ _ _ _ fun j => keepsMine_move hG hρ _
      split
      · exact keepsMine_pure _
      · exact keepsMine_bind hG hρ (keepsMine_hear hG hρ _) fun _ => ih _ _
    · exact keepsMine_pure _

theorem keepsMine_batchTail (t : Task G) (i : Party G) (key : KeyInfo) (n : ℕ) (a : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)) :
    KeepsMine μ (batchTail t i key n a) := by
  rcases a with y | ⟨κ, h, c⟩
  · exact keepsMine_pure _
  · simp only [batchTail]
    refine keepsMine_bind hG hρ (keepsMine_late hG hρ _ i _ _ _ _ _ _ _ _ fun j => keepsMine_move hG hρ _) fun r => ?_
    split
    · exact keepsMine_waves hG hρ _ i _ _ n _ false
    · exact keepsMine_pure _

omit hG hρ in
theorem keepsMine_map {p : Coordinator G α} (f : α → β) (hp : KeepsMine μ p) : KeepsMine μ (f <$> p) := fun m z hs h =>
  Gives.map (hp m z hs h)

theorem keepsMine_ending (t : Task G) (h : RoundLog G) (c : Party G → ℕ) : KeepsMine μ (h.discloseAndReplay t c) := by
  rw [endsSplit]
  exact keepsMine_map _ (keepsMine_gather hG hρ t {} false (x := fun j => move (.abort (c j))) fun j => keepsMine_move hG hρ _)

omit hG hρ in
theorem keepsMine_bound (t : Task G) (h : RoundLog G) (a : CorruptReply G) : KeepsMine μ (h.bound t a) := by
  unfold RoundLog.bound
  split_ifs
  · exact keepsMine_drawn _
  · exact keepsMine_pure _

omit hG hρ in
theorem keepsMine_further (t : Task G) (h : RoundLog G) (key : KeyInfo) (v : View G) (c : Party G → ℕ) (b : Party G → Message G) (n : ℕ) :
    KeepsMine μ (h.further t key v c b n) := by
  unfold RoundLog.further
  by_cases h1 : t.slots ≠ 0 ∧ n = 6
  · rw [if_pos h1]; exact keepsMine_map _ (keepsMine_oracles _)
  rw [if_neg h1]
  by_cases h2 : t.slots ≠ 0 ∧ 3 ≤ n
  · rw [if_pos h2]; exact keepsMine_pure _
  rw [if_neg h2]
  rcases n with _ | _ | _ | _ | n
  · exact keepsMine_pure _
  · exact keepsMine_pure _
  · exact keepsMine_drawn _
  · exact keepsMine_map _ (keepsMine_oracles _)
  · exact keepsMine_pure _

theorem keepsMine_early (t : Task G) (key : KeyInfo) : ∀ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ),
    KeepsMine μ (coordBeforeCommit t key p h v c) := by
  intro p
  induction p with
  | done κ => intro h v c; exact keepsMine_pure _
  | fail => intro h v c; exact keepsMine_bind hG hρ (keepsMine_ending hG hρ t h c) fun _ => keepsMine_pure _
  | ask x k => exact x.elim
  | send s k ih =>
    intro h v c
    rw [early_fly_eq]
    refine keepsMine_bind hG hρ (keepsMine_gather hG hρ t v _ fun j => ?_) fun y => ?_
    · unfold RoundLog.hand; split_ifs <;> exact keepsMine_move hG hρ _
    · dsimp only
      split_ifs
      all_goals first
        | exact keepsMine_pure _
        | (refine keepsMine_bind hG hρ (keepsMine_bound t h _) fun h₁ =>
            keepsMine_bind hG hρ (keepsMine_further t h₁ key v _ _ _) fun r => ?_
           split_ifs
           · exact keepsMine_pure _
           · exact keepsMine_map _ (keepsMine_ending hG hρ t _ _)
           · exact ih _ _ _ _ _)

theorem keepsMine_batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) : KeepsMine μ (batch S i key K n) := by
  rw [batch_eq]
  exact keepsMine_bind hG hρ (keepsMine_early hG hρ _ key _ {} {} 0) fun a => keepsMine_batchTail hG hρ _ i key n a

omit hG hρ in
theorem avg_mono_supp' {γ : Type} (p : PMF γ) {f f' : γ → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ f' a) :
    avg p f ≤ avg p f' := by
  unfold avg
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 ha, zero_mul, zero_mul]

omit hG hρ in
theorem supp_reaches (g : Oracles) {z₀ : St (later G g)} : ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)),
    Reaches g z₀ z → ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, Reaches g z₀ r.2 := by
  intro P
  induction P with
  | ret a => intro z hz r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; subst hr; exact hz
  | draw p k ih =>
    intro z hz r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b z hz r hr
  | ask x k ih =>
    intro z hz r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 y.2 (hz.tail ⟨x, y.1, hy⟩) r hr

omit hG hρ in
theorem val_le_supp (g : Oracles) (fin : α → St (later G g) → ℝ≥0∞) (P : Prog (Move G) Move.Reply α)
    (z : St (later G g)) (c : ℝ≥0∞) (h : ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, fin r.1 r.2 ≤ c) :
    Hop.val (step Task.plan (realMode G g)) fin P z ≤ c := by
  unfold Hop.val
  exact (avg_mono_supp' _ h).trans (Shared.Gauss.Tool.Hyb.avg_const _ _).le

omit hG hρ in
theorem val_mono_supp (g : Oracles) (fin fin' : α → St (later G g) → ℝ≥0∞) (P : Prog (Move G) Move.Reply α)
    (z : St (later G g)) (h : ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, fin r.1 r.2 ≤ fin' r.1 r.2) :
    Hop.val (step Task.plan (realMode G g)) fin P z ≤ Hop.val (step Task.plan (realMode G g)) fin' P z := by
  unfold Hop.val
  exact avg_mono_supp' _ h

omit hG hρ in
theorem supp_mine (g : Oracles) (B : Cheaters G) {p : Coordinator G α} (hp : KeepsMine (realMode G g) p) (m : CoordRuns G) (b : B.σ)
    (z : St (later G g)) (hs : z.1.Sane Task.plan) (hm : MineOk m z.1) :
    ∀ r ∈ (lawWith (step Task.plan (realMode G g)) (runsBeside B p m b) z).support, MineOk r.1.1.2 r.2.1 :=
  fun r hr => Wp.sound B (hp m z hs hm) b r hr

theorem reaches_sane' (g : Oracles) {z : St (later G g)} (hz : Reaches g (.empty, GameState.init.2, false) z) :
    z.1.Sane Task.plan := by
  induction hz with
  | refl => exact (keeps G Task.plan hG hρ).1
  | tail _ st ih =>
    obtain ⟨x, y, hy⟩ := st
    exact sane_steady hG hρ x _ ih _ hy

end MoulinHelped.Find
