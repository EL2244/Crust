import Seed.Proof.EpochLoose
/-! # A final root of keys is the true one, in the epoch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}
open Seed.Go


theorem go_serve_last {Q Q' α St St' σ : Type} {R₁ : Q → Type} {R₂ : Q' → Type} {h : (x : Q) → St → R₁ x × St}
    (H : (y : Q') → St' → R₂ y × St') (hd : (x : Q) → σ → Prog Q' R₂ (R₁ x × σ)) (Rel : St → σ → St' → Prop)
    (hstep : ∀ x s u t, Rel s u t → ∃ u' t', (∀ g, go H g (hd x u) t = g ((h x s).1, u') t') ∧ Rel (h x s).2 u' t')
    {G : St → ℝ≥0∞} {G' : St' → ℝ≥0∞} (hG : ∀ s u t, Rel s u t → G' t = G s) (q : Prog Q R₁ α) (s : St) (u : σ) (t :
        St')
    (hr : Rel s u t) : go H (fun _ t => G' t) (q.serve hd u) t = go h (fun _ s => G s) q s := by
  induction q generalizing s u t with
  | ret a => exact hG s u t hr
  | draw q k ih => simp only [Prog.serve, go, ih _ s u t hr]
  | ask x k ih =>
    obtain ⟨u', t', e, hr'⟩ := hstep x s u t hr
    rw [Prog.serve, go_bind, e, go]
    exact ih _ _ u' t' hr'

theorem root_after (hw : w.Ok N B B' ε η η') (seeds : Bool) (z : w.seed.Draws Y) (c : Sender Lb C) {r u} {θ : Left R}
    (lo : Low f θ.2.1) {σ : w.State Lb} (hn : σ.named = some (r, u, θ)) (hk : σ.keys = (w.game θ).init)
    (𝒜 : w.Adversary Y Lb) {l' n' : ℕ}
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') :
    mean _ (fun e => go (host true seeds (z, e, c)) (fun _ σ => if FalseKeys σ then 1 else 0) 𝒜 σ) ≤
      ENNReal.ofReal (Game.split N B' η' l' n') := by
  obtain ⟨e₀⟩ : Nonempty w.keys.Draws := inferInstance
  let ℰ : (w.game θ).Adversary Unit := (𝒜.serve (outer seeds (z, e₀, c) r θ) σ).bind fun _ => .ret ()
  have := Game.trueValues (hw.keys θ lo) ℰ l' n'
    (calls_congr (calls_bind (n := 0) (calls_serve (outer_calls _ rfl) hl' σ) fun _ => trivial) fun x => by
      cases x <;> rfl)
    (calls_congr (calls_bind (n := 0) (calls_serve (outer_calls _ rfl) hn' σ) fun _ => trivial) fun x => by
      cases x <;> rfl)
  rw [Game.play, chance_mean] at this
  refine le_trans (mean_mono fun e => ?_) ((ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le fun _ => go_ind_le (fun _ τ => Game.FalseSquares (w := w.game θ) τ ∨ Game.FalseRoot (w := w.game θ) τ) _
        _))
    (split_nonneg hw _ _)).2 this)
  rw [← go_serve_last (keyHost θ true e) _ (Mirror r u θ) (outer_step true seeds z e e₀ c)
    (G' := fun τ => if Game.FalseRoot (w := w.game θ) τ then 1 else 0) (fun s _ _ h => by
      simp only [FalseKeys, h.named, h.keys, Option.mem_def, Option.some.injEq, exists_eq_left']) 𝒜 σ σ
    (w.game θ).init ⟨hk, hn, rfl, by rw [hk], by rw [hk], fun _ => ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩⟩]
  refine le_trans (go_mono (fun _ τ => ?_) _ _) (go_bind _ _ _ _).ge
  simp only [go]
  split_ifs with a b
  · rfl
  · exact absurd (.inr a) b
  · exact zero_le
  · rfl
theorem root_before (hw : w.Ok N B B' ε η η') (seeds : Bool) (z : w.seed.Draws Y) (e₀ : w.keys.Draws) (c : Sender Lb C)
    {L M : ℕ} (𝒜 : w.Adversary Y Lb) {l' n' : ℕ} (hL : l' ≤ L) (hM : n' ≤ M)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') {σ : w.State Lb}
    (hn : σ.named = none) :
    mean _ (fun e => go (host true seeds (z, e, c)) (fun _ σ => if FalseKeys σ then 1 else 0) 𝒜 σ) ≤
      ENNReal.ofReal (Game.split N B' η' L M) + loose (host true seeds (z, e₀, c)) 𝒜 σ := by
  induction 𝒜 generalizing σ l' n' with
  | ret a => exact mean_le fun _ => (if_neg fun ⟨_, a, _⟩ => by rw [hn] at a; cases a).trans_le zero_le
  | draw q k ih =>
    simp only [go, loose, mean_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hL hM (hl' b) (hn' b) hn) _).trans (le_of_eq ?_)
    simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have pre : ∀ e, host true seeds (z, e, c) x σ = host true seeds (z, e₀, c) x σ := fun _ => host_pre x hn
    simp only [go, loose, pre]
    have hl : ∀ {a}, l' - a ≤ L := (Nat.sub_le _ _).trans hL
    have hm : ∀ {a}, n' - a ≤ M := (Nat.sub_le _ _).trans hM
    split
    · rename_i n e
      split_ifs with lo
      · obtain ⟨-, -, a, -⟩ := host_named hn e
        exact (root_after hw seeds z c lo e a _ (calls_mono (hl'.2 _) hl) (calls_mono (hn'.2 _) hm)).trans le_self_add
      · exact (mean_le fun _ => go_ind_le (fun _ σ => FalseKeys σ) _ _).trans le_add_self
    · rename_i e
      exact ih _ hl hm (hl'.2 _) (hn'.2 _) e
theorem root_le (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (s : Bool) (l l' n' : ℕ)
    (hl : 𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') :
    chance (host true s) {} 𝒜 (fun _ _ σ => FalseKeys σ) ≤
      Session.Frame.split (Pr := Pr) N B η l + Game.split N B' η' l' n' := by
  obtain ⟨e₀⟩ : Nonempty w.keys.Draws := inferInstance
  have s0 : 0 ≤ Session.Frame.split (Pr := Pr) N B η l := mul_nonneg (by positivity) hw.seed.check.1
  rw [chance_mean]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg s0 (split_nonneg hw _ _)) ?_
  rw [mean_three (Z := Sender Lb C)]
  refine mean_le fun c => (mean_mono fun z => root_before hw s z e₀ c 𝒜 le_rfl le_rfl hl' hn' rfl).trans ?_
  rw [mean_add, mean_const, add_comm (Session.Frame.split N B η l), ENNReal.ofReal_add (split_nonneg hw _ _) s0]
  exact add_le_add le_rfl (loose_mean hw 𝒜 s l hl e₀ c)
end Seed.Epoch.Frame
