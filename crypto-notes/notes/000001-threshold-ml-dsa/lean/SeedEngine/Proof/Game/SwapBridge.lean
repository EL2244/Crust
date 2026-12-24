import SeedEngine.Proof.Game.SwapDefs
/-! From runs over the helper to runs on public states. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

section Leaves
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_bind {E : α → Prop} {E' : β → Prop} {p : Prog Q R α} (hp : Common.Leaves E p) {f : α → Prog Q R β}
    (hf : ∀ a, E a → Common.Leaves E' (f a)) : Common.Leaves E' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)

theorem leaves_true (p : Prog Q R α) : Common.Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem leaves_map {E : α → Prop} {E' : β → Prop} {p : Prog Q R α} (hp : Common.Leaves E p) {f : α → β}
    (hf : ∀ a, E a → E' (f a)) : Common.Leaves E' (f <$> p) := leaves_bind (f := fun a => pure (f a)) hp hf

theorem leaves_via {E : α → Prop} {p : Prog Q R α} (hp : Common.Leaves E p) (h : (x : Q) → Prog Q' R' (R x)) :
    Common.Leaves E (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind (leaves_true (h x)) fun b _ => ih b (hp b)
end Leaves

theorem user_hid (c : G.User) (F : G.Func) : Common.Leaves (fun r => r.2.hid = F.hid) (user X c F) := by
  cases c with
  | store => rfl
  | draw i =>
    simp only [user]
    split_ifs
    · exact fun _ => rfl
    · rfl
  | start i x priv =>
    simp only [user]
    split
    · rfl
    · split_ifs
      · refine leaves_bind (leaves_true _) fun rid _ => ?_
        show _ = _
        split_ifs <;> rfl
      · rfl
  | give => rfl
  | result => rfl
  | peek => rfl

theorem adversary_hid (c : G.Adv) (F : G.Func) : Common.Leaves (fun r => r.2.hid = F.hid) (adversary M c F) := by
  cases c with
  | hash z => exact fun _ => rfl
  | fix => rfl
  | points => rfl
  | «show» => rfl
  | go i n =>
    simp only [adversary]
    show _ = _
    repeat' split
    all_goals rfl
  | name rid e =>
    simp only [adversary]
    show _ = _
    repeat' split
    all_goals rfl
  | enter i n e o =>
    simp only [adversary]
    repeat' split
    all_goals first | rfl | exact fun _ => rfl
  | spoil rid =>
    simp only [adversary]
    show _ = _
    repeat' split
    all_goals rfl
  | judge i n o =>
    simp only [adversary]
    show _ = _
    repeat' split
    all_goals rfl

/-- The hidden streams of a state. -/
def hidden (s : Vault G) : Omega G := (s.F.hid, s.side)

theorem vault_hidden (mode : Bool) (c : Ext G) (s : Vault G) :
    Common.Leaves (fun r => hidden r.2 = hidden s) (vault₀ X M mode c s) := by
  have u (c : G.User) : Common.Leaves (fun r : User.Ans G c × G.Func => r.2.hid = s.F.hid) (lift (user X c s.F)) :=
    leaves_via (user_hid c s.F) _
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      simp only [vault₀]
      split_ifs
      · exact fun _ => rfl
      · rfl
    | _ => exact leaves_map (u _) fun a h => Prod.ext h rfl
  · exact leaves_map (leaves_via (adversary_hid c s.F) _) fun a h => Prod.ext h rfl
  · cases c with
    | sides k => exact fun _ => rfl
    | reveal rid S v z ask => exact leaves_bind (leaves_true _) fun m _ _ _ => rfl
    | world rid test => exact fun _ => rfl

theorem vault_foul (mode : Bool) (c : Ext G) (s : Vault G) (φ : Prop) :
    vault₀ X M mode c { s with foul := φ } = (fun r => (r.1, { r.2 with foul := φ })) <$> vault₀ X M mode c s := by
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      simp only [vault₀]
      split_ifs <;> rfl
    | _ => simp only [vault₀, Functor.map_map]
  · simp only [vault₀, Functor.map_map]
  · cases c with
    | sides k => rfl
    | reveal rid S v z ask =>
      simp only [vault₀, map_bind, map_pure]
      rfl
    | world rid test => rfl

theorem tape_wipe (c : Low G) (T : Tape G) : (tape X c T).map (fun r => (r.1, wipe r.2)) = tape' X c (wipe T) := by
  obtain ⟨tab, salts, bad, _ | m, early, a, b, c', d, e⟩ := T
  · rfl
  · cases c with
    | hash z =>
      simp only [tape', tape, PMF.map_comp]
      cases z <;> rfl
    | salt => simp only [tape', tape, PMF.map_comp]; rfl
    | mark t => simp [tape', tape, wipe, PMF.pure_map]
    | seen z => simp [tape', tape, wipe, PMF.pure_map]

theorem fair_foul (c : Ext G) (s : Vault G) (φ : Prop) : Fair M { s with foul := φ } c ↔ Fair M s c := by
  rcases c with (c | c) | c
  · rfl
  · cases c with
    | judge i n o => rcases o with _ | ⟨_, _, _, _⟩ <;> rfl
    | _ => rfl
  · cases c <;> rfl

/-- The public part of a state. -/
def core (s : Vault G × Tape G) : Vault G × Tape G := ({ plug s.1 blankΩ with foul := False }, wipe s.2)

theorem inner_core (mode : Bool) (c : Ext G) (s : Vault G × Tape G)
    (φ : Ext.Ans c → Vault G × Tape G → Omega G → Prop → ℝ≥0∞) :
    mean (inner X M mode c s) (fun r => φ r.1 (core r.2) (hidden r.2.1) r.2.1.foul) =
      mean (pubHost X M mode (hidden s.1) c (core s)) fun r => φ r.1 r.2 (hidden s.1) (s.1.foul ∨ ¬ Fair M s.1 c) := by
  have e : plug (core s).1 (hidden s.1) = { s.1 with foul := False } := rfl
  rw [pubHost, e, vault_foul, mean_map, mean_lawWith_map, show (core s).2 = wipe s.2 from rfl,
    ← lawWith_abs wipe tape_wipe, mean_map, inner, under, mean_map, vault, mean_lawWith_map]
  refine mean_congr _ fun r hr => ?_
  have h := lawWith_leaves (vault_hidden mode c s.1) s.2 r hr
  exact congrArg (fun ω => φ _ _ ω _) h

theorem run_left {α : Type} (p : Plays G α) (g : α → ℝ≥0∞) (s : Vault G × Tape G) :
    mean (lawWith (inner X M true) p s) (fun r => ind (¬ r.2.1.foul) * g r.1) =
      ind (¬ s.1.foul) * worth (pubHost X M true) (fun ω c z => Fair M (plug z.1 ω) c) g (hidden s.1) p (core s) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, worth]
  | draw l k ih => simp only [lawWith, mean_bind, worth, ih, mean_mul]
  | ask c k ih =>
    simp only [lawWith, mean_bind, worth, ih]
    rw [inner_core true c s fun a z ω f => ind (¬ f) *
      worth (pubHost X M true) (fun ω c z => Fair M (plug z.1 ω) c) g ω (k a) z, mean_mul, ← mul_assoc, ← ind_and]
    congr 1
    exact ind_congr (by rw [not_or, not_not]; exact and_congr_right fun _ => (fair_foul c s.1 False).symm)

theorem run_right {α : Type} (p : Plays G α) (g : α → ℝ≥0∞) (s : Vault G × Tape G) :
    mean (lawWith (inner X M false) p s) (fun r => g r.1) =
      worth (pubHost X M false) (fun _ _ _ => True) g (hidden s.1) p (core s) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, worth]
  | draw l k ih => simp only [lawWith, mean_bind, worth, ih]
  | ask c k ih =>
    simp only [lawWith, mean_bind, worth, ih, ind_pos trivial, one_mul]
    exact inner_core false c s fun a z ω _ => worth (pubHost X M false) (fun _ _ _ => True) g ω (k a) z

theorem bridge_left {α : Type} (p : Plays G α) (g : α → ℝ≥0∞) (ω : Omega G) :
    mean (lawWith (inner X M true) p (Vault.first ω, Tape.first)) (fun r => ind (¬ r.2.1.foul) * g r.1) =
      worth (pubHost X M true) (fun ω c z => Fair M (plug z.1 ω) c) g ω p (Vault.first blankΩ, Tape.first) := by
  rw [run_left, ind_pos (show ¬ (Vault.first ω).foul from id), one_mul]
  rfl

theorem bridge_right {α : Type} (p : Plays G α) (g : α → ℝ≥0∞) (ω : Omega G) :
    mean (lawWith (inner X M false) p (Vault.first ω, Tape.first)) (fun r => g r.1) =
      worth (pubHost X M false) (fun _ _ _ => True) g ω p (Vault.first blankΩ, Tape.first) := run_right p g _

end SeedEngine.Proof.Game.Swap
