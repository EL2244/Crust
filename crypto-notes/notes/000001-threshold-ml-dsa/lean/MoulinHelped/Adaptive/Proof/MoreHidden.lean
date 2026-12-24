import Common.Tools.Ring
import MoulinHelped.Adaptive.Proof.MoreBox
/-! # Moves that later messages do not read, as a linear class -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {A : Mat} {lev lev' : ℕ → ℕ} {δ δ' v : OutputShares} {t : Task G} {Rv : ℕ → Prop} {a a' : OnlineRun G} {x : Step}

theorem image_add (A : Mat) (x y : ℕ → Fq) : imageOf A (x + y) = imageOf A x + imageOf A y := by
  have e : (both (x + y)).1 = (both x).1 + (both y).1 := rfl
  have e' : (both (x + y)).2 = (both x).2 + (both y).2 := rfl
  rw [imageOf, imageOf, imageOf, e, e', Common.app_add]; abel
theorem image_smul (A : Mat) (c : Fq) (x : ℕ → Fq) : imageOf A (c • x) = c • imageOf A x := by
  have e : (both (c • x)).1 = c • (both x).1 := rfl
  have e' : (both (c • x)).2 = c • (both x).2 := rfl
  rw [imageOf, imageOf, e, e', Common.app_smul, smul_add]
theorem image_zero (A : Mat) : imageOf A 0 = 0 := by simpa using image_smul A 0 0
theorem Hidden.zero : Hidden A lev 0 := ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => image_zero A, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
theorem Hidden.add (h : Hidden A lev δ) (h' : Hidden A lev δ') : Hidden A lev (δ + δ') := by
  refine ⟨fun x a b => ?_, fun τ => ⟨fun k => ?_, fun e => ?_, fun e => ?_⟩, fun τ => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [Pi.add_apply, h.other x a b, h'.other x a b, add_zero]
  · simp only [Pi.add_apply, Prod.fst_add, (h.nonce τ).1 k, (h'.nonce τ).1 k, add_zero]
  · have := image_add A (fun k => (δ (.nonce τ) k).2) fun k => (δ' (.nonce τ) k).2
    rw [(h.nonce τ).2.1 e, (h'.nonce τ).2.1 e, add_zero] at this
    exact this
  · rw [Pi.add_apply, (h.nonce τ).2.2 e, (h'.nonce τ).2.2 e, add_zero]
  · simp only [Pi.add_apply, Prod.fst_add, (h.noise τ).1 e, (h'.noise τ).1 e, add_zero]
  · rw [Pi.add_apply, (h.noise τ).2 e, (h'.noise τ).2 e, add_zero]
theorem Hidden.smul (h : Hidden A lev δ) (c : Twin) : Hidden A lev (c • δ) := by
  refine ⟨fun x a b => ?_, fun τ => ⟨fun k => ?_, fun e => ?_, fun e => ?_⟩, fun τ => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [Pi.smul_apply, h.other x a b, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul, (h.nonce τ).1 k, mul_zero]
  · have := image_smul A c.2 fun k => (δ (.nonce τ) k).2
    rw [(h.nonce τ).2.1 e, smul_zero] at this
    exact this
  · rw [Pi.smul_apply, (h.nonce τ).2.2 e, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul, (h.noise τ).1 e, mul_zero]
  · rw [Pi.smul_apply, (h.noise τ).2 e, smul_zero]
theorem Hidden.mono (h : Hidden A lev' δ) (le : lev ≤ lev') : Hidden A lev δ :=
  ⟨h.other, fun τ => ⟨(h.nonce τ).1, fun e => (h.nonce τ).2.1 (e.trans (le τ)), fun e => (h.nonce τ).2.2 (e.trans (le τ))⟩,
    fun τ => ⟨fun e => (h.noise τ).1 (e.trans (le τ)), fun e => (h.noise τ).2 (e.trans (le τ))⟩⟩
theorem Hidden.eq_zero (h : Hidden A (fun _ => 3) δ) : δ = 0 := by
  funext x
  cases x
  case nonce τ => exact (h.nonce τ).2.2 le_rfl
  case noise τ => exact (h.noise τ).2 le_rfl
  all_goals exact h.other _ nofun nofun
theorem Hidden.sum {ι : Type} (s : Finset ι) {f : ι → OutputShares} (h : ∀ i ∈ s, Hidden A lev (f i)) : Hidden A lev (∑ i ∈ s, f i) :=
  sum_induction f _ (fun _ _ => Hidden.add) Hidden.zero h
theorem Veiled.mono (h : Veiled g t lev' δ) (le : lev ≤ lev') : Veiled g t lev δ :=
  let ⟨d, u, p, h1, h2⟩ := h; ⟨d, u, p, h1.mono le, h2⟩
theorem levels_after (l : List KeyState) (no : ℕ) : levels l t.afterCommit no = levels l t no := by
  rcases t with _ | ⟨S, key, K, _ | k, w, b⟩ | _ <;> rfl
theorem mat_after : mat g t.afterCommit = mat g t := by
  rcases t with _ | ⟨S, key, K, _ | k, w, b⟩ | _ <;> rfl
theorem Rises.levels {m no : ℕ} (h : Rises G m l l₁) (lt : no < m) : levels l t no ≤ levels l₁ t no := by
  cases t
  case batch => exact h _ _ lt
  all_goals exact le_rfl
theorem Rises.refl {m : ℕ} : Rises G m l l := fun _ _ _ => le_rfl
theorem Rises.trans {m : ℕ} {l₂ : List KeyState} (h : Rises G m l l₁) (h' : Rises G m l₁ l₂) : Rises G m l l₂ :=
  fun k no lt => (h k no lt).trans (h' k no lt)
theorem Rises.mono {m m' : ℕ} (h : Rises G m l l₁) (le : m' ≤ m) : Rises G m' l l₁ := fun k no lt => h k no (lt.trans_le le)
theorem Later.refl {Sx : ℕ → ℕ → Prop} : Later g Sx w n l n l :=
  ⟨Rises.refl, fun _ _ _ y hy => ⟨y, hy, rfl, ⟨rfl, rfl⟩, by rw [sub_self, sub_self], by rw [sub_self]; exact Hidden.zero⟩⟩
theorem within_iff : Within t Rv δ ↔ ∀ x k, ((room t Rv x).1 ≤ k → (δ x k).1 = 0) ∧ ((room t Rv x).2 ≤ k → (δ x k).2 = 0) := by
  refine forall_congr' fun x => ⟨fun h k => ⟨fun e => ?_, fun e => ?_⟩, fun h => funext fun k => Prod.ext ?_ ?_⟩
  · rw [h]; exact if_neg (by omega)
  · rw [h]; exact if_neg (by omega)
  · simp only [cut]; split_ifs with e; exacts [rfl, (h k).1 (by omega)]
  · simp only [cut]; split_ifs with e; exacts [rfl, (h k).2 (by omega)]
theorem Within.zero : Within t Rv 0 := within_iff.2 fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
theorem Within.add (h : Within t Rv δ) (h' : Within t Rv δ') : Within t Rv (δ + δ') := by
  rw [within_iff] at *
  exact fun x k => ⟨fun e => by simp only [Pi.add_apply, Prod.fst_add, (h x k).1 e, (h' x k).1 e, add_zero],
    fun e => by simp only [Pi.add_apply, Prod.snd_add, (h x k).2 e, (h' x k).2 e, add_zero]⟩
theorem Within.smul (h : Within t Rv δ) (c : Twin) : Within t Rv (c • δ) := by
  rw [within_iff] at *
  exact fun x k => ⟨fun e => by simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul, (h x k).1 e, mul_zero],
    fun e => by simp only [Pi.smul_apply, smul_eq_mul, Prod.snd_mul, (h x k).2 e, mul_zero]⟩
theorem Within.sub (h : Within t Rv δ) (h' : Within t Rv δ') : Within t Rv (δ - δ') := by
  rw [sub_eq_add_neg, ← neg_one_smul Twin]; exact h.add (h'.smul _)
theorem Within.sum {ι : Type} (s : Finset ι) {f : ι → OutputShares} (h : ∀ i ∈ s, Within t Rv (f i)) : Within t Rv (∑ i ∈ s, f i) :=
  sum_induction f _ (fun _ _ => Within.add) Within.zero h
theorem room_congr {t' : Task G} {Rv' : ℕ → Prop} (e : t'.attempts = t.attempts) (c : t'.macCount = t.macCount) (e' : ∀ τ, Rv' τ ↔ Rv τ) :
    room t' Rv' = room t Rv := by
  obtain rfl : Rv' = Rv := funext fun τ => propext (e' τ)
  funext x; simp only [room.eq_def, e, c]
theorem Within.congr {t' : Task G} {Rv' : ℕ → Prop} (h : Within t Rv δ) (e : t'.attempts = t.attempts) (c : t'.macCount = t.macCount)
    (e' : ∀ τ, Rv' τ ↔ Rv τ) : Within t' Rv' δ := by
  rw [Within, room_congr e c e']; exact h
theorem Within.mono {Rv' : ℕ → Prop} (h : Within t Rv δ) (le : ∀ τ, Rv τ → Rv' τ) : Within t Rv' δ := by
  rw [within_iff] at *
  have : ∀ x, room t Rv x ≤ room t Rv' x := fun x => by
    unfold room
    split_ifs
    · exact le_rfl
    · cases x <;> first | exact le_rfl | (dsimp only; split_ifs with a b <;> first | exact le_rfl | exact absurd (le _ a) b | exact zero_le)
  exact fun x k => ⟨fun e => (h x k).1 ((this x).1.trans e), fun e => (h x k).2 ((this x).2.trans e)⟩
theorem Within.wide (h : Within t Rv δ) : δ .wideMask = 0 ∧ δ .pad = 0 := by
  rw [within_iff] at h
  have r : room t Rv .wideMask = 0 ∧ room t Rv .pad = 0 := by unfold room; split_ifs <;> exact ⟨rfl, rfl⟩
  exact ⟨funext fun k => Prod.ext ((h _ k).1 (by rw [r.1]; exact Nat.zero_le _)) ((h _ k).2 (by rw [r.1]; exact Nat.zero_le _)),
    funext fun k => Prod.ext ((h _ k).1 (by rw [r.2]; exact Nat.zero_le _)) ((h _ k).2 (by rw [r.2]; exact Nat.zero_le _))⟩
theorem Within.reach {X : Scene G} (h : Within X.d.task (fun τ => (X.κ.revealed τ).isSome) δ) : Patch.Reach X δ := by
  intro x
  have e : Patch.size X x = room X.d.task (fun τ => (X.κ.revealed τ).isSome) x := by
    unfold Patch.size room
    split_ifs
    · cases x <;> rfl
    · cases x <;> first | rfl | (dsimp only; split_ifs <;> rfl)
  rw [e]; exact h x
theorem pushed_zero (ρ no : ℕ) (s : State G) : pushed D ρ no 0 s = s := by
  have : s.runs.map (fun b => if b.own.1 = no then { b with own := (b.own.1, b.own.2 + zeroOn D ρ b.party • (0 : OutputShares)) } else b) = s.runs :=
    (List.map_congr_left fun b _ => by simp).trans (List.map_id _)
  rw [pushed, this]
theorem noted_zero (no : ℕ) (n : Notes G) : noted no 0 n = n := by
  have : (n.moved.modify no fun y => { y with total := y.total + 0, secret := y.secret + 0 }) = n.moved := by
    simp only [add_zero]; exact List.modify_id ..
  rw [noted, this]
/-- The hook before a step makes the calls of pull and adds their move. -/
theorem ahead_eq (a : OnlineRun G) (x : Step) (s : State G) (n : Notes G) : @Sim.ahead G (Bad.of D) a x s n =
    (fun v => (pushed D a.transcript.task.committee a.own.1 v s, noted a.own.1 v n)) <$> pull a n.moved x := by
  unfold Sim.ahead pull
  rcases e : a.transcript.task with _ | ⟨S, key, K⟩ | _
  · simp only [map_pure, pushed_zero, noted_zero]
  · rcases e' : n.moved[a.own.1]? with _ | y
    · simp only [map_pure, pushed_zero, noted_zero]
    · have m (v : OutputShares) : n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } =
          n.moved.modify a.own.1 fun y => { y with total := y.total + v, secret := y.secret + v } := by
        rw [List.modify_eq_set_getElem?, e']; rfl
      simp only [m]
      cases x <;> simp only [Bool.false_eq_true, if_false, if_true, bind_pure_comp, pure_bind] <;> rfl
  · simp only [map_pure, pushed_zero, noted_zero]
theorem pull_congr (e : a'.transcript = a.transcript) (e' : a'.own.1 = a.own.1) (m : List (Moved G)) : pull a' m x = pull a m x := by
  have st (key q y M) : Sim.step key a' q y x M = Sim.step key a q y x M := by unfold Sim.step; rw [e, e']
  unfold pull; simp only [st]; rw [e, e']
end MoulinHelped.Adaptive.More
