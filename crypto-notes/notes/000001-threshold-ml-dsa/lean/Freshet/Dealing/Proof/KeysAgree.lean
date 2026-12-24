import Freshet.Dealing.Proof.KeysValue
import Freshet.Dealing.Proof.CountsTools
/-! # Honest parties form one key (proof of `KeysAgree`)

Two honest parties with keys hold one plan (`agree`), and each key is the plan's sum less the pads of openings that gave
the deal's digests (`keyValue`). If the keys differ, two openings at one label gave one digest. A new value of the commitment
oracle meets the digest of an older one with chance at most `Q/2^512`, and the game makes at most `Q` such calls. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count
open scoped ENNReal
variable {G : Setting}

namespace KeyInv
/-- The calls of the commitment oracle. -/
def isCommit : Point G → Bool | .commit .. => true | _ => false
/-- Two openings at one label gave one digest. -/
def Twice (T : Table G) : Prop := ∃ (e : Label G) (op op' : Op) (d : Dig) (pad pad' : RangeKeys.Cover G.toSetting),
  op ≠ op' ∧ T (.commit e op) = some (d, pad) ∧ T (.commit e op') = some (d, pad')
/-- The points of the commitment oracle at which the table holds a value. -/
def commits (T : Table G) : ℕ∞ := {z : Point G | isCommit z = true ∧ T z ≠ none}.encard

/-! ## One call -/
theorem twice_other {T : Table G} {x : Point G} (hx : isCommit x = false) (v : Option x.Ans) (h : Twice (update T x v)) :
    Twice T := by
  obtain ⟨e, op, op', d, pad, pad', ne, h1, h2⟩ := h
  have n : ∀ o, Point.commit (G := G) e o ≠ x := fun o e' => by subst e'; simp [isCommit] at hx
  rw [update_of_ne (n _)] at h1 h2
  exact ⟨e, op, op', d, pad, pad', ne, h1, h2⟩
theorem commit_step (T : Table G) (K : ℕ) (hK : commits T ≤ K) (e : Label G) (op : Op) (hn : ¬ Twice T) :
    mean (Point.law (Point.commit e op)) (fun v => ind (Twice (update T (.commit e op) (some v)))) ≤
      K * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  let S : Set Dig := {d | ∃ op' pad, T (.commit e op') = some (d, pad)}
  have claim : ∀ v : Dig × RangeKeys.Cover G.toSetting, Twice (update T (.commit e op) (some v)) → v.1 ∈ S := by
    rintro v ⟨e', o, o', d, pad, pad', ne, h1, h2⟩
    by_cases x1 : Point.commit (G := G) e' o = .commit e op
    · obtain ⟨rfl, rfl⟩ := Point.commit.inj x1
      rw [update_self] at h1
      rw [update_of_ne fun x => ne (Point.commit.inj x).2.symm] at h2
      obtain rfl := Option.some.inj h1
      exact ⟨o', pad', h2⟩
    · rw [update_of_ne x1] at h1
      by_cases x2 : Point.commit (G := G) e' o' = .commit e op
      · obtain ⟨rfl, rfl⟩ := Point.commit.inj x2
        rw [update_self] at h2
        obtain rfl := Option.some.inj h2
        exact ⟨o, pad, h1⟩
      · rw [update_of_ne x2] at h2
        exact absurd ⟨e', o, o', d, pad, pad', ne, h1, h2⟩ hn
  let g : Point G → Dig := fun z => match z with
    | .commit e' o => ((T (.commit e' o)).map Prod.fst).getD default
    | _ => default
  have hS : S.encard ≤ K := by
    have : S ⊆ g '' {z : Point G | isCommit z = true ∧ T z ≠ none} := fun d ⟨o, pad, h⟩ =>
      ⟨.commit e o, ⟨rfl, by rw [h]; simp⟩, by simp [g, h]⟩
    exact ((Set.encard_le_encard this).trans (Set.encard_image_le _ _)).trans hK
  calc _ ≤ mean (unif (Dig × RangeKeys.Cover G.toSetting)) (fun v => ind (v.1 ∈ S)) :=
        mean_mono _ fun v _ => ind_mono (claim v)
    _ = mean (unif Dig) (fun d => ind (d ∈ S)) := by simp only [mean_unif_prod, mean_const]
    _ ≤ K * (2 ^ 512 : ℝ≥0∞)⁻¹ := mean_ind_mem_le _ (fun a => unif_dig_le a) S K hS
theorem step_mean (K : ℕ) (x : Point G) (T : Table G) (hT : commits T ≤ K) :
    mean (ro Point.law x T) (fun r => ind (Twice r.2)) ≤ ind (Twice T) + (isCommit x).toNat * (K * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
  rcases hTx : T x with _ | v0
  · rw [ro_none Point.law hTx, mean_map]
    by_cases ht : Twice T
    · rw [ind_pos ht]; exact mean_le _ fun _ _ => le_trans (ind_le_one _) le_self_add
    by_cases hm : isCommit x = true
    · cases x with
      | commit e op =>
        rw [hm, Bool.toNat_true, Nat.cast_one, one_mul]
        exact (commit_step T K hT e op ht).trans le_add_self
      | _ => simp [isCommit] at hm
    · exact mean_le _ fun v _ => le_trans (ind_mono (twice_other (by simpa using hm) _)) le_self_add
  · rw [ro_some Point.law hTx, mean_pure]; exact le_self_add
theorem commits_update (T : Table G) (x : Point G) (v : x.Ans) :
    commits (update T x (some v)) ≤ commits T + (isCommit x).toNat := by
  unfold commits
  by_cases hm : isCommit x = true
  · rw [hm, Bool.toNat_true, Nat.cast_one]
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_insert_le _ x)
    by_cases e : z = x
    · exact Or.inl e
    · exact Or.inr ⟨hz.1, by have := hz.2; rwa [update_of_ne e] at this⟩
  · refine (Set.encard_le_encard fun z hz => ?_).trans le_self_add
    have e : z ≠ x := by rintro rfl; exact hm hz.1
    exact ⟨hz.1, by have := hz.2; rwa [update_of_ne e] at this⟩
/-- A program with at most `K` calls of the commitment oracle leaves two openings with one digest with chance at most
`K²/2^512`. -/
theorem mean_twice (K : ℕ) {α : Type} (p : O G α) (hp : Law.Calls isCommit p K) :
    mean (lawWith (ro Point.law) p (fun _ => none)) (fun r => ind (Twice r.2)) ≤ K * (K * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
  have := mean_lawWith_le_calls (h := ro Point.law) (Ψ := fun T : Table G => ind (Twice T)) (δ := K * (2 ^ 512 : ℝ≥0∞)⁻¹)
    (Inv := fun n (T : Table G) => commits T + n ≤ K) (c := isCommit) (o := isCommit)
    (fun x T n hn hT r hr => by
      rw [(mem_ro Point.law hr).1]
      calc commits (update T x (some r.1)) + ↑(n - (isCommit x).toNat)
          ≤ commits T + (isCommit x).toNat + ↑(n - (isCommit x).toNat) := by gcongr; exact commits_update T x r.1
        _ = commits T + n := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hn]
        _ ≤ K := hT)
    (fun x T n _ hT => step_mean K x T (le_trans le_self_add hT)) hp hp (s := fun _ => none) (by simp [commits])
  rwa [ind_neg (fun ⟨_, _, _, _, _, _, _, h, _⟩ => by simp at h), zero_add] at this

/-! ## The count of calls -/
section
variable (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G)
theorem lot_c (a : Lot G) : (lot s i c a).Calls isCommit 0 :=
  calls0_bind (Prog.Calls.call_zero rfl _) fun _ => Prog.Calls.pure _ _
theorem sealed_c (a : Lot G) : (sealed A s i c a).Calls isCommit 1 :=
  Prog.Calls.bind_le (b := 1) (lot_c s i c a)
    (fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.call_one _) (fun _ => Prog.Calls.pure _ _) le_rfl) le_rfl
theorem listed_c (a : Lot G) : (listed s i c a).Calls isCommit 0 := by
  unfold listed
  exact calls0_ite (Prog.Calls.pure _ _)
    (calls0_bind (lot_c s i c a) fun _ => calls0_bind (Prog.Calls.call_zero rfl _) fun _ => Prog.Calls.pure _ _)
theorem holding_c (l : Party G) : (holding s i c l).Calls isCommit 0 :=
  calls0_bind (calls0_each fun a => lot_c s i c a) fun _ => Prog.Calls.pure _ _
theorem rootOf_c (h : Holding G) (l : Party G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) :
    (rootOf s i h l m).Calls isCommit 0 :=
  calls0_bind (Prog.Calls.call_zero rfl _) fun _ => Prog.Calls.call_zero rfl _
end
theorem ownRow_c (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    (ownRow s κ l d v k).Calls isCommit 0 := by
  unfold ownRow
  exact calls0_ite (calls0_map (Prog.Calls.call_zero rfl _)) (Prog.Calls.pure _ _)
theorem readH_c (x : Bytes) : (read (.h x) : O G Out).Calls isCommit 0 := Prog.Calls.call_zero rfl _
theorem digest_c (pk : PK) (m : Bytes) : (digest (fun x => (read (.h x) : O G Out)) pk m).Calls isCommit 0 :=
  Prog.Calls.digest (k := 0) readH_c pk m
theorem challengeOf_c (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (fun x => (read (.h x) : O G Out)) mu w1).Calls isCommit 0 := Prog.Calls.challengeOf (k := 0) readH_c mu w1
theorem viaH_c {β : Type} (p : Prog Bytes (fun _ => Out) β) : (p.via fun x => (read (.h x) : O G Out)).Calls isCommit 0 := by
  simpa using Prog.Calls.via (o := fun _ : Bytes => false) (o' := isCommit) (k := 0)
    (g := fun x => (read (.h x) : O G Out)) (fun x => readH_c x) (Prog.Calls.none p 0)
/-- The reads of a dealing: one commitment for each lot. -/
theorem dealing_c {β : Type} (A : Mat) (κ : Fin G.U) (i : Party G)
    {f : Coins G → (Lot G → Dig × RangeKeys.Cover G.toSetting) → O G β} (hf : ∀ c o, (f c o).Calls isCommit 0) :
    (read (.coins κ i) >>= fun c : Coins G => (each G.Λ fun b => sealed A κ i c b) >>= f c).Calls isCommit (G.Λ + G.D) :=
  Prog.Calls.bind_le (a := 0) (b := G.Λ * 1 + 0) (Prog.Calls.call_zero rfl _)
    (fun c => (Prog.Calls.each fun b => sealed_c A κ i c b).bind (hf c)) (by omega)
/-- **A step of an honest party** calls the commitment oracle at most `Λ + D` times. -/
theorem act_c (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) :
    (act s κ l a x).Calls isCommit (G.Λ + G.D) := by
  cases x
  case key k ops =>
    simp only [act]
    split
    · refine Prog.Calls.ite (Prog.Calls.bind_le (a := G.D * 1) (b := 0)
        (Prog.Calls.each fun _ => Prog.Calls.call_one _) (fun _ => ?_) (by omega)) (Prog.Calls.pure _ _)
      exact calls0_ite (Prog.Calls.pure _ _) (Prog.Calls.pure _ _)
    · exact Prog.Calls.pure _ _
  case deal =>
    simp only [act]
    refine Prog.Calls.ite (Prog.Calls.pure _ _) (dealing_c _ _ _ fun c o => ?_)
    repeat' first
      | with_reducible exact Prog.Calls.pure _ _ | exact Prog.Calls.call_zero rfl _
      | with_reducible exact listed_c .. | with_reducible exact holding_c .. | with_reducible exact rootOf_c ..
      | with_reducible apply calls0_bind | with_reducible apply calls0_each | intro _
  case take i =>
    simp only [act]
    refine Prog.Calls.ite (dealing_c _ _ _ fun c o => ?_) (Prog.Calls.pure _ _)
    repeat' first
      | with_reducible exact Prog.Calls.pure _ _ | exact Prog.Calls.call_zero rfl _
      | with_reducible exact listed_c .. | with_reducible exact holding_c .. | with_reducible exact rootOf_c ..
      | with_reducible apply calls0_bind | with_reducible apply calls0_each | intro _
  all_goals
    refine Prog.Calls.mono (a := 0) ?_ (Nat.zero_le _)
    simp only [act]
    repeat' first
      | with_reducible exact Prog.Calls.pure _ _ | exact Prog.Calls.call_zero rfl _ | with_reducible exact lot_c ..
      | with_reducible exact rootOf_c .. | with_reducible exact ownRow_c .. | with_reducible exact digest_c ..
      | with_reducible exact challengeOf_c .. | with_reducible apply calls0_bind | with_reducible apply calls0_map
      | with_reducible apply calls0_each | with_reducible apply calls0_ite | with_reducible apply calls0_dite
      | exact calls0_each fun _ => by exact Prog.Calls.call_zero rfl _
      | intro _ | split | dsimp only

/-- The host's calls of the commitment oracle. -/
def hostCommit : Point G ⊕ Party G × Bytes → Bool | .inl z => isCommit z | .inr _ => false
theorem host_c (a : Rho × Mat) (x : Move G) (s : State G) :
    (host a x s).Calls hostCommit (if x.isHash then 1 else G.Λ + G.D) := by
  cases x with
  | call z =>
    cases z <;> simp only [host, Move.isHash, ↓reduceIte] <;>
      first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.ite (Prog.Calls.map (Prog.Calls.call_one _)) (Prog.Calls.pure _ _)
      | exact Prog.Calls.map (Prog.Calls.call_one _)
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [host, Move.isHash, Bool.false_eq_true, ↓reduceIte]
    split
    · exact Prog.Calls.pure _ _
    · exact (Prog.Calls.via (o := isCommit) (o' := hostCommit) (k := 1) (g := fun y => (call (Sum.inl y) :
        Prog (Point G ⊕ Party G × Bytes) (Below G) _)) (fun y => (Prog.Calls.call _).mono (by simp [hostCommit]))
        (act_c s κ l a x)).mono (by omega)
  | sign i m =>
    simp only [host]
    exact Prog.Calls.ite (Prog.Calls.map (Prog.Calls.call_zero rfl _)) (Prog.Calls.pure _ _)
theorem below_c (sk : Party G → G.Γ.SK) (y : Point G ⊕ Party G × Bytes) :
    (below sk y).Calls isCommit (1 * (hostCommit y).toNat) := by
  cases y with
  | inl z => simp only [below, hostCommit, one_mul]; exact Prog.Calls.call z
  | inr y => simpa [below, hostCommit] using viaH_c (G.Γ.sign (sk y.1) y.2)
theorem passes_c (a : Rho × Mat) (pub : Keys G) (F : Forgery G) : (passes a pub F).Calls isCommit 0 := by
  unfold passes
  exact calls0_bind (calls0_each fun i => viaH_c _) fun _ =>
    calls0_bind (Prog.Calls.accepts (k := 0) readH_c 55 _ _ _) fun _ => Prog.Calls.pure _ _
/-- **The game** calls the commitment oracle at most `qh + qm (Λ + D)` times. -/
theorem game_c (𝒜 : Adversary G) {qh qm : ℕ} (h1 : ∀ i, (𝒜 i).Calls Move.isHash qh)
    (h2 : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) : (game 𝒜).Calls isCommit (qh + qm * (G.Λ + G.D)) := by
  unfold game play
  refine Prog.Calls.sample_bind fun a => ?_
  refine Prog.Calls.bind_le (a := 0) (calls0_each fun _ => viaH_c _) (fun k => ?_) (Nat.zero_add _).le
  refine Prog.Calls.bind_le (a := qh + qm * (G.Λ + G.D)) (b := 0) ?_
    (fun r => calls0_bind (passes_c _ _ _) fun _ => Prog.Calls.pure _ _) le_rfl
  have hs := Prog.Calls.serve_two (fun x s => host_c a x s) (h1 (a, fun i => (k i).1)) (h2 _) (State.empty : State G)
  exact (Prog.Calls.via (o := hostCommit) (o' := isCommit) (k := 1) (g := below fun i => (k i).2)
    (fun y => below_c _ y) hs).mono (le_of_eq (by ring))

/-- Different keys leave two openings with one digest. -/
theorem twice_of_split (hG : G.Valid) {e : Ending G} {T : Table G} (h : Inv e.s T) (hs : e.SplitKey) : Twice T := by
  obtain ⟨κ, k, l, l', t, t', -, -, e1, e2, ne⟩ := hs
  obtain ⟨π, p1, ops, pads, o1, rfl⟩ := (h κ l).key k t e1
  obtain ⟨π', p2, ops', pads', o2, rfl⟩ := (h κ l').key k t' e2
  obtain rfl : π = π' := (agree G hG e.s κ l l').2 _ _ p1 p2
  by_contra hn
  refine ne (congrArg (π.sum k - ·) (sum_congr rfl fun i _ => ?_))
  by_cases eo : ops i = ops' i
  · have := (o1 i).symm.trans (eo ▸ o2 i)
    exact congrArg (·.2.1) (Option.some.inj this)
  · exact absurd ⟨_, _, _, _, _, _, eo, o1 i, o2 i⟩ hn
end KeyInv

/-- **Honest parties form one key.** -/
theorem keysAgree : KeysAgree := by
  intro G hG 𝒜 qh qm h1 h2
  generalize hQ : qh + qm * (G.Λ + G.D) = Q
  have hmean := KeyInv.mean_twice Q (game 𝒜) (hQ ▸ KeyInv.game_c 𝒜 h1 h2).law
  have key : lazy Point.law (Ending.SplitKey <$> game 𝒜) (fun _ => none) True ≤ Q * (Q * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
    rw [← mean_ind_true (lazy Point.law (Ending.SplitKey <$> game 𝒜) (fun _ => none)), lazy_eq_lawWith, mean_map]
    show mean (lawWith (ro Point.law) (Ending.SplitKey <$> game 𝒜) (fun _ => none)) (fun a => ind a.1) ≤ _
    rw [mean_lawWith_map]
    exact le_trans (mean_mono _ fun r hr => ind_mono (KeyInv.twice_of_split hG (KeyInv.game_inv 𝒜 r hr))) hmean
  have hfin : (Q : ℝ≥0∞) * (Q * (2 ^ 512 : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp))
  unfold chance
  refine (ENNReal.toReal_mono hfin key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  ring

end Freshet.Dealing
