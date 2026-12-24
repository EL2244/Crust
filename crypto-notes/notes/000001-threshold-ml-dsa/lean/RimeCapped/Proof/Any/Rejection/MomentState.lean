import RimeCapped.Proof.Any.Rejection.MomentOwe
import RimeCapped.Proof.Any.Rejection.Counts
import RimeCapped.Proof.Rejection.Moment
import RimeCapped.Proof.Rejection.Levels
import RimeCapped.Proof.Rejection.Offers
/-! # The potential for the moment of the charge -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Real Common Row
open Any.Core (Record Attempt Team Stage)
open Reject (ofReal_exp_add ofReal_exp_le)
open scoped ENNReal
variable {G : Sharing} (κ : Choice) (lam : ℝ) (A : Mat) (g : Seed → Out) (key : Key G)

/-! ## What is put aside for responses, draws, refinements and joins -/
def stages (a : Name G → Option (Try G)) (n : Name G) : Option Stage := (a n).map (·.stage)
/-- The charges for a draw and a refinement that a name may still meet. -/
def ahead : Option Stage → ℝ
  | none => κ.a * (κ.e1 - 1) + κ.a * (2 ^ 22 * (κ.e1 - 1)) | some .drawn => κ.a * (2 ^ 22 * (κ.e1 - 1)) | _ => 0
def toCome (a : Name G → Option (Try G)) : ℝ := ∑ n ∈ names G, ahead κ (stages a n) + lam * free a
/-- The responses that are left. -/
def unused (b : Party G → Books G.ρ) : ℝ := ∑ i ∈ univ \ G.C.1, ((G.ρ.Q - (b i).res : ℕ) : ℝ)
def bank (t : Shared G) : ℝ := t.spent + κ.Γ0 * unused t.books + toCome κ lam t.log.attempts

/-! ## What a team will still cost -/
def flagOf (T : Crew G) (I : Places G.ρ.m) (l : Party G) : ℝ :=
  if nu I T.val (key.rest l T.S) ≤ G.ρ.level G.ρ.Z then κ.flagCost G.ρ.M (nu I T.val (key.rest l T.S)) else 0
def aboveOf (T : Crew G) (I : Places G.ρ.m) (l : Party G) : ℝ :=
  if nu I T.val (key.rest l T.S) ≤ G.ρ.level G.ρ.Z then max (κ.releaseCost G.ρ.M (nu I T.val (key.rest l T.S)) - κ.Γ0) 0 else 0
def teamPsi (S : Signers G) (I : Places G.ρ.m) : ℝ≥0∞ := (#S.honest : ℝ≥0∞)⁻¹ * ∑ l ∈ S.honest, psiMean κ #S.honest g (key.rest l S) I
def marks (st : Name G → Option Stage) (T : Crew G) (l : Party G) : Stage := (st (l, T.num l)).getD .done
def owedAimed (T : Crew G) (I : Places G.ρ.m) (s : Party G → Stage) : ℝ :=
  owe G.ρ.M κ.R κ.Γ0 T.S.honest (flagOf κ key T I) (aboveOf κ key T I) s
def owedTeam (st : Name G → Option Stage) (T : Crew G) : ℝ≥0∞ :=
  T.aim.elim (1 + ∑ e, (places A T.x T.keys e).elim 0 (teamPsi κ g key T.S)) fun z =>
    if G.ρ.admits z.1 T.val then .ofReal (owedAimed κ key T z.1 (marks st T)) else 1
def owed (t : Shared G) (m : Name G) : ℝ≥0∞ := (t.log.teams m).elim 1 (owedTeam κ A g key (stages t.log.attempts))
def potential (t : Shared G) : ℝ≥0∞ := .ofReal (exp (κ.R * bank κ lam t)) * ∏ m ∈ names G, owed κ A g key t m

variable {κ lam A g key} {t t' : Shared G} {a : Name G → Option (Try G)} {n : Name G}
theorem stages_update (a : Name G → Option (Try G)) (n : Name G) (u : Try G) : stages (update a n (some u)) = update (stages a) n (some u.stage) :=
  funext fun m => by
    by_cases c : m = n
    · subst c; simp [stages]
    · simp [stages, c]
theorem stages_drawn (t : Shared G) (i slot join l keys) :
    stages (t.drawn κ i slot join l keys).log.attempts = update (stages t.log.attempts) (t.next i) (some .drawn) := by
  rw [← stages_update _ _ ⟨slot, none, .drawn, none, ⟨l, none, 0, 0, 0⟩⟩]
  funext m
  simp only [stages, Shared.drawn, drawn_attempts, Option.map_map]
  refine congrArg (Option.map · _) (funext fun u => ?_)
  simp only [comp_apply]; split_ifs <;> rfl
theorem sum_ahead (st : Name G → Option Stage) (hn : n ∈ names G) (s : Option Stage) :
    ∑ m ∈ names G, ahead κ (update st n s m) = ∑ m ∈ names G, ahead κ (st m) - ahead κ (st n) + ahead κ s := by
  rw [← add_sum_erase _ _ hn, ← add_sum_erase _ (fun m => ahead κ (st m)) hn, update_self,
    sum_congr rfl fun m hm => by rw [update_of_ne (ne_of_mem_erase hm)]]
  ring
theorem toCome_put (hn : n ∈ names G) {u u' : Try G} (h : a n = some u) (e : u'.team = u.team) :
    toCome κ lam (update a n (some u')) = toCome κ lam a - ahead κ (some u.stage) + ahead κ (some u'.stage) := by
  rw [toCome, toCome, free_put h e, stages_update, sum_ahead _ hn, stages, h]; simp only [Option.map_some]; ring
theorem unused_congr {b b' : Party G → Books G.ρ} (h : ∀ i, (b' i).res = (b i).res) : unused b' = unused b := by simp only [unused, h]
theorem unused_answered {b : Party G → Books G.ρ} {i : Party G} (hi : i ∉ G.C.1) (h : (b i).res < G.ρ.Q) (slot I c) :
    unused (update b i ((b i).answered slot I c)) = unused b - 1 := by
  have m : i ∈ univ \ G.C.1 := mem_sdiff.2 ⟨mem_univ _, hi⟩
  have e : ((G.ρ.Q - (b i).res : ℕ) : ℝ) = (G.ρ.Q - ((b i).res + 1) : ℕ) + 1 := by rw [← Nat.cast_add_one]; congr 1; omega
  rw [unused, unused, ← add_sum_erase _ _ m, ← add_sum_erase _ (fun i => ((G.ρ.Q - (b i).res : ℕ) : ℝ)) m, update_self,
    sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)], e]
  simp only [Books.answered]; ring
theorem marks_update {T : Crew G} (hn : n ∈ members T) (st : Name G → Option Stage) (s : Stage) :
    marks (update st n (some s)) T = update (marks st T) n.1 s := funext fun l => by
  have e := (mem_members.1 hn).2
  by_cases c : l = n.1
  · subst c; simp [marks, e]
  · rw [marks, update_of_ne fun h => c (congrArg Prod.fst h), update_of_ne c, marks]
theorem owedTeam_other {T : Crew G} (hn : n ∉ members T ∨ T.aim = none) (st : Name G → Option Stage) (s : Option Stage) :
    owedTeam κ A g key (update st n s) T = owedTeam κ A g key st T := by
  unfold owedTeam
  rcases hn with hn | hn
  · refine congrArg _ (funext fun z => if_congr .rfl (congrArg _ (owe_congr fun l hl => ?_)) rfl)
    rw [marks, update_of_ne fun h => hn (by rw [← h]; exact mem_members.2 ⟨hl, rfl⟩), marks]
  · simp only [hn, Option.elim_none]
/-- A step on the attempt n changes nothing for a team of which n is no member, or which is not yet aimed. -/
theorem owed_other (W : Wf A key t) {s m} (hs : stages t'.log.attempts = update (stages t.log.attempts) n s) (ht : t'.log.teams m = t.log.teams m)
    (h : ∀ u, t.log.attempts n = some u → u.team ≠ some m ∨ u.stage ∈ [.drawn, .dropped, .kept]) : owed κ A g key t' m = owed κ A g key t m := by
  rw [owed, owed, ht, hs]
  rcases hT : t.log.teams m with _ | T
  · rfl
  refine owedTeam_other (or_iff_not_imp_left.2 fun c => ?_) _ _
  rw [not_not] at c
  obtain ⟨u, hu, e⟩ := W.team_of hT c
  rcases ha : T.aim with _ | ⟨I, y⟩
  · rfl
  obtain ⟨u', v, p, -, -, q⟩ := W.aimed m T I y hT ha _ (mem_members.1 c).1
  rw [(mem_members.1 c).2, hu] at p
  obtain rfl := Option.some.inj p
  have := (h u hu).resolve_left (not_not.2 e)
  generalize u.stage = z at q this
  cases z <;> simp at q this
theorem potential_mono (R : 0 ≤ κ.R) (hb : bank κ lam t' ≤ bank κ lam t) (h : ∀ m, owed κ A g key t' m = owed κ A g key t m) :
    potential κ lam A g key t' ≤ potential κ lam A g key t := by
  simp only [potential, h]
  exact mul_le_mul_left (ofReal_exp_le (mul_le_mul_of_nonneg_left hb R)) _
/-- A step that changes the bank by d and the factor of one team. -/
theorem potential_one {β : Type} (R : 0 ≤ κ.R) (p : PMF β) (f : β → Shared G) {m : Name G} (hm : m ∈ names G) {d : ℝ}
    (hb : ∀ x, bank κ lam (f x) ≤ bank κ lam t + d) (h : ∀ x m', m' ≠ m → owed κ A g key (f x) m' = owed κ A g key t m')
    (le : .ofReal (exp (κ.R * d)) * mean p (fun x => owed κ A g key (f x) m) ≤ owed κ A g key t m) :
    mean p (fun x => potential κ lam A g key (f x)) ≤ potential κ lam A g key t := by
  rw [potential, ← mul_prod_erase _ _ hm, ← mul_assoc]
  refine le_trans (mean_mono (g' := fun x => .ofReal (exp (κ.R * bank κ lam t)) * (.ofReal (exp (κ.R * d)) * owed κ A g key (f x) m) *
    ∏ m' ∈ (names G).erase m, owed κ A g key t m') _ fun x _ => ?_) ?_
  · rw [potential, ← mul_prod_erase _ _ hm, ← mul_assoc, ← mul_assoc, ← ofReal_exp_add, ← mul_add,
      prod_congr rfl fun m' hm' => h x m' (ne_of_mem_erase hm')]
    exact mul_le_mul_left (mul_le_mul_left (ofReal_exp_le (mul_le_mul_of_nonneg_left (hb x) R)) _) _
  · rw [mean_mul_const, mean_mul, mean_mul]
    exact mul_le_mul_left (mul_le_mul_right le _) _
theorem sound (P : Prices) (F : RimeCapped.Fit G.ρ κ) (T : Crew G) (I : Places G.ρ.m) :
    Sound G.ρ.M κ.R κ.Γ0 (flagOf κ key T I) (aboveOf κ key T I) := by
  obtain ⟨f, f0⟩ := (P G.ρ κ F).1 (κ.flagCost G.ρ.M) (by simp)
  obtain ⟨M, -, R, -, Γ, -⟩ := F.orders
  refine ⟨M, by linarith, Γ, fun l => ?_, fun l => ?_⟩
  · unfold flagOf
    split_ifs with c
    exacts [f0.trans (f ⟨le_rfl, (Reject.nu_nonneg ..).trans c⟩ ⟨Reject.nu_nonneg .., c⟩ (Reject.nu_nonneg ..)), le_rfl]
  · unfold aboveOf
    split_ifs
    exacts [le_max_right .., le_rfl]
theorem one_le_owed (P : Prices) (F : RimeCapped.Fit G.ρ κ) (t : Shared G) (m : Name G) : 1 ≤ owed κ A g key t m := by
  unfold owed owedTeam
  rcases t.log.teams m with _ | T
  · exact le_rfl
  rcases hT : T.aim with _ | z <;> simp only [hT, Option.elim]
  · exact le_self_add
  · split_ifs
    exacts [ENNReal.one_le_ofReal.2 ((sound P F T z.1).one_le ..), le_rfl]
theorem ahead_nonneg (F : RimeCapped.Fit G.ρ κ) (s : Option Stage) : 0 ≤ ahead κ s := by
  have e := sub_nonneg.2 (Reject.one_le_e1 F)
  have a := F.orders.2.1
  unfold ahead; split <;> positivity
end RimeCapped.Any.Teams
