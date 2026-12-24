import Gyre.Party.Many.Proof.Couple
import Gyre.Party.Proof.SeedGuessBase
import Gyre.Keyed.Proof.ServiceBase
/-! # A link key is seldom named before it is shown

In the game with drawn secrets nobody reads the seed of a link key before that key is shown. So each key that a move names meets it by chance alone. -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped BigOperators ENNReal
open Gyre.Party.Bridge (Seed32 prims)
variable {p : Setup} {κ : Fixed} {K : ℕ}

theorem kemSpread_nonneg (κ : Fixed) : 0 ≤ kemSpread κ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
theorem ahead_nonneg (p : Setup) (κ : Fixed) (K a : ℕ) : 0 ≤ ahead p κ K a := mul_nonneg (by positivity) (kemSpread_nonneg κ)
theorem key_le (ek : Bytes) : mean (unif Seed) (fun k => Common.ind (κ.kemKey (List.ofFn k) = ek)) ≤ .ofReal (kemSpread κ) := by
  have e (ek : Bytes) : Env.closed.Pr (do let a ← (prims κ).kem.keygen; pure (a.1 = ek)) =
      (mean (unif Seed) fun k => Common.ind (κ.kemKey (List.ofFn k) = ek)).toReal := by
    rw [Keyed.pr_closed]
    simp only [prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, mean_bind, mean_map, Keyed.dist_pure, mean_pure]
  rw [← ENNReal.ofReal_toReal (mean_ne_top _ fun _ => ind_le_one _), ← e]
  refine ENNReal.ofReal_le_ofReal (le_ciSup (f := fun ek : Bytes => Env.closed.Pr (do let a ← (prims κ).kem.keygen; pure (a.1 = ek))) ⟨1, ?_⟩ ek)
  rintro _ ⟨ek, rfl⟩
  exact (e ek).trans_le (ENNReal.toReal_le_of_le_ofReal zero_le_one ((mean_le_one _ fun _ => ind_le_one _).trans ENNReal.ofReal_one.ge))
theorem keys_le (l : List Bytes) : mean (unif Seed) (fun k => Common.ind (κ.kemKey (List.ofFn k) ∈ l)) ≤ l.length * .ofReal (kemSpread κ) := by
  induction l with
  | nil => exact mean_le _ fun _ _ => (ind_neg List.not_mem_nil).trans_le bot_le
  | cons b l ih =>
    refine (mean_mono _ fun k _ => (ind_mono List.mem_cons.1).trans (ind_or_le _ _)).trans ?_
    rw [mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ih (key_le b)
/-- A move names at most `2 p.T` link keys, and a call of the hash names none. -/
theorem named_length (mv : Move p) : (mv.named.flatMap fun c => c.all.map c.linkKey).length ≤ (!(mv matches .hash _)).toNat * (2 * p.T) := by
  cases mv
  case join j c job =>
    have one (d) (h : Formed p d) : (d.all.map d.linkKey).length ≤ p.T := by
      rw [List.length_map, Committee.all, upTo, List.length_range']; exact h.cap
    have two : (Move.join j c job).named.length ≤ 2 := (List.length_filter_le ..).trans (by cases job <;> simp [Job.task])
    rw [List.length_flatMap]
    refine (List.sum_le_card_nsmul _ p.T fun n hn => ?_).trans
      (by rw [List.length_map, smul_eq_mul]; exact (Nat.mul_le_mul_right _ two).trans_eq (one_mul _).symm)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    exact one d (of_decide_eq_true (List.mem_filter.1 hd).2)
  all_goals exact Nat.zero_le _
theorem early_rare (kem : Fin K → Seed) (a : Fin K) (mv : Move p) (s : Drawn.State p) :
    mean (unif Seed) (fun k => Common.ind (Early κ (update kem a k) a mv s)) ≤ (!(mv matches .hash _)).toNat * ((2 * p.T : ℕ) * .ofReal (kemSpread κ)) := by
  refine (mean_mono _ fun k _ => ind_mono fun ⟨_, c, hc, i, hi, e⟩ => ?_).trans ((keys_le (κ := κ) (mv.named.flatMap fun c => c.all.map c.linkKey)).trans ?_)
  · rw [← mul_assoc]; gcongr; exact_mod_cast named_length mv
  · rw [update_self] at e; exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨i, hi, e⟩⟩
/-- Processes and stored shares lie under link seeds in use. -/
def InUse (s : Drawn.State p) : Prop := (∀ q ∈ s.procs, q.slot < s.seeds.length) ∧ ∀ h ∈ s.disk, h.slot < s.seeds.length
theorem slot_used {s : Drawn.State p} {j u a} (h : s.slot j u = some a) : a < s.seeds.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem leaves_fixed {α : Type} {P : α → Prop} (c : Prog Empty (fun _ => Unit) α) (h : Leaves P c) : ∀ r ∈ (fixed (fun _ => ()) c).support, P r := by
  induction c with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih a (h a) r hr
  | ask x => exact x.elim
variable [Width] {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {dec : Decoder} {g : Table}
/-- The list of link seeds in use only grows, and it covers each new process and share. -/
theorem seeds_grow (v : Locks p K) (mv : Move p) (s : Drawn.State p) : ∀ r ∈ (hostL κ H E Ends v dec g mv s).support,
    s.seeds.length ≤ r.2.seeds.length ∧ (InUse s → InUse r.2) := by
  have same : s.seeds.length ≤ s.seeds.length ∧ (InUse s → InUse s) := ⟨le_rfl, id⟩
  have all {γ : Type} {l l' : List γ} {P : γ → Prop} (h : ∀ q ∈ l, P q) (k : ∀ q ∈ l', P q) : ∀ q ∈ l ++ l', P q := fun y hy =>
    (List.mem_append.1 hy).elim (h y) (k y)
  have set {n : ℕ} {q q' : LProc p} (hq : s.procs[n]? = some q) (e : q'.slot = q.slot) (u : InUse s) : ∀ y ∈ s.procs.set n q', y.slot < s.seeds.length :=
    fun y hy => (List.mem_or_eq_of_mem_set hy).elim (u.1 y) fun k => k ▸ e ▸ u.1 q (List.mem_of_getElem? hq)
  refine leaves_fixed _ ?_
  cases mv <;> simp only [Drawn.answer]
  case hash => exact same
  case link =>
    split_ifs; swap; · exact same
    have le (y) : s.seeds.length ≤ (s.seeds ++ [y]).length := by simp
    exact fun _ => ⟨le _, fun u => ⟨fun q h => (u.1 q h).trans_le (le _), fun q h => (u.2 q h).trans_le (le _)⟩⟩
  case join j c job =>
    rcases ha : s.slot j _ with _ | a; · exact same
    dsimp only [Option.elim]
    split; swap; · exact same
    intro _ _ _
    show _ ∧ _
    generalize Party.join _ _ _ _ _ _ _ = y
    rcases y with _ | y; · exact same
    exact ⟨le_rfl, fun u => ⟨all u.1 fun q h => List.mem_singleton.1 h ▸ slot_used ha, u.2⟩⟩
  case deliver n b =>
    split_ifs with c; · exact same
    rcases hq : s.procs[n]? with _ | q; · exact same
    have new {γ : Type} (l : List γ) (f : γ → Entry p Share) (e : ∀ y, (f y).slot = q.slot) (u : InUse s) : ∀ h ∈ s.disk ++ l.map f, h.slot < s.seeds.length :=
      all u.2 fun h hh => let ⟨y, _, k⟩ := List.mem_map.1 hh; k ▸ e y ▸ u.1 q (List.mem_of_getElem? hq)
    dsimp only [Option.elim]
    split
    exacts [fun _ _ _ _ => ⟨le_rfl, fun u => ⟨set hq rfl u, new _ _ (fun _ => rfl) u⟩⟩, fun _ => ⟨le_rfl, fun u => ⟨set hq rfl u, new _ _ (fun _ => rfl) u⟩⟩]
  case approve n ctx m =>
    show _ ∧ _
    split; · exact same
    rcases hq : s.procs[n]? with _ | q; · exact same
    dsimp only [Option.elim]
    split; swap; · exact same
    cases s.stored _ _ _; · exact same
    exact ⟨le_rfl, fun u => ⟨set hq rfl u, u.2⟩⟩
  case endorse => split_ifs; exacts [same, fun _ => same]
  case receive =>
    rcases ha : s.slot _ _ with _ | a; · exact same
    dsimp only [Option.elim]
    split_ifs
    · refine Keyed.lv_map _ fun _ => ?_
      split; swap; · exact same
      exact ⟨le_rfl, fun u => ⟨u.1, all u.2 fun q h => by cases List.mem_singleton.1 h; exact slot_used ha⟩⟩
    · exact same
  case erase => show _ ∧ _; cases s.stored _ _ _ <;> exact same
/-- No move reads the seed of a link key that is not shown, but for the move that shows it. -/
theorem seeds_blind (ids : Fin p.N → Seed) (kem : Fin K → Seed) (coins : Fin K → Seed → Seed32) (a : Fin K) (mv : Move p) {s : Drawn.State p} (u : InUse s)
    (ha : ¬ a.val < s.seeds.length) :
    (∀ k, hostL κ H E Ends ⟨⟨update kem a k, coins⟩, ids⟩ dec g mv s = hostL κ H E Ends ⟨⟨update kem a 0, coins⟩, ids⟩ dec g mv s) ∨
      ∀ k, ∀ r ∈ (hostL κ H E Ends ⟨⟨update kem a k, coins⟩, ids⟩ dec g mv s).support, a.val < r.2.seeds.length := by
  have off (k) {b : ℕ} (h : b ≠ a.val) (c) : Drawn.oracles κ K ids g ⟨update kem a k, coins⟩ c b = Drawn.oracles κ K ids g ⟨kem, coins⟩ c b := by
    have : nth (update kem a k) b = nth kem b := by
      unfold nth; split; swap; · rfl
      exact update_of_ne (fun e => h (congrArg Fin.val e)) ..
    funext w R; simp only [Drawn.oracles, this]
  have low {b : ℕ} (h : b < s.seeds.length) : b ≠ a.val := by omega
  cases mv
  case link j c old =>
    by_cases e : s.seeds.length = a.val
    swap; · exact .inl fun k => by simp only [hostL, Drawn.answer, off _ e]
    simp only [hostL, Drawn.answer]
    split_ifs
    · exact .inr fun k => leaves_fixed _ fun _ => (show a.val < (s.seeds ++ [_]).length by simp [e])
    · exact .inl fun _ => rfl
  all_goals refine .inl fun k => ?_
  case hash => rfl
  case approve => rfl
  case erase => rfl
  case join =>
    simp only [hostL, Drawn.answer]
    rcases h : s.slot _ _ with _ | b; · rfl
    simp only [Option.elim, off _ (low (slot_used h))]
  case receive =>
    simp only [hostL, Drawn.answer]
    rcases h : s.slot _ _ with _ | b; · rfl
    simp only [Option.elim, off _ (low (slot_used h))]
  case deliver n b =>
    simp only [hostL, Drawn.answer]
    rcases h : s.procs[n]? with _ | q; · simp only [Option.elim_none]
    simp only [Option.elim, off _ (low (u.1 q (List.mem_of_getElem? h)))]
  case endorse => simp only [hostL, Drawn.answer, Identity.sign, Drawn.oracles]
/-- With at most `n` moves other than calls of the hash, a link key is named early with a chance of at most `ahead`. -/
theorem early_le (ids : Fin p.N → Seed) (coins : Fin K → Seed → Seed32) {α : Type} {c : Prog (Move p) Move.Reply α} {n : ℕ}
    (hc : Law.Calls (fun x => !(x matches .hash _)) c n) :
    mean (unif (Fin K → Seed)) (fun kem => hit (hostL κ H E Ends ⟨⟨kem, coins⟩, ids⟩ dec g) (fun x s => ∃ a, Early κ kem a x s) c ⟨[], [], [], [], [], []⟩) ≤
      .ofReal (ahead p κ K n) := by
  refine ((mean_mono _ fun kem _ => hit_exists _ _ _).trans (mean_sum ..).le).trans
    ((sum_le_card_nsmul _ _ ((n : ℝ≥0∞) * ((2 * p.T : ℕ) * ENNReal.ofReal (kemSpread κ))) fun a _ => ?_).trans_eq ?_)
  · rw [Party.Seeds.mean_update a]
    exact mean_le _ fun kem _ => hit_hidden (Fine := InUse) (Gone := fun s => a.val < s.seeds.length)
      (g := fun k => hostL κ H E Ends ⟨⟨update kem a k, coins⟩, ids⟩ dec g) (B := fun k => Early κ (update kem a k) a) (unif Seed) 0
      (fun x s u r hr => (seeds_grow _ x s r hr).2 u)
      (fun k x s h => ⟨fun e => h.not_ge e.1, fun r hr => h.trans_le (seeds_grow _ x s r hr).1⟩) (fun x s u h => seeds_blind ids kem coins a x u h)
      (early_rare kem a) hc ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  · rw [ahead, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
end Gyre.Party.Many
