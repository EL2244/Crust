import Pingo.Powers.Witness.Setting
import Pingo.Powers.Proof.IdealHost
import Pingo.Powers.Proof.Words
import Common.Tools.CoupledDist
/-! # A control in the game: one corrupt holder too many

With three holders, `f = 1` and two corrupt holders each set seed has a corrupt member. The first message of the honest holder then
completes round 1. In the real world it follows from the known streams, and the simulator draws it. -/
noncomputable section
namespace Pingo.Powers.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
variable {G : Setting}

theorem real_mean {α : Type} (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) : mean (G.real.law A) g =
    mean G.streams fun t => mean (lawWith G.real.answer A (⟨t, none, fun _ _ => .unused⟩, fun _ => none)) fun r => g r.1 := by
  rw [Env.mean_law]
  exact (mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans (mean_pure _ _))

/-- The environment names zero streams, starts one holder, and says yes if its first message is zero. -/
def tester (i : G.Party) (name : G.Nonce → G.Name) : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix 0)
  let d ← call (Call.draw i)
  let ν := d.getD (Classical.arbitrary _)
  let a ← call (Call.start i ν (name ν))
  pure (∃ pid, a = some (pid, .round 0))

variable {L : G.Lay} {j : Fin G.T} {name : G.Nonce → G.Name}

theorem lone_message (alone : ∀ l, Honest L l → l = j) (small : G.f + 2 ≤ G.T) (hid : G.Table) (pid : G.Dg) :
    message L ⟨pid, []⟩ (mix hid 0) j = 0 := by
  have open' : ∀ U : Sets G.T G.f, ¬ G.Secret (group L U) := fun U s => by
    have := card_le_card (show univ.erase j ⊆ U.1 from fun l hl =>
      (secret_group L U).1 s l fun k => ne_of_mem_erase hl (alone l k))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, U.2] at this
    omega
  rw [message, termOf, points_congr (t' := 0) fun U _ => ⟨fun _ => mix_known _ _ _ (open' U), fun _ _ => mix_known _ _ _ (open' U)⟩,
    sum_eq_zero fun l hl => ?_, add_zero]
  · funext p
    simp only [term, keep]
    split_ifs with k
    · cases p with
      | none => cases k
      | some a => simp [form, points, inputs, Places.point]
    · rfl
  · have : ¬ G.Secret (pair L j l) := fun s => ne_of_mem_erase hl (alone l ((secret_pair L j l).1 s).2)
    simp only [padOf, mix_known _ _ _ this, Pi.zero_apply, mul_zero]
    exact keep_zero _ _

theorem tester_real (hj : Honest L j) (alone : ∀ l, Honest L l → l = j) (small : G.f + 2 ≤ G.T)
    (hn : ∀ ν, G.parse (name ν) = some (L, fun _ => ν)) : 1 ≤ mean (G.real.law (tester (L.S j) name)) ind := by
  rw [real_mean]
  refine le_mean _ fun hid _ => le_mean _ fun r hr => (ind_pos ?_).ge
  change r ∈ (lawWith (rh G) _ _).support at hr
  obtain ⟨r0, h0, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := real_pure (s' := ⟨hid, some 0, fun _ _ => .unused⟩) (a := ()) rfl h0
  obtain ⟨d, hd, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call, real_answer] at hd
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  simp only [engine, Runs.draw] at ha
  rw [if_pos ⟨hj, rfl⟩] at ha
  obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
  obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hb
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rw [lawWith_call, real_answer] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  simp only [engine, if_true, Option.getD_some, set_self, opens_of (hn c.1) j] at hz
  obtain ⟨w, -, hz⟩ := mem_lawWith_seq.1 hz
  obtain rfl := mem_lawWith_pure.1 hz
  exact ⟨w.1, congrArg (fun m => some (w.1, m)) ((if_pos (by simp [View.len])).trans
    (congrArg _ (lone_message alone small hid w.1)))⟩

theorem tester_ideal (hj : Honest L j) (alone : ∀ l, Honest L l → l = j) {a : G.Ser} (ha : a ∈ L.series)
    (hn : ∀ ν, G.parse (name ν) = some (L, fun _ => ν)) :
    mean (G.ideal.law (tester (L.S j) name)) ind ≤ 1 / Fintype.card G.F := by
  rw [Env.mean_law, show G.ideal.answer = host from funext fun c => funext fun t => ideal_answer c t]
  refine (mean_bind _ _ _).le.trans (mean_le _ fun own _ => (mean_map _ _ _).le.trans ((mean_bind _ _ _).le.trans
    (mean_le _ fun t _ => (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans ?_))))
  change mean (lawWith (σ := Both G) host _ _) _ ≤ _
  refine (mean_lawWith_call_seq _ _ _ _ _).le.trans ((mean_pure _ _).le.trans ((mean_lawWith_call_seq _ _ _ _ _).le.trans ?_))
  simp only [host]
  rw [if_pos ⟨hj, rfl⟩, mean_map]
  refine mean_le _ fun ν _ => (mean_lawWith_call_seq _ _ _ _ _).le.trans ?_
  simp only [host, if_true, Option.getD_some, set_self, opens_of (hn ν) j, mean_bind, mean_map]
  refine mean_le _ fun r _ => ?_
  have o : ∀ s : Fin G.T → Option G.Msg, Others L j s := fun _ l hl ne => absurd (alone l hl) ne
  rw [Log.send, if_pos (by simp [View.len]), mean_map]
  simp only [Log.round, if_pos (o _)]
  refine le_trans (mean_mono _ fun u _ => (mean_lawWith_pure _ _ _ _).le) ?_
  dsimp only
  generalize kappa L _ _ = κ
  generalize (others L j _ : G.Msg) = m
  refine le_trans (mean_ind_mono _ (E' := fun u : G.Msg => u (some a) = m (some a) - κ (some a)) fun u _ e => ?_) ?_
  · obtain ⟨_, e⟩ := e
    have := congrFun (Out.round.inj (Prod.mk.inj (Option.some.inj e)).2) (some a)
    have k : Uses L ((⟨r.1, []⟩ : G.View).len + 1) (some a) := ⟨ha, by simp, by simp [View.len]⟩
    simp only [keep, if_pos k, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this
    linear_combination this
  · rw [← mean_map (unif G.Msg) (· (some a)) fun x => ind (x = m (some a) - κ (some a)), Engine.Proof.unif_coord, mean_ind_eq,
      unif_apply, one_div]

theorem gap (pr : G.Printed) (hj : Honest L j) (alone : ∀ l, Honest L l → l = j) (small : G.f + 2 ≤ G.T) {a : G.Ser}
    (ha : a ∈ L.series) (hn : ∀ ν, G.parse (name ν) = some (L, fun _ => ν)) :
    1 - 1 / 2 ^ 254 ≤ statDist (G.real.law (tester (L.S j) name)) (G.ideal.law (tester (L.S j) name)) := by
  have e := (tester_real hj alone small hn).trans ((Coupled.of_statDist le_rfl).mean_le'
    (p' := G.ideal.law (tester (L.S j) name)) fun _ => ind_le_one _)
  rw [one_mul] at e
  have k := e.trans (add_le_add_left ((tester_ideal hj alone ha hn).trans (card_le pr)) _)
  have b : (1 : ℝ≥0∞) / 2 ^ 254 = .ofReal (1 / 2 ^ 254) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le]; simp
  rw [b, ← ENNReal.ofReal_add (by positivity) (statDist_nonneg _ _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (statDist_nonneg _ _))] at k
  linarith

set_option exponentiation.threshold 600 in
/-- **One corrupt holder too many.** At the printed numbers, with three holders, `f = 1` and two corrupt holders, an environment with
one call of the hash and one draw tells the worlds apart with a gap of at least `1 - 2⁻²⁵⁴`, so they do not lie within the bound. -/
theorem tooMany : ∃ G : Setting, G.Printed ∧ Full G ∧ G.T = 3 ∧ G.f = 1 ∧ #G.corrupt = 2 ∧ ¬ G.Close ∧
    ∃ A : Prog G.Call (Call.Ans G) Prop, A.Calls Call.hashes 1 ∧ A.Calls Call.draws 1 ∧
      1 - 1 / 2 ^ 254 ≤ statDist (G.real.law A) (G.ideal.law A) := by
  let G := setting 3 3 1 (by norm_num) {1, 2}
  let L : G.Lay := ⟨Function.Embedding.refl _, univ⟩
  have h : ∀ l : Fin 3, Honest L l ↔ l = 0 := fun l => by
    show l ∉ ({1, 2} : Finset (Fin 3)) ↔ _
    revert l; decide
  have k := gap (L := L) (j := (0 : Fin 3)) (name := fun ν => (true, L, fun _ => ν)) (setting_printed _ _) ((h _).2 rfl)
    (fun l => (h l).1) le_rfl (a := (0 : Fin (2 ^ 16))) (mem_univ _) fun _ => rfl
  have c1 : ∀ i name, (tester (G := G) i name).Calls Call.hashes 1 := fun _ _ =>
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have c2 : ∀ i name, (tester (G := G) i name).Calls Call.draws 1 := fun _ _ =>
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
  refine ⟨G, setting_printed _ _, setting_full _ _ le_rfl, rfl, rfl, rfl, fun c => ?_, _, c1 .., c2 .., k⟩
  exact absurd (k.trans (c _ _ 1 1 (c1 ..) (c2 ..))) (by norm_num [bound])

end Pingo.Powers.Witness
