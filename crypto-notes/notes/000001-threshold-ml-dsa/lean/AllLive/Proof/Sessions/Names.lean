import AllLive.Proof.Sessions.Shared
/-! # Tokens by number, unless fresh bytes repeat -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple
open Finset hiding image
open scoped ENNReal
open Rime (gaussianSample)
variable {G : Setting} {α : Type}
namespace Names
/-- A Commit after its fresh bytes. -/
def rest (tok : Token G) (b : Fixed G) (gid : Dig) (i : G.Party) (n : ℕ) (fresh : Seed) : L G (Option (Tok G.r)) := do
  (← nonces tok b gid i n fresh).elim (pure none) fun y => do ends b gid i n fresh y (← tok b gid i n fresh .seed)
section Routes
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Side R σ} {h' : Host R' σ'} {low : (z : Low G) → Prog Q R z.Ans}
  {low' : (z : Low G) → Prog Q' R' z.Ans} {I : σ → σ' → Prop} {tok tok' : Token G} {b : Fixed G} {gid i n fresh}
  (l : ∀ x t t', I t t' → Le h h' ((tok b gid i n fresh x).via low) t ((tok' b gid i n fresh x).via low') t' fun a u a' u' => a' = a ∧ I u u')
include l
theorem many_le {k : ℕ} (x : Fin k → Under G.r) (g : (j : Fin k) → (x j).Ans → α) {t t'} (e : I t t') :
    Le h h' ((each k fun j => g j <$> tok b gid i n fresh (x j)).via low) t ((each k fun j => g j <$> tok' b gid i n fresh (x j)).via low') t'
      fun a u a' u' => a' = a ∧ I u u' := by
  simp only [via_each, Common.via_map]
  exact Le.each (fun j _ _ e => (l _ _ _ e).map fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩) _ _ e
theorem rest_le (k : Keeps h h' low low' I) {t t'} (e : I t t') :
    Le h h' ((rest tok b gid i n fresh).via low) t ((rest tok' b gid i n fresh).via low') t' fun o u o' u' =>
      (o = none ∧ o' = none ∧ I u u') ∨ ∃ a, o = some a ∧ o' = some a ∧ a.n = n ∧ a.fresh = fresh ∧ I u u' := by
  simp only [rest, nonces, Common.via_bind, Common.via_map]
  refine Le.bind (J := fun (a : Option (Fin G.r.K → Pair)) u a' u' => a' = a ∧ I u u')
    ((many_le l (fun k => .nonce k) (fun _ => gaussianSample (32 * G.r.V, 1) (G.r.V, 1)) e).map fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩)
    fun o u o' u' ⟨e, j⟩ => ?_
  subst e
  cases o' with
  | none => exact .pure (.inl ⟨rfl, rfl, j⟩)
  | some y =>
    simp only [Option.elim, Common.via_bind]
    exact (l _ _ _ j).bind fun _ _ _ _ j => by rw [j.1]; exact (k.ends b gid i n fresh y _ j.2).mono fun _ _ _ _ => .inr
theorem test_le {a : Tok G.r} (en : a.n = n) (ef : a.fresh = fresh) (lb) {t t'} (e : I t t') :
    Le h h' (((tokened tok false).test b gid i a lb).via low) t (((tokened tok' false).test b gid i a lb).via low') t'
      fun o u o' u' => o' = o ∧ I u u' := by
  subst en ef
  simp only [tokened, Common.via_bind, Common.via_pure]
  exact (many_le l (fun k => .pad lb k) (fun _ => gaussianSample (2 ^ 31, 1) (1, 1)) e).bind fun _ _ _ _ j =>
    (l (.coin lb) _ _ j.2).bind fun _ _ _ _ j' => .pure ⟨by rw [j.1, j'.1], j'.2⟩
end Routes

/-- The cells, and a call that draws fresh bytes. -/
abbrev Wide (G : Setting) : Low G ⊕ Unit → Type := Two Low.Ans fun _ => Seed
def lowIn (z : Low G) : Prog _ (Wide G) z.Ans := call (Sum.inl z)
/-- The table, the fresh bytes so far, and whether one of the first `qc` draws repeated. -/
abbrev Noted (G : Setting) := LowTab G × List Seed × Bool
def host : Host (Wide G) (Noted G)
  | .inl z, u => (lowHost G z u.1).map fun r => (r.1, r.2, u.2)
  | .inr _, u => (unif Seed).map fun x => (x, u.1, x :: u.2.1, u.2.2 || decide (u.2.1.length < G.qc ∧ x ∈ u.2.1))
def side : Side (Wide G) (Noted G) := ⟨host, (·.2.2 = true), by
  rintro (z | z) u d r hr <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> simp [d]⟩
theorem law_lowIn (z : Low G) (u : Noted G) : lawWith host (lowIn z) u =
    peek (Low.law false z) (u.1 z) u fun v => (update u.1 z (some v), u.2) := by
  rw [lowIn, law_call, host, lowHost, lazyHost, lazyT_call]; exact peek_map _ _ _ _ fun T => (T, u.2)
def noting : Sim G (Wide G) := { (tokened byLasting false).via lowIn with
  close := fun b gid i n => (call (Sum.inr ()) : Prog _ (Wide G) Seed) >>= fun fresh => (rest byLasting b gid i n fresh).via lowIn }

/-! ## The notes change nothing -/
def first : Tie G (LowTab G) (Noted G) := fun _ _ S T u => u.1 = T ∧ ∀ w ∈ S, w.a' = w.a
variable {c : Outer.Written G} {n : ℕ} {S : Set (Wait G)}
theorem first_read (z : Low G) (T u) (e : first c n S T u) :
    Le (.plain (lowHost G)) host (call z) T (lowIn z) u fun a T a' v => a' = a ∧ first c n S T v :=
  Le.peek (law_read ..) ((law_lowIn ..).trans (by rw [e.1])) (fun _ => ⟨rfl, e⟩) fun _ _ => ⟨rfl, by rw [← e.1], e.2⟩
theorem first_keeps : Keeps (.plain (lowHost G)) host call lowIn (first c n S) := fun z T u _ => first_read z T u
theorem first_token (b : Fixed G) (gid i k fresh x T u) (e : first c n S T u) : Le (.plain (lowHost G)) host
    ((byLasting b gid i k fresh x).via call) T ((byLasting b gid i k fresh x).via lowIn) u fun a T a' v => a' = a ∧ first c n S T v := by
  simp only [byLasting, Common.via_bind, Common.via_call]
  exact (first_read _ _ _ e).bind fun _ _ _ _ j => by rw [j.1]; exact first_keeps.plain (plain_at _ x) j.2
theorem fits_first (b : Fixed G) : Fits (.plain (lowHost G)) host (tokened byLasting false) noting b first where
  mono _ _ _ _ _ _ _ i _ s := ⟨i.1, fun w hw => i.2 w (s hw)⟩
  read x c n S T u i := by
    have := first_keeps.plain (plain_planted b x) i
    rw [via_self] at this; exact this
  f y c n S T u i := by
    have := first_keeps.plain (Plain.call (z := .f y) rfl) i
    rw [via_self] at this; exact this
  mask i s lb k v K K' n S T u lv j := by
    have := first_keeps.inner false b i s lb k v lv j
    rw [via_self] at this; exact this
  close gid i c n S T u j _ _ := by
    refine Le.bind (f := rest byLasting b gid i n) (J := fun a T a' v => a' = a ∧ first c n S T v)
      (Le.peek (law_sample ..) (law_call ..) (fun _ => ⟨rfl, j⟩) fun _ _ => ⟨rfl, j⟩) fun fresh T _ v ⟨e, j⟩ => ?_
    have := rest_le (first_token b gid i n fresh) first_keeps j
    rw [via_self] at this; subst e
    refine this.mono fun _ _ _ _ k => k.imp id fun ⟨a, e, e', en, _, k⟩ => ⟨a, a, e, e', en, rfl, rfl, k.1, ?_⟩
    rintro w (rfl | hw)
    · rfl
    · exact k.2 w hw
  shown w c n S T u i _ hw _ := by
    refine .pure ⟨by rw [i.2 w hw], rfl, i.1, ?_⟩
    rintro v (rfl | hv)
    · exact i.2 w hw
    · exact i.2 v hv.1
  test w lb c n S T u i _ hw _ := by
    rw [i.2 w hw]
    have := test_le (first_token b w.gid w.i w.a.n w.a.fresh) rfl rfl lb i
    rw [via_self] at this
    exact this.mono fun _ _ _ _ j => ⟨j.1, j.2.1, fun v hv => j.2.2 v hv.1⟩

/-! ## A repeat is rare -/
/-- The chance that a repeat has come or is still to come. -/
def risk (u : Noted G) : ℝ≥0∞ := if u.2.2 then 1 else ∑ j ∈ Ico u.2.1.length G.qc, (j : ℝ≥0∞) / 2 ^ 384
theorem card_seed : Fintype.card Seed = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem hit_le (l : List Seed) : avg (unif Seed) (fun x => if x ∈ l then 1 else 0) ≤ (l.length : ℝ≥0∞) / 2 ^ 384 := by
  have : avg (unif Seed) (fun x => if x ∈ l then 1 else 0) = (#l.toFinset : ℝ≥0∞) / 2 ^ 384 := by
    unfold avg
    simp only [PMF.uniformOfFintype_apply, card_seed, tsum_fintype, mul_ite, mul_one, mul_zero, ← List.mem_toFinset]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]; push_cast; rfl
  rw [this]; gcongr; exact l.toFinset_card_le
theorem risk_falls (x) (u : Noted G) : avg (host x u) (fun r => risk r.2) ≤ risk u := by
  rcases x with z | z
  · rw [host, avg_map']; exact avg_le fun _ => le_rfl
  · rw [host, avg_map']
    obtain ⟨T, l, _ | _⟩ := u
    · by_cases c : l.length < G.qc
      · refine (avg_le_avg (F' := fun x => (if x ∈ l then 1 else 0) + ∑ j ∈ Ico (l.length + 1) G.qc, (j : ℝ≥0∞) / 2 ^ 384)
          fun x _ => ?_).trans ?_
        · by_cases e : x ∈ l <;> simp [risk, c, e]
        · rw [avg_eq_mean, mean_add, mean_const]
          simp only [risk, Bool.false_eq_true, if_false]
          rw [sum_eq_sum_Ico_succ_bot c]; exact add_le_add (hit_le l) le_rfl
      · refine avg_le fun x => ?_
        simp only [risk, c, false_and, decide_false, Bool.or_self, Bool.false_eq_true, if_false, List.length_cons]
        rw [Ico_eq_empty (by omega), sum_empty]; exact zero_le
    · exact avg_le fun x => by simp [risk]
theorem rare (p : Prog _ (Wide G) α) :
    avg (lawWith host p (fun _ => none, [], false)) (fun r => indB r.2.2.2) ≤ .ofReal (G.qc ^ 2 / 2 ^ 385) := by
  refine (val_le_falls (h := host) (fin := fun _ u => indB u.2.2) risk (fun _ u => ?_) risk_falls p _).trans ?_
  · unfold risk indB; split <;> simp
  · simp only [risk, Bool.false_eq_true, if_false, List.length_nil, div_eq_mul_inv, ← sum_mul]
    rw [show ∑ j ∈ Ico 0 G.qc, (j : ℝ≥0∞) = (∑ j ∈ Ico 0 G.qc, j : ℕ) by push_cast; rfl]
    have : (∑ j ∈ Ico 0 G.qc, j) * 2 ≤ G.qc ^ 2 := by
      rw [← range_eq_Ico, sum_range_id_mul_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
    generalize ∑ j ∈ Ico 0 G.qc, j = k at this
    rw [← ENNReal.ofReal_natCast, show ((2 : ℝ≥0∞) ^ 384)⁻¹ = .ofReal ((2 ^ 384)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (k : ℝ) * 2 ≤ G.qc ^ 2 := by exact_mod_cast this
    have n0 : (0 : ℝ) < 2 ^ 384 := by positivity
    rw [pow_succ 2 384]; generalize (2 : ℝ) ^ 384 = y at n0
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ n0 (by positivity)]; nlinarith
end Names
end AllLive.Proof
