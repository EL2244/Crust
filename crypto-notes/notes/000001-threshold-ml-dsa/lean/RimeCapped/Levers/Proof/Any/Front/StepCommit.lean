import RimeCapped.Levers.Proof.Any.Front.StepCommitLaw
/-! # Any T of N: the step Commit -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (made result)
variable {G : Sharing} {D : Draws G} {i : Party G} {a : Rho × Mat} {key : Key G} {b N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g : Dig}

/-! ## New secrets -/
/-- The bytes, label, token or seed that a cell names. -/
def nameFresh : Spot G → Option Seed | .inr (.inl (.token _ _ x)) => some x | _ => none
def nameLabel : Spot G → Option Dig | .inr (.inr (.own _ d)) => some d | _ => none
def nameToken : Spot G → Option Dig | .inr (.inl (.seeds tk)) | .inr (.inl (.draw tk _ _)) => some tk | _ => none
def nameLow : Spot G → Option Seed | .inr (.inl (.low _ _ x)) => some x | _ => none
def nameHigh : Spot G → Option Seed | .inr (.inl (.high _ _ x)) => some x | _ => none
theorem hides_new {σ : Secret G.ρ} {u : Rec G} (h1 : ¬ Old T t.all nameFresh (fun k => (ω k.run).fresh) σ.fresh)
    (h2 : ¬ Old T t.all nameToken (fun k => (ω k.run).tk) σ.tk) (h3 : ¬ Old T t.all nameLow (fun k => (ω k.run).sd) σ.sd)
    (h4 : ¬ Old T t.all nameHigh (fun k => (ω k.run).sd') σ.sd') (z : Spot G) (hz : Hides t.gid σ u z) : T z = none ∧ ¬ Covered t ω z := by
  rcases z with y | c | d
  · exact hz.elim
  · cases c with
    | token g l x => exact ⟨Old.none h1 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h1 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | seeds tk => exact ⟨Old.none h2 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h2 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | draw tk n j => exact ⟨Old.none h2 (congrArg some hz), fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h2 (.inr ⟨k, hk, hz.symm.trans e⟩)⟩
    | low g l x => exact ⟨Old.none h3 (congrArg some hz.2.2.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h3 (.inr ⟨k, hk, hz.2.2.1.symm.trans e.2.2.1⟩)⟩
    | high g l x => exact ⟨Old.none h4 (congrArg some hz.2.2.1),
        fun | .inl ⟨_, e⟩ => nomatch e | .inr ⟨k, hk, e⟩ => h4 (.inr ⟨k, hk, hz.2.2.1.symm.trans e.2.2.1⟩)⟩
    | _ => exact hz.elim
  · exact hz.elim

/-! ## The end of Commit -/
/-- The relation once all cells are filled, with the record that Commit makes. -/
theorem tabs_entered {S : Table D} {fr tk y} {s : Seed × Seed} {lo hi} (hg : t.gid = some g) (hs : t.Shape)
    (h : Tabs a b (entered t i none) (update ω t.count ⟨fr, tk, s.1, s.2, 0, 0⟩) S T') (hlo : S.low g i s.1 = some lo)
    (hhi : S.high g i s.2 = some hi) (hd : ∀ n j, n ≠ 0 → S (cell (.draw tk n j)) = none)
    (new : ∀ u ∈ t.sessions, u.i = i → u.seed (ω u.run) ≠ s.1) (o : Option (Fin G.ρ.K → Pair)) (hy : o.getD 0 = y) :
    let v := o.bind fun y => made a.2 y lo hi
    Tabs a b (entered t i (v.map (·.1))) (update ω t.count ⟨fr, tk, s.1, s.2, y, (v.map (·.2)).getD 0⟩) S T' := by
  intro v
  have h' := (h.agree (agree_dead (σ' := ⟨fr, tk, s.1, s.2, y, (v.map (·.2)).getD 0⟩) hs ⟨rfl, rfl, rfl, rfl⟩)).1
  rcases hv : v with _ | ⟨r, f⟩
  · rw [hv] at h'; exact h'
  rw [hv] at h'
  obtain ⟨y₀, rfl, h1⟩ := Option.bind_eq_some_iff.1 hv
  obtain rfl : y₀ = y := hy
  obtain ⟨p, hp, h3⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨p', hp', h4⟩ := Option.map_eq_some_iff.1 h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
  refine h'.handle hs hg ?_ ?_ fun u hu e c => ?_
  · rw [update_self]
    refine ⟨hlo.trans ?_, hhi.trans ?_⟩
    · rw [← Prod.mk.eta (p := lo), hp]; congr 3; funext j; simp [Rec.new, Rec.nonces, lowPads, Levers.Mid.low_add, Levers.Mid.low_pad]
    · rw [← Prod.mk.eta (p := hi), hp']; congr 3; funext j; simp [Rec.new, Rec.nonces, Rec.pads, highPads, Levers.Mid.top_pad]
  · rw [update_self]; exact hd
  · have o := (h'.own g hg u hu).1
    rw [update_of_ne (hs.lt u (St.mem_all hu)).ne, c] at o
    exact new u hu e (h'.clean.low o hlo).2.2.1

/-- The last three calls, on the table S that holds the token and the coins. -/
theorem below_streams {fr : Seed} {lb tk : Dig} (w : Fin G.ρ.K → D.Coins) (hg : t.gid = some g) (h : Tabs a b t ω T T')
    (hQ : b + most G ≤ Q) (hN : t.count + 1 ≤ N) (h1 : ¬ Old T t.all nameFresh (fun k => (ω k.run).fresh) fr)
    (h0 : T (sealed (.own i lb)) = none) (h2 : ¬ Old T t.all nameToken (fun k => (ω k.run).tk) tk) (o : Option (Fin G.ρ.K → Pair)) :
    Below (fun r r' => After a (b + most G) r'.2 ((r.1.map (·.1), { t.real ω with
        sessions := (t.real ω).sessions ++ (r.1.map fun r => (i, .committed r.2)).toList }), r.2) r'.1)
      (2 * ((Q + N) / 2 ^ 384) + (clash Q N + (clash Q N + 0))) (streams D i g tk (result a.2 tk o))
      (puts G.ρ.K (fun j => cell (.draw tk 0 j)) w (update (update T (cell (.token g i fr)) (some lb)) (sealed (.own i lb)) (some tk)))
      ((unif (Seed × Seed)).bind fun s => (padded D.short _).bind fun lo => (padded D.short' _).bind fun hi =>
        pure (landed a.2 t i T' ω fr tk o s lo hi)) := by
  have hC : most G = G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2) := rfl
  have hT : Tab.size T ≤ Q := h.size.trans (by exact_mod_cast le_self_add.trans hQ)
  have hL : t.all.length ≤ N := h.shape.length.trans (le_self_add.trans hN)
  set S := puts G.ρ.K (fun j => cell (.draw tk 0 j)) w (update (update T (cell (.token g i fr)) (some lb)) (sealed (.own i lb)) (some tk)) with hS
  have keep : ∀ z, (∀ j, z ≠ cell (.draw tk 0 j)) → z ≠ cell (.token g i fr) → z ≠ sealed (.own i lb) → S z = T z := fun z e1 e2 e3 => by
    rw [hS, puts_other _ e1, update_of_ne e3, update_of_ne e2]
  refine Below.fresh_unless (z := cell (.seeds tk)) ((keep _ (by simp) (by simp) (by simp)).trans (Old.none h2 rfl))
    (fun s : Seed × Seed => Old T t.all nameLow (fun k => (ω k.run).sd) s.1 ∨ Old T t.all nameHigh (fun k => (ω k.run).sd') s.2) ?_
    fun s hs => ?_
  · refine (mean_ind_or_le _ _ _).trans ?_
    show mean (unif (Seed × Seed)) _ + mean (unif (Seed × Seed)) _ ≤ _
    simp only [mean_unif_prod (α := Seed), mean_const]
    rw [two_mul, ← card_Seed]
    exact add_le_add (mean_old hT hL _ _) (mean_old hT hL _ _)
  obtain ⟨h3, h4⟩ := not_or.1 hs
  set ω₁ := update ω t.count ⟨fr, tk, s.1, s.2, 0, 0⟩ with hω
  have mem : Rec.new t.count i 0 0 ∈ (entered t i none).all := mem_entered_none.2 (.inl rfl)
  have at₁ : ω₁ (Rec.new t.count i 0 0).run = ⟨fr, tk, s.1, s.2, 0, 0⟩ := update_self ..
  have own : ∀ z, Hides t.gid ⟨fr, tk, s.1, s.2, 0, 0⟩ (.new t.count i 0 0) z → Covered (entered t i none) ω₁ z := fun z hz =>
    .inr ⟨_, mem, at₁.symm ▸ hz⟩
  have k0 : Tabs a b (entered t i none) ω₁ T T' := h.enter (by simp [hg]) (hides_new h1 h2 h3 h4)
  have k1 := k0.add_hidden (plain_cell (.token g i fr)) (own _ rfl) (Old.none h1 rfl) (fun _ _ _ _ _ e => by cases e) (v := lb) (not_hits rfl)
  have k2 := k1.add_hidden (plain_own i lb) (.inl ⟨_, rfl⟩) (by rw [update_of_ne (by simp)]; exact h0) (fun _ _ _ _ _ e => by cases e) (v := tk)
    (not_hits rfl)
  have k3 : Tabs a (b + 1 + 1 + G.ρ.K) (entered t i none) ω₁ S T' := by
    have := k2.toBase.add_draws mem rfl 0 (fun j => by
      rw [update_of_ne (by simp), update_of_ne (by simp), at₁]; exact Old.none h2 rfl) w
    have key : ∀ tk' : Dig, tk' = tk → ∀ U : Table D, puts G.ρ.K (fun j => cell (.draw tk' 0 j)) w U =
        puts G.ρ.K (fun j => cell (.draw tk 0 j)) w U := by rintro _ rfl _; rfl
    rw [key _ (by rw [at₁])] at this
    exact ⟨this, fun g' e => (k2.guards g' e).puts (c := fun j => .draw tk 0 j) w fun _ _ _ => ⟨nofun, nofun⟩,
      k2.seals.puts (c := fun j => .draw tk 0 j) w⟩
  have k4 := k3.add_hidden (plain_cell (.seeds tk)) (own _ rfl) ((keep _ (by simp) (by simp) (by simp)).trans (Old.none h2 rfl))
    (fun _ _ _ _ _ e => by cases e) (v := s) (not_hits rfl)
  have hL' : (entered t i none).all.length ≤ N := k0.shape.length.trans hN
  have e4 : update S (cell (.seeds tk)) (some s) (cell (.low g i s.1)) = none := by
    rw [update_of_ne (by simp), keep _ (by simp) (by simp) (by simp)]; exact Old.none h3 rfl
  refine Below.fresh_unless (z := cell (.low g i s.1)) e4 (Hits (entered t i none) _ _)
    (mean_hits (k4.size.trans (by exact_mod_cast (by omega : b + 1 + 1 + G.ρ.K + 1 ≤ Q))) hL' _) fun lo hlo => ?_
  have k5 := k4.add_hidden (plain_cell (.low g i s.1)) (own _ ⟨hg, rfl, rfl, Nat.zero_lt_two⟩) e4 (fun _ _ _ _ _ e => by cases e) hlo
  have e5 : update (update S (cell (.seeds tk)) (some s)) (cell (.low g i s.1)) (some lo) (cell (.high g i s.2)) = none := by
    rw [update_of_ne (by simp), update_of_ne (by simp), keep _ (by simp) (by simp) (by simp)]; exact Old.none h4 rfl
  refine Below.fresh_unless (z := cell (.high g i s.2)) e5 (Hits (entered t i none) _ _)
    (mean_hits (k5.size.trans (by exact_mod_cast (by omega : b + 1 + 1 + G.ρ.K + 1 + 1 ≤ Q))) hL' _) fun hi hhi => ?_
  have k6 := k5.add_hidden (plain_cell (.high g i s.2)) (own _ ⟨hg, rfl, rfl, Nat.zero_lt_succ 3⟩) e5 (fun _ _ _ _ _ e => by cases e) hhi
  refine Below.pure ⟨?_, ?_, (tabs_entered hg h.shape k6 ?_ (update_self ..) (fun n j hn => ?_) (fun u hu e c => ?_) o rfl).mono (by omega)⟩
  · cases o <;> simp [result, landed, Function.comp_def]
  · simp only [landed, real_entered h.shape]
    rcases o with _ | y
    · rfl
    · simp only [result, Option.bind_some]
      cases made a.2 y lo hi <;> rfl
  · exact (update_of_ne (by simp) _ _).trans (update_self ..)
  · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), keep _ (by simp [hn]) (by simp) (by simp)]
    exact Old.none h2 rfl
  · have o := (h.own g hg u hu).1
    rw [c] at o
    exact h3 (.inl ⟨cell (.low g u.i s.1), by rw [show T (cell (.low g u.i s.1)) = _ from o]; nofun, rfl⟩)

theorem step_commit (i : Party G) : StepAt D a key (.commit i) := by
  intro t T' b Q N s hQ hN
  by_cases hg : t.gid.isSome ∧ i ∉ G.C.1
  swap
  · have e : (t.gid.filter fun _ => i ∉ G.C.1) = none := by
      rcases c : t.gid with _ | g
      · rfl
      · simpa [c, Option.filter] using hg
    refine matches_plain (fun _ => 0) (fun ω T h => ?_) (fun r hr => ?_) (by simp)
    · simp only [answer, if_neg hg, Direct.answer, show (t.real ω).gid = t.gid from rfl, e, Option.elim_none]
      exact Below.pure ⟨rfl, rfl, h.mono le_self_add⟩
    · simp only [answer, if_neg hg] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
  obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 hg.1
  have hN' : t.count + 1 ≤ N := hN
  have hc : cost (G := G) (.commit i) = most G := rfl
  rw [hc] at hQ ⊢
  refine matches_of (eagerCommit D a.2 t i T') (fun _ => (Q + N) / 2 ^ 384 + (((Q + (0 : ℕ)) / 2 ^ 512) + ((Q + N) / 2 ^ 512 +
    (2 * ((Q + N) / 2 ^ 384) + (clash Q N + (clash Q N + 0)))))) (fun ω T h => ?_)
    (fun Φ hΦ => (commit_law s.shape hg Φ hΦ).le) ?_
  · have hT : Tab.size T ≤ Q := h.size.trans (by exact_mod_cast le_self_add.trans hQ)
    have hL : t.all.length ≤ N := h.shape.length.trans (le_self_add.trans hN')
    have e : Direct.answer D a key (.commit i) (t.real ω) = (fun r => (r.map (·.1), { t.real ω with
        sessions := (t.real ω).sessions ++ (r.map fun r => (i, .committed r.2)).toList })) <$> (Direct.commit D i a.2 g).run := by
      show Option.elim (t.gid.filter _) _ _ = _
      rw [eg, Option.filter_some, if_pos (by simpa using hg.2)]; rfl
    rw [e, ← id_map (eagerCommit D a.2 t i T' ω)]
    refine Below.map (mid := fun r r' => After a (b + most G) r'.2 ((r.1.map (·.1), { t.real ω with
      sessions := (t.real ω).sessions ++ (r.1.map fun r => (i, .committed r.2)).toList }), r.2) r'.1) ?_ fun _ _ c => c
    rw [commit_run]
    refine (Below.sample (e := fun fr => ind (Old T t.all nameFresh (fun k => (ω k.run).fresh) fr) + _) _
      fun fr _ => Below.unless _ fun h1 => ?_).weaken (by
        rw [mean_add_const]; exact add_le_add (card_Seed ▸ mean_old hT hL _ _) le_rfl)
    refine Below.fresh_unless (z := cell (.token g i fr)) (Old.none h1 rfl) (Old T ([] : List ℕ) nameLabel fun _ => 0)
      (card_Dig ▸ mean_old hT le_rfl _ _) fun lb h0 => ?_
    refine Below.fresh_unless (z := sealed (.own i lb)) ((update_of_ne (by simp) _ _).trans (Old.none h0 rfl))
      (Old T t.all nameToken fun k => (ω k.run).tk) (card_Dig ▸ mean_old hT hL _ _) fun tk h2 => ?_
    have inj : Injective fun j : Fin G.ρ.K => cell (G := G) (.draw tk 0 j) := fun _ _ e => by simpa using e
    refine Below.puts inj (fun j => by rw [update_of_ne (by simp), update_of_ne (by simp)]; exact Old.none h2 rfl) D.coins (fun _ v => v)
      (fun _ => (PMF.map_id _).symm) fun w => ?_
    have := below_streams (i := i) w eg h hQ hN' h1 (Old.none h0 rfl) h2 (every fun j => D.nonce a.2 (w j))
    refine Below.congr (d := (every fun j => D.nonce a.2 (w j)).elim (pure none) fun y => streams D i g tk (result a.2 tk (some y))) ?_ ?_ rfl
    · revert this
      rcases every fun j => D.nonce a.2 (w j) with _ | y <;> intro this
      · refine Below.early (streams D i g tk fun _ _ _ => ()) (this.congr ?_ rfl)
        simp only [streams, bind_assoc, pure_bind]; rfl
      · exact this
    · rw [run_bind, run_each_pure (v := fun j => D.nonce a.2 (w j)) fun j => ?_, PMF.pure_bind]
      rw [run_map]
      exact (congrArg _ (run_known (puts_self inj _ j))).trans (PMF.pure_map _ _)
  · have h5 : (5 : ℝ≥0∞) ≤ most G := by exact_mod_cast (by omega : 5 ≤ G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2))
    rw [mean_const]
    calc _ ≤ 5 * (guess N + clash Q N) + stale Q := by
          simp only [guess, clash, stale, Nat.cast_zero, add_zero, div_eq_mul_inv]
          generalize (2 ^ 384 : ℝ≥0∞)⁻¹ = u; generalize (2 ^ 512 : ℝ≥0∞)⁻¹ = v
          exact le_self_add.trans_eq (b := _ + (2 * N * u + (3 * Q + 2 * N) * v)) (by ring)
      _ ≤ _ := by
          simp only [Move.isOracle, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
          exact le_trans (by gcongr) le_self_add
end RimeCapped.Levers.Any.Middle
