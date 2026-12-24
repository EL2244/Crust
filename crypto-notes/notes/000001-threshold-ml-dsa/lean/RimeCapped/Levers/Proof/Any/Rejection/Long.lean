import RimeCapped.Levers.Proof.Any.Rejection.Counts
import RimeCapped.Levers.Proof.Rejection.Long
import RimeCapped.Levers.Proof.Rejection.Offers
import RimeCapped.Levers.Proof.Any.Rejection.Picks
import RimeCapped.Proof.Any.Rejection.Long
/-! # The chance of a shift over ν_Z, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open RimeCapped.Reject (chal)
open Reject (steered mean_pick_or)
open RimeCapped.Any.Teams.Long (potential)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {δ : ℝ≥0∞}
/-- The sum of Φ over the sets that the offsets offer to a team. -/
def onOffer (os : G.ρ.Offsets) (x : G.ρ.Low) (keys : G.ρ.Keys) (Φ : G.ρ.Places → ℝ≥0∞) : ℝ≥0∞ := ∑ e, (offer os x keys e).elim 0 fun v => Φ v.2
theorem le_onOffer {os : G.ρ.Offsets} {x keys e I} (Φ : G.ρ.Places → ℝ≥0∞) (h : ∃ o, offer os x keys e = some (o, I)) : Φ I ≤ onOffer os x keys Φ :=
  le_trans (by rw [h.choose_spec]; rfl) (single_le_sum (f := fun e => (offer os x keys e).elim 0 fun v => Φ v.2) (fun _ _ => zero_le) (mem_univ e))
namespace Long

theorem sum_update {β : Type} (φ : β → ℝ≥0∞) (f : Name G → β) {m : Name G} (hm : m ∈ names G) (v : β) :
    ∑ i ∈ names G, φ (update f m v i) = φ v + ∑ i ∈ (names G).erase m, φ (f i) := by
  rw [← add_sum_erase _ _ hm, update_self]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
/-- The chance that some honest signer has a long shift on the set I, bounded by a sum. -/
def rate (g : Seed → Out) (key : Key G) (S : Signers G) (I : G.ρ.Places) : ℝ≥0∞ := ∑ l ∈ S.honest, longRate g (key.rest l S) I
/-- A bound on the chance that the team still meets a long shift. -/
def ahead (g : Seed → Out) (key : Key G) (T : Option (Crew G)) : ℝ≥0∞ := T.elim 0 fun T =>
  T.aim.elim (onOffer T.offsets T.x T.keys (steered (rate g key T.S))) fun z =>
    ∑ l ∈ T.S.honest, ind (Over (key.rest l T.S) (G.ρ.level G.ρ.Z) (z.1, T.val))
def owed (g : Seed → Out) (key : Key G) (δ : ℝ≥0∞) (t : Shared G) : ℝ≥0∞ :=
  δ * free t.log.attempts + ∑ m ∈ names G, ahead g key (t.log.teams m)
def risk (g : Seed → Out) (key : Key G) (δ : ℝ≥0∞) (t : Shared G) : ℝ≥0∞ := if t.long then 1 else owed g key δ t
theorem risk_le {t' : Shared G} (h : ¬ t.long) (e : t'.long = t.long) : risk g key δ t' = owed g key δ t' := if_neg (e ▸ h)
theorem act_le (h0 : ∃ o, G.ρ.Fits (chal g o)) (hg : (G.ρ.k : ℕ) ≤ G.ρ.g) (W : Wf key t) (L : Reads G.ρ) (hδ : ∀ (S : Signers G) base os, mean L.index (fun k => mean (unif G.ρ.Keys) fun keys =>
      onOffer os (low k + base) keys (steered (rate g key S))) ≤ #S.honest * δ) (a) {c : Core.Call G} (p : Plan G c) (V : p.Valid key t) :
    mean (L.engine.act κ g key t a p) (fun r => risk g key δ r.2.1) ≤ risk g key δ t := by
  by_cases long : t.long
  · exact mean_le _ fun r hr => by rw [risk, risk, if_pos long, if_pos ((L.engine.leads a p r hr).lost.2 long)]
  rw [risk_le long rfl]
  have same {t' : Shared G} (e : t'.long = t.long) (f : free t'.log.attempts = free t.log.attempts) (h : t'.log.teams = t.log.teams) :
      risk g key δ t' ≤ owed g key δ t := by rw [risk_le long e, owed, owed, f, h]
  cases p with
  | calm => exact (mean_pure ..).le.trans (same rfl rfl rfl)
  | hash => exact (mean_map ..).le.trans (mean_le _ fun _ _ => same rfl rfl rfl)
  | draw i slot join =>
    simp only [Engine.act, Reads.engine, mean_bind, mean_map]
    rcases join with _ | x
    · exact mean_le _ fun k _ => mean_le _ fun keys _ => same rfl (free_draw W ..) rfl
    have hm := W.next_mem V
    have e (k : G.ρ.Index) (keys) : risk g key δ (t.drawn κ i slot (some x) (low k) keys) + #x.S.honest * δ =
        owed g key δ t + onOffer x.offsets (low k + x.base) keys (steered (rate g key x.S)) := by
      rw [risk, if_neg (by exact long), owed, owed, ← free_join (κ := κ) W V (low k) keys, ← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, W.next_team]
      have : ∑ m ∈ (names G).erase (t.next i), ahead g key ((t.drawn κ i slot (some x) (low k) keys).log.teams m) =
          ∑ m ∈ (names G).erase (t.next i), ahead g key (t.log.teams m) := sum_congr rfl fun m hm =>
        congrArg _ (update_of_ne (ne_of_mem_erase hm) ..)
      rw [this, show (t.drawn κ i slot (some x) (low k) keys).log.teams (t.next i) = some ⟨x.S, x.num, low k + x.base, x.offsets, keys, none, 0⟩ from
        update_self ..]
      simp only [ahead, Option.elim, Nat.cast_add]
      ring
    by_cases top : (#x.S.honest : ℝ≥0∞) * δ = ⊤
    · refine le_top.trans (le_of_eq ?_)
      rw [owed, ← free_join (κ := κ) W V 0 0, Nat.cast_add, mul_add, mul_comm δ (#x.S.honest : ℝ≥0∞), top]; simp
    refine (ENNReal.add_le_add_iff_right top).1 ?_
    simp only [← mean_add_const, e, mean_add, mean_const]
    exact add_le_add_right (hδ x.S x.base x.offsets) _
  | drop n how u => exact (mean_pure ..).le.trans (same rfl (free_put V.1 rfl) rfl)
  | refine n how u e I => exact (mean_map ..).le.trans (mean_le _ fun _ _ => same rfl (free_put V.1 rfl) rfl)
  | unkept n aim u => exact (mean_map ..).le.trans (mean_le _ fun _ _ => same rfl (free_put V.1 rfl) rfl)
  | reveal n aim u v =>
    refine (mean_bind ..).le.trans (mean_le _ fun r _ => (mean_map ..).le.trans ?_)
    dsimp only
    rcases revealed_cases (g := g) (t := t) n u aim v.I r.1 r.2.1 with ⟨⟨m, T, x, e⟩, hz, -, h⟩ | ⟨old, h⟩ <;> simp only [h]
    swap
    · exact mean_le _ fun _ _ => same rfl (free_put V.1 rfl) rfl
    obtain ⟨tm, hT, -, ⟨k, hk, ke, -⟩, -, na⟩ := aims_eq.1 hz
    dsimp only at tm hT ke na
    obtain rfl : v = k := Option.some.inj (V.2.2.symm.trans hk)
    have pl := W.offset n u v e m T V.1 hk ke tm hT
    have hm := W.teams_mem hT
    have f (d : Reject.Deal G.ρ) : risk g key δ ((t.shown n u r.1 r.2.1).aimed m T x.mu v.I (asked (m, T, x, e) v.I r.1 r.2.1) d.1 (chosen g (m, T, x, e) v.I r.1 r.2.1 d)) =
        δ * free t.log.attempts + ∑ i ∈ (names G).erase m, ahead g key (t.log.teams i) +
          (pick (chal g ∘ d.1) (x.rate v.I (spot (m, T, x, e) v.I r.1 r.2.1) (chal g ∘ d.1)) d.2).elim (ahead g key (some T)) fun j =>
            ∑ l ∈ T.S.honest, ind (Over (key.rest l T.S) (G.ρ.level G.ρ.Z) (v.I, chal g (d.1 j) - G.ρ.fixed)) := by
      rw [risk, if_neg (by exact long), owed, ← free_put (u' := { u with stage := .shown, val := { u.val with w := point r.1 + modq r.2.1 } }) V.1 rfl,
        add_assoc, add_comm (∑ i ∈ (names G).erase m, _)]
      refine congrArg (δ * _ + ·) ?_
      simp only [Shared.aimed, chosen, picked]
      rcases pick _ _ d.2 with _ | j
      · exact (add_sum_erase _ _ hm).symm.trans (congrArg (ahead g key · + _) hT)
      · exact (sum_update (ahead g key) t.log.teams hm _).trans (by simp only [ahead, Option.elim_some, comp_apply])
    simp only [f, mean_add, mean_const]
    rw [owed, ← add_sum_erase _ _ hm, add_comm (ahead _ _ (t.log.teams m)), ← add_assoc, hT]
    refine add_le_add_right (mean_pick_or h0 hg _ (fun o => ∑ l ∈ T.S.honest, ind (Over (key.rest l T.S) (G.ρ.level G.ρ.Z) (v.I, chal g o - G.ρ.fixed))) ?_) _
    simp only [ahead, Option.elim_some, na, Option.elim_none, mean_sum]
    exact le_onOffer (steered (rate g key T.S)) pl
  | refuse n u far =>
    refine (mean_pure ..).le.trans ?_
    obtain ⟨T, I, y, am, hf, no⟩ := V
    by_cases c : far
    swap
    · exact same (by simp [Shared.refused, c]) (free_put am.1 rfl) rfl
    have me := (mem_members.1 (W.aimed_self am).1).1
    obtain ⟨-, -, ⟨m, -, hT⟩, hy, -⟩ := am
    rw [risk, if_pos (show (t.refused n u far).long from .inr c)]
    refine le_trans ?_ (le_add_self.trans' (single_le_sum (f := fun m => ahead g key (t.log.teams m)) (fun _ _ => zero_le) (W.teams_mem hT)))
    simp only [hT, ahead, Option.elim_some, hy]
    refine le_trans (ind_pos ?_).ge (single_le_sum (f := fun l => ind (Over (key.rest l T.S) (G.ρ.level G.ρ.Z) (I, T.val))) (fun _ _ => zero_le) me)
    exact ⟨hf.1 c, not_le.1 fun l => no ⟨hf.1 c, l⟩⟩
  | flag n u T I y v => exact (mean_map ..).le.trans (mean_le _ fun _ _ => same rfl (free_put V.1.1 rfl) rfl)
  | answer n u T I => exact (mean_pure ..).le.trans (same rfl (free_put V.1.choose_spec.1 rfl) rfl)
  | release n u T I => exact (mean_map ..).le.trans (mean_le _ fun _ _ => same rfl (free_put V.1.choose_spec.1 rfl) rfl)
end Long

theorem longBound_of (h : Readings) (K : Keeps) (L : Levels) : LongBound := by
  intro G κ ℓ F A good g key bal rests accept B
  have o := Reject.offers_nonneg G.ρ
  have t0 : 0 ≤ 2 ^ ℓ * topRate G.ρ := by unfold topRate meanRate; positivity
  have fall := fun c (s : Shared G × _) (W : Wf key s.1) => Long.act_le (κ := κ) (g := g)
    (δ := .ofReal (G.ρ.g * (2 * offers G.ρ * (2 ^ ℓ * topRate G.ρ)))) (Reject.exists_fit F.row.1 bal) F.row.1.pick.1 W (exactReads A accept) (fun S base os => by
      refine (((Reject.signer_of h F.row.1 good).index 0 accept).1.mean_le _).trans ?_
      refine (mul_le_mul_right (Reject.offered G.ρ ⟨base, os⟩ _) _).trans ?_
      have e : (∑ I, Long.rate g key S I) / Fintype.card (G.ρ.Places) ≤ #S.honest * .ofReal ((1 + 1 / 2 ^ 72) * (2 ^ ℓ * topRate G.ρ)) := by
        simp only [Long.rate]
        rw [sum_comm, div_eq_mul_inv, sum_mul, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun l hl => (div_eq_mul_inv ..).ge.trans (L G κ ℓ F g key bal rests S l hl).1
      refine (mul_le_mul_right (mul_le_mul_right ((Reject.sum_steered _).trans_le (mul_le_mul_right e _)) _) _).trans ?_
      have k : (G.ρ.g / G.ρ.k : ℝ) ≤ G.ρ.g := div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 G.ρ.k.pos)
      have := Reject.one_le_e1 F.row.1; have := Reject.e1_le F.row.1
      rw [mul_left_comm (ENNReal.ofReal _) (#S.honest : ℝ≥0∞), mul_left_comm (ENNReal.ofReal _) (#S.honest : ℝ≥0∞), mul_left_comm,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul o, ← ENNReal.ofReal_mul (by linarith)]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      calc _ = κ.e1 * (1 + 1 / 2 ^ 72) * (G.ρ.g / G.ρ.k) * (offers G.ρ * (2 ^ ℓ * topRate G.ρ)) := by ring
        _ ≤ 3 / 2 * (4 / 3) * G.ρ.g * (offers G.ρ * (2 ^ ℓ * topRate G.ρ)) := by gcongr; norm_num
        _ = _ := by ring) s.2 (plan A key c s.1) (valid ..)
  have := potential (h := (exactReads A accept).engine.host κ A g key) (Inv := fun s => Wf key s.1)
    (Ψ := fun s => Long.risk g key (.ofReal (G.ρ.g * (2 * offers G.ρ * (2 ^ ℓ * topRate G.ρ)))) s.1) (Engine.host_wf K _) fall B
    (.start g, fun _ => (exactReads A accept).engine.nil) .start
  refine ((mean_mono _ fun r _ => ?_).trans this).trans ?_
  · unfold Long.risk; split_ifs with c
    exacts [ind_le_one _, (ind_neg c).le.trans zero_le]
  · rw [Long.risk, if_neg (show ¬ (Shared.start g : Shared G).long from not_false), Long.owed,
      sum_eq_zero fun m _ => (show Long.ahead g key ((Shared.start g : Shared G).log.teams m) = 0 from rfl), add_zero]
    refine (mul_le_mul_right (Nat.cast_le.2 ((free_le _).trans (card_names F).le)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), overTerm, Levers.overTerm]
    congr 1; push_cast; ring
end RimeCapped.Levers.Any.Teams
