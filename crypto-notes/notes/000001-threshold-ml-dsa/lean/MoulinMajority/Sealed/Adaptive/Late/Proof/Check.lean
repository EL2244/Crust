import MoulinMajority.Sealed.Adaptive.Late.Proof.CheckView
/-! # The check is sound in the game with falls and late names -/
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Chk
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {v N c n i : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)} {α : Type}

/-- The game with falls and late names at the table g. -/
def HostLate (g : Oracles) (x : Act G) (z : Stand G) : PMF (x.Reply × Stand G) := Host g x (z.late x)
theorem ridAt_late : (z.late x).w.ridAt n = z.w.ridAt n := by simp only [World.ridAt, late_w_tables]
theorem hostLate_good (fit : G.Fit) (h : Good z) : ∀ y ∈ (HostLate g x z).support, Good y.2 := fun y hy => (host_good fit (good_late h) y hy).1
/-- From a safe state the event is not reached. -/
theorem quiet_late (fit : G.Fit) (A : Prog (Act G) Act.Reply α) (h : Good z) (hs : S.Ok → Live S z → S.Safe v (view S z)) :
    Stop.reach (HostLate g) (fun z => Ev S z v) A z = 0 :=
  Stop.reach_zero (Inv := fun z => Good z ∧ (S.Ok → Live S z → S.Safe v (view S z)))
    (fun _ _ hz y hy => ⟨hostLate_good fit hz.1 y hy, fun hS ly => have l := live_late.1 (host_live y hy ly)
      (host_good fit (good_late hz.1) y hy).2 S v hS ly (safe_late hz.1 hS l (hz.2 hS l))⟩)
    (fun _ hz e => e.2.2.2 (hz.2 e.1 e.2.1)) A z ⟨h, hs⟩
section
variable {X : Type} [AddCommGroup X] [Fintype X] {E : X → Table G}
theorem ask_late (fit : G.Fit) (hT : (z.w.tables.lookup S.I).isSome) (h : Cases g S v E N z x) (K : x.Reply → Prog (Act G) Act.Reply α)
    (good : ∀ δ, ∀ y ∈ (Host g x (bump z S.I (E δ))).support, Good y.2)
    (ih : ∀ b z', Chk.Kin S v E z' → ∑ δ, Stop.reach (HostLate g) (fun z => Ev S z v) (K b) (bump z' S.I (E δ)) ≤ N) :
    ∑ δ, mean (Host g x (bump z S.I (E δ))) (fun y => Stop.reach (HostLate g) (fun z => Ev S z v) (K y.1) y.2) ≤ N := by
  rcases h with ⟨hmap, hnl⟩ | hsafe | ⟨e, B, hB, hbad⟩
  · simp only [hmap, mean_map]
    rw [← mean_sum]
    refine mean_le _ fun y hy => ih y.1 y.2 ⟨fun δ => good δ (y.1, bump y.2 S.I (E δ)) ?_, ?_, hnl y hy⟩
    · rw [hmap δ, PMF.mem_support_map_iff]; exact ⟨y, hy, rfl⟩
    · obtain ⟨m, hm⟩ := host_tables y hy
      let _ := Bad.of S.C
      rw [← hm]; exact Stop.lookup_isSome_append hT
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact le_antisymm (mean_le _ fun y hy => (quiet_late fit _ (good δ y hy) fun _ => hsafe δ y hy).le) zero_le
  · let _ := Bad.of S.C
    calc _ ≤ ∑ δ : X, if e + δ ∈ B then (1 : ℝ≥0∞) else 0 := Finset.sum_le_sum fun δ _ => mean_le _ fun y hy => by
            by_cases hs : Live S y.2 → S.Safe v (view S y.2)
            · rw [quiet_late fit _ (good δ y hy) fun _ => hs]; exact zero_le
            · rw [Classical.not_imp] at hs
              rw [if_pos (hbad δ y hy hs.1 hs.2)]; exact Stop.reach_le_one _ _
      _ = #B := Stop.sum_shift_mem e B
      _ ≤ N := by exact_mod_cast hB
theorem family_late (fit : G.Fit) (hS : S.Ok) (F : S.Family v E N) (A : Prog (Act G) Act.Reply α) :
    ∀ z, Chk.Kin S v E z → ∑ δ, Stop.reach (HostLate g) (fun z => Ev S z v) A (bump z S.I (E δ)) ≤ N := by
  have noHit (z : Stand G) (hz : Chk.Kin S v E z) (δ) : ¬ Ev S (bump z S.I (E δ)) v := by
    rintro ⟨-, l, ⟨a, ha⟩, -⟩
    rw [view_bump hz.2.1 (F.inner δ)] at ha
    exact hz.2.2 l a ha
  induction A with
  | ret a => exact fun z hz => (Finset.sum_eq_zero fun δ _ => if_neg (noHit z hz δ)).le.trans zero_le
  | draw p k ih =>
    intro z hz
    show ∑ δ, mean p (fun b => Stop.reach (HostLate g) (fun z => Ev S z v) (k b) (bump z S.I (E δ))) ≤ N
    rw [← mean_sum]
    exact mean_le p fun b _ => ih b z hz
  | ask x k ih =>
    intro z hz
    by_cases hl : Live S z
    swap
    · exact (Finset.sum_eq_zero fun δ _ => quiet_late fit _ (hz.1 δ) fun _ l => absurd l hl).le.trans zero_le
    have g0 : Good z := by have := hz.1 0; rwa [F.zero, bump_zero] at this
    have gd (δ) : Good (bump (z.late x) S.I (E δ)) := bump_late (x := x) ▸ good_late (hz.1 δ)
    have hT : ((z.late x).w.tables.lookup S.I).isSome := by rw [late_w_tables]; exact hz.2.1
    have hl' : Live S (z.late x) := live_late.2 hl
    refine (Finset.sum_congr rfl fun δ _ => if_neg (noHit z hz δ)).trans_le ?_
    have := ask_late (g := g) fit hT (cases_all hS F (tame_of (late_sane' g0.1)) hl' hT (fun δ => (gd δ).2 S hS hl') (blind_late g0.1 hl (hz.2.2 hl)) x) k
      (fun δ y hy => (host_good fit (gd δ) y hy).1) ih
    simp only [← bump_late] at this
    exact this
end
/-- Once the session has its number, the event is one of four. -/
theorem four_late (A : Prog (Act G) Act.Reply α) (h : z.w.ridAt n = some I) : Stop.reach (HostLate g) (fun z => EvAt z n i) A z ≤
    ∑ v ∈ range 4, Stop.reach (HostLate g) (fun z => Ev ⟨I, pick G i I.1.committee⟩ z v) A z :=
  (Stop.reach_mono (Inv := fun z : Stand G => z.w.ridAt n = some I) (B' := fun z => ∃ v ∈ range 4, Ev ⟨I, pick G i I.1.committee⟩ z v)
    (fun _ _ hz y hy => ridAt_suffix (host_tables y hy) (ridAt_late.trans hz))
    (fun z hz ⟨I', hI', v, hv, e⟩ => by
      obtain rfl : I = I' := Option.some.inj (hz.symm.trans hI')
      exact ⟨v, mem_range.2 hv, e⟩) A z h).trans (Stop.reach_sum (range 4) (fun v z => Ev ⟨I, pick G i I.1.committee⟩ z v) _ _)
/-- The move that draws the table of the session. -/
theorem draw_late (fit : G.Fit) (hz : Good z) (h : Chk.Takes z S.I c r p a k) (hT : z.w.tables.lookup S.I = none)
    (K : Response G → Prog (Act G) Act.Reply α) :
    ∑ v ∈ range 4, mean (unif (Table G)) (fun T => mean (Host g (.move (.reply c r p)) (add z S.I T)) fun y =>
      Stop.reach (HostLate g) (fun z => Ev S z v) (K y.1) y.2) ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  have sup (T) (y) (hy : y ∈ (Host g (.move (.reply c r p)) (add z S.I T)).support) : y ∈ (Host g (.move (.reply c r p)) z).support := by
    rw [host_draw h hT, PMF.mem_support_bind_iff]; exact ⟨T, PMF.mem_support_uniformOfFintype T, hy⟩
  by_cases ok : S.Ok ∧ Live S z
  swap
  · refine (Finset.sum_eq_zero fun v _ => le_antisymm (mean_le _ fun T _ => mean_le _ fun y hy => ?_) zero_le).le.trans zero_le
    exact (quiet_late fit _ (host_good fit hz y (sup T y hy)).1 fun hS ly => absurd ⟨hS, host_live y (sup T y hy) ly⟩ ok).le
  obtain ⟨hS, hl⟩ := ok
  have ht := tame_of hz.1
  refine families hS _ fun v _ X _ _ E N F T => ?_
  simp only [add_bump hT]
  refine ask_late (g := g) (x := .move (.reply c r p)) (α := α) fit add_lookup
    (cases_all hS F (tame_add ht) hl add_lookup (fun δ => ?_) ?_ _) K (fun δ y hy => ?_) fun (b : Response G) => family_late (g := g) fit hS F (K b)
  · rw [← add_bump hT, view_add ht hT]; exact hz.2 S hS hl
  · rw [view_add ht hT]; exact view_blind ht hT
  · rw [← add_bump hT] at hy; exact (host_good fit hz y (sup _ y hy)).1
/-- The bound for one session and one set. -/
theorem rare_late (fit : G.Fit) (A : Prog (Act G) Act.Reply α) (n i : ℕ) :
    Stop.reach (HostLate g) (fun z => EvAt z n i) A Stand.init ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  let _ := Bad.of (G := G) ∅
  refine Stop.reach_le_of_draw (Inv := Good) (C := fun z => ∃ I, z.w.ridAt n = some I) (fun x z hz y hy => hostLate_good fit hz y hy)
    (fun z _ hc ⟨I, hI, _⟩ => hc ⟨I, hI⟩) (fun x z₀ K hz hc => ?_) A _ (good_init fit) (by simp [World.ridAt, Stand.init, GameState.init])
  have hz := good_late (x := x) hz
  rw [← ridAt_late (x := x)] at hc
  rw [show HostLate g x z₀ = Host g x (z₀.late x) from rfl]
  generalize z₀.late x = z at hz hc
  by_cases hex : ∃ y ∈ (Host g x z).support, ∃ I, y.2.w.ridAt n = some I
  swap
  · rw [mean_congr _ fun y hy => if_neg fun e => hex ⟨y, hy, e⟩, mean_const]; exact zero_le
  obtain ⟨y₀, hy₀, I₀, hI₀⟩ := hex
  have hn : z.w.ridAt n = none := by simpa [Option.eq_none_iff_forall_ne_some] using hc
  rcases host_new y₀ hy₀ with e | ⟨c, r, p, a, k, I, T₀, rfl, h, hT, e⟩
  · exact absurd ⟨I₀, by simpa only [World.ridAt, e] using hI₀⟩ hc
  have hlen : n = z.w.tables.length := by
    have h1 := Stop.ridAt_none_le hn
    have h2 := Stop.ridAt_some_lt hI₀
    rw [e, List.length_cons] at h2
    omega
  have rid (T) (y) (hy : y ∈ (Host g (.move (.reply c r p)) (add z I T)).support) : y.2.w.ridAt n = some I :=
    ridAt_suffix (host_tables y hy) (hlen ▸ Stop.ridAt_top (J := (I, T)) (l := z.w.tables) rfl)
  rw [host_draw h hT, mean_bind, mean_bind, mean_congr _ fun T _ => mean_congr _ fun y hy => if_pos ⟨I, rid T y hy⟩,
    mean_congr (unif (Table G)) (g' := fun _ => 1) fun T _ => (mean_congr _ fun y hy => if_pos ⟨I, rid T y hy⟩).trans (mean_const _ _),
    mean_const, mul_one]
  refine le_trans ?_ (draw_late (g := g) (S := ⟨I, pick G i I.1.committee⟩) fit hz h hT K)
  rw [← mean_sum]
  refine mean_mono _ fun T _ => ?_
  rw [← mean_sum]
  exact mean_mono _ fun y hy => four_late _ (rid T y hy)

theorem over_late (h : Over z) : Over (z.late x) := by
  obtain ⟨t, ht, hc, h⟩ := h
  refine ⟨t, ht, hc, fun j hj => ?_⟩
  rw [late_fallen] at hj
  obtain ⟨a, ha, e1, e2⟩ := h j hj
  let _ := Bad.of z.fallen
  obtain ⟨b, hb, r⟩ := late_mem (ρ := Task.plan) (x := naming x) ha
  exact ⟨b, by rw [late_w]; exact hb, r.party.trans e1, by rw [r.transcript, e2]⟩
theorem flag_late (fit : G.Fit) (A : Prog (Act G) Act.Reply α) : ∀ (z : Stand G) (b : Bool), Good z → (b = true → Over z) →
    Hop.val (flagged (lateOf (realHost g))) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((z, ()), b) ≤
      Stop.reach (HostLate g) (fun z => ∃ k ∈ range G.maxRuns, ∃ i ∈ range G.sets, EvAt z k i) A z := by
  induction A with
  | ret a =>
    intro z b hz hb
    rw [Hop.val_ret, if_neg fun q => over_capped fit hz.1 (hb q.1) q.2]
    exact zero_le
  | draw p k ih => intro z b hz hb; rw [Hop.val_draw]; exact Moulin.Base.mean_mono _ fun a _ => ih a z b hz hb
  | ask x k ih =>
    intro z b hz hb
    by_cases e : ∃ k ∈ range G.maxRuns, ∃ i ∈ range G.sets, EvAt z k i
    · rw [Stop.reach_of _ z e]
      exact Hop.val_le_falls (fun _ => 1) (fun _ _ => by split_ifs <;> simp) (fun _ _ => (Moulin.Base.mean_const _ 1).le) _ _
    rw [Hop.val_ask, flagged_late]
    simp only [Stop.reach, if_neg e, flagged, realHost, PMF.map_comp, Hop.avg_map]
    refine Moulin.Base.mean_mono _ fun y hy => ih y.1 y.2 _ (hostLate_good fit hz y hy) fun q => ?_
    rcases Bool.or_eq_true_iff.1 q with q | q
    · exact host_over (late_tidy' hz.1.toTidy) (over_late (hb q)) y hy
    · refine (spoils_event fit (good_late hz) y hy (of_decide_eq_true q)).resolve_left fun ⟨k, hk, i, hi, I, hI, v, hv, ev⟩ => ?_
      exact e ⟨k, hk, i, hi, I, ridAt_late.symm.trans hI, v, hv, ev_back hz ev⟩
theorem checksLate : ChecksLate := by
  intro G α g A fit
  refine (flag_late fit A .init false (good_init fit) nofun).trans ((Stop.reach_sum (range G.maxRuns)
    (fun k (z : Stand G) => ∃ i ∈ range G.sets, EvAt z k i) A _).trans ?_)
  refine (sum_le_card_nsmul _ _ ((G.sets : ℝ≥0∞) * .ofReal (2 ^ (-329.2 : ℝ))) fun k _ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, mul_assoc])
  refine (Stop.reach_sum (range G.sets) (fun i (z : Stand G) => EvAt z k i) A _).trans ?_
  exact (sum_le_card_nsmul _ _ _ fun i _ => rare_late fit A k i).trans_eq (by rw [card_range, nsmul_eq_mul])
end MoulinMajority.Adaptive.Late
