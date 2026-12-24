import RobustTables.Proof.Blame.BudgetCut
import RobustTables.Proof.Luck.Tag
import RobustTables.Proof.Luck.Key
import RobustTables.Proof.Luck.Row
import RobustTables.Proof.Luck.Lane
import RobustTables.Proof.Luck.Leaf

/-! # The five tests on ends within the budget -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Luck
open MoulinCores (bits)
open scoped ENNReal

/-- All calls of a run that ends within the budget came in time. -/
theorem timely_at (ht : Sound.Timely) {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Z : X.Cheats} {Q : ℕ} {ε : ℝ} {g : X.Fixed} {key : Key}
    {next : Books p → Turn p} {n : ℕ} {b : Count} (fine : X.Fine C C' ε) {r} (hr : r ∈ (fixed g (timed C C' key Q (stopped C Q Z next n b))).support) {a}
    (e : r.1 = some a) : r.2.2 := by
  rw [Tags.timed_eq] at hr
  exact ht p X C C' Z Q ε g key next n fine (a, r.2) (by rw [Tags.timed_eq]; exact mem_fixed_cut hr e)

open Tags in
theorem tagAt_of (hk : Sound.Keeps) (ht : Sound.Timely) (hl : LoggedAt) : RareAt 0 fun _ _ _ h' m => (h' + 17 * m) * bits 127 := by
  intro p X C C' Z Q ε H ν key next n h h' m hf
  have hc : (stopped C Q Z next n (h, h', m)).Calls h h' m := cut_player _ h h' m
  rw [chanceAt]
  refine lazy_le_mixed _ Plain _ ind fun g => le_trans ?_ (figure h' m)
  have run := mean_le_two (h := under (tagged H ν g) (watch C C' Q key)) (inv_step hk hf) (pot_step hk hf) (calls_tries hc) (calls_others hc)
    (s := ((({}, {}, {}), True), fun _ => none)) ⟨(hk p X C C' Q ε key g hf).1, fun _ _ e => (e rfl).elim⟩
  have start : pot (X := X) C' key g ((({}, {}, {}), True), fun _ => none) = 0 := (if_pos trivial).trans total_empty
  rw [start, zero_add] at run
  refine le_trans ?_ run
  rw [mean_lawWith_seq, played_timed, mean_lawWith_map, ← mean_lawWith_serve (tagged H ν g) (watch C C' Q key) _ _ _ fun r => pot C' key g (r.1.2, r.2),
    ← timed_eq]
  refine mean_mono _ fun r hr => luckyAt_le fun a e => ?_
  have flag : r.1.2.2 := timely_at ht hf (mem_fixed_laid hr (Grown.refl _)) e
  have inv : Inv C key (r.1.2, r.2) := lawWith_serve_inv (Inv := fun s T => Inv C key (s, T))
    (fun x s T hu y hy => inv_step hk hf x (s, T) hu (y.1.1, y.1.2, y.2) ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩)) _
    ⟨(hk p X C C' Q ε key g hf).1, fun _ _ e => (e rfl).elim⟩ r (timed_eq C C' Q key _ ▸ hr)
  have read := (hl p X C C' Z Q key next n _ _ Plain g ((r.1.1, r.1.2.1), r.2) (by
    rw [played_timed]; exact mem_lawWith_map.2 ⟨r, hr, rfl⟩) a e).1
  rw [pot, if_pos flag]
  refine mean_audit _ _ _ fun x hx => ?_
  have e : seen r.2 x ≠ none := (read.late _ hx).resolve_left (not_plain x)
  exact ⟨e, inv.2 flag x e⟩

open Keys in
theorem keyAt_of (hk : KeysShut) (hl : LoggedAt) : RareAt 1 fun _ _ ε h' m => (6 * h' + 34 * m) * ε := by
  intro p X C C' Z Q ε H ν key next n h h' m fine
  have calls : (stopped C Q Z next n (h, h', m)).Calls h h' m := cut_player _ h h' m
  let f (r : Option (Books p × X.Net Z.σ × X.Log)) : List (Try X) := (r.elim [] fun a => tested a.2.2).take h'
  let A : X.Player (List (Try X)) := f <$> stopped C Q Z next n (h, h', m)
  have b := hk p X C C' Q ε ν key A H h h' m h' fine ⟨calls_map _ calls.1, calls_map _ calls.2.1, calls_map _ calls.2.2⟩
    (leaves_map (P := fun l : List (Try X) => l.length ≤ h') _ (fun _ => List.length_take_le _ _) _)
  have b' : mean (fixed (V := fun _ => Out) H (closed ν (played C C' Q key (A >>= probes)))) (fun r => ind (Wins C key r)) ≤
      .ofReal ((6 * h' + 34 * m) * ε) := by
    rw [guessed_eq] at b
    refine (pr_map H _ _).ge.trans ((ENNReal.ofReal_le_ofReal b).trans (le_of_eq ?_))
    congr 1; ring
  refine le_trans ?_ b'
  rw [chanceAt, flat]
  refine lazy_le_of_fixed _ _ _ _ _ fun g => ?_
  have e : played C C' Q key (A >>= probes) = played C C' Q key (stopped C Q Z next n (h, h', m)) >>= fun r =>
      (probes (f r.1)).serve (host C C' Q key) r.2 := by
    simp only [played_eq, A, serve_seq, serve_map, bind_map_left]
  rw [e, fixed_bind, fixed_bind, mean_bind, mean_bind]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨_ | a, s⟩ := r
  · exact (mean_pure _ _).le.trans ((ind_neg id).le.trans zero_le)
  have c : (tested a.2.2).length ≤ h' := (length_tested _).trans
    (hl p X C C' Z Q key next n _ (cellLaw H ν) (fun _ => True) g ((some a, s), fun _ => none)
      (by rw [all_fixed, PMF.mem_support_map_iff]; exact ⟨_, hr, rfl⟩) a rfl).2.1
  rw [show f (some a, s).1 = tested a.2.2 from List.take_of_length_le c]
  refine mean_le _ fun t ht => le_mean _ fun u hu => ind_mono fun tt => ?_
  obtain ⟨y, hy, a, a'⟩ := of_luck C C' key (L := a.2.2) (s := s) ht tt
  obtain rfl := mem_probes C C' Q key hu
  exact ⟨(y, _), List.mem_map.2 ⟨y, hy, rfl⟩, a, a'⟩

open Row in
theorem rowAt_of (keeps : Sound.Keeps) (timely : Sound.Timely) (logged : LoggedAt) : RareAt 2 fun _ _ ε h' m => (h' + m) * ε := by
  intro p X C C' Z Q ε H ν key next n h h' m fine
  have calls : (stopped C Q Z next n (h, h', m)).Calls h h' m := cut_player _ h h' m
  have ε0 : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  rw [chanceAt]
  refine lazy_le_mixed _ Row.Apart _ _ fun g => ?_
  rw [mean_lawWith_seq]
  have lg := logged p X C C' Z Q key next n (h, h', m) (cellLaw H ν) Row.Apart g
  rw [played_timed] at lg ⊢
  rw [mean_lawWith_map]
  refine (mean_mono (g' := fun r => cost C' key g (r.1.2, r.2)) _ fun r hr => luckyAt_le fun a e => ?_).trans ?_
  · have f := timely_at timely fine (mem_fixed_laid hr (Grown.refl _)) e
    exact mean_le _ fun y hy => ind_mono fun t => ⟨f, hit_of_luck (lg _ (mem_lawWith_map.2 ⟨r, hr, rfl⟩) a e).1 hy t⟩
  · rw [timed_eq, mean_lawWith_serve]
    refine (mean_le_two (Ψ := cost C' key g) (inv_step keeps fine) (cost_step keeps fine) (calls_tries calls) (calls_others calls)
      ⟨(keeps p X C C' Q ε key g fine).1, fun _ _ h => (h rfl).elim⟩).trans (le_of_eq ?_)
    rw [cost, ind_neg (fun ⟨_, _, _, h, _⟩ => by cases h), zero_add, ← add_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ← Nat.cast_add,
      ENNReal.ofReal_natCast]

open Lane in
theorem laneAt_of (hk : Sound.Keeps) (hn : Sound.KeepsNet) (ht : Sound.Twice) (hl : LoggedAt) :
    RareAt 3 fun p X ε h' m => 2 * (h' + m) * ε + p.f * h' / Fintype.card X.F := by
  intro p X C C' Z Q ε H ν key next n h h' m fine
  have c : (stopped C Q Z next n (h, h', m)).Calls h h' m := cut_player _ h h' m
  refine le_trans ?_ (figures fine h' m)
  rw [chanceAt]
  refine lazy_le_mixed _ (fun z => ¬ LaneCell z) _ _ fun g => ?_
  refine le_trans ?_ (run_le (Q := Q) (key := key) (g := g) (Z := Z) (H := H) (ν := ν) hk hn fine (2 * (h' + m)) h' next n)
  have e := mean_lawWith_serve (onMove C C' Q key (lanes g H ν)) (noting C Z) (coordinator' X Q next n) ({ own := Z.start }, [])
    (({}, {}, {}), fun _ => none) fun r => cost C C' key (2 * (h' + m)) h' (r.1.2, r.2)
  refine le_trans ?_ (le_trans (mean_cut (fee := moveFee) (noted C Z Q next n) (h, h', m) _ fun r => cost C C' key (2 * (h' + m)) h' (r.1.2, r.2)) e.le)
  rw [mean_onMove, mean_lawWith_seq, played_eq]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨⟨_ | a, s⟩, T⟩ := r
  · exact (mean_lawWith_pure _ _ _ _).le.trans (ind_neg id).le
  obtain ⟨rd, ct, -⟩ := hl p X C C' Z Q key next n _ _ _ g _ (by rwa [played_eq]) a rfl
  have hm : (some a, s, T) ∈ _ := (mem_onMove C C' Q key (lanes g H ν)).2 hr
  have two := lawWith_leaves (ht p X C Z Q ε next n fine.ok) _ _ (mem_cut hm rfl)
  have k : ¬ Above (2 * (h' + m)) h' a.2.2 T :=
    not_or.2 ⟨not_lt.2 (spent_le (filled_le C C' Q key c _ _ hm) two), not_lt.2 ((checks_le _).trans ct)⟩
  refine (mean_le _ fun y hy => ind_mono (hit_of_luck rd y hy)).trans ?_
  exact (le_self_add.trans le_self_add).trans (cost_below (N := a.2.1) k).ge

open Leaf in
theorem leafAt_of (hl : LoggedAt) : RareAt 4 fun _ _ _ h' _ => (h' + 1) ^ 2 * bits 511 := fun p X C C' Z Q ε H ν key next n h h' m _ => by
  have hc : (stopped C Q Z next n (h, h', m)).Calls h h' m := cut_player _ h h' m
  rw [chanceAt]
  refine lazy_le_mixed _ Firmly _ _ fun g => ?_
  rw [mean_lawWith_seq]
  refine le_trans (mean_mono _ fun r hr => luckyAt_le fun a e => ?_) ((cost_run C H ν Firmly g h' _).trans (figure h'))
  obtain ⟨a, -, b⟩ := hl p X C C' Z Q key next n _ _ Firmly g r hr a e
  rw [cost, if_neg (not_lt.2 (filled_mine C C' Q key hc hr))]
  exact mean_le _ fun y hy => le_trans (ind_mono (twin_of_luck a b hy)) le_self_add

end RobustTables.Blame
