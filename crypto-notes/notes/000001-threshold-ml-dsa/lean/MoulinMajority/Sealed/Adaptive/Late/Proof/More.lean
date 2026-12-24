import MoulinMajority.Sealed.Adaptive.Late.Proof.MoreCore
import MoulinMajority.Adaptive.Proof.Packed
import MoulinMajority.Adaptive.Proof.PackedSolve
import MoulinMajority.Adaptive.Proof.Plain
import MoulinMajority.Adaptive.Proof.Solve
/-! # One more party leaves the set that the simulator is told, with late names -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

/-- The state with the names that the act gives. -/
def renamedAt (x : Act G) (u : Spot' G) : Spot' G := (((u.1.1.1.late x, u.1.1.2), u.1.2), u.2)
theorem beside_late (x : Act G) (u : Spot' G) : beside (box G g) (lateMachine ω P) x u = beside (box G g) (machine ω P) x (renamedAt x u) := by
  simp only [beside, lateMachine, renamedAt]
theorem flagged_shape (x : Act G) (u : Spot' G) : flagged (Late.lateOf (simHost g P)) x (shape u) = flagged (simHost g P) x (shape (renamedAt x u)) :=
  flagged_late ..
theorem late_noDraw (x : Act G) (y : (Stand G × Notes G) × Bool) : NoDraw (lateMachine ω P x y) := machine_noDraw ..
theorem late_falls' {x : Act G} {r : x.Reply} {y y₁ : (Stand G × Notes G) × Bool} (h : Goes (box G g) (lateMachine ω D x y) l τ (r, y₁) l₁) :
    (y.2 = true → y₁.2 = true) ∧ (y₁.1.1.falls = y.1.1.falls ∨ ∃ i, x = .fall i ∧ i ∉ y.1.1.falls ∧ y₁.1.1.falls = y.1.1.falls ++ [i]) := by
  have := machine_falls (y := ((y.1.1.late x, y.1.2), y.2)) h
  rwa [late_falls] at this
theorem val_same {α : Type} {P' : Finset (Party G)} (K : Finset (Party G) → Prop) (mono : ∀ F F', K F → F ⊆ F' → K F')
    (eq : ∀ ω x (y : Stand G × Notes G), K y.1.fallen → told ω P' x y = told ω P x y)
    (fin : α → ((Stand G × Notes G) × Bool) × List KeyState → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    ∀ u, K u.1.1.1.fallen → (∀ k, u.1.1.2.coins.length ≤ k → ω' k = ω k) →
      Hop.val (beside (box G g) (lateMachine ω P)) fin A u = Hop.val (beside (box G g) (lateMachine ω' P')) fin A u := by
  induction A with
  | ret a => intro u _ _; rw [Hop.val_ret, Hop.val_ret]
  | draw q k ih => intro u hK same; rw [Hop.val_draw, Hop.val_draw]; exact avg_on fun b _ => ih b u hK same
  | ask x k ih =>
    intro u hK same
    rw [Hop.val_ask, Hop.val_ask, beside_late, beside_late]
    replace hK : K (renamedAt x u).1.1.1.fallen := by rwa [show (renamedAt x u).1.1.1.fallen = _ from late_fallen]
    replace same : ∀ k, (renamedAt x u).1.1.2.coins.length ≤ k → ω' k = ω k := same
    generalize renamedAt x u = u at hK same ⊢
    rw [avg_beside, avg_beside, eq _ _ _ hK, told_congr x _ (same _ le_rfl)]
    refine avg_on fun r m => ?_
    obtain ⟨d, t⟩ := lawWith_leaves (told_calm x u.1.1).2 _ r m
    exact ih _ _ (mono _ _ hK t.1) fun k hk => same k ((Nat.le_add_right _ d).trans (t.2.2.ge.trans hk))
/-- Once j and all parties of P have fallen the two simulators are one, and it reads no draw of an earlier session from ω. -/
theorem after_fall {α : Type} (fin : α → ((Stand G × Notes G) × Bool) × List KeyState → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) (b : Bool)
    (all : insert j P ⊆ z.fallen) (same : ∀ k, n.coins.length ≤ k → ω' k = ω k) :
    Hop.val (beside (box G g) (lateMachine ω (insert j P))) fin A (((z, n), b), l) = Hop.val (beside (box G g) (lateMachine ω' P)) fin A (((z, n), b), l) := by
  refine val_same (insert j P ⊆ ·) (fun _ _ => Subset.trans) (fun ω x y h => ?_) fin A _ all same
  have e : y.1.fallen ∪ P = y.1.fallen ∪ insert j P := by
    rw [union_eq_left.2 h, union_eq_left.2 ((subset_insert _ _).trans h)]
  cases x with
  | move x => rw [told, told, e]
  | fall i =>
    simp only [told, Sim.answer]
    by_cases may : y.1.May i
    · rw [if_pos may, if_pos may, if_neg fun m => may.1 (h m), if_neg fun m => may.1 (h (mem_insert_of_mem m)), e]
    · rw [if_neg may, if_neg may]

theorem early_from {α : Type} (P : Finset (Party G)) (fin : α → SimStand G × Bool → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    ∀ u : ((Stand G × Notes G) × Bool) × List KeyState, u.1.1.1.Tidy → u.1.1.2.coins.length = u.1.1.1.w.tables.length →
    Hop.val (flagged (Late.lateOf (simHost g P))) fin A (shape u) = avg (each G.maxRuns fun _ => coinLaw G) fun v =>
      Hop.val (beside (box G g) (lateMachine (spread v) P)) (fun a z => fin a (shape z)) A u := by
  induction A with
  | ret a => intro u _ _; simp only [Hop.val_ret]; exact (Hop.avg_const _ _).symm
  | draw q k ih =>
    intro u h e
    simp only [Hop.val_draw]
    exact (avg_on fun b _ => ih b u h e).trans (mean_comm ..)
  | ask x k ih =>
    intro u h e
    simp only [Hop.val_ask, beside_late, flagged_shape]
    replace h : (renamedAt x u).1.1.1.Tidy := late_tidy' h
    replace e : (renamedAt x u).1.1.2.coins.length = (renamedAt x u).1.1.1.w.tables.length := e.trans (congrArg List.length late_w_tables.symm)
    generalize renamedAt x u = u at h e ⊢
    have tidy (r) (m : r ∈ (lawWith (box G g) (Sim.answer P x u.1.1) u.2).support) : r.1.2.1.Tidy :=
      simHost_tidy g x (C := P) (z := (shape u).1) h (r.1.1, r.1.2.1, r.1.2.2, r.2) (by
        rw [simHost, boxed, onBox_eq, PMF.mem_support_map_iff]; exact ⟨r, m, rfl⟩)
    simp only [avg_flagged, avg_beside]
    rcases told_form P x u.1.1 with ⟨p, same, -, grew⟩ | ⟨rest, given, drawn, grew⟩
    · simp only [told_eq, same]
      rw [answer_eq, same] at tidy ⊢
      refine (avg_on fun r m => ih _ _ (tidy r m) ?_).trans (mean_comm ..)
      have t := lawWith_leaves grew _ r m
      exact t.2.2.trans (e ▸ t.2.1.symm)
    · simp only [given]
      rw [drawn] at tidy ⊢
      have tidy' (c) (hc : c ∈ (coinLaw G).support) (r) (m : r ∈ (lawWith (box G g) (rest c) u.2).support) : r.1.2.1.Tidy :=
        tidy r (by rw [lawWith_sample_seq, PMF.mem_support_bind_iff]; exact ⟨c, hc, m⟩)
      have lt : u.1.1.2.coins.length < G.maxRuns := by
        obtain ⟨c, hc⟩ := (coinLaw G).support_nonempty
        obtain ⟨r, m⟩ := (lawWith (box G g) (rest c) u.2).support_nonempty
        have t := lawWith_leaves (grew c).2 _ r m
        have := (tidy' c hc r m).tidy
        have a := (@World.TidyF.count G (Bad.of _) _ _ this).2.trans (List.countP_le_length.trans (@World.TidyF.count G (Bad.of _) _ _ this).1)
        have b := t.2.1
        omega
      rw [lawWith_sample_seq, avg_bind, avg_eq_mean (each _ _), mean_each_update _ ⟨_, lt⟩]
      refine avg_on fun c hc => ?_
      have here (v : Fin G.maxRuns → Coins G) : spread (update v ⟨_, lt⟩ c) u.1.1.2.coins.length = c := by
        rw [spread, dif_pos lt, update_self]
      simp only [here]
      refine (avg_on fun r m => ?_).trans (mean_comm ..)
      have t := lawWith_leaves (grew c).2 _ r m
      refine (ih _ _ (tidy' c hc r m) (t.2.2.trans (e ▸ t.2.1.symm))).trans (avg_on fun v _ => ?_)
      refine val_same (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) _ _ _ trivial fun k hk => ?_
      have := t.2.2
      unfold spread
      split_ifs with hk'
      · exact update_of_ne (fun q => by have := congrArg Fin.val q; dsimp only at this hk; omega) _ _
      · rfl
theorem early {α : Type} (_fit : G.Fit) (P : Finset (Party G)) (fin : α → SimStand G × Bool → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    Hop.val (flagged (Late.lateOf (simHost g P))) fin A (SimStand.init, false) = avg (each G.maxRuns fun _ => coinLaw G) fun v =>
      Hop.val (beside (box G g) (lateMachine (spread v) P)) (fun a z => fin a (shape z)) A start :=
  early_from P fin A start Stand.tidy_init rfl
theorem val_pure {α : Type} {r : Option (Shown G)} {y₁ : (Stand G × Notes G) × Bool} {b : Bool} (fin : α → Spot' G → ℝ≥0∞)
    (k : Option (Shown G) → Prog (Act G) Act.Reply α) (e : machine ω D (.fall j) ((z, n), b) = pure (r, y₁)) :
    Hop.val (beside (box G g) (lateMachine ω D)) fin (.ask (.fall j) k) (((z, n), b), l) = Hop.val (beside (box G g) (lateMachine ω D)) fin (k r) (y₁, l) := by
  have e' : lateMachine ω D (.fall j) ((z, n), b) = pure (r, y₁) := by rw [lateMachine, ← e]; simp only [Stand.late]
  rw [val_beside, e']; exact avg_pure _ _
theorem lost_val {y : Spot' G} (h : Lost P j y) (A : Prog (Act G) Act.Reply Win) : Hop.val (beside (box G g) (lateMachine ω D)) (pay g P j) A y = 0 := by
  refine val_dead (Dead := Lost P j) late_noDraw (fun x y τ r s l h go => ?_) (fun o y h => if_neg fun ⟨e, next⟩ => ?_) A h
  · obtain ⟨flag, falls⟩ := late_falls' go
    refine h.imp flag fun ⟨nd, no⟩ => ?_
    rcases falls with e | ⟨i, -, hi, e⟩ <;> simp only [e]
    · exact ⟨nd, no⟩
    · exact ⟨nodup_snoc nd hi, fun m hm => by rw [List.append_assoc] at hm ⊢; exact no _ hm⟩
  · rcases h with h | ⟨nd, no⟩
    · exact Bool.false_ne_true (e.symm.trans h)
    · exact no [] (by simpa using nd) (by rw [List.append_nil]; exact next)
theorem before_fall {H y} (h : Runs (box G g) (lateMachine ω D) start H y) (free : ∀ e ∈ H, ¬ e.1 = .fall j) : y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls := by
  refine h.keeps (I := fun y => y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls) (fun e he y s l hy go => ?_) ⟨List.nodup_nil, List.not_mem_nil⟩
  rcases (late_falls' go).2 with e' | ⟨i, ei, hi, e'⟩ <;> simp only [e']
  · exact hy
  · refine ⟨nodup_snoc hy.1 hi, fun m => (List.mem_append.1 m).elim hy.2 fun m => free e he ?_⟩
    rw [ei, List.mem_singleton.1 m]

theorem more_of (core : Core) : MoreLate := by
  intro G g P j A fit out bears
  unfold simOn
  rw [early fit, early fit]
  refine stories (box G g) _ (fun v => lateMachine (spread v) (insert j P)) (fun v => lateMachine (spread v) P) (pay g P j) (pay g P j) (· = .fall j) start
    (fun v y i => (patch P j y.1).2.coins[i.val]?.getD (v i)) (fun _ => late_noDraw) (fun v H y o h free => if_neg fun e => ?_) ?_ A
  · exact (before_fall h free).2 (List.mem_of_getElem? e.2.2)
  rintro v H ⟨⟨⟨z, n⟩, b⟩, l⟩ x k h free rfl ne
  obtain ⟨nd, hj⟩ : z.falls.Nodup ∧ j ∉ z.falls := before_fall h free
  obtain rfl : b = false := by
    cases b
    · rfl
    · exact absurd (lost_val (.inl rfl) _) ne
  have may : z.May j := by_contra fun no => ne (by
    rw [val_pure _ k (fall_refused no false)]
    exact lost_val (.inr ⟨nd, fun m _ next => no ⟨fun e => hj (List.mem_toFinset.1 e), bears.mono (insert_subset_insert j (next_sub hj next))⟩⟩) _)
  rw [val_pure _ k (fall_told (mem_insert_self j P) may false)] at ne ⊢
  have all : z.fallen = P := by_contra fun no => ne (lost_val (.inr ⟨nodup_snoc nd hj, fun m hm next => no (next_at hm next)⟩) _)
  obtain ⟨len, coins, ω', z', n', run, falls, e, same, law⟩ := core G g P j fit out bears _ H z n l h all
  have sp : spread (fun i : Fin G.maxRuns => ω' i) = ω' := funext fun k => by
    by_cases lt : k < G.maxRuns
    · simp only [spread, dif_pos lt]
    · rw [same k (len.trans (not_lt.1 lt))]; simp only [spread, dif_neg lt]
  have at' (i : Fin G.maxRuns) : spread v i = v i := dif_pos i.2
  have fallen : z'.fallen = z.fallen := congrArg List.toFinset falls
  refine ⟨fun i => ω' i, ((z', n'), false), by rwa [sp], funext fun i => ?_, le_of_eq ?_, le_of_eq ?_⟩
  · simp only [e]
    by_cases lt : i.val < n.coins.length
    · rw [coins, List.getElem?_map, List.getElem?_range lt]; exact at' i
    · rw [List.getElem?_eq_none (not_lt.1 lt)]; exact (same i (not_lt.1 lt)).trans (at' i)
  · simp only [each_apply, law, at']
  · rw [sp, val_pure _ k (fall_patched out (by unfold Stand.May at may ⊢; rwa [fallen]) (fallen.trans all) e false)]
    exact after_fall _ _ false (by rw [Stand.fallen_without, all]) same
end MoulinMajority.Adaptive.More.Late
namespace MoulinMajority.Adaptive.Late
theorem moreLate : MoreLate := More.Late.more_of (More.Late.core
  ⟨Patch.solvableMake, Patch.solvableBatch, Patch.solvablePacked, Patch.worksPlain, Patch.worksPacked⟩)
end MoulinMajority.Adaptive.Late
