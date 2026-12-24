import Gyre.Engine.Proof.SchemeTop
import Common.Ladder.Proof.Published
import Common.Threshold.Proof.Average
/-! # The caps that the number of processes sets, and the bound under a random oracle -/
noncomputable section
namespace Gyre.Engine.Scheme
open Common Common.Threshold Gyre.Circuit Classical Finset Function MeasureTheory
open scoped ENNReal
variable {p : Setup} {S α : Type}

theorem notes_step {c k : Plan S} {e : Event p} (h : c.after e = (k, false)) (V : View p) :
    notesBefore c (e :: V) = c.front.2.2.length + notesBefore k V := by rw [notesBefore, h]
theorem notes_byShows {k : α → Plan S} (hk : ∀ a, (k a).settle = (k a, false)) {n : ℕ} (h : ∀ a (V : View p), notesBefore (k a) V ≤ n)
    (c : Circ S α) (note : Note) (V : View p) : notesBefore (byShows k c note) V ≤ note.length + n := by
  induction c generalizing note V with
  | ret a => exact (h a V).trans (Nat.le_add_left _ _)
  | ask r c ih =>
    rcases V with _ | ⟨e, V⟩
    · exact Nat.zero_le _
    cases e
    case shown o =>
      rw [byShows, show_notes (fun o => byShows_settle hk (c o) [])]
      simpa using ih o [] V
    all_goals exact (notes_step (k := .stop) rfl V).trans_le (by rw [notesBefore_stop]; exact Nat.le_add_right _ _)
variable [CommRing S] [Algebra Fq S]
theorem notes_spend (Γ : Suite) (H pk t) (s1 : Vec 5 S) (w n : ℕ) (mo : Option Bytes) (rs : List (Γ.Ready S)) (V : View p) :
    notesBefore (spend Γ H pk t s1 w n mo rs) V ≤ rs.length := by
  have stop : ∀ (c : Plan S) (e : Event p) (V : View p) (m : ℕ), c.after e = (.stop, false) → c.front.2.2 = [] →
      notesBefore c (e :: V) ≤ m := fun c e V m a b => by rw [notes_step a, b, notesBefore_stop]; exact Nat.zero_le _
  induction n generalizing mo rs V with
  | zero => rw [spend_zero, notesBefore_stop]; exact Nat.zero_le _
  | succ n ih =>
    by_cases hrs : rs = []
    · subst hrs; rw [spend_nil, notesBefore_stop]; exact Nat.zero_le _
    rcases mo with _ | m
    · rw [spend_none _ _ _ _ _ _ n hrs]
      rcases V with _ | ⟨e, V⟩
      · exact Nat.zero_le _
      cases e
      case message m =>
        rw [notes_step (k := .echo (spend Γ H pk t s1 w n (some m) rs)) rfl]
        rcases V with _ | ⟨e, V⟩
        · exact Nat.zero_le _
        cases e
        case echoed =>
          refine (zero_add _).trans_le ((notes_step (k := spend Γ H pk t s1 w n (some m) rs)
            (by rw [Plan.after_eq]; exact spend_settle ..) V).trans_le ?_)
          exact (zero_add _).trans_le (ih (some m) rs V)
        all_goals exact (zero_add _).trans_le (stop _ _ _ _ rfl rfl)
      all_goals exact stop _ _ _ _ rfl rfl
    rw [spend_some _ _ _ _ _ _ n m hrs]
    refine (notes_byShows (n := (rs.drop (w + 1)).length) (fun _ => afterSet_settle ..) (fun left V => ?_) _ _ V).trans
      (by simp only [List.length_map, List.length_take, List.length_drop]; omega)
    unfold afterSet
    split
    · rcases V with _ | ⟨e, V⟩
      · exact Nat.zero_le _
      cases e
      case told =>
        refine (notes_step (k := spend Γ H pk t s1 w n none (rs.drop (w + 1)))
          (by rw [Plan.after_eq]; exact spend_settle ..) V).trans_le ?_
        exact (zero_add _).trans_le (ih none _ V)
      all_goals exact stop _ _ _ _ rfl rfl
    · exact ih _ _ _
theorem notes_batch (τ : ℕ → S) (c : Circ S α) (k : α → Plan S) {n : ℕ} (V : View p)
    (h : ∀ (V₀ : View p) a, walk c V₀ = some a → ∀ U : View p, notesBefore (k a) U ≤ n) : notesBefore (batch τ c k) V ≤ n := by
  by_cases hV : ((batch τ c k).run V).2 = false
  · rw [(hole_batch τ c).notesBefore k V (Plan.unlocked_prefix _ (List.dropLast_prefix V) hV)]; exact Nat.zero_le _
  obtain ⟨V₀, ⟨U, rfl⟩, h₀⟩ := Plan.exists_locksAt _ V (by simpa using hV)
  obtain ⟨a, ha, e⟩ := batch_after h₀
  rw [(e U).2]; exact h V₀ a ha U
theorem notes_program (H E) (sid : Sid p) (D : Finset (Party p)) (s1 : Vec 5 S) (τ : ℕ → S) (V : View p) :
    notesBefore (programIn gyre H E (size sid D) s1 τ sid.1) V ≤ most p := by
  rcases sid with ⟨_ | ⟨name, w, B⟩, M⟩ <;> simp only [programIn] <;> split
  · rw [keygen_eq]
    refine (notes_batch (n := 0) _ _ _ V fun _ k _ U => ?_).trans (Nat.zero_le _)
    rcases k with _ | k
    · exact (notesBefore_stop U).le
    rcases U with _ | ⟨e, U⟩
    · rfl
    cases e
    case echoed =>
      refine (notes_step (k := byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) (by rw [keyFinish_eq]; rfl) U).trans_le ?_
      refine (zero_add _).trans_le (notes_byShows (n := 0) (fun _ => rfl) (fun a V => ?_) _ [] U)
      rcases V with _ | ⟨e, V⟩
      · rfl
      · exact (notes_step (k := .stop) (by cases e <;> rfl) V).trans_le (by rw [notesBefore_stop]; rfl)
    all_goals exact (notes_step (k := .stop) rfl U).trans_le (by rw [notesBefore_stop]; rfl)
  · rw [notesBefore_stop]; exact Nat.zero_le _
  · rw [sign_eq]
    refine notes_batch _ _ _ V fun V₀ left ha U => (notes_spend ..).trans (le_trans ?_ (size_le (.sign name w B, M) D B))
    have := ready_le (p := p) gyre (E name.rho) (min B ((size (Task.sign name w B, M) D - 2944) / gyre.len)) τ V₀
    rwa [ha] at this
  · rw [notesBefore_stop]; exact Nat.zero_le _
theorem notes_skeleton (H E) (sid : Sid p) (V : View p) :
    ∑ i ∈ range (V.length + 1), (skeleton gyre H E sid (V.take i)).1.front.2.2.length ≤ most p := by
  rcases V with _ | ⟨e, V⟩
  · simp [skeleton, Plan.front]
  rw [sum_range_succ']
  cases e
  case dealt D h =>
    have := notes_program (S := PUnit) H E sid D 0 0 (V ++ [.told])
    rw [notesBefore_eq_sum, List.length_append, List.length_singleton] at this
    refine le_trans (le_of_eq ?_) this
    refine (add_zero _).trans (sum_congr rfl fun i hi => ?_)
    rw [List.take_append_of_le_length (by have := mem_range.1 hi; omega)]
    rfl
  all_goals simp [skeleton, Plan.front]
theorem sum_union_le {ι β : Type} [DecidableEq β] (s : Finset ι) (t : ι → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega
theorem caps (hp : p.Ok) {H E} {ω : Coins p} {s : State p} (h : Reached gyre H E ω s) :
    s.born.length ≤ p.procs ∧ (s.first.map (·.2.2)).sum ≤ p.procs * most p := by
  have B := (reaches p gyre gyreGood H E ω hp).2 s h
  have owner : ∀ sid V k, (sid, V, k) ∈ s.first → ∃ n < p.procs, ∃ x, s.procs[n]? = some x ∧ x.task = sid.1 ∧
      x.members = some sid.2 ∧ V <+: x.view := fun sid V k a => by
    obtain ⟨-, -, j, v, b⟩ := B.first.2 _ _ _ a
    obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ b
    obtain ⟨n, -, c, -, d, e⟩ := member_iff.1 hx
    exact ⟨n, (B.honest n x c).2.1, x, c, d, e, hV⟩
  constructor
  · have nd : s.born.Nodup := nodup_eraseDups _
    rw [← List.toFinset_card_of_nodup nd]
    refine (card_le_card (t := (range p.procs).image fun n => ((s.procs[n]?).bind (·.members)).getD fun _ => none) fun M hM => ?_).trans
      (card_image_le.trans (card_range _).le)
    obtain ⟨V, k, a⟩ := mem_born.1 (List.mem_toFinset.1 hM)
    obtain ⟨n, hn, x, b, -, c, -⟩ := owner _ _ _ a
    exact mem_image.2 ⟨n, mem_range.2 hn, by simp [b, c]⟩
  · let len (y : Sid p × View p) := (skeleton gyre H E y.1 y.2).1.front.2.2.length
    let at' (n : ℕ) : Sid p × View p := (s.procs[n]?).elim ((.keygen, fun _ => none), []) fun x =>
      ((x.task, x.members.getD fun _ => none), x.view)
    have e : (s.first.map (·.2.2)).sum = ∑ y ∈ (s.first.map fun y => (y.1, y.2.1)).toFinset, len y := by
      rw [List.sum_toFinset _ B.first.1, List.map_map]
      exact congrArg _ (List.map_congr_left fun y hy => (B.first.2 _ _ _ hy).2.1)
    rw [e]
    refine (sum_le_sum_of_subset (t := (range p.procs).biUnion fun n => (range ((at' n).2.length + 1)).image
      fun i => ((at' n).1, (at' n).2.take i)) fun y hy => ?_).trans ?_
    · obtain ⟨⟨sid, V, k⟩, a, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨n, hn, x, b, c, d, f⟩ := owner _ _ _ a
      refine mem_biUnion.2 ⟨n, mem_range.2 hn, mem_image.2 ⟨V.length, ?_, ?_⟩⟩
      · simpa [at', b, Nat.lt_succ_iff] using f.length_le
      · simp only [at', b, Option.elim, c, d, Option.getD_some, ← List.prefix_iff_eq_take.1 f]
    · refine (sum_union_le _ _ _).trans ((sum_le_card_nsmul _ _ (most p) fun n _ => ?_).trans (by simp))
      exact (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (notes_skeleton H E _ _)
theorem atRandomHash : AtRandomHash := fun p E A qG a L hp hb hL => by
  letI : MeasurableSpace Out := ⊤
  haveI : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have e₁ : (model p E).adv (.random (Oracle.law p)) p.C ((model p E).unapproved 2) A =
      (Env.random fun _ : Bytes => unif Out).Pr (aside (fun _ => unif (Ext Fq)) ((model p E).game p.C ((model p E).unapproved 2) A)) := by
    refine Eq.trans ?_ (Ladder.pr_aside (fun _ : HashIn p => unif (Ext Fq)) _)
    exact congrArg (fun ν => (Env.random ν).Pr _) (funext fun x => by cases x <;> rfl)
  rw [e₁, Env.ofReal_pr, Env.law_random, Witness.lazy_eq_lintegral]
  refine lintegral_mono fun H => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (atEachHash p E H A p.procs (p.procs * most p) qG a L hp hb hL).1)
  have e₂ : chanceAt H ((model p E).game p.C ((model p E).unapproved 2) A) = chanceAt H (capped E p.procs (p.procs * most p) A) := by
    rw [capped, game_law E H A (fun f g => Wins E H f g.log) _ (wins_law E H), game_law E H A (fun f g => Wins E H f g.log ∧
      g.shared.2.1.born.length ≤ p.procs ∧ (g.shared.2.1.first.map (·.2.2)).sum ≤ p.procs * most p) _
      fun f g T => by rw [lawWith_seq, wins_law, PMF.pure_bind]; rfl]
    refine congrArg _ (mean_congr _ fun ω _ => mean_congr _ fun r hr => congrArg _ (propext ⟨fun h => ⟨h, ?_⟩, And.left⟩))
    exact caps hp (runs_logged E H hp A ω r hr).reached
  rw [← e₂, chanceAt, Env.ofReal_pr, Env.law_fixed]
  rfl
end Gyre.Engine.Scheme
