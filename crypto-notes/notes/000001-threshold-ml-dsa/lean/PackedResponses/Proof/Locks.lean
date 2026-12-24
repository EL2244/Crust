import Common.Tools.Prog
import PackedResponses.Statement.Locks
import PackedResponses.Proof.Simulate
/-! # The stops at a guessed seed -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal
variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L) (K : Secrets L)

def nxS (log : Log L) : Seeded L → Log L | .inl c => nx G log c | .inr _ => log
/-- The seed of this place has shown. Seeds of sets never show. -/
def Shown (log : Log L) : Spot L ⊕ ρ.Sets → Prop
  | .inl z => (z.1, z.2.2) ∈ log ∧ z.2.1 ∈ (L.O z.1).erase z.2.2 \ G.C | .inr _ => False
/-- The value of a stream. -/
def read (ω : Streams L) (z : Stream L) : ρ.Low := z.2.elim (fun t => ω.piece t.1 t.2 z.1) fun ν => ω.lasting ν z.1
/-- Steps on the streams ω with the seeds s. A call on a true seed gets its stream if p holds, and else the table's value. -/
def answers (p : Log L → Spot L ⊕ ρ.Sets → Prop) (ω : Streams L) (T : (Key × Spot L → ρ.Point) × (Key × Stream L → ρ.Low))
    (s : Spot L ⊕ ρ.Sets → Key) (log : Log L) : (z : Seeded L) → z.Reply
  | .inr (.inl z) => if z.1 = s (.inl z.2) ∧ p log (.inl z.2) then ω.cover z.2.1 z.2.2.1 z.2.2.2 else T.1 z
  | .inr (.inr z) => if z.1 = s (.inr z.2.1) ∧ p log (.inr z.2.1) then read ω z.2 else T.2 z
  | .inl (.respond x i) => (wrap G (G.code K ω) log (.respond x i)).map fun r => (r.1, G.seeds (s, T) x i, r.2.2)
  | .inl (.openMask ν W i) => wrap G (G.code K ω) log (.openMask ν W i)
  | .inl (.carry x l) => wrap G (G.code K ω) log (.carry x l)
abbrev Whole (L : Labels ρ) := Streams L × Tables L
/-- The exchange of the streams with the tables' values on the seeds. -/
def swap (w : Whole L) : Whole L := (w.2.streams w.1, w.2.1,
  fun z => if z.1 = w.2.1 (.inl z.2) then w.1.cover z.2.1 z.2.2.1 z.2.2.2 else w.2.2.1 z,
  fun z => if z.1 = w.2.1 (.inr z.2.1) then read w.1 z.2 else w.2.2.2 z)
theorem read_streams (w : Whole L) (z : Stream L) : read (w.2.streams w.1) z = w.2.2.2 (w.2.1 (.inr z.1), z) := by
  obtain ⟨U, _ | _⟩ := z <;> rfl
theorem swap_swap : Involutive (swap (L := L)) := fun w => by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))
    (Prod.ext rfl (Prod.ext (funext fun z => ?_) (funext fun z => ?_)))
  · funext i n U; exact if_pos rfl
  · funext ν U; exact if_pos rfl
  · funext x l g; exact if_pos rfl
  · show (if z.1 = w.2.1 (.inl z.2) then w.2.2.1 (w.2.1 (.inl z.2), z.2) else if z.1 = w.2.1 (.inl z.2) then _ else w.2.2.1 z) = _
    split_ifs with c
    exacts [by rw [← c], rfl]
  · show (if z.1 = w.2.1 (.inr z.2.1) then read (w.2.streams w.1) z.2 else if z.1 = w.2.1 (.inr z.2.1) then _ else w.2.2.2 z) = _
    split_ifs with c
    exacts [by rw [read_streams, ← c], rfl]
theorem seededHost_eq (w : Whole L) : G.seededHost K w =
    host (nxS G) (answers G K (fun _ _ => True) (swap w).1 (swap w).2.2 (swap w).2.1) := by
  funext z log
  rcases z with (_ | _ | _) | z | z
  · simp only [Setting.seededHost, host, nxS, nx, answers, wrap, Setting.next, ite_self]; rfl
  · simp only [Setting.seededHost, host, nxS, nx, answers, wrap, Setting.next]; split_ifs <;> rfl
  · simp only [Setting.seededHost, host, nxS, nx, answers, wrap, Setting.next, ite_self]; rfl
  · simp only [Setting.seededHost, host, nxS, answers, swap, and_true]
    split_ifs with c
    · show _ = (pure (w.2.2.1 (w.2.1 (.inl z.2), z.2), log) : PMF _)
      rw [← c]
    · rfl
  · simp only [Setting.seededHost, host, nxS, answers, swap, and_true, read_streams]
    split_ifs with c
    · rw [← c]
    · rfl

theorem layer_eq (ω : Streams L) (s T) (φ : α → ℝ≥0∞) (A : Prog (Seeded L) Seeded.Reply α) (log : Log L) :
    mean (lawWith (host (nx G) (wrap G (G.code K ω))) (A.serve (G.layer (s, T))
      fun z => if Shown G log (.inl z) then some (ω.cover z.1 z.2.1 z.2.2) else none) log) (fun r => φ r.1.1) =
    mean (lawWith (host (nxS G) (answers G K (Shown G) ω T s)) A log) fun r => φ r.1 := by
  induction A generalizing log with
  | ret a => simp [Prog.serve, lawWith]
  | draw p k ih => simp only [Prog.serve, lawWith, mean_bind, ih]
  | ask z k ih =>
    rw [mean_host_ask, ← ih]
    rcases z with (⟨ν, W, i⟩ | ⟨x, i⟩ | ⟨x, l⟩) | z | z
    · refine (mean_host_ask ..).trans ?_
      simp only [nxS, nx, Setting.next, ite_self]; rfl
    · refine (mean_host_ask ..).trans ?_
      by_cases p : G.Passes log (.respond x i)
      · simp only [nxS, nx, wrap, answers, if_pos p, Setting.next, Option.map_some, comp_apply, Prog.bind]
        congr 3
        funext z
        by_cases c : z.1 = x ∧ z.2.2 = i ∧ z.2.1 ∈ (L.O x).erase i \ G.C
        · obtain ⟨x', l, g⟩ := z
          obtain ⟨rfl, rfl, c⟩ := c
          rw [if_pos ⟨rfl, rfl, c⟩, if_pos (show Shown G _ (.inl _) from ⟨List.mem_cons_self, c⟩)]
          exact congrArg some ((if_pos (mem_sdiff.1 c).1).trans (if_pos ⟨(mem_sdiff.1 c).2, (mem_sdiff.1 (worker G p)).2⟩))
        · rw [if_neg c]
          refine if_congr ⟨fun t => ⟨List.mem_cons_of_mem _ t.1, t.2⟩, fun t => ⟨(List.mem_cons.1 t.1).resolve_left fun e => ?_, t.2⟩⟩
            rfl rfl
          cases e; exact c ⟨rfl, rfl, t.2⟩
      · simp only [nxS, nx, wrap, answers, if_neg p, Option.map_none, comp_apply, Prog.bind]
    · refine (mean_host_ask ..).trans ?_
      simp only [nxS, nx, Setting.next, ite_self]; rfl
    · have : (if z.1 = s (.inl z.2) then (if Shown G log (.inl z.2) then some (ω.cover z.2.1 z.2.2.1 z.2.2.2) else none).getD (T.1 z)
          else T.1 z) = answers G K (Shown G) ω T s log (.inr (.inl z)) := by
        by_cases a : z.1 = s (.inl z.2) <;> by_cases b : Shown G log (.inl z.2) <;> simp [answers, a, b]
      rw [← this]; rfl
    · rw [show answers G K (Shown G) ω T s log (.inr (.inr z)) = T.2 z from if_neg And.right]; rfl

theorem mean_coord {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] (i : I) (g : V → ℝ≥0∞) :
    mean (unif (I → V)) (fun v => g (v i)) = mean (unif V) g := by
  rw [← mean_unif_congr (Equiv.funSplitAt i V).symm, mean_unif_prod]
  simp
/-- The key and the seed that a call of the oracle tests. -/
def tests : Key × Spot L ⊕ Key × Stream L → Key × (Spot L ⊕ ρ.Sets) | .inl z => (z.1, .inl z.2) | .inr z => (z.1, .inr z.2.1)
def Bad (s : Spot L ⊕ ρ.Sets → Key) (log : Log L) : Seeded L → Prop
  | .inr z => (tests z).1 = s (tests z).2 ∧ ¬ Shown G log (tests z).2 | .inl _ => False
theorem rarely (ω : Streams L) (T) (A : Prog (Seeded L) Seeded.Reply α) (q : ℕ) (hA : A.Calls Sum.isRight q) :
    mean (unif (Spot L ⊕ ρ.Sets → Key)) (fun s => hits (nxS G) (answers G K (Shown G) ω T s) (Bad G s) A []) ≤ q * (2 ^ 256)⁻¹ := by
  have := hidden (nxS G) (answers G K (Shown G) ω T) (Bad G) (Shown G) (fun log z i h => by
      cases z
      · cases i; exacts [⟨sub_nx G _ _ h.1, h.2⟩, h]
      · exact h) (fun v v' log z h => by
      rcases z with (_ | ⟨x, i⟩ | _) | z | z
      · rfl
      · by_cases p : G.Passes log (.respond x i)
        · have : G.seeds (v, T) x i = G.seeds (v', T) x i := funext fun l => by
            unfold Setting.seeds
            split_ifs with c
            exacts [h (.inl _) ⟨by simp [nxS, nx, p, Setting.next], c⟩, rfl]
          simp only [answers, this]
        · simp only [answers, wrap, if_neg p, Option.map_none]
      · rfl
      · by_cases b : Shown G log (.inl z.2)
        · simp only [answers, h _ b]
        · simp only [answers, b, and_false]
      · simp only [answers, Shown, and_false]) Sum.isRight (2 ^ 256)⁻¹ (fun log z τ => by
      cases z with
      | inl c => simp [Bad]
      | inr z =>
        by_cases b : Shown G log (tests z).2
        · simp [Bad, b]
        · simp only [Bad, merge, b, if_false, not_false_eq_true, and_true, Sum.isRight_inr, Bool.toNat_true, Nat.cast_one, one_mul]
          rw [mean_coord (tests z).2 fun a => ind ((tests z).1 = a)]
          simp only [eq_comm (a := (tests z).1), mean_ind_eq, unif_apply]
          rw [show Fintype.card Key = 2 ^ 256 by simp [Key], Nat.cast_pow, Nat.cast_ofNat]) A q hA [] 0
  have e (v : Spot L ⊕ ρ.Sets → Key) : merge (Shown G []) 0 v = v := funext fun z => if_neg fun t => by
    cases z; exacts [List.not_mem_nil t.1, t]
  refine le_of_eq_of_le (congrArg _ (funext fun v => ?_)) this
  rw [e]

variable {G} in
theorem onClass_exists (h : ρ.Fits) : ∃ ω, OnClass G K ω := by
  have _ : Nonempty P := Fintype.card_pos_iff.1 (by have := h.members; omega)
  obtain ⟨piv, hp, -⟩ := exists_last G [] []
  refine (exists_match (final := []) h 0 (fun x ok => (hp x fun t => ?_).1) (inv_nil G)).imp fun _ => And.left
  obtain ⟨g, hg⟩ := sdiff_nonempty_of_card_lt_card ((few G).trans_lt (L.many _ ok.1))
  simpa using t g hg

theorem locks : Locks := by
  intro P _ _ ρ h L G K hs α A q hA
  rw [← simulated P ρ h L G K hs]
  refine (statDist_le_toReal (δ := q * (2 ^ 256)⁻¹) (ENNReal.mul_ne_top (by simp) (by simp))
    (excess_le_of_means fun φ hφ => ?_)).trans (by simp [div_eq_mul_inv])
  let F (p : Log L → Spot L ⊕ ρ.Sets → Prop) (w : Whole L) :=
    mean (lawWith (host (nxS G) (answers G K p w.1 w.2.2 w.2.1)) A []) fun r => φ r.1
  let D := given (unif (Streams L)) (OnClass G K)
  have one : mean (G.seeded K A) φ = mean D fun ω => mean (unif _) fun r => F (fun _ _ => True) (ω, r) := by
    have ne := event_ne_zero (onClass_exists K h (G := G))
    have same : (unif (Whole L)).toOuterMeasure {w | OnClass G K (swap w).1} = (unif (Streams L)).toOuterMeasure {ω | OnClass G K ω} := by
      rw [← mean_ind, ← mean_ind]
      refine (mean_unif_equiv swap_swap.toPerm fun w => ind (OnClass G K w.1)).trans ?_
      rw [mean_unif_prod (α := Streams L)]; simp only [mean_const]
    refine (ENNReal.mul_right_inj ne (event_ne_top _ _)).1 ?_
    rw [mul_mean_given, ← same]
    simp only [Setting.seeded, mean_bind, mean_map', seededHost_eq]
    refine (mul_mean_given _ (fun w : Whole L => OnClass G K (swap w).1) fun w => F (fun _ _ => True) (swap w)).trans ?_
    refine (mean_unif_equiv swap_swap.toPerm fun w => if OnClass G K w.1 then F (fun _ _ => True) w else 0).trans ?_
    rw [mean_unif_prod (α := Streams L)]
    refine congrArg _ (funext fun ω => ?_)
    split_ifs <;> simp
  have two : mean (Prod.fst <$> G.real K (G.unseeded A)) φ = mean D fun ω => mean (unif _) fun r => F (Shown G) (ω, r) := by
    simp only [Setting.real, mean_map', mean_bind, play_eq, Setting.unseeded, mean_lawWith_sample_seq, mean_lawWith_map, F,
      ← layer_eq]
    simp only [Shown, List.not_mem_nil, false_and, if_false]
    rfl
  rw [one, two, ← mean_add_const]
  refine mean_mono _ fun ω _ => ?_
  rw [mean_unif_prod (α := Spot L ⊕ ρ.Sets → Key), mean_unif_prod (α := Spot L ⊕ ρ.Sets → Key), mean_comm,
    mean_comm (unif (Spot L ⊕ ρ.Sets → Key)), ← mean_add_const]
  refine mean_mono _ fun T _ => le_trans (mean_mono _ fun s _ => until_bad (nxS G) (f := answers G K (Shown G) ω T s)
    (bad := Bad G s) (fun log z b => ?_) (fun r => hφ r.1) A []) ?_
  · rcases z with (_ | _ | _) | z | z
    iterate 3 rfl
    all_goals
      simp only [answers, and_true]
      exact if_congr ⟨fun t => ⟨t, by_contra fun c => b ⟨t, c⟩⟩, And.left⟩ rfl rfl
  · rw [mean_add]; exact add_le_add le_rfl (rarely G K ω T A q hA)
end PackedResponses.Proof
