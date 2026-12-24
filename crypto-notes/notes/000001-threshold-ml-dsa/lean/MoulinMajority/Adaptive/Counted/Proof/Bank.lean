import MoulinMajority.Adaptive.Counted.Proof.BankMove
/-! # The credit pays for each fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Code
open Classical Finset Function Shared.Games Moulin.Proof Common
open Stored (Framed due)
variable {G : Setup} {α ι : Type} (P H S L R U : ℕ) {F : Finset (Party G)} {j : Party G} {z z' : Stand G}

theorem sum_pay {f g : α → ℕ} (p : α → Bool) (c : ℕ) {l : List α} (h : ∀ a, f a + (if p a then c else 0) ≤ g a) :
    (l.map f).sum + l.countP p * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.map_cons, List.sum_cons, List.countP_cons, add_mul, ite_mul, one_mul, zero_mul]; omega
/-- Tests that belong to distinct numbers count each member once. -/
theorem sum_count {l : List ι} (u : List α) (key : ι → ℕ) (f : α → ℕ) (q : ι → α → Bool) (r : α → Bool) (nd : (l.map key).Nodup)
    (h : ∀ x ∈ l, ∀ b, q x b → f b = key x ∧ r b) : (l.map fun x => u.countP (q x)).sum ≤ u.countP r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    have := ih (fun b => r b && f b != key x) nd fun y hy b g => have ⟨e, e'⟩ := h y (.tail _ hy) b g
      ⟨e, by simpa [e, e'] using fun e'' : key y = key x => new (e'' ▸ List.mem_map_of_mem hy)⟩
    have := List.countP_mono_left (l := u) (q := fun b => r b && f b == key x) fun b _ g => by simpa [and_comm] using h x (.head _) b g
    have := List.countP_eq_countP_filter_add u r fun b => f b == key x
    simp only [List.countP_filter, List.map_cons, List.sum_cons, bne] at *
    omega
theorem framed_without (z : Stand G) (j : Party G) : Framed z { z.without j with falls := z.falls } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.map_map, List.map_map.trans (List.map_congr_left fun b _ => by dsimp only [comp]; split_ifs <;> rfl)⟩
theorem framed_runs (h : Framed z z') : z'.w.runs.length = z.w.runs.length := by simpa using congrArg List.length h.early
theorem framed_credit (h : Framed z z') (F : Finset (Party G)) : earlyCredit S L R F z'.w = earlyCredit S L R F z.w ∧
    banked U F z'.w = banked U F z.w ∧ runMoves z'.w = runMoves z.w ∧ z'.s.runs.map (·.party) = z.s.runs.map (·.party) := by
  have e1 := congrArg (List.map fun y : Party G × Transcript G × Option (PrepResult G) => (if y.2.1.past = [] then 256 * S else 0) +
    (if y.1 ∈ F then 0 else S) + L) h.early
  have e2 := congrArg (List.map fun I : SessionId G => (seats I.1).countP (· ∉ F) * S) h.keys
  have e3 := congrArg (List.map Prod.fst) h.late
  have e4 := congrArg (List.countP fun y => 16 ≤ y.2.1.past.length ∧ y.2.1.sid ∈ z.w.committed.map (some ·.1)) h.early
  have e5 := congrArg (List.map (·.2.1.past.length + 1)) h.early
  rw [List.map_map, List.map_map] at e1 e2 e3 e5
  rw [List.countP_map, List.countP_map] at e4
  exact ⟨by rw [earlyCredit, framed_runs h]; exact congrArg₂ (fun a b => _ + List.sum a + List.sum b) e1 e2,
    by rw [banked, cashed, h.committed]; exact congrArg (fun n => (U - n) / 2 + _) e4, congrArg List.sum e5, e3⟩
theorem left_fall (may : z.May j) (ρ c : ℕ) : left (insert j z.fallen) ρ * c + (if ρ = G.committee j then c else 0) ≤ left z.fallen ρ * c := by
  unfold left
  split_ifs with e
  · have m : j ∈ G.members ρ := by simp [Setup.members, e]
    have := may.2 ρ
    rw [inter_insert_of_mem m, card_insert_of_notMem fun g => may.1 (mem_inter.1 g).2] at *
    rw [← add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [inter_insert_of_notMem (by simpa [Setup.members] using Ne.symm e)]; rfl
theorem banked_fall (may : z.May j) :
    banked U (insert j z.fallen) z.w + (due z.w.committed (G.committee j)).length ≤ banked U z.fallen z.w := by
  have h1 := sum_pay (f := fun y => if y.1.1.receivers = ∅ then left (insert j z.fallen) y.1.1.committee else 0)
    (g := fun y => if y.1.1.receivers = ∅ then left z.fallen y.1.1.committee else 0)
    (fun y => y.1.1.committee = G.committee j ∧ y.1.1.receivers = ∅) 1 (l := z.w.committed) fun y => by
      have := left_fall may y.1.1.committee 1; grind
  have h2 : (due z.w.committed (G.committee j)).length = z.w.committed.countP fun y => y.1.1.committee = G.committee j ∧ y.1.1.receivers = ∅ := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 z.w.committed, List.countP_map]
    rw [due, List.length_map, ← List.countP_eq_length_filter]; rfl
  unfold banked; omega
theorem early_fall (may : z.May j) : earlyCredit S L R (insert j z.fallen) z.w +
    (z.w.tables.countP (fun y => j ∈ seats y.1.1) + z.w.runs.countP (·.party = j)) * S ≤ earlyCredit S L R z.fallen z.w := by
  have h1 := sum_pay (f := runCredit S L (insert j z.fallen)) (g := runCredit S L z.fallen) (·.party = j) S (l := z.w.runs) fun a => by
    by_cases e : a.party = j <;> simp [runCredit, e, may.1]; omega
  have h2 := sum_pay (f := fun y => (seats y.1.1).countP (· ∉ insert j z.fallen) * S) (g := fun y => (seats y.1.1).countP (· ∉ z.fallen) * S)
    (fun y => j ∈ seats y.1.1) S (l := z.w.tables) fun y => by
      have sub : (seats y.1.1).countP (· ∉ z.fallen) = (seats y.1.1).countP (· ∉ insert j z.fallen) + (seats y.1.1).countP (· = j) := by
        induction seats y.1.1 with
        | nil => rfl
        | cons i l ih => by_cases e : i = j <;> simp [List.countP_cons, e, may.1] at ih ⊢ <;> omega
      rw [sub, add_mul]
      split_ifs with e
      · exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (List.countP_pos_iff.2 ⟨j, of_decide_eq_true e, decide_eq_true rfl⟩)) _
      · exact Nat.le_add_right ..
  simp only [earlyCredit, add_mul _ _ S]; omega
theorem late_fall (h : z.Tidy) (may : z.May j) : ((z.s.runs.map (·.party)).map (lateCredit H S (insert j z.fallen))).sum +
    ((due z.w.committed (G.committee j)).map (visits z j)).sum * H + z.s.runs.countP (·.party = j) * S ≤
    ((z.s.runs.map (·.party)).map (lateCredit H S z.fallen)).sum := by
  have h1 := sum_pay (f := fun b : OnlineRun G => lateCredit H S (insert j z.fallen) b.party)
    (g := fun b => left (insert j z.fallen) (G.committee b.party) * H + if b.party ∈ z.fallen then 0 else S)
    (·.party = j) S (l := z.s.runs) fun b => by by_cases e : b.party = j <;> simp [lateCredit, e, may.1]
  have h2 := sum_pay (g := fun b : OnlineRun G => lateCredit H S z.fallen b.party)
    (f := fun b => left (insert j z.fallen) (G.committee b.party) * H + if b.party ∈ z.fallen then 0 else S)
    (fun b => G.committee b.party = G.committee j) H (l := z.s.runs) fun b => by
      have := left_fall may (G.committee b.party) H
      simp only [lateCredit, decide_eq_true_eq]; omega
  have h3 : ((due z.w.committed (G.committee j)).map (visits z j)).sum ≤ z.s.runs.countP fun b => G.committee b.party = G.committee j := by
    refine sum_count z.s.runs (·.1) (·.own.1) _ _ ?_ fun x hx b g => ?_
    · rw [due, List.map_map]
      exact (List.filter_sublist.map _).nodup (by simpa [comp_def] using List.nodup_range' (s := 0) (n := z.w.committed.length))
    obtain ⟨e, rfl | g⟩ := of_decide_eq_true g
    · exact ⟨e, decide_eq_true rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy, home⟩ := List.mem_filter.1 hy
    let _ := Bad.of z.fallen
    obtain ⟨a, ha, hI, -⟩ := (h.tidy.passed.2 y.1.1).1 (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hy))
    obtain ⟨_, -, f⟩ := Fallen.fine_of_mem h.tidy ha
    have task : y.1.1.1 = a.transcript.task := by obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 hI; rw [← e]
    exact ⟨e, decide_eq_true ((mem_filter.1 ((task ▸ f.task.1 : y.1.1.1.Ok).1 (mem_sdiff.1 (mem_of_min g)).1)).2.trans (of_decide_eq_true home).1)⟩
  have := Nat.mul_le_mul_right H h3
  simp only [List.map_map, comp_def]; omega
theorem banks : Banks (G := G) := by
  intro _ P H S L N n z h few lt short
  refine ⟨bank_move P H S L N n z h few lt, fun j => ?_⟩
  rw [Stored.answer]
  split_ifs with may
  swap; · exact ⟨h, few, rfl, le_rfl⟩
  refine .map _ ((Stored.patches_kept _ h).mono fun y ⟨t, f⟩ => ?_)
  have g := f.trans (framed_without y j)
  obtain ⟨e1, e3, e4, e2⟩ := framed_credit S L (min N G.maxRuns) (min (N / 16) G.maxRuns) g (insert j z.fallen)
  refine ⟨t.without (f.may.2 may), ⟨(congrArg _ g.tags).trans_le few.1, (congrArg _ g.tags').trans_le few.2⟩, e4, ?_⟩
  have := Nat.mul_le_mul_right P (banked_fall (min (N / 16) G.maxRuns) may)
  have := early_fall S L (min N G.maxRuns) may
  have := late_fall H S h may
  have h1 : z.s.stored.countP (·.1 ∈ insert j z.fallen) = z.s.stored.countP (·.1 ∈ z.fallen) + z.s.stored.countP (·.1 = j) := by
    induction z.s.stored with
    | nil => rfl
    | cons b l ih => by_cases e : b.1 = j <;> simp [List.countP_cons, e, may.1] at ih ⊢ <;> omega
  have h2 := (List.countP_le_length (p := fun b => b.1 ∈ insert j z.fallen)).trans short
  have : (n - z.s.stored.countP (·.1 ∈ insert j z.fallen)) * S + z.s.stored.countP (·.1 = j) * S = (n - z.s.stored.countP (·.1 ∈ z.fallen)) * S := by
    rw [← add_mul]; congr 1; omega
  rw [credit_eq, credit_eq, Stand.fallen_without, f.fallen, e1, e2, e3, show (y.without j).s.stored = _ from g.stored,
    show (y.without j).opened = _ from g.opened, List.sum_map_add, List.sum_map_mul_right, shows]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, add_mul] at *
  omega
end MoulinMajority.Adaptive.Code
