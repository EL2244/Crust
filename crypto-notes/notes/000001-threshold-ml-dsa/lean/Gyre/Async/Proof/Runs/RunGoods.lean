import Gyre.Async.Proof.Runs.RunDealt

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

def dealerOf (r l : ℕ) : ℕ := (l - 1 + r) % 4 + 1

def goodOf (c : Ctx K A ℕ) (s : Sid ℕ A) (sh : ℕ → Share A) (v : A) (r l : ℕ) : List (Fact ℕ A) :=
  c.goodFacts s (dealerOf r l) (hdOf c s (dealerOf r l) v (sh (dealerOf r l - 1))) l (Ctx.keyOf (constKeys s v) l)
    (itemOf c s (dealerOf r l) v (sh (dealerOf r l - 1)) l)

def goodsUpTo (c : Ctx K A ℕ) (s : Sid ℕ A) (sh : ℕ → Share A) (v : A) : ℕ → ℕ → List (Fact ℕ A)
  | 0, _ => []
  | r + 1, l => goodOf c s sh v (r + 1) l ++ goodsUpTo c s sh v r l

def procE (c : Ctx K A ℕ) (s : Sid ℕ A) (pids : ℕ → ℕ) (xs : ℕ → Proc ℕ A) (sh : ℕ → Share A) (v : A) (r l : ℕ) :
    Proc ℕ A :=
  addMem (goodsUpTo c s sh v r l) (addMem ((dealJobs c s pids sh v).reverse.flatMap (·.adds (pids (l - 1))))
    (dealtProc c s xs sh v l))

theorem dealerOf_mem {r l : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) (hl : l ∈ positions4) : dealerOf r l ∈ positions4 ∧ dealerOf r l ≠ l := by
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  unfold dealerOf
  omega

theorem dealerOf_ne {r r' l : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) (hr' : 1 ≤ r' ∧ r' ≤ 3) (hl : l ∈ positions4) (h : r ≠ r') :
    dealerOf r l ≠ dealerOf r' l := by
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl
  unfold dealerOf
  omega

theorem mem_goodsUpTo {v : A} : ∀ {r l : ℕ} {y : Fact ℕ A}, y ∈ goodsUpTo c s sh v r l → ∃ r', 1 ≤ r' ∧ r' ≤ r ∧
    (y = .good s (dealerOf r' l) (hdOf c s (dealerOf r' l) v (sh (dealerOf r' l - 1))) (Ctx.keyOf (constKeys s v) l)
        (itemOf c s (dealerOf r' l) v (sh (dealerOf r' l - 1)) l) ∨
      ∃ xs', y = .pts s (dealerOf r' l) (hdOf c s (dealerOf r' l) v (sh (dealerOf r' l - 1))) xs')
  | 0, _, _, h => by simp [goodsUpTo] at h
  | r + 1, l, y, h => by
    simp only [goodsUpTo, List.mem_append] at h
    rcases h with h | h
    · refine ⟨r + 1, by omega, le_rfl, ?_⟩
      simp only [goodOf, Ctx.goodFacts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
    · obtain ⟨r', h1, h2, h3⟩ := mem_goodsUpTo h
      exact ⟨r', h1, by omega, h3⟩

theorem mem_procE {v : A} {r l : ℕ} {y : Fact ℕ A} : y ∈ (procE c s pids xs sh v r l).mem ↔
    y ∈ goodsUpTo c s sh v r l ∨ y ∈ (dealJobs c s pids sh v).reverse.flatMap (·.adds (pids (l - 1))) ∨
      y ∈ (dealtProc c s xs sh v l).mem := by
  simp [procE, addMem]

theorem got_dealtProc (hS : Setting c σ0 s pids xs sh) {v : A} {l i : ℕ} (hl : l ∈ positions4) {pay : Pay ℕ A}
    (h : Fact.got s i pay ∈ (dealtProc c s xs sh v l).mem) : pay = .hello := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  rcases (mem_dealtProc).1 h with h | h | h | h
  · simp [dealFacts] at h
  · simp only [helloGots, List.mem_map, List.mem_reverse] at h
    obtain ⟨j, -, e⟩ := h
    cases e; rfl
  · cases h
  · rcases hS.clean _ hl' _ h with ⟨t, e⟩ | ⟨o, e⟩ <;> cases e

theorem firstHd_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l i : ℕ} (hl : l ∈ positions4) (hi : i ∈ positions4) :
    (procE c s pids xs sh v r l).firstHd s 1 i = some (hdOf c s i v (sh (i - 1))) := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  unfold Proc.firstHd
  by_cases hil : i = l
  · subst hil
    refine findSome_only (y := .first s i (hdOf c s i v (sh (i - 1))))
      (mem_procE.2 (.inr (.inr (mem_dealtProc.2 (.inl (by simp [dealFacts, hdOf])))))) (by simp) ?_
    intro z hz b' hb'
    rcases mem_procE.1 hz with h | h | h
    · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> simp at hb'
    · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, hjl, rfl | rfl⟩ | ⟨_, -, -, rfl⟩
      · simp [hjl] at hb'
      · simp at hb'
      · simp at hb'
    · rcases (mem_dealtProc).1 h with h | h | h | h
      · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
        rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> simp_all [hdOf]
      · simp only [helloGots, List.mem_map, List.mem_reverse] at h
        obtain ⟨_, _, rfl⟩ := h
        simp at hb'
      · subst h; simp at hb'
      · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> simp at hb'
  · refine findSome_only (y := .first s i (hdOf c s i v (sh (i - 1))))
      (mem_procE.2 (.inr (.inl ((mem_dealAdds hS v hl).2 (.inl ⟨i, hi, hil, .inl rfl⟩))))) (by simp) ?_
    intro z hz b' hb'
    rcases mem_procE.1 hz with h | h | h
    · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> simp at hb'
    · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, hjl, rfl | rfl⟩ | ⟨_, -, -, rfl⟩
      · by_cases e : j = i
        · subst e; simp at hb'; exact hb'.symm
        · simp [e] at hb'
      · simp at hb'
      · simp at hb'
    · rcases (mem_dealtProc).1 h with h | h | h | h
      · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
        rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> simp_all
      · simp only [helloGots, List.mem_map, List.mem_reverse] at h
        obtain ⟨_, _, rfl⟩ := h
        simp at hb'
      · subst h; simp at hb'
      · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> simp at hb'

theorem exists_round {l i : ℕ} (hl : l ∈ positions4) (hi : i ∈ positions4) (hil : i ≠ l) :
    ∃ r, 1 ≤ r ∧ r ≤ 3 ∧ dealerOf r l = i := by
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl hi
  refine ⟨(i + 4 - l) % 4, by omega, by omega, by unfold dealerOf; omega⟩

theorem good_mem_procE3 (hS : Setting c σ0 s pids xs sh) (v : A) {l i : ℕ} (hl : l ∈ positions4) {key item : List A}
    {H : Header ℕ A} (h : Fact.good s i H key item ∈ (procE c s pids xs sh v 3 l).mem)
    (hH : H = hdOf c s i v (sh (i - 1))) :
    (key, item) = if i = l then ([], []) else (Ctx.keyOf (constKeys s v) l, itemOf c s i v (sh (i - 1)) l) := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  rcases mem_procE.1 h with h | h | h
  · obtain ⟨r', hr1, hr2, e | ⟨_, e⟩⟩ := mem_goodsUpTo h
    · injection e with e1 e2 e3 e4 e5
      subst e2 e4 e5
      rw [if_neg (dealerOf_mem (by omega) hl).2]
    · cases e
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e
  · rcases (mem_dealtProc).1 h with h | h | h | h
    · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with (e | e | e | e) | ⟨_, _, e⟩
      · cases e
      · cases e
      · injection e with e1 e2 e3 e4 e5
        subst e2 e4 e5
        simp
      · cases e
      · cases e
    · simp only [helloGots, List.mem_map, List.mem_reverse] at h
      obtain ⟨_, _, e⟩ := h
      cases e
    · cases h
    · rcases hS.clean _ hl' _ h with ⟨t, e⟩ | ⟨o, e⟩ <;> cases e

theorem goodOn_procE3 (hS : Setting c σ0 s pids xs sh) (v : A) {l i : ℕ} (hl : l ∈ positions4) (hi : i ∈ positions4) :
    (procE c s pids xs sh v 3 l).goodOn s i (hdOf c s i v (sh (i - 1))) =
      some (if i = l then ([], []) else (Ctx.keyOf (constKeys s v) l, itemOf c s i v (sh (i - 1)) l)) := by
  have hmem : Fact.good s i (hdOf c s i v (sh (i - 1)))
      (if i = l then ([], []) else (Ctx.keyOf (constKeys s v) l, itemOf c s i v (sh (i - 1)) l)).1
      (if i = l then ([], []) else (Ctx.keyOf (constKeys s v) l, itemOf c s i v (sh (i - 1)) l)).2 ∈
      (procE c s pids xs sh v 3 l).mem := by
    by_cases hil : i = l
    · rw [if_pos hil]
      subst hil
      exact mem_procE.2 (.inr (.inr (mem_dealtProc.2 (.inl (by simp [dealFacts, hdOf])))))
    · rw [if_neg hil]
      obtain ⟨r, hr1, hr3, hri⟩ := exists_round hl hi hil
      refine mem_procE.2 (.inl ?_)
      have : ∀ r0, r ≤ r0 → Fact.good s i (hdOf c s i v (sh (i - 1))) (Ctx.keyOf (constKeys s v) l)
          (itemOf c s i v (sh (i - 1)) l) ∈ goodsUpTo c s sh v r0 l := by
        intro r0 hr0
        induction r0 with
        | zero => omega
        | succ r0 ih =>
          simp only [goodsUpTo, List.mem_append]
          by_cases e : r0 + 1 = r
          · left; subst e; rw [← hri]; simp [goodOf, Ctx.goodFacts]
          · right; exact ih (by omega)
      exact this 3 hr3
  unfold Proc.goodOn
  refine findSome_only hmem (by simp) fun z hz b' hb' => ?_
  cases z with
  | good s' i' H' key item =>
    simp only at hb'
    split_ifs at hb' with e
    obtain ⟨rfl, rfl, rfl⟩ := e
    cases hb'
    exact good_mem_procE3 hS v hl hz rfl
  | _ => simp at hb'

theorem no_failed_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l : ℕ} (hl : l ∈ positions4) :
    ∀ y ∈ (procE c s pids xs sh v r l).mem, ∀ s' b i q, y ≠ .failed s' b i q := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  intro y hy s' b i q e
  subst e
  rcases mem_procE.1 hy with h | h | h
  · obtain ⟨r', -, -, e | ⟨_, e⟩⟩ := mem_goodsUpTo h <;> cases e
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e
  · rcases (mem_dealtProc).1 h with h | h | h | h
    · simp [dealFacts] at h
    · simp [helloGots] at h
    · cases h
    · rcases hS.clean _ hl' _ h with ⟨t, e⟩ | ⟨o, e⟩ <;> cases e

theorem saysGood_procE3 (hS : Setting c σ0 s pids xs sh) (v : A) {l i : ℕ} (hl : l ∈ positions4) (hi : i ∈ positions4) :
    (procE c s pids xs sh v 3 l).saysGood s i (hdOf c s i v (sh (i - 1))) = true := by
  unfold Proc.saysGood
  rw [goodOn_procE3 hS v hl hi]
  simp only [Option.isSome_some, Bool.true_and, Bool.not_eq_true', Option.any_eq_false_iff_get]
  intro _
  simp only [Proc.bans, List.any_eq_false]
  intro y hy
  have := no_failed_procE hS v hl y ((List.dropWhile_suffix _).subset hy)
  cases y <;> simp_all

theorem live_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l : ℕ} (hl : l ∈ positions4) :
    c.live (procE c s pids xs sh v r l) s = some (l, sh (l - 1)) := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  have hl1 : l - 1 + 1 = l := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  unfold procE
  rw [live_addMem (fun y hy s' j' sh' e => by
      subst e; obtain ⟨r', -, -, e | ⟨_, e⟩⟩ := mem_goodsUpTo hy <;> cases e),
    live_addMem (fun y hy s' j' sh' e => by
      subst e; rcases (mem_dealAdds hS v hl).1 hy with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e)]
  unfold dealtProc
  rw [live_addMem (fun y hy s' j' sh' e => by subst e; simp [dealFacts] at hy), live_helloProc hS hl', hl1]

theorem lg_procE (hS : Setting c σ0 s pids xs sh) (v : A) {r l : ℕ} (hl : l ∈ positions4) :
    (procE c s pids xs sh v r l).lg s = [.opn s] := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  simp [Proc.lg, procE, addMem, dealtProc, helloProc, joinedProc, logWith, hS.log _ hl']

end JoinRun
end Gyre.Async
