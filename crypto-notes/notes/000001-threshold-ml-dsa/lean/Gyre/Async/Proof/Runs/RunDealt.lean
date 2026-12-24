import Gyre.Async.Proof.Runs.RunDeal
import Gyre.Async.Proof.Runs.RunHello
import Gyre.Async.Proof.Runs.RunRound

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

theorem findSome_clean {β : Type} {m : List (Fact ℕ A)} (h : Clean m) {f : Fact ℕ A → Option β}
    (hok : ∀ t, f (.ok t) = none) (hholds : ∀ o, f (.holds o) = none) : m.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]
  intro y hy
  rcases h y hy with ⟨t, rfl⟩ | ⟨o, rfl⟩
  · exact hok t
  · exact hholds o

theorem filterMap_clean {β : Type} {m : List (Fact ℕ A)} (h : Clean m) {f : Fact ℕ A → Option β}
    (hok : ∀ t, f (.ok t) = none) (hholds : ∀ o, f (.holds o) = none) : m.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro y hy
  rcases h y hy with ⟨t, rfl⟩ | ⟨o, rfl⟩
  · exact hok t
  · exact hholds o

theorem findSome_only {α β : Type} {l : List α} {f : α → Option β} {y : α} {b : β} (hy : y ∈ l) (hb : f y = some b)
    (hu : ∀ z ∈ l, ∀ b', f z = some b' → b' = b) : l.findSome? f = some b := by
  have hs : (l.findSome? f).isSome = true := List.findSome?_isSome_iff.2 ⟨y, hy, by rw [hb]; rfl⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs
  rw [hb']
  obtain ⟨z, hz, hzb⟩ := List.exists_of_findSome?_eq_some hb'
  rw [hu z hz b' hzb]

section Stages

variable {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

theorem live_helloProc (hS : Setting c σ0 s pids xs sh) {k : ℕ} (hk : k < 4) :
    c.live (helloProc s xs sh k) s = some (k + 1, sh k) := by
  unfold helloProc
  rw [live_addMem (fun y hy => by
    simp only [helloGots, List.mem_map, List.mem_reverse] at hy
    obtain ⟨j, -, rfl⟩ := hy
    intro s' j' sh' e
    cases e)]
  exact live_joinedProc hS hk

theorem dealtHd_helloProc (hS : Setting c σ0 s pids xs sh) {k : ℕ} (hk : k < 4) (b : ℕ) :
    (helloProc s xs sh k).dealtHd s b = none := by
  simp only [Proc.dealtHd, Proc.dealtAt, helloProc, addMem, joinedProc, List.findSome?_append, List.findSome?_cons]
  rw [findSome_clean (hS.clean k hk) (fun _ => rfl) (fun _ => rfl)]
  simp only [helloGots, List.findSome?_map, Function.comp_def]
  simp

def dealtProc (c : Ctx K A ℕ) (s : Sid ℕ A) (xs : ℕ → Proc ℕ A) (sh : ℕ → Share A) (v : A) (j : ℕ) : Proc ℕ A :=
  addMem (dealFacts c s j (nOf j) (constKeys s v) (sh (j - 1))) (helloProc s xs sh (j - 1))

def dealJobs (c : Ctx K A ℕ) (s : Sid ℕ A) (pids : ℕ → ℕ) (sh : ℕ → Share A) (v : A) : List (DJob ℕ A) :=
  pairs4.map fun q => ⟨pids (q.1 - 1), pids (q.2 - 1), s, q.1, q.2, hdOf c s q.1 v (sh (q.1 - 1)),
    Ctx.keyOf (constKeys s v) q.2, itemOf c s q.1 v (sh (q.1 - 1)) q.2⟩

theorem mem_dealtProc {v : A} {j : ℕ} {y : Fact ℕ A} :
    y ∈ (dealtProc c s xs sh v j).mem ↔ y ∈ dealFacts c s j (nOf j) (constKeys s v) (sh (j - 1)) ∨
      y ∈ helloGots s (j - 1) ∨ y = .joined s (j - 1 + 1) (sh (j - 1)) ∨ y ∈ (xs (j - 1)).mem := by
  simp [dealtProc, helloProc, addMem, joinedProc, or_assoc]

theorem frames_dealtProc (hS : Setting c σ0 s pids xs sh) (v : A) {j : ℕ} (hj : j ∈ positions4) {h : ℕ} (hh : h ∈ positions4)
    (hhj : h ≠ j) : (dealtProc c s xs sh v j).frames s h = [.hello] := by
  have hj' : j - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  simp only [Proc.frames, dealtProc, helloProc, addMem, joinedProc, List.filterMap_append, List.filterMap_cons]
  rw [filterMap_clean (hS.clean _ hj') (fun _ => rfl) (fun _ => rfl)]
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hj with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    simp_all [dealFacts, helloGots, others, (hS.four).2.2]

theorem firstHd_dealtProc (hS : Setting c σ0 s pids xs sh) (v : A) {j : ℕ} (hj : j ∈ positions4) {i : ℕ} (hij : i ≠ j)
    (b : ℕ) : (dealtProc c s xs sh v j).firstHd s b i = none := by
  have hj' : j - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  simp only [Proc.firstHd, dealtProc, helloProc, addMem, joinedProc, List.findSome?_append, List.findSome?_cons]
  rw [findSome_clean (hS.clean _ hj') (fun _ => rfl) (fun _ => rfl)]
  simp [dealFacts, helloGots, Ne.symm hij]
  intro x l _ _ e
  subst e
  rfl

theorem made_dealtProc (hS : Setting c σ0 s pids xs sh) (v : A) {j l : ℕ} (hj : j ∈ positions4) (hl : l ∈ positions4)
    (hjl : j ≠ l) : (dealtProc c s xs sh v j).has (.made s l (.deal (hdOf c s j v (sh (j - 1)))
      (Ctx.keyOf (constKeys s v) l) (itemOf c s j v (sh (j - 1)) l))) = true := by
  have hm := (hS.four).2.2
  simp only [Proc.has, decide_eq_true_eq, mem_dealtProc]
  left
  simp only [dealFacts, List.mem_append, List.mem_map, List.mem_filter, hm]
  right
  exact ⟨l, ⟨hl, by simpa using Ne.symm hjl⟩, rfl⟩

theorem sent_dealtProc (hS : Setting c σ0 s pids xs sh) (v : A) {j : ℕ} (hj : j ∈ positions4) (l : ℕ) (pay : Pay ℕ A) :
    (dealtProc c s xs sh v j).has (.sent s l pay) = false := by
  have hj' : j - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  simp only [Proc.has, decide_eq_false_iff_not, mem_dealtProc, not_or]
  refine ⟨by simp [dealFacts], by simp [helloGots], by simp, fun h => ?_⟩
  rcases hS.clean _ hj' _ h with ⟨t, e⟩ | ⟨o, e⟩ <;> cases e

end Stages

section Stages2

variable {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

def payD (c : Ctx K A ℕ) (s : Sid ℕ A) (sh : ℕ → Share A) (v : A) (j l : ℕ) : Pay ℕ A :=
  .deal (hdOf c s j v (sh (j - 1))) (Ctx.keyOf (constKeys s v) l) (itemOf c s j v (sh (j - 1)) l)

theorem mem_dealAdds (hS : Setting c σ0 s pids xs sh) (v : A) {l : ℕ} (hl : l ∈ positions4) {y : Fact ℕ A} :
    y ∈ (dealJobs c s pids sh v).reverse.flatMap (·.adds (pids (l - 1))) ↔
      (∃ j ∈ positions4, j ≠ l ∧ (y = .first s j (hdOf c s j v (sh (j - 1))) ∨ y = .got s j (payD c s sh v j l))) ∨
        ∃ l' ∈ positions4, l' ≠ l ∧ y = .sent s l' (payD c s sh v l l') := by
  have hinj : ∀ j ∈ positions4, ∀ k ∈ positions4, pids (j - 1) = pids (k - 1) → j = k := by
    intro j hj k hk e
    simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj hk
    have := hS.inj (j - 1) (by omega) (k - 1) (by omega) e
    omega
  simp only [List.mem_flatMap, List.mem_reverse, dealJobs, List.mem_map]
  constructor
  · rintro ⟨jb, ⟨⟨j, l'⟩, hq, rfl⟩, hy⟩
    obtain ⟨hj, hl', hjl⟩ := mem_pairs4.1 hq
    rcases dadds_cases hy with ⟨e, h | h⟩ | ⟨e, h⟩
    · have := hinj _ hl' _ hl e; subst this; exact .inl ⟨j, hj, hjl, .inl h⟩
    · have := hinj _ hl' _ hl e; subst this; exact .inl ⟨j, hj, hjl, .inr h⟩
    · have := hinj _ hj _ hl e; subst this; exact .inr ⟨l', hl', Ne.symm hjl, h⟩
  · rintro (⟨j, hj, hjl, h⟩ | ⟨l', hl', hll, h⟩)
    · refine ⟨_, ⟨(j, l), mem_pairs4.2 ⟨hj, hl, hjl⟩, rfl⟩, ?_⟩
      rcases h with rfl | rfl <;> simp [DJob.adds, payD, DJob.pay]
    · refine ⟨_, ⟨(l, l'), mem_pairs4.2 ⟨hl, hl', Ne.symm hll⟩, rfl⟩, ?_⟩
      subst h
      have : pids (l' - 1) ≠ pids (l - 1) := fun e => hll (hinj _ hl' _ hl e)
      simp [DJob.adds, payD, DJob.pay, this]

end Stages2

end JoinRun
end Gyre.Async
