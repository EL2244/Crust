import Gyre.Async.Proof.Runs.RunDecide

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

def PrePay : Pay ℕ A → Prop
  | .hello | .deal .. | .stmt _ => True
  | _ => False

def PreFact : Fact ℕ A → Prop
  | .ok _ | .holds _ | .joined .. | .dealt .. | .first .. | .good .. | .pts .. | .said _ => True
  | .made _ _ pay | .sent _ _ pay | .got _ _ pay => PrePay pay
  | _ => False

theorem PrePay.deal {pay : Pay ℕ A} (h : PrePay pay) : PayOfDeal pay := by
  cases pay <;> trivial

theorem PreFact.deal {y : Fact ℕ A} (h : PreFact y) : DealFact y := by
  cases y <;> first | trivial | exact PrePay.deal h

theorem preFact_procF (hS : Setting c σ0 s pids xs sh) (v : A) {l : ℕ} (hl : l ∈ positions4) (st : Stmt ℕ A) :
    ∀ y ∈ (procF c s pids xs sh v l st).mem, PreFact y := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · simp only [stateFacts, List.mem_cons, toAll, List.mem_map] at h
    rcases h with rfl | ⟨l', -, rfl⟩
    · trivial
    · split <;> trivial
  rcases mem_procE.1 h with h | h | h
  · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> trivial
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, rfl | rfl⟩ | ⟨_, -, -, rfl⟩ <;> trivial
  · rcases mem_dealtProc.1 h with h | h | h | h
    · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> trivial
    · simp only [helloGots, List.mem_map, List.mem_reverse] at h
      obtain ⟨_, _, rfl⟩ := h
      trivial
    · subst h; trivial
    · rcases hS.clean _ hl' _ h with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> trivial

def Late : Fact ℕ A → Prop
  | .held _ | .got .. | .sent .. | .made .. | .echoed _ | .said _ => True
  | _ => False

theorem late_addMem {ys : List (Fact ℕ A)} (h : ∀ y ∈ ys, Late y) (x : Proc ℕ A) :
    (∀ i H, (addMem ys x).ptsOn s i H = x.ptsOn s i H) ∧ (∀ i H, (addMem ys x).goodOn s i H = x.goodOn s i H) ∧
      (∀ b, (addMem ys x).dealtAt s b = x.dealtAt s b) ∧ (addMem ys x).joinedAt s = x.joinedAt s := by
  refine ⟨fun i H => ?_, fun i H => ?_, fun b => ?_, ?_⟩
  · simp only [Proc.ptsOn, addMem, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hy => by have := h y hy; cases y <;> first | rfl | exact this.elim),
      Option.none_or]
  · simp only [Proc.goodOn, addMem, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hy => by have := h y hy; cases y <;> first | rfl | exact this.elim),
      Option.none_or]
  · simp only [Proc.dealtAt, addMem, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hy => by have := h y hy; cases y <;> first | rfl | exact this.elim),
      Option.none_or]
  · simp only [Proc.joinedAt, addMem, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hy => by have := h y hy; cases y <;> first | rfl | exact this.elim),
      Option.none_or]

theorem mem_goodsUpTo_iff {v : A} : ∀ {r l : ℕ} {y : Fact ℕ A},
    y ∈ goodsUpTo c s sh v r l ↔ ∃ r', 1 ≤ r' ∧ r' ≤ r ∧ y ∈ goodOf c s sh v r' l
  | 0, _, _ => by
    simp only [goodsUpTo, List.not_mem_nil, false_iff, not_exists, not_and]
    intro r' h1 h2
    omega
  | r + 1, l, y => by
    simp only [goodsUpTo, List.mem_append, mem_goodsUpTo_iff (r := r)]
    constructor
    · rintro (h | ⟨r', h1, h2, h⟩)
      · exact ⟨r + 1, by omega, le_rfl, h⟩
      · exact ⟨r', h1, by omega, h⟩
    · rintro ⟨r', h1, h2, h⟩
      by_cases e : r' = r + 1
      · exact .inl (e ▸ h)
      · exact .inr ⟨r', h1, by omega, h⟩

structure After (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (k : ℕ) (x0 : Proc ℕ A) (sh : Share A) (x : Proc ℕ A) :
    Prop where
  dealt : DealtAt c s D (k + 1) x
  party : x.party = k
  life : x.life = x0.life
  live : c.live x s = some (k + 1, sh)
  log : x.lg s = [.opn s, .deal s 1 D]
  logs : ∀ w, w ≠ s.hd.sequencer → x.logs w = x0.logs w
  keeps : ∀ y ∈ x0.mem, y ∈ x.mem

theorem position_facts : ∀ j ∈ positions4, j - 1 < 4 ∧ j - 1 + 1 = j := fun j hj => by
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj; omega

theorem pids_inj (hS : Setting c σ0 s pids xs sh) : ∀ j ∈ positions4, ∀ k ∈ positions4, pids (j - 1) = pids (k - 1) → j = k :=
  fun j hj k hk e => by
    have := hS.inj (j - 1) (position_facts j hj).1 (k - 1) (position_facts k hk).1 e
    have := (position_facts j hj).2
    have := (position_facts k hk).2
    omega

theorem late_stateFacts (j : ℕ) (st : Stmt ℕ A) : ∀ z ∈ stateFacts s j st, Late z := fun z hz => by
  simp only [stateFacts, List.mem_cons, toAll, List.mem_map] at hz
  rcases hz with rfl | ⟨l', -, rfl⟩
  · trivial
  · split <;> trivial

def procG (c : Ctx K A ℕ) (s : Sid ℕ A) (pids : ℕ → ℕ) (xs : ℕ → Proc ℕ A) (sh : ℕ → Share A) (v : A)
    (st : ℕ → Stmt ℕ A) (j : ℕ) : Proc ℕ A :=
  readProc (procF c s pids xs sh v j (st j)) s.hd.sequencer (.deal s 1 (dealStmts st))

theorem procG_fields (v : A) (st : ℕ → Stmt ℕ A) (j : ℕ) :
    (procG c s pids xs sh v st j).party = (xs (j - 1)).party ∧ (procG c s pids xs sh v st j).life = (xs (j - 1)).life ∧
      (∀ w, w ≠ s.hd.sequencer → (procG c s pids xs sh v st j).logs w = (xs (j - 1)).logs w) ∧
      ∀ y ∈ (xs (j - 1)).mem, y ∈ (procG c s pids xs sh v st j).mem := by
  refine ⟨rfl, rfl, fun w hw => ?_, fun y hy => List.mem_append_right _
    (mem_procE.2 (.inr (.inr (mem_dealtProc.2 (.inr (.inr (.inr hy)))))))⟩
  show logWith (procF c s pids xs sh v j (st j)) s.hd.sequencer _ w = _
  rw [logWith, if_neg hw]
  show logWith (xs (j - 1)) s.hd.sequencer _ w = _
  rw [logWith, if_neg hw]

section Read

variable (hS : Setting c σ0 s pids xs sh) (v : A) (st : ℕ → Stmt ℕ A) {j : ℕ} (hj : j ∈ positions4)
include hS hj

theorem lg_procG : (procG c s pids xs sh v st j).lg s = [.opn s, .deal s 1 (dealStmts st)] := by
  have h : (procF c s pids xs sh v j (st j)).logs s.hd.sequencer = [.opn s] := lg_procE hS v (r := 3) hj
  simp [procG, Proc.lg, readProc, logWith, h]

theorem live_procG : c.live (procG c s pids xs sh v st j) s = some (j, sh (j - 1)) := by
  have h := live_procE hS v (r := 3) hj
  have hc : c.current (procE c s pids xs sh v 3 j) s = true := by
    simp [Ctx.current, lg_procE hS v hj, Log.isOpen, Log.certified]
  rw [Ctx.live, if_pos hc] at h
  have hc' : c.current (procG c s pids xs sh v st j) s = true := by
    simp [Ctx.current, lg_procG hS v st hj, Log.isOpen, Log.certified]
  rw [Ctx.live, if_pos hc']
  exact ((late_addMem (s := s) (late_stateFacts j (st j)) _).2.2.2).trans h

theorem party_procG : s.party j = some (procG c s pids xs sh v st j).party := by
  have h : (procG c s pids xs sh v st j).party = j - 1 := hS.party _ (position_facts j hj).1
  rw [h, Sid.party, hS.committee]
  simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> rfl

theorem life_procG : s.life j = some (procG c s pids xs sh v st j).life := by
  have h := hS.life _ (position_facts j hj).1
  rwa [(position_facts j hj).2] at h

theorem frames_procG {l : ℕ} (hl : l ∈ positions4) (hlj : l ≠ j) : (procG c s pids xs sh v st j).frames s l ≠ [] := by
  intro h
  have h0 := frames_dealtProc hS v hj hl hlj
  have : (procG c s pids xs sh v st j).frames s l = (addMem (stateFacts s j (st j)) (addMem (goodsUpTo c s sh v 3 j)
    (addMem ((dealJobs c s pids sh v).reverse.flatMap (·.adds (pids (j - 1)))) (dealtProc c s xs sh v j)))).frames s l :=
    rfl
  rw [this, frames_addMem, frames_addMem, frames_addMem, h0] at h
  simp at h

end Read

end JoinRun
end Gyre.Async
