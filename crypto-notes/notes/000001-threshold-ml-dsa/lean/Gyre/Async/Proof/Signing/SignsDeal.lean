import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.DealingActs
import Gyre.Async.Proof.Model.DealingTrue
import Gyre.Async.Proof.Runs.RunDealing
import Gyre.Async.Proof.Runs.RunEcho
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async
namespace JoinRun
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ0 : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}

def Asked (s : Sid ℕ A) : Fact ℕ A → Prop
  | .ok (.task k _ o ..) => k = s.hd.kind ∧ o = s.out
  | _ => True
def New (v : A) : Fact ℕ A → Prop
  | .ok _ => False
  | .dealt s ks H => H.b = 1 ∧ ks = constKeys s v
  | _ => True

theorem new_procF (hS : Setting c σ0 s pids xs sh) (v : A) {l : ℕ} (hl : l ∈ positions4) (st : Stmt ℕ A) :
    ∀ y ∈ (procF c s pids xs sh v l st).mem, y ∈ (xs (l - 1)).mem ∨ New v y := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · simp only [stateFacts, List.mem_cons, toAll, List.mem_map] at h
    rcases h with rfl | ⟨l', -, rfl⟩
    · exact .inr trivial
    · split <;> exact .inr trivial
  rcases mem_procE.1 h with h | h | h
  · obtain ⟨r', -, -, rfl | ⟨_, rfl⟩⟩ := mem_goodsUpTo h <;> exact .inr trivial
  · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, rfl | rfl⟩ | ⟨_, -, -, rfl⟩ <;> exact .inr trivial
  · rcases mem_dealtProc.1 h with h | h | h | h
    · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with (rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩
      exacts [.inr ⟨rfl, rfl⟩, .inr trivial, .inr trivial, .inr trivial, .inr trivial]
    · simp only [helloGots, List.mem_map, List.mem_reverse] at h
      obtain ⟨_, _, rfl⟩ := h
      exact .inr trivial
    · subst h; exact .inr trivial
    · exact .inl h

theorem honestWith (hr0 : c.committeeOk s.committee = true) (hS : Setting c σ0 s pids xs sh) (v : A) {i : ℕ} (hi : i ∈ positions4) :
    Dealing.HonestWith c s i (hdOf c s i v (sh (i - 1))) (constKeys s v) (sh (i - 1)) := by
  obtain ⟨hn, hf, hm⟩ := hS.four
  have hsh := hS.share _ (position_facts i hi).1
  rw [(position_facts i hi).2] at hsh
  refine ⟨rfl, hr0, by simp [Sid.t, Sid.m, hm, hS.committee], by rw [hm]; exact hi, ⟨by simp [constKeys], fun g hg => ?_⟩,
    four_nOk hS.four hi, Dealing.shareFor_ok hsh⟩
  rw [List.eq_of_mem_replicate hg]
  simp

variable (hG : c.Good) (hr0 : c.committeeOk s.committee = true)
include hG hr0

theorem ptsOn_procE3' (hS : Setting c σ0 s pids xs sh) (v : A) {l i : ℕ} (hl : l ∈ positions4) (hi : i ∈ positions4) :
    (procE c s pids xs sh v 3 l).ptsOn s i (hdOf c s i v (sh (i - 1))) =
      some ((c.layout s []).map fun w => c.dealPt s i [] (nOf i) (constKeys s v) (sh (i - 1)) w l) := by
  have hl' : l - 1 < 4 := by simp only [positions4, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  have hgo : ∀ r, 1 ≤ r ∧ r ≤ 3 → goodOf c s sh v r l =
      [.good s (dealerOf r l) (hdOf c s (dealerOf r l) v (sh (dealerOf r l - 1))) (Ctx.keyOf (constKeys s v) l)
          (itemOf c s (dealerOf r l) v (sh (dealerOf r l - 1)) l),
        .pts s (dealerOf r l) (hdOf c s (dealerOf r l) v (sh (dealerOf r l - 1))) ((c.layout s []).map fun w =>
          c.dealPt s (dealerOf r l) [] (nOf (dealerOf r l)) (constKeys s v) (sh (dealerOf r l - 1)) w l)] := by
    intro r hr
    simp only [goodOf, Ctx.goodFacts, hdOf_prev]
    rw [List.map_congr_left fun w (hw : w ∈ c.layout s []) => show c.ptFrom s (dealerOf r l) (hdOf c s (dealerOf r l) v (sh (dealerOf r l - 1))) l (Ctx.keyOf (constKeys s v) l)
        (itemOf c s (dealerOf r l) v (sh (dealerOf r l - 1)) l) w = c.dealPt s (dealerOf r l) [] (nOf (dealerOf r l))
          (constKeys s v) (sh (dealerOf r l - 1)) w l from (honestWith hr0 hS v (dealerOf_mem hr hl).1).ptFrom hw]
  have hmem : Fact.pts s i (hdOf c s i v (sh (i - 1)))
      ((c.layout s []).map fun w => c.dealPt s i [] (nOf i) (constKeys s v) (sh (i - 1)) w l) ∈
      (procE c s pids xs sh v 3 l).mem := by
    by_cases hil : i = l
    · subst hil
      exact mem_procE.2 (.inr (.inr (mem_dealtProc.2 (.inl (by simp [dealFacts, hdOf])))))
    · obtain ⟨r, hr1, hr3, hri⟩ := exists_round hl hi hil
      refine mem_procE.2 (.inl (mem_goodsUpTo_iff.2 ⟨r, hr1, hr3, ?_⟩))
      rw [hgo r ⟨hr1, hr3⟩, hri]
      simp
  unfold Proc.ptsOn
  refine findSome_only hmem (by simp) fun z hz b' hb' => ?_
  cases z with
  | pts s' i' H' ys =>
    simp only at hb'
    split_ifs at hb' with e
    obtain ⟨rfl, rfl, rfl⟩ := e
    cases hb'
    rcases mem_procE.1 hz with h | h | h
    · obtain ⟨r, hr1, hr3, h⟩ := mem_goodsUpTo_iff.1 h
      rw [hgo r ⟨hr1, hr3⟩] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Fact.pts.injEq] at h
      obtain ⟨-, e1, -, e2⟩ := h
      rw [e2, ← e1]
    · rcases (mem_dealAdds hS v hl).1 h with ⟨j, -, -, e | e⟩ | ⟨_, -, -, e⟩ <;> cases e
    · rcases mem_dealtProc.1 h with h | h | h | h
      · simp only [dealFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, reduceCtorEq,
          false_or, and_false, exists_false, Fact.pts.injEq] at h
        obtain ⟨-, e1, -, e2⟩ := h
        rw [e2, ← e1]
      · simp only [helloGots, List.mem_map, List.mem_reverse] at h
        obtain ⟨_, _, e⟩ := h
        cases e
      · cases h
      · rcases hS.clean _ hl' _ h with ⟨t, e⟩ | ⟨o, e⟩ <;> cases e
  | _ => simp at hb'

theorem notLucky_stmts' (hS : Setting c σ0 s pids xs sh) (v : A) {st : ℕ → Stmt ℕ A}
    (hg : ∀ l ∈ positions4, StmtGood c s sh v l (st l)) :
    ∀ d ∈ Ctx.counted Faults.none s 1 (dealStmts st), ¬ c.Lucky s d.1 d.2 := fun d hd => by
  rw [counted_stmts hS v hg] at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
  exact (honestWith hr0 hS v hi).notLucky hG

theorem dealtAt_end' (hS : Setting c σ0 s pids xs sh) (v : A) {st : ℕ → Stmt ℕ A}
    (hg : ∀ l ∈ positions4, StmtGood c s sh v l (st l)) {j : ℕ} (hj : j ∈ positions4) {G : List (Fact ℕ A)}
    (cG : ∀ z ∈ G, (∃ i, z = .got s i (.echo (.deal s 1 (dealStmts st)))) ∨ ∃ l, z = .sent s l (.echo (.deal s 1 (dealStmts st))))
    {z : Proc ℕ A} (hz : z = addMem (.held (.deal s 1 (dealStmts st)) :: (G ++ echoFacts s j (.deal s 1 (dealStmts st))))
      (procG c s pids xs sh v st j)) (hup : z.up = true) :
    DealtAt c s (dealStmts st) j z ∧ c.live z s = some (j, sh (j - 1)) ∧
      (∀ i H, z.goodOn s i H = (procE c s pids xs sh v 3 j).goodOn s i H) ∧
      z.dealtAt s 1 = (procE c s pids xs sh v 3 j).dealtAt s 1 := by
  have hm := hS.four.2.2
  have hkind : ∀ w ∈ Fact.held (.deal s 1 (dealStmts st)) :: (G ++ echoFacts s j (.deal s 1 (dealStmts st))),
      Late w ∧ DealFact w := fun w hw => by
    simp only [List.mem_cons, List.mem_append, echoFacts, toAll, List.mem_map] at hw
    rcases hw with rfl | hw | rfl | ⟨l', -, rfl⟩
    · exact ⟨trivial, trivial⟩
    · rcases cG w hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · split <;> exact ⟨trivial, trivial⟩
  have a := late_addMem (s := s) (fun w hw => (hkind w hw).1) (procG c s pids xs sh v st j)
  have b := late_addMem (s := s) (late_stateFacts (s := s) j (st j)) (procE c s pids xs sh v 3 j)
  have hlive : c.live z s = some (j, sh (j - 1)) := by
    rw [hz, live_addMem (fun w hw s' i sh' e => by have := (hkind w hw).1; subst e; exact this)]
    exact live_procG hS v st hj
  have hlg : z.lg s = [.opn s, .deal s 1 (dealStmts st)] := by rw [hz]; exact lg_procG hS v st hj
  refine ⟨⟨hup, by rw [hz]; exact party_procG hS v st hj, by rw [hz]; exact life_procG hS v st hj, ⟨_, hlive⟩,
    by simp [hz, addMem, Proc.heldDec, Entry.dec], by simp [hz, addMem], by simp [hlg, Log.decision, Entry.dec],
    by simp [hlg, Log.decision, Entry.dec], fun l hl hlj h => ?_, fun d hd => ?_, fun w hw => ?_⟩, hlive,
    fun i H => by rw [hz]; exact (a.2.1 i H).trans (b.2.1 i H), by rw [hz]; exact (a.2.2.1 1).trans (b.2.2.1 1)⟩
  · rw [hz, frames_addMem] at h
    rw [hm] at hl
    exact frames_procG hS v st hj hl hlj (List.append_eq_nil_iff.1 h).2
  · rw [counted_stmts hS v hg] at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    rw [hz, (a.1 _ _).trans (b.1 _ _), ptsOn_procE3' hG hr0 hS v hj hi, hdOf_prev]
    exact congrArg some (List.map_congr_left fun w hw =>
      ((honestWith hr0 hS v hi).truePt hG hw j).symm)
  · rw [hz] at hw
    rcases List.mem_append.1 hw with h | h
    · exact (hkind w h).2
    · exact (preFact_procF hS v hj (st j) w h).deal

end JoinRun
end Gyre.Async
