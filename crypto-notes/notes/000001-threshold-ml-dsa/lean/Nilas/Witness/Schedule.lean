import Nilas.Proof.Fits
/-! # The rule on further Reveals: a witness and a control

One signer, a budget of 2,852 units, and hash functions that give one challenge, charged more than 450 units at a root. -/
noncomputable section
namespace Nilas.Schedule
open Common ShortLived Classical Finset Function

def P : Params := ⟨1, 2, 2852, 9, 0, .pure 0, .pure 0⟩
/-- The one answer of `H`. Its challenge is charged more than 450 units at the first root (`heavy`). -/
def out : Out := fun k => if k.val < 8 then 0 else Fin.ofNat 256 (k.val - 8)
theorem heavy : 450 * 2 ^ 32 < charge (sampleInBall out) 0 := by decide +kernel
def O : Oracles Unit P.b
  | .h _ => out | .list _ => 0 | .share .. => 0 | .key .. => 0 | .turn _ => 0 | .nonce .. => 0 | .spin .. => 0
def terms : Terms := ⟨0, 0, []⟩
def opened : Opened := ⟨[1], [0], 0, 0, terms, 0, 0⟩
def k : KeyState := ⟨[1], terms, 0, [0], 0, fun _ => 0⟩
/-- A fresh run with two nonces. -/
def r₀ : Run Unit P.b := ⟨0, ⟨1, 1, 0, [()]⟩, 0, 1, 0, 0, 0, some opened, some 0,
  fun n => if n < 2 then some ⟨0, 0, 0, none⟩ else none, 2, 0, 0, fun _ => 0, []⟩
def x₀ : Joined Unit P.b := ⟨r₀, k, 0, fun _ => none, fun _ => none, ∅, fun _ => none, ∅⟩
theorem start : Joined.Start P O x₀ := ⟨r₀, k, 1, 0, rfl, ⟨rfl, rfl, rfl, opened, rfl, rfl, rfl, rfl⟩,
  ⟨fun n hn => if_neg (not_lt.2 hn), rfl, rfl, rfl⟩, rfl, rfl⟩
theorem headroom : k.headroom P = 2852 := by
  simp only [KeyState.headroom, k, P, Finset.sup_const Finset.univ_nonempty]
  norm_num
theorem hash_eq (y : Bytes) : hashOf O y = out := rfl
variable (a : Rho × Mat) (Bd : Bounds)
theorem sends : ∃ e req, k.reveal P O a [(0, 0)] 0 [] [] = .ok (e, req) ∧ e.ds = [0] := ⟨_, _, rfl, rfl⟩
theorem tests (e : Session P.b) (h : e.ds = [0]) :
    ∃ q, Session.answer P O a k e [0] = .ok (q, [0]) ∧ q.c = sampleInBall out := by
  have : firstBad k.S ((k.S.zip [(0 : Seed)]).map fun x => (O (.nonce k.kid x.1 x.2) : Dig × Pad P.b))
      (fun j x => e.ds[j]? = some x.1) = none := by
    simp [firstBad, k, h, O]
  simp only [Session.answer]
  rw [if_neg (by simp [k]), this]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [hash_eq]

/-- After a Reveal was sent, passed and tested. -/
structure Tested (again : Bool) (x : Joined Unit P.b) (q : Asked P.b) (β : Binding P.b) : Prop where
  reached : x.Reached P O a Bd again
  key : x.k = k ∧ x.sent = 1 ∧ x.combined = ∅ ∧ x.answered = ∅ ∧ x.asked 0 = some (q, [0]) ∧ x.nonce 0 = some 0 ∧ x.nonce 1 = none
  run : x.r = { r₀ with nonces := update r₀.nonces 0 (some ⟨0, 0, 0, some β⟩), count := 1 }
  ball : q.c = sampleInBall out ∧ β.ds = [0]
theorem tested (again : Bool) : ∃ x q β, Tested a Bd again x q β := by
  obtain ⟨e, req, he, hd⟩ := sends a
  obtain ⟨q, hq, hc⟩ := tests a e hd
  have s1 := Joined.Step.send (O := O) (a := a) (Bd := Bd) (again := again) (x := x₀) _ _ _ _ e req
    ⟨by show 2402 * 0 + 450 ≤ k.headroom P; rw [headroom]; omega, fun _ _ _ _ h => by cases h⟩ he
  have g := reveal_passes P O a (r := r₀) (n := 0) (ds := e.ds) (ctx := []) 0 e.sum [] (e := ⟨0, 0, 0, none⟩) rfl rfl rfl
    (by rw [hd]; rfl) rfl (by rw [hd]; rfl) (by decide) (by decide)
  have s2 := Joined.Step.reveal (O := O) (a := a) (Bd := Bd) (again := again)
    (x := { x₀ with sent := x₀.sent + 1, job := update x₀.job x₀.sent (some ⟨e, 0, [], []⟩) }) 0 ⟨e, 0, [], []⟩ 0 _
    (by simp [x₀]) rfl g
  rw [if_pos (by rfl)] at s2
  refine ⟨_, q, _, ⟨x₀, start, ((Relation.ReflTransGen.single s1).tail s2).tail
    (.test 0 ⟨e, 0, [], []⟩ [0] (q, [0]) (by simp [x₀]) rfl hq ⟨Nat.zero_le _, fun ζ => ?_⟩)⟩,
    ⟨rfl, rfl, rfl, rfl, (by simp), (by simp), (by simp [x₀])⟩, rfl, hc, hd⟩
  have := (chargeBounds out ζ).2
  show 0 + worst * 0 + charge q.c ζ ≤ 2852 * 2 ^ 32
  rw [hc]
  unfold worst at this
  omega
/-- **Witness:** with the rule, steps reach a session that was tested and revealed and is not answered, so `AnswersAsked` speaks
of it, and they go on to a state in which it is answered and combined. -/
theorem met : (∃ (x : Joined Unit P.b) (q : Asked P.b), x.Reached P O a Bd true ∧ x.asked 0 = some (q, [0]) ∧
    x.nonce 0 = some 0 ∧ 0 ∉ x.answered) ∧ ∃ x : Joined Unit P.b, x.Reached P O a Bd true ∧ 0 ∈ x.answered ∧ 0 ∈ x.combined := by
  obtain ⟨x, q, β, hr, ⟨hk, -, hc, ha, hq, hn, -⟩, -, -⟩ := tested a Bd true
  have h0 : 0 ∉ x.answered := by rw [ha]; exact notMem_empty _
  refine ⟨⟨x, q, hr, hq, hn, h0⟩, ?_⟩
  obtain ⟨z, r', g⟩ := ((Ledgers.answers Unit P O a Bd x hr).2 0 q [0] hq).1 0 hn h0
  have s1 := Joined.Step.answer (Bd := Bd) (again := true) 0 0 q [0] _ hq hn g
  rw [if_pos (by rfl)] at s1
  obtain ⟨x₁, h1, h2⟩ := hr
  have s2 := Joined.Step.combine (O := O) (a := a) (Bd := Bd) (again := true)
    (x := { x with r := r', answered := insert 0 x.answered }) 0 q [0] [z] hq (mem_insert_self _ _) (by rw [hc]; exact notMem_empty _)
  have hb := ((Ledgers.answers Unit P O a Bd x ⟨x₁, h1, h2⟩).2 0 q [0] hq).2 (by rw [hc]; exact notMem_empty _) [z]
  have no : ¬ ∃ why, (x.k.combine P a Bd q [z]).2 = .error (unblamed why) := fun ⟨why, e⟩ => by
    have e' := e
    simp only [KeyState.combine] at e'
    split_ifs at e' with c1 c2
    · exact c1 (by rw [hk]; rfl)
    · split at e' <;> cases e'
    · cases e'; exact hb e
  rw [if_neg no] at s2
  exact ⟨_, ⟨x₁, h1, (h2.tail s1).tail s2⟩, mem_insert_self _ _, mem_insert_self _ _⟩
theorem refuses {r : Run Unit P.b} {β : Binding P.b} (ho : r.opened = some opened) (he : r.nonces 0 = some ⟨0, 0, 0, some β⟩)
    (hβ : β.ds = [0]) (hc : r.count = 2) (ha : r.answered = 0) (hl : r.ledger 0 = 0) :
    ∃ r', Gives O (answer P a 0 [0] r) (.error .budget, r') := by
  have g := answer_gives P O a (ops := [0]) ho he rfl (by omega) rfl (by rw [hβ]; rfl) rfl
  dsimp only at g
  split_ifs at g with h
  swap; · exact ⟨_, g⟩
  exfalso
  have h0 := h 0
  rw [hash_eq, hc, ha, hl] at h0
  have := heavy
  rw [show P.B = 2852 from rfl] at h0
  unfold worst at h0
  omega
/-- **Control:** without the second test before a further Reveal, that Reveal overtakes the Answer, and the honest party
refuses on its budget a session that the coordinator tested. -/
theorem retestNeeded : ∃ (x : Joined Unit P.b) (q : Asked P.b), x.Reached P O a Bd false ∧ x.asked 0 = some (q, [0]) ∧
    x.nonce 0 = some 0 ∧ 0 ∉ x.answered ∧ ∃ r', Gives O (answer P a 0 [0] x.r) (.error .budget, r') := by
  obtain ⟨x, q, β, ⟨x₁, h1, h2⟩, ⟨hk, hs, hc, ha, hq, hn, hn'⟩, hr, hb, hβ⟩ := tested a Bd false
  obtain ⟨r, k', sent, job, asked, combined, nonce, answered⟩ := x
  dsimp only at hk hs hc ha hq hn hn' hr
  subst hk hs hc ha hr
  obtain ⟨e, req, he, hd⟩ := sends a
  have s1 := Joined.Step.send (O := O) (a := a) (Bd := Bd) (again := false)
    (x := ⟨{ r₀ with nonces := update r₀.nonces 0 (some ⟨0, 0, 0, some β⟩), count := 1 }, k, 1, job, asked, ∅, nonce, ∅⟩)
    _ _ _ _ e req ⟨by show 2402 * 1 + 450 ≤ k.headroom P; rw [headroom], fun h => by cases h⟩ he
  have g := reveal_passes P O a (r := { r₀ with nonces := update r₀.nonces 0 (some ⟨0, 0, 0, some β⟩), count := 1 }) (n := 1)
    (ds := e.ds) (ctx := []) 0 e.sum [] (e := ⟨0, 0, 0, none⟩) rfl rfl (by simp [r₀])
    (by rw [hd]; rfl) rfl (by rw [hd]; rfl) (show 1 < 2 by decide) (by decide)
  have s2 := Joined.Step.reveal (O := O) (a := a) (Bd := Bd) (again := false)
    (x := ⟨{ r₀ with nonces := update r₀.nonces 0 (some ⟨0, 0, 0, some β⟩), count := 1 }, k, 1 + 1,
      update job 1 (some ⟨e, 0, [], []⟩), asked, ∅, nonce, ∅⟩) 1 ⟨e, 0, [], []⟩ 1 _ (by simp) hn' g
  rw [if_pos (by rfl)] at s2
  exact ⟨_, q, ⟨x₁, h1, (h2.tail s1).tail s2⟩, hq, (by simpa using hn), notMem_empty _,
    refuses a (β := β) rfl (by simp) hβ rfl rfl rfl⟩
end Nilas.Schedule
