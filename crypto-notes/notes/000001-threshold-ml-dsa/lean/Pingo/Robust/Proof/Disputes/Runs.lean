import Pingo.Robust.Proof.Disputes.Game
/-! Tools for the witnesses on pair disputes: a dispute on stores that differ in one leaf, and runs of the game on a toy scheme. -/
noncomputable section
namespace Pingo.Robust.Proof.Disputes
open Pair Pair.World Finset Function Classical Common
open Adaptive.Records (Scheme above)
open RobustTools.Proof.Signed (host)
variable {N : ℕ} {S : Setting N} {q : S.Question}

/-! ## Halving finds the one leaf on which two stores differ -/
section Reach
variable {L : Bool → ℕ → S.Leaf} {k : ℕ} (hk : k < S.count q)
  (only : ∀ j, j ≠ k → S.term q j (L false (S.place q j)) = S.term q j (L true (S.place q j)))
  (ne : S.term q k (L false (S.place q k)) ≠ S.term q k (L true (S.place q k)))
include hk only ne

theorem sum_ne {a len : ℕ} : S.sum q (L false) a len ≠ S.sum q (L true) a len ↔ a ≤ k ∧ k < a + len := by
  refine ⟨fun h => by_contra fun no => h (sum_congr rfl fun j hj => only j ?_), fun h e => ne ?_⟩
  · rintro rfl
    exact no ⟨(mem_Ico.1 hj).1, (mem_Ico.1 hj).2.trans_le (min_le_left ..)⟩
  · have m : k ∈ Ico a (min (a + len) (S.count q)) := mem_Ico.2 ⟨h.1, lt_min h.2 hk⟩
    rw [Setting.sum, Setting.sum, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m, sum_congr rfl fun j hj => only j (ne_of_mem_erase hj)] at e
    exact add_right_cancel e

theorem halve_reaches {E : Bool → S.Replies q} (sums : ∀ e r a, (E e).sums r a = some (S.parts q (L e) r a)) (r a : ℕ) (h : a ≤ k)
    (h' : k < a + width (S.count q) ^ r) : S.halve E r a (fun e => S.sum q (L e) a (width (S.count q) ^ r)) =
      S.halve E 0 k fun e => S.term q k (L e (S.place q k)) := by
  induction r generalizing a with
  | zero =>
    obtain rfl : a = k := by simp at h'; omega
    simp only [pow_zero, sum_one _ hk]
  | succ r ih =>
    have eq (e) : said E r a e = S.parts q (L e) r a := by simp only [said, sums, Option.getD_some]
    rcases halve_succ E r a fun e => S.sum q (L e) a (width (S.count q) ^ (r + 1)) with ⟨i, -, d, e⟩ | ⟨no, -⟩
    · simp only [eq] at d e
      have := (sum_ne hk only ne).1 d
      exact e.trans (ih _ this.1 this.2)
    · have good (e) : ¬ Bad E r a (fun e => S.sum q (L e) a (width (S.count q) ^ (r + 1))) e := by
        simpa only [Bad, eq] using parts_good (q := q) (L e) r a
      refine absurd ⟨fun e => ⟨by simp [sums], good e⟩, by_contra fun same => (sum_ne hk only ne).2 ⟨h, h'⟩ ?_⟩ no
      exact (not_not.1 (not_or.1 (good false)).1).symm.trans
        ((sum_congr rfl fun i _ => not_not.1 fun k => same ⟨i, k⟩).trans (not_not.1 (not_or.1 (good true)).1))

/-- Ends that take values and sums from the stores `L` and open leaves from the stores `O`. -/
def replies (q : S.Question) (L O : Bool → ℕ → S.Leaf) (e : Bool) : S.Replies q := { S.honest q (L e) with opens := (S.honest q (O e)).opens }

/-- All rounds pass, and the dispute is decided at the leaf on which the stores differ. -/
theorem referee_reaches (O : Bool → ℕ → S.Leaf) (value : S.value q = S.base q + S.sum q (L false) 0 (S.count q)) :
    S.referee (replies q L O) = S.halve (replies q L O) 0 k fun e => S.term q k (L e (S.place q k)) := by
  have d : S.base q + S.sum q (L true) 0 (S.count q) ≠ S.value q := by
    rw [value]; exact fun e => (sum_ne hk only ne).2 ⟨Nat.zero_le _, by simpa⟩ (add_left_cancel e).symm
  rw [← halve_reaches hk only ne (fun _ _ _ => rfl) (Pair.rounds (S.count q)) 0 (Nat.zero_le _) (by simpa using hk.trans_le (width_spec _).2),
    Setting.referee, if_neg (by simp [replies, Setting.honest]), if_neg (by simp [replies, Setting.honest])]
  refine (if_neg d).trans (congrArg _ (funext fun e => ?_))
  rw [sum_all]
  cases e <;> simp [value]
end Reach

/-! ## Runs on a toy scheme -/
/-- A scheme with one key, in which the signature of a text is the text. -/
abbrev plain : Scheme :=
  { PK := Unit, SK := Unit, Sig := Option Bytes, keygen := .pure ((), ()), sign := fun _ m => .pure (some (some m)), checks := fun _ m s => s = some m }
abbrev Nothing : Empty → Type := fun _ => Unit
variable {α β : Type}
/-- The program leads from the book `b` to a result and a book, with no draw, and it tests no forgery. -/
inductive Clean : Code plain N Nothing α → plain.Book N → α → plain.Book N → Prop
  | ret {a b} : Clean (.ret a) b a b
  | keys {k b a b'} : Clean (k fun _ => ()) b a b' → Clean (.ask (.inr .keys) k) b a b'
  | sign {j m k b a b'} : Clean (k (some (some m))) { b with signed := (j, m) :: b.signed } a b' → Clean (.ask (.inr (.sign j m)) k) b a b'
  | reveal {j k b a b'} : Clean (k ()) { b with shown := insert j b.shown } a b' → Clean (.ask (.inr (.show j)) k) b a b'
  | pass {j m k b a b'} : j ∈ b.shown ∨ (j, m) ∈ b.signed → Clean (k True) b a b' → Clean (.ask (.inr (.check j m (some m))) k) b a b'
  | fail {j m k b a b'} : Clean (k False) b a b' → Clean (.ask (.inr (.check j m none)) k) b a b'

variable {p : Code plain N Nothing α} {b b' b'' : plain.Book N} {a : α}
theorem Clean.bind {k : α → Code plain N Nothing β} {c} (h : Clean p b a b') (h' : Clean (k a) b' c b'') : Clean (p >>= k) b c b'' := by
  induction h with
  | ret => exact h'
  | keys _ ih => exact .keys (ih h')
  | sign _ ih => exact .sign (ih h')
  | reveal _ ih => exact .reveal (ih h')
  | pass m _ ih => exact .pass m (ih h')
  | fail _ ih => exact .fail (ih h')
theorem Clean.map (h : Clean p b a b') (f : α → β) : Clean (f <$> p) b (f a) b' := h.bind .ret

theorem not_forged {j m} (h : j ∈ b.shown ∨ (j, m) ∈ b.signed) (σ) : ¬ b.Forged j m σ := fun k => h.elim k.2.1 k.2.2
theorem Clean.law (h : Clean p b a b') (logs : Prop) (E : Env Empty Nothing) (e : E.σ) : lawWith (host plain N logs E) p (b, e) = .pure (a, b', e) := by
  induction h with
  | ret => rfl
  | keys _ ih => simpa [lawWith, host, Scheme.beside, Scheme.serve, Scheme.serveBy, PMF.pure_map] using ih
  | sign _ ih => simpa [lawWith, host, Scheme.beside, Scheme.serve, Scheme.serveBy, lawWith_map, lawWith_sample, PMF.pure_map] using ih
  | reveal _ ih => simpa [lawWith, host, Scheme.beside, Scheme.serve, Scheme.serveBy, PMF.pure_map] using ih
  | pass m _ ih => simpa [lawWith, host, Scheme.beside, Scheme.serve, Scheme.serveBy, PMF.pure_map, not_forged m] using ih
  | fail _ ih => simpa [lawWith, host, Scheme.beside, Scheme.serve, Scheme.serveBy, PMF.pure_map] using ih

theorem Clean.planted (h : Clean p b a b') (E : Env Empty Nothing) (e : E.σ) (j : Fin N) (log) :
    ∃ log', lawWith (above (Γ := plain) E j ()) p ((b, none), log, e) = .pure (a, (b', none), log', e) := by
  induction h generalizing log with
  | ret => exact ⟨_, rfl⟩
  | keys _ ih =>
    obtain ⟨l, ih⟩ := ih log
    exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, lawWith_map, PMF.pure_map] using ih⟩
  | @sign i m _ _ _ _ _ ih =>
    by_cases c : i = j
    · obtain ⟨l, ih⟩ := ih ((m, some (some m)) :: log)
      exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, lawWith_map, lawWith_call, lawWith_sample,
        PMF.pure_map, SigScheme.oracle, c] using ih⟩
    · obtain ⟨l, ih⟩ := ih log
      exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, lawWith_map, lawWith_sample, PMF.pure_map, c] using ih⟩
  | reveal _ ih =>
    obtain ⟨l, ih⟩ := ih log
    exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, lawWith_map, PMF.pure_map] using ih⟩
  | @pass i x _ b _ _ m _ ih =>
    obtain ⟨l, ih⟩ := ih log
    have : ¬ (i = j ∧ b.Forged j x (some x)) := fun k => not_forged m _ (k.1 ▸ k.2)
    exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, lawWith_map, PMF.pure_map, this, not_forged m] using ih⟩
  | fail _ ih =>
    obtain ⟨l, ih⟩ := ih log
    exact ⟨l, by simpa [lawWith, under, Scheme.planted, Scheme.serveBy, Scheme.Book.spot, Scheme.Book.Forged, lawWith_map, PMF.pure_map] using ih⟩

/-- The first book. -/
abbrev book (N : ℕ) : plain.Book N := ⟨fun _ => ((), ()), [], ∅⟩
theorem start : plain.start N = .pure (book N) := ext_mean fun φ => by
  rw [Scheme.start, PMF.monad_map_eq_map, mean_map, mean_pure]
  exact (mean_congr (g := fun _ => φ (book N)) _ fun _ _ => rfl).trans (mean_const ..)
theorem Clean.result (h : Clean p (book N) a b') (logs : Prop) : (plain.beside N logs .closed).law p = .pure a := ext_mean fun φ => by
  rw [Env.mean_law, mean_pure]
  refine (mean_congr _ fun u hu => ?_).trans (mean_const ..)
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (start ▸ hb)
  exact (congrArg (mean · _) (h.law logs _ e)).trans (mean_pure ..)
theorem Clean.pr (h : Clean p (book N) a b') (logs : Prop) (φ : α → Prop) :
    (plain.beside N logs .closed).Pr (φ <$> p) = if φ a then 1 else 0 := by
  rw [Env.Pr, (h.map φ).result]
  by_cases k : φ a <;> simp [k]
/-- The forgers that run such a program find no forgery. -/
theorem Clean.euf (h : Clean p (book N) a b') (j : Fin N) : (plain.scheme Nothing).euf .closed (Scheme.forger ((fun _ => True) <$> p) j) = 0 := by
  rw [SigScheme.euf, Env.pr_eq_mean]
  simp only [start, Scheme.scheme, Scheme.forger, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_serve, mean_lawWith_pure, mean_pure]
  refine (congrArg _ ((mean_congr _ fun e _ => ?_).trans (mean_const ..))).trans ENNReal.toReal_zero
  obtain ⟨l, k⟩ := (h.map fun _ => True).planted .closed e j []
  exact (congrArg (mean · _) k).trans ((mean_pure ..).trans (ind_neg (by simp)))

/-! ## The acts of the game -/
variable {W : World S} {s : W.State} {e : Bool}
abbrev Adversary (W : World S) := Prog (Empty ⊕ W.Act plain) (Two Nothing fun _ => Answer S plain)
abbrev Parties (W : World S) := (x : Empty ⊕ W.Act plain) → W.State → Code plain N Nothing (Two Nothing (fun _ => Answer S plain) x × W.State)
/-- One act. -/
def act (x : W.Act plain) : Adversary W (Answer S plain) := call (R := Two Nothing fun _ => Answer S plain) (.inr x)
/-- The signature in an answer. -/
def signature : Answer S plain → Option Bytes | .signed (some σ) | .opened _ (some σ) => σ | _ => none
/-- The opening in an answer. -/
def opened [Inhabited S.Leaf] : Answer S plain → S.Leaf × List S.Dg | .opened o _ => o | _ => default

variable (W) in
/-- The parties, with a gate that reads the test of the far end's claim through `test`. -/
def gated (test : Prop → Prop) : Parties W
  | .inr (.step (.gate q e σ)), s => s.record.elim (pure (.refused, s)) fun r => do
    if r.Stands q e ∧ (e → (q, e) ∈ s.claimed) ∧ test (← service (.check (S.party q !e) (W.claim q !e) σ)) then
      if e then pure (.value (S.base q + S.sum q (r.own q e) 0 (S.count q)), { s with passed := (q, e) :: s.passed })
      else (fun σ => (.signed σ, { s with claimed := (q, e) :: s.claimed, passed := (q, e) :: s.passed })) <$>
        service (.sign (S.party q e) (W.claim q e))
    else pure (.refused, s)
  | x, s => W.parties x s
theorem gated_id : gated W id = W.parties := by
  funext x s
  rcases x with y | _ | _ | _ | (_ | _ | _ | _) | _ <;> rfl
variable (W) in
/-- The game with the parties `h`. -/
def playBy (h : Parties W) (B : Adversary W (Cert S plain)) : Code plain N Nothing (Cert S plain × W.State × Prop) := do
  let (c, s) ← B.serve h ⟨none, [], []⟩
  pure (c, s, ← service (.check (S.party c.q c.e) (W.last c.q c.e c.k c.t) c.σ))
theorem playBy_id (B : Adversary W (Cert S plain)) : playBy W (gated W id) B = W.play B := by rw [gated_id]; rfl

theorem Clean.act {h : Parties W} {x y s'} {k : Answer S plain → Adversary W α} {r} (one : Clean (h (.inr x) s) b (y, s') b')
    (rest : Clean ((k y).serve h s') b' r b'') : Clean ((act x >>= k).serve h s) b r b'' := one.bind rest
/-- The book after a signature. -/
abbrev signed (b : plain.Book N) (j : Fin N) (m : Bytes) : plain.Book N := { b with signed := (j, m) :: b.signed }
variable {test : Prop → Prop} {r : W.Record} {cl pa : List (S.Question × Bool)}
theorem keys : Clean (gated W test (.inr .keys) s) b (.keys fun _ => (), s) b := .keys .ret
theorem secret {i} (h : i ∈ W.corrupt) : Clean (gated W test (.inr (.secret i)) s) b (.secret (), s) { b with shown := insert i b.shown } := by
  simp only [gated, parties, if_pos h]
  exact .reveal .ret
theorem record : Clean (gated W test (.inr (.record r)) ⟨none, cl, pa⟩) b (.refused, ⟨some r, cl, pa⟩) b := .ret
theorem complain (h : r.Stands q true) : Clean (gated W test (.inr (.step (.complain q))) ⟨some r, cl, pa⟩) b
    (.signed (some (some (W.claim q true))), ⟨some r, (q, true) :: cl, pa⟩) (signed b (S.party q true) (W.claim q true)) := by
  simp only [gated, parties, Option.elim_some, ends, if_pos h]
  exact .sign .ret
theorem gate_owner {σ ok} (h : r.Stands q false) (c : Clean (service (.check (S.party q true) (W.claim q true) σ)) b ok b) (t : test ok) :
    Clean (gated W test (.inr (.step (.gate q false σ))) ⟨some r, cl, pa⟩) b
      (.signed (some (some (W.claim q false))), ⟨some r, (q, false) :: cl, (q, false) :: pa⟩) (signed b (S.party q false) (W.claim q false)) := by
  refine c.bind ?_
  rw [if_pos ⟨h, nofun, t⟩]
  exact .sign .ret
theorem gate_other {σ ok} (h : r.Stands q true) (m : (q, true) ∈ cl)
    (c : Clean (service (.check (S.party q false) (W.claim q false) σ)) b ok b) (t : test ok) :
    Clean (gated W test (.inr (.step (.gate q true σ))) ⟨some r, cl, pa⟩) b
      (.value (S.base q + S.sum q (r.own q true) 0 (S.count q)), ⟨some r, cl, (q, true) :: pa⟩) b := by
  refine c.bind ?_
  rw [if_pos ⟨h, fun _ => m, t⟩]
  exact .ret
theorem sums {n a} (m : (q, e) ∈ pa) : Clean (gated W test (.inr (.step (.sums q e n a))) ⟨some r, cl, pa⟩) b
    (.sums (List.ofFn (S.parts q (r.own q e) n a)), ⟨some r, cl, pa⟩) b := by
  simp only [gated, parties, Option.elim_some, ends, if_pos m]
  exact .ret
/-- The last claim of an honest end. -/
abbrev truth (r : W.Record) (q : S.Question) (e : Bool) (k : ℕ) : Bytes := W.last q e k (S.term q k (r.own q e (S.place q k)))
theorem opens {k} (m : (q, e) ∈ pa) (hk : k < S.count q) : Clean (gated W test (.inr (.step (.opens q e k))) ⟨some r, cl, pa⟩) b
    (.opened (r.setting.opening q (r.own q e) k) (some (some (truth r q e k))), ⟨some r, cl, pa⟩) (signed b (S.party q e) (truth r q e k)) := by
  simp only [gated, parties, Option.elim_some, ends]
  rw [if_pos ⟨m, hk⟩]
  exact .sign .ret
theorem passes {j m} (h : j ∈ b.shown ∨ (j, m) ∈ b.signed) : Clean (service (.check j m (some m)) : Code plain N Nothing _) b True b := .pass h .ret
theorem Clean.play {h : Parties W} {B : Adversary W (Cert S plain)} {c : Cert S plain} (run : Clean (B.serve h ⟨none, [], []⟩) (book N) (c, s) b)
    (σ : c.σ = some (W.last c.q c.e c.k c.t)) (m : S.party c.q c.e ∈ b.shown ∨ (S.party c.q c.e, W.last c.q c.e c.k c.t) ∈ b.signed) :
    Clean (playBy W h B) (book N) (c, s, True) b :=
  run.bind (.bind (σ ▸ passes m :) .ret)

end Pingo.Robust.Proof.Disputes
