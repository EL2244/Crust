import MoulinCores.Statement.Engine.Game
import MoulinCores.Statement.Wire.First

/-! # What the caps on tests and attempts count

On messages a test is an attempt on which one honest signer calls Release, and on the engine an attempt counts from the start of one signer. So both counts
run over all honest signers. The totals that section 9 of specs/serac.md gives to one caller bound other counts. -/
noncomputable section
namespace MoulinCores.Run.Counts
open Common Common.KeyOnly Finset Classical Wire
open _root_.MoulinCores.Run.Frame
variable {p : Profile} (C : Finset p.Party) (N : Counts)

/-- **One call of Release counts as a test.** A signer releases while another honest signer has not, and the reply shows nothing. In both kinds the
record then holds the attempt as tested, and at the cap a Release on a new attempt is refused. -/
theorem lone_release {R : Rings p} (n i : ℕ) (j : p.Party) :
    (∀ (K : Book p) pk (r : MoulinCores.Request p) v, K.phase j (n, i) = some (.releasing, v) → K.held j (.nonce (r.nonce i)) = some (.bound (n, i)) →
      ∀ l ∈ p.signers r.crew \ C, l ≠ j → K.releases (n, i) l = none → ∃ B, K.act C N pk n r (.release i j) = pure (some none, B)) ∧
    (∀ (W : Desk R) a b B, (W.note a b B (.act n (.release i j)) (some none)).1.tested = insert (n, i) W.tested ∧
      ((n, i) ∉ W.tested → N.tests ≤ #W.tested → ¬ W.Admits N (.act n (.release i j)))) ∧
    ∀ (W : First.Desk R) a b B, (W.note a b B (.act n (.release i j)) (some none)).1.tested = insert (n, i) W.tested ∧
      ((n, i) ∉ W.tested → N.tests ≤ #W.tested → ¬ W.Admits N (.act n (.release i j))) := by
  refine ⟨fun K pk r v h g l hl ne no => ?_, fun W a b B => ⟨rfl, fun x y z => z.elim x (not_lt.2 y)⟩,
    fun W a b B => ⟨rfl, fun x y z => z.2.elim x (not_lt.2 y)⟩⟩
  have lone : ¬ ∀ l ∈ p.signers r.crew \ C, Function.update (K.releases (n, i)) j (some v) l = some v := fun all => by
    have := all l hl
    rw [Function.update_of_ne ne, no] at this
    cases this
  simp only [Book.act, h]
  rw [if_pos g, if_neg lone]
  exact ⟨_, rfl⟩

/-- **One start counts all attempts of a request.** If a signer joins a new request for attempts, the count rises by the size of the request, and no
other signer has moved. -/
theorem lone_start {F : Frame p} (s s' : F.Front) (j : p.Party) (o : F.Order) (new : o ∉ s.orders) (kind : o.program = .attempts)
    (joined : s.join N C j o = some s') :
    s'.desk.book.tries = s.desk.book.tries + o.size ∧ ∀ l ≠ j, s'.desk.book.status l = s.desk.book.status l := by
  have listed : (s.list o).desk.book.tries = s.desk.book.tries + o.size ∧ (s.list o).desk.book.status = s.desk.book.status := by
    simp only [Front.list, if_neg new, if_pos kind]; exact ⟨rfl, rfl⟩
  have step (t : F.Front) (n) : (t.local' N C (.act n (.join j))).2.tries = t.desk.book.tries ∧
      ∀ l ≠ j, (t.local' N C (.act n (.join j))).2.status l = t.desk.book.status l := by
    simp only [Front.local', Book.step]
    rcases t.desk.book.key with _ | k
    · exact ⟨rfl, fun _ _ => rfl⟩
    rcases t.desk.book.requests[n]? with _ | r
    · exact ⟨rfl, fun _ _ => rfl⟩
    simp only [Book.act]
    split_ifs
    · exact ⟨rfl, fun l ne => Function.update_of_ne ne ..⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  simp only [Front.join] at joined
  split_ifs at joined
  cases joined
  exact ⟨(step _ _).1.trans listed.1, fun l ne => ((step _ _).2 l ne).trans (congrFun listed.2 l)⟩

/-- **Totals at the callers.** Among up to 25 holders, `2^53` requests at each caller, of up to 128 attempts, come to at most `2^62` requests and
`2^65` attempts in all. For `1 ≤ f < T ≤ N ≤ 25`, `2^65 (T - f)/(N - f)` calls of Release at each of `N` callers come to more than `2^65`, and to more
than `2^67` at 17 of 25 beside 8. -/
theorem totals : (∀ n ≤ 25, n * 2 ^ 53 ≤ 2 ^ 62 ∧ n * 2 ^ 53 * 128 ≤ 2 ^ 65) ∧
    (∀ n ≤ 25, ∀ t ≤ n, ∀ f < t, 1 ≤ f → 2 ^ 65 < n * (2 ^ 65 * (t - f) / (n - f))) ∧ 2 ^ 67 < 25 * (2 ^ 65 * (17 - 8) / (25 - 8)) := by
  refine ⟨fun n h => by omega, by decide +kernel, by norm_num⟩

end MoulinCores.Run.Counts
