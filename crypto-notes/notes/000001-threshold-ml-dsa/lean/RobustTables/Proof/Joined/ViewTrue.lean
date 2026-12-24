import RobustTables.Proof.Joined.ViewPlan
import RobustTools.Proof.AccountsHopTrue
/-! What a true message meets. -/
noncomputable section
namespace RobustTables.Groups
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Accounting (masked drawn)
open scoped ENNReal
namespace Account

section Messages
variable {G : Checks} {S : Statement G} {Q Dg σ : Type} {R : Q → Type} {hash : ℕ → Dg → G.Part → Prog Q R (Dg × G.Coins)}
  {g : (x : Q) → σ → PMF (R x × σ)} {h : G.Hand}

/-- Each part is that of an honest prover. -/
def Honest (S : Statement G) (h : G.Hand) (t : G.Talk) : Prop := ∀ n (hn : n < t.length), t[n].1 = part S (t.take n) h

theorem Honest.snoc {t : G.Talk} (k : Honest S h t) (a : G.Coins) : Honest S h (t ++ [(part S t h, a)]) := fun n hn => by
  by_cases c : n < t.length
  · rw [List.getElem_append_left c, List.take_append_of_le_length c.le]
    exact k n c
  · obtain rfl : n = t.length := by simp at hn; omega
    simp

theorem talk_honest (n : ℕ) {d : Dg} {t₀ t : G.Talk} {s : σ} {r : Option G.Talk × σ} (k : Honest S h t₀)
    (hr : r ∈ (lawWith g (talk (spread S) hash (fun t => pure (part S t h)) n d t₀) s).support) (e : r.1 = some t) :
    t.length = t₀.length + n ∧ Honest S h t := by
  induction n generalizing d t₀ s with
  | zero =>
    obtain rfl := mem_lawWith_pure.1 hr
    obtain rfl := Option.some.inj e
    exact ⟨rfl, k⟩
  | succ n ih =>
    rw [talk, pure_bind] at hr
    obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
    split_ifs at hr
    · obtain rfl := mem_lawWith_pure.1 hr
      cases e
    · obtain ⟨l, k'⟩ := ih (k.snoc a.1.2) hr
      exact ⟨by rw [l, List.length_append, List.length_singleton]; omega, k'⟩

/-- A message of an honest prover is whole and true, on rows that are zero. -/
theorem prove_honest {d : Dg} {t : G.Talk} {s : σ} {r : Option G.Talk × σ} (hr : r ∈ (lawWith g (prove S hash h d) s).support)
    (e : r.1 = some t) : t.length = depth (spread S) + 2 ∧ Honest S h t ∧ Sound (spread S) h (part S [] h) := by
  unfold prove at hr
  split_ifs at hr with ok
  · obtain ⟨l, k⟩ := talk_honest _ (fun _ hn => absurd hn (by simp)) hr e
    exact ⟨by simpa using l, k, ok⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    cases e
end Messages


end Account
end RobustTables.Groups
