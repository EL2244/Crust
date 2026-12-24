import MoulinHelped.Sealed.OnBytes.Proof.CoreMasked
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
/-- Each batch that the steps make ready names the key. -/
def Names (key : KeyInfo) : PostCommit G (Option ReadyBatch) → Prop
  | .send _ k => ∀ r l, Names key (k r l)
  | .ask _ k => ∀ y, Names key (k y)
  | .done b => ∀ p ∈ b, p.key = key
  | .fail => True
variable {o : Oracles} {key : KeyInfo}
theorem Names.asked {p : PostCommit G (Option ReadyBatch)} (h : Names key p) : Names key (Hop.eval o (Sessions.asked p)) := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h _)
  | _ => exact h
theorem names_bind (p : PostCommit G α) {f : α → PostCommit G (Option ReadyBatch)} (h : ∀ a, Names key (f a)) : Names key (p.bind f) := by
  induction p with
  | done a => exact h a
  | fail => trivial
  | send s k ih => exact fun r l => ih r l
  | ask x k ih => exact fun y => ih y
theorem bind_bind (p : PostCommit G α) {γ : Type} (f : α → PostCommit G β) (k : β → PostCommit G γ) : (p.bind f).bind k = p.bind fun a => (f a).bind k := by
  induction p with
  | send s c ih => exact congrArg _ (funext₂ ih)
  | ask x c ih => exact congrArg _ (funext ih)
  | _ => rfl
theorem names_loading (t : Task G) (i word told) : Names key (some <$> openMaskedKey t i key word told) := by
  show Names key (PartySteps.bind (PartySteps.bind _ _) _)
  rw [bind_bind]
  exact names_bind _ fun _ _ _ u => by cases u; rfl
def Named (key : KeyInfo) (c : Phase G) : Prop := (∀ k ∈ c.wait, ∀ r l, Names key (k r l)) ∧ ∀ p ∈ c.result.join, p.key = key
theorem named_next {c : Phase G} {p} (h : Names key p) (w : c.wait = none) (r : c.result = none) : Named key (Sessions.next c c.own p) := by
  cases p with
  | send s k => exact ⟨fun _ u => by cases u; exact h, fun _ u => by simp [Sessions.next, r] at u⟩
  | done b => exact ⟨fun _ u => by simp [Sessions.next, w] at u, fun p u => h p u⟩
  | _ => exact ⟨fun _ u => by simp [Sessions.next, w] at u, fun _ u => by simp [Sessions.next, r] at u⟩
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G}
theorem named_at (ad : Admits x.i (mine recs x.i) t) {S n} (af : t.afterCommit = .batch S key n) (H : Hist G) :
    ∀ c ∈ (batchAt D g K recs t x H).2.phases 0, Named key c := by
  induction H with
  | nil => intro c v; have := ((sent_nil (D := D) (g := g) (K := K) ad).cases ad).elim (·.2.1) fun u => by have := u.1; unfold lockAt at this; split at this <;> simp at this
           rw [this] at v; cases v
  | cons e H ih =>
    obtain ⟨r, h⟩ := e
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]; exact nofun
    have st := (stage_at (D := D) (g := g) (K := K) ad H).2
    rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q]
    generalize batchAt D g K recs t x H = y at ih st
    rcases st with ⟨len, p₀, a, s, k, ba, tr, w, hd, -, al, -⟩ | ⟨len, sg, bs, c, s, k, p₀, tr, res, w, hd, -, al⟩ | st
    · simp only [calm, eval_reply, ba, if_neg q, p₀, if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · intro c v; cases p₀.symm.trans v
      generalize k r _ = p
      let a' := tookEarly x.i (coinsAt g t x H r) a r h
      cases p with
      | ask z => exact z.elim
      | fail => intro c v; cases p₀.symm.trans v
      | send s' k' => intro c v; cases p₀.symm.trans v
      | done z =>
        have af' : a'.transcript.afterCommit.task = .batch S key n := by rw [Transcript.after_t, ← af]; simp only [a', tookEarly, tr]
        simp only [onEarly]
        rw [commit_batch af']
        intro c v; cases v
        exact named_next (Names.asked (names_loading _ _ _ _)) rfl rfl
    · obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
      simp only [calm, eval_reply, ba, if_neg q, p₀, eval_after]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u] <;> intro c' v <;> cases v
      · exact ⟨nofun, (ih c p₀).2⟩
      · exact named_next ((ih c p₀).1 k w _ _).asked rfl res
    · rw [calm, rests st]; exact ih
end MoulinHelped.Sealed.OnBytes.Core
