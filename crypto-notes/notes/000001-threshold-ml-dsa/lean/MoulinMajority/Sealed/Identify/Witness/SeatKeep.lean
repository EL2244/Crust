import MoulinMajority.Sealed.Identify.Witness.RunBatch
import MoulinMajority.Sealed.Identify.Proof.EndsKey
import MoulinMajority.Sealed.Identify.Proof.EndsOwn
/-! # What a process keeps after the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Lasting
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner ran)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {j : Party G}
/-- The batch has passed its commit point with the state o and the transcript d. -/
def Firm (o : PartyState G) (d : Transcript G) (a : Memory G) : Prop := (∃ b, a.batch = some b ∧ b.own = o ∧ b.transcript = d) ∧ (a.phases 0).isSome
theorem step_firm (g : (x : Need G) → x.Ans) (level i l cn) {a : Memory G} {o d} (same : Firm o d a) (k x) :
    Firm o d (eval g (Sessions.step (V := V) level i l cn a k x)).2 := by
  obtain ⟨⟨b₀, h₀, rfl, rfl⟩, hb⟩ := id same
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
  have up (k y) : Firm b₀.own b₀.transcript { a with phases := update a.phases k (some y) } := ⟨same.1, by
    by_cases e : 0 = k
    · subst e; simp only [update_self, Option.isSome_some]
    · simp only [update_of_ne e, hb, Option.isSome_some]⟩
  unfold Sessions.step
  split
  · unfold Sessions.begin
    rw [if_neg fun u => by rw [h₀] at u; cases u.1]; exact same
  · rw [hb]
    dsimp only [Option.elim]; unfold Sessions.sign
    split
    · split
      · simp only [eval_bind, eval_pure]
        exact ⟨same.1, by dsimp only; rw [update_of_ne (Nat.succ_ne_zero _).symm, update_self]; rfl⟩
      · exact same
    · exact same
  · rename_i k _ _ _ _ _ _ _ _
    split
    · exact same
    split
    · unfold Sessions.replyAfter; rw [eval_bind]
      split
      swap
      · exact same
      simp only [eval_bind, eval_pure]
      exact up _ _
    split
    · rename_i e k0; subst k0; rw [hb] at e; cases e
    · exact same
  · rename_i e
    cases h₀.symm.trans e
    exact ⟨⟨_, rfl, rfl, rfl⟩, same.2⟩
  · exact same
/-- One input keeps what the inner steps keep. If all hashes are 0, it keeps the identifier and the hash at 0. -/
theorem take_keeps (g : (x : Want G) → x.Ans) {l armed x y} {a b : Proc G} {P : Memory G → Prop} {z : Prop} (hz : z → ∀ x, g (.hash x) = (0 : Dig))
    (step : ∀ g' cn m k x, P m → P (eval g' (Sessions.step (V := V) D.level j l cn m k x)).2) (same : P a.memory ∧ (z → a.rid = 0 ∧ a.th = 0))
    (e : eval g (a.take j D l armed x) = some (y, b)) : P b.memory ∧ (z → b.rid = 0 ∧ b.th = 0) := by
  have inner (a' : Proc G) (u : P a'.memory) (cn old new k x) : P (eval g (a'.inner j D l cn old new k x)).2 := by
    unfold Proc.inner; rw [eval_via]; exact step _ _ _ _ _ u
  unfold Proc.take at e
  split at e
  · cases e
  cases x <;> dsimp only at e
  · split at e
    swap; · cases e
    unfold Proc.begin at e; rw [eval_bind] at e
    split at e
    · cases e; exact same
    · simp only [eval_bind, eval_pure] at e; cases e; exact ⟨inner _ (by exact same.1) .., fun u => ⟨hz u _, hz u _⟩⟩
  · split at e
    swap; · cases e
    unfold Proc.reply at e; dsimp only at e; rw [eval_bind] at e
    split at e
    · cases e; exact same
    have tail (q : Steps G Bool) (f : Bool → Steps G (Option (Word G × Proc G))) (hf : ∀ v, eval g (f v) = some (y, b) → P b.memory ∧ (z → b.rid = 0 ∧ b.th = 0)) :
        eval g (q >>= f) = some (y, b) → P b.memory ∧ (z → b.rid = 0 ∧ b.th = 0) := fun v => hf _ (eval_bind .. ▸ v)
    split at e <;> refine tail _ _ (fun v e => ?_) e <;> split at e
    any_goals (cases e; exact same)
    all_goals
      simp only [eval_bind] at e
      split at e
      · simp only [eval_bind, eval_pure] at e; cases e; exact ⟨inner _ same.1 .., fun u => ⟨(same.2 u).1, hz u _⟩⟩
      · cases e; exact ⟨inner _ same.1 .., fun u => ⟨(same.2 u).1, hz u _⟩⟩
      · split at e <;> cases e <;> exact ⟨inner _ same.1 .., fun u => ⟨(same.2 u).1, hz u _⟩⟩
  · split at e
    swap; · cases e
    unfold Proc.handed at e; dsimp only at e; rw [eval_bind] at e; cases e; exact same
  · split at e
    swap; · cases e
    unfold Proc.stop at e; split at e
    · cases e
    · simp only [eval_bind] at e; cases e; exact same
  · split at e
    swap; · cases e
    unfold Proc.sign at e; split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e
    split at e <;> cases e
    exact ⟨inner _ same.1 .., same.2⟩
  · unfold Proc.online at e; split at e
    swap; · cases e
    split at e
    swap; · cases e
    simp only [eval_bind, eval_pure] at e; cases e
    exact ⟨inner _ same.1 .., same.2⟩
def Firms (c : Party G → ℕ) (o : Party G → PartyState G) (d : Party G → Transcript G) (z : St D) : Prop := ∀ j, ∃ a, proc z j (c j) = some a ∧ Firm (o j) (d j) a.memory
theorem firms_steady {g : Table G} {c o d} : Steady g (Firms (D := D) c o d) := by
  refine ⟨fun x z b j => ?_, fun _ _ b => b⟩
  obtain ⟨a, ha, u⟩ := b j
  by_cases n : ∀ run y, x ≠ .step j run (.inr (.give (c j) y))
  · exact ⟨a, does_keeps ha n, u⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := g) x z <;> rw [e]
  · exact ⟨a, ha, u⟩
  push Not at n
  obtain ⟨run', y', n⟩ := n
  cases n
  unfold proc at ha ⊢
  simp only [update_self, stepAt, Desk.step, ha, eval_bind]
  cases e' : eval (wants g j (z.1.state j).1) (a.take j D (z.1.state j).1.1 (z.1.state j).2.armed y') with
  | none => exact ⟨a, ha, u⟩
  | some r =>
    have := (take_keeps (b := r.2) (z := False) (P := Firm (o j) (d j)) _ nofun (fun _ _ _ _ _ v => step_firm _ _ _ _ _ v _ _) ⟨u, nofun⟩ e').1
    exact ⟨_, update_self .., this⟩
def Zero (z : St D) : Prop := ∀ j p a, proc z j p = some a → a.rid = 0 ∧ a.th = 0
theorem zero_steady {g : Table G} (hz : ∀ x, g (.inr (.hash x)) = (0 : Dig)) : Steady g (Zero (D := D)) := by
  refine ⟨fun x z b j p a ha => ?_, fun _ _ b => b⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := g) x z <;> rw [e] at ha
  · exact b j p a ha
  unfold proc at ha
  by_cases v : j = i
  swap; · simp only [update_of_ne v] at ha; exact b j p a ha
  subst v
  simp only [update_self, stepAt] at ha
  have put {k} {y : Option (Proc G)} (u : ∀ a ∈ y, a.rid = 0 ∧ a.th = 0) (ha : update (z.1.state j).2.procs k y p = some a) : a.rid = 0 ∧ a.th = 0 := by
    by_cases e : p = k
    · subst e; exact u a (by rwa [update_self] at ha)
    · exact b j p a (by rwa [update_of_ne e] at ha)
  rcases y with y | ⟨k, t, s⟩ | ⟨k, k'⟩ | ⟨k, y⟩
  · cases y <;> exact b j p a ha
  · rw [Desk.step] at ha; split_ifs at ha
    · rw [eval_map] at ha; exact put (fun _ u => by cases u; exact ⟨rfl, rfl⟩) ha
    · exact b j p a ha
  · rw [Desk.step, eval_pure] at ha; dsimp only at ha; split_ifs at ha
    · exact put (fun a u => b j k a u) ha
    · exact b j p a ha
  · rcases h₀ : (z.1.state j).2.procs k with _ | a₀ <;> simp only [Desk.step, h₀, eval_bind] at ha
    · exact b j p a ha
    cases e' : eval (wants g j (z.1.state j).1) (a₀.take j D (z.1.state j).1.1 (z.1.state j).2.armed y) with
    | none => rw [e'] at ha; exact b j p a ha
    | some r =>
      rw [e'] at ha
      exact put (fun _ u => by cases u; exact (take_keeps (b := r.2) (z := True) (P := fun _ => True) _ (fun _ => hz) (fun _ _ _ _ _ _ => trivial)
        ⟨trivial, fun _ => b j k a₀ h₀⟩ e').2 trivial) ha
theorem steady_ran {o : Table G} {P : St D → Prop} (h : Steady o P) (p : Net D α) : ∀ {z y z'}, ran o p z = (y, z') → P (z, []) → P (z', []) := by
  induction p with
  | ret a => intro z y z' e b; cases e; exact b
  | draw q k ih => exact fun e b => ih _ e b
  | ask x k ih => exact fun {z} _ _ e b => ih _ (z := (does o x (z, [])).2.1) ((eval_bind ..).symm.trans e) (h.1 x (z, []) b)
theorem steady_serve {o : Table G} {P : St D → Prop} (h : Steady o P) (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) :
    ∀ z : St D, P z → ∀ r ∈ (fixed o (p.serve (model D).answer z.1)).support, P (r.2, z.2) := by
  induction p with
  | ret a => intro z b r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact b
  | draw q k ih => intro z b r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y z b r hr
  | ask x k ih =>
    intro z b r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hr
    exact ih (does o x z).1 (does o x z).2 (h.1 x z b) r hr
theorem zero_play {o : Table G} (hz : ∀ x, o (.inr (.hash x)) = (0 : Dig)) (A : Threshold.Adversary (layered D) α) :
    ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, Zero (D := D) (y.2, []) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, -, -, e₂, -⟩ := setup_ends hs
  dsimp only at e₂ hy
  subst e₂
  exact steady_serve (zero_steady hz) _ (⟨_, _, sh⟩, []) (fun _ _ _ u => by cases u) y hy
end MoulinMajority.Sealed.Identify.Sure.Lasting
