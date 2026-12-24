import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.LogInv
/-! # Hints belong to complete requests and are never written twice -/
noncomputable section
namespace HelpedWhiteout.Sessions.Pool
open Common Common.Hop Classical Finset Function
variable {G : Setting} {Q α : Type} {R : Q → Type} {L : Log G} {K : Kept G}

theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (a : Leaves P p) (b : Leaves P' p) : Leaves (fun x => P x ∧ P' x) p := by
  induction p with
  | ret x => exact ⟨a, b⟩
  | draw l k ih => exact fun x => ih x (a x) (b x)
  | ask z k ih => exact fun x => ih x (a x) (b x)
theorem leaves_fixed {P : α → Prop} {p : Prog Q R α} (a : Leaves P p) (g) : ∀ x ∈ (fixed g p).support, P x := by
  induction p with
  | ret x => intro y m; obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact a
  | draw l k ih => intro y m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (a b) y m
  | ask z k ih => exact ih _ (a _)
/-- A request of the place is complete. -/
def Closed (L : Log G) (π : Place) : Prop := ∃ rq : Request G, (rq.rid, rq.k) = π ∧ L.Complete rq
theorem complete_cons {rq : Request G} (c : L.Complete rq) {L' : Log G} {e} (b : L'.bound = e :: L.bound) : L'.Complete rq :=
  let ⟨β, n, a⟩ := c; ⟨β, n, fun i m => b ▸ List.mem_cons_of_mem _ (a i m)⟩
/-- A token that is not bound belongs to an honest signer, and no request of its place is complete. -/
theorem unbound (h : L.Inv) {i β t} {rq : Request G} (e : L.token (rq.rid, rq.k, i) = some t) (f : L.Fits β)
    (r : β.rid = rq.rid) (n : t.bound = none) : i ∈ β.S \ G.C ∧ ¬ Closed L (rq.rid, rq.k) := by
  obtain ⟨b₀, c1, c2, c3, -, c5, -⟩ := h.token _ t e
  obtain rfl : b₀ = β := f.2.2.2 b₀ c1 (c2.trans r.symm)
  refine ⟨c3, fun ⟨rq', p, β', ⟨j, m⟩, all⟩ => ?_⟩
  obtain ⟨p1, p2⟩ := Prod.mk.inj p
  obtain ⟨d1, d2, -⟩ := h.bound.2 j β' rq' (all j m)
  obtain rfl : β' = b₀ := f.2.2.2 β' d1 (by rw [d2, p1, r])
  exact c5 n _ _ (all i c3) (by rw [p1, p2])
/-- The record holds its facts, and only complete requests have hints. -/
def Good (L : Log G) (K : Kept G) : Prop := L.Inv ∧ ∀ rq, K.hint rq ≠ none → L.Complete rq
theorem spent_of_update {K' : Kept G} {rq v} (s : K'.Spent) (e : K'.hint = update K.hint rq v) (n : K.hint rq = none) : K.Spent :=
  fun j F => le_trans (sum_le_sum fun x _ => by
    by_cases c : x = rq
    · subst c; rw [n]; exact Nat.zero_le _
    · rw [e, update_of_ne c]) (s j F)
theorem ahead_good (new i₀ s x Y) (h : Good L K) :
    Leaves (fun r => Good r.2.1 r.2.2.1 ∧ (r.2.2.1.Spent → K.Spent)) (step (ahead new i₀ s) x (L, K, Y)) := by
  suffices Leaves (fun r => (∀ rq, r.2.2.1.hint rq ≠ none → r.2.1.Complete rq) ∧ (r.2.2.1.Spent → K.Spent))
      (step (ahead new i₀ s) x (L, K, Y)) from by
    have := leaves_and (step_inv (ahead new i₀ s) x (L, K, Y) h.1) this
    rw [← bind_pure (step _ _ _)]; exact leaves_bind this fun r a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  cases x with
  | h y => exact leaves_map _ fun _ => ⟨h.2, id⟩
  | com x sd => exact leaves_map _ fun _ => ⟨h.2, id⟩
  | lend j β k =>
    simp only [step]; split_ifs
    exacts [fun _ _ => ⟨h.2, id⟩, ⟨h.2, id⟩]
  | commit i β k =>
    simp only [step]; split_ifs
    exacts [fun _ => ⟨h.2, id⟩, ⟨h.2, id⟩]
  | bind i β rq =>
    simp only [step]
    rcases e₀ : L.token (rq.rid, rq.k, i) with _ | t
    · exact ⟨h.2, id⟩
    simp only [Option.elim]; split_ifs with c
    swap; · exact ⟨h.2, id⟩
    obtain ⟨u, o⟩ := unbound h.1 e₀ c.1 c.2.1 c.2.2.1
    have old (rq') (n : K.hint rq' ≠ none) {L' : Log G} (b : L'.bound = (i, β, rq) :: L.bound) := complete_cons (h.2 rq' n) b
    simp only [ahead, StateT.run, _root_.map_bind]
    refine leaves_bind (leaves_true _) fun sd _ => ?_
    by_cases l : ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound
    swap; · rw [if_neg l]; exact fun _ => ⟨fun rq' n => old rq' n rfl, id⟩
    simp only [if_pos l, _root_.map_bind]
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun _ _ => ⟨fun rq' n => ?_, fun s => spent_of_update s rfl (by_contra fun n => o ⟨rq, rfl, h.2 rq n⟩)⟩
    by_cases e : rq' = rq
    · subst e
      refine ⟨β, ⟨i, u⟩, fun j m => ?_⟩
      by_cases e : j = i
      · subst e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (l j (mem_erase.2 ⟨e, m⟩))
    · exact old rq' (by simpa only [update_of_ne e] using n) rfl
  | answer i β k sd =>
    simp only [step]
    rcases L.token (β.rid, k, i) with _ | t
    · exact ⟨h.2, id⟩
    simp only [Option.elim]
    rcases t.bound with _ | rq
    · exact ⟨h.2, id⟩
    dsimp only; split_ifs
    swap; · exact ⟨h.2, id⟩
    simp only [ahead, StateT.run, _root_.map_bind]
    refine leaves_bind (leaves_true _) fun o _ => ?_
    rcases o with _ | ⟨ct, c⟩
    · exact ⟨h.2, id⟩
    dsimp only; split_ifs
    exacts [⟨h.2, id⟩, fun _ => ⟨h.2, id⟩, ⟨h.2, id⟩]
end HelpedWhiteout.Sessions.Pool
