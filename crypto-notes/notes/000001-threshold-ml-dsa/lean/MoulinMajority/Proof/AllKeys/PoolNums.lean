import Moulin.Proof.Gauss.Core.SisKeep
import MoulinMajority.Proof.AllKeys.PoolBox
import MoulinMajority.Proof.Simulation.Moves
open Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Sim
noncomputable section
namespace MoulinMajority.AllKeys.Totals
open Classical Function Shared.Games Common Moulin.Proof
open Shared.Gauss.Core (support_fixed)
variable {G : Setup} {g : Oracles} {α β : Type} {P Q T : List KeyState → Prop} {top n : ℕ}

variable (G g) in
def Takes (P Q : List KeyState → Prop) (p : OverIdeal α) : Prop := ∀ l, P l → ∀ r ∈ (onBox G g p l).support, Q r.2
theorem takes_pure (a : α) : Takes G g P P (pure a) := fun _ h _ hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
theorem Takes.bind {p : OverIdeal α} {f : α → OverIdeal β} (h : Takes G g P Q p) (h' : ∀ a, Takes G g Q T (f a)) :
    Takes G g P T (p >>= f) := fun l hl r hr => by
  rw [onBox_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact h' _ _ (h l hl y hy) r hr
theorem Takes.map {p : OverIdeal α} (h : Takes G g P Q p) (f : α → β) : Takes G g P Q (f <$> p) := h.bind fun _ => takes_pure _
theorem Takes.imp {p : OverIdeal α} (h : Takes G g P Q p) (i : ∀ l, Q l → T l) : Takes G g P T p :=
  fun l hl r hr => i _ (h l hl r hr)
theorem takes_boxed (p : X α) : Takes G g P P (viaIdeal p) := fun l h r hr => by
  rw [onBox_boxed] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h
theorem takes_sample (p : PMF α) : Takes G g P P (sample p) := fun l h r hr => by
  rw [onBox_sample] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h
theorem takes_elim {o : Option β} {p : OverIdeal α} {f : β → OverIdeal α} (h : Takes G g P Q p) (h' : ∀ b, Takes G g P Q (f b)) :
    Takes G g P Q (o.elim p f) := by cases o; exacts [h, h' _]
theorem takes_loop : ∀ (m : ℕ) (f : Fin m → OverIdeal α) (P : ℕ → List KeyState → Prop),
    (∀ i : Fin m, Takes G g (P i) (P (i + 1)) (f i)) → Takes G g (P 0) (P m) (each m f)
  | 0, _, _, _ => takes_pure _
  | m + 1, _, P, h => (h 0).bind fun _ => (takes_loop m _ (fun i => P (i + 1)) fun i => h i.succ).bind fun _ => takes_pure _

def Numbered (top n : ℕ) (l : List KeyState) : Prop :=
  (numbers l).Nodup ∧ (∀ b ∈ numbers l, b < top) ∧ (numbers l).length ≤ n
theorem Numbered.mono {l top' n'} (h : Numbered top n l) (a : top ≤ top') (b : n ≤ n') : Numbered top' n' l :=
  ⟨h.1, fun x hx => (h.2.1 x hx).trans_le a, h.2.2.trans b⟩
theorem Numbered.same {l l' m} (h : Numbered top n l) (e : Grows [] m l l') : Numbered top n l' := by
  have p := e.1
  rw [List.append_nil] at p
  exact ⟨p.nodup_iff.2 h.1, fun b hb => h.2.1 b (p.subset hb), p.length_eq ▸ h.2.2⟩
theorem Numbered.snoc {l l' m} (h : Numbered top n l) (e : Grows [top] m l l') : Numbered (top + 1) (n + 1) l' := by
  refine ⟨e.1.nodup_iff.2 (List.nodup_append.2 ⟨h.1, List.nodup_singleton _, fun a ha b hb => ?_⟩), fun b hb => ?_, ?_⟩
  · rw [List.mem_singleton.1 hb]; exact (h.2.1 a ha).ne
  · exact (List.mem_append.1 (e.1.subset hb)).elim (fun hb => (h.2.1 b hb).trans (Nat.lt_succ_self _))
      fun hb => List.mem_singleton.1 hb ▸ Nat.lt_succ_self _
  · rw [e.1.length_eq, List.length_append]; exact Nat.succ_le_succ h.2.2
theorem takes_call (x : IdealSigner.Call) (h : newNos (stepOf x) = []) : Takes G g (Numbered top n) (Numbered top n) (call x) :=
  fun l hl r hr => (support_fixed g (answer_adds _ x l) r (onBox_call g l x ▸ hr)).elim hl.same fun e => hl.same (h ▸ e)
theorem takes_under (of : ℕ) (x : IdealSigner.Step) (h : newNos x = []) : Takes G g (Numbered top n) (Numbered top n) (under of x) :=
  takes_call (.under of x) h
theorem takes_block (of : ℕ) (a) : Takes G g (Numbered top n) (Numbered (top + 1) (n + 1)) (under of (.use (.block top a))) :=
  fun l hl r hr => (support_fixed g (answer_adds _ (.under of (.use (.block top a))) l) r (onBox_call g l _ ▸ hr)).elim
    (fun e => (hl.same e).mono (Nat.le_succ _) (Nat.le_succ _)) hl.snoc

theorem takes_before (a : OnlineRun G) (x : Step) (s : State G) :
    Takes G g (Numbered top n) (Numbered top n) (Sim.before a x s) := by
  unfold Sim.before
  split
  · refine (takes_loop 32 _ (fun _ => Numbered top n) fun τ => ?_).bind fun _ => takes_pure _
    dsimp only
    split
    · split_ifs
      exacts [(takes_under _ _ rfl).map _, takes_pure _]
    · exact takes_elim (takes_pure _) fun _ => (takes_under _ _ rfl).map _
    · exact takes_elim (takes_pure _) fun _ => (takes_under _ _ rfl).map _
    · exact takes_pure _
  · exact takes_pure _
theorem takes_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) :
    ∀ s, Takes G g (Numbered top n) (Numbered top n) (State.settle Sim.hooks c p s) := by
  induction p with
  | done b => exact fun _ => takes_pure _
  | fail => exact fun _ => takes_pure _
  | send f k _ =>
    exact fun s => takes_elim (takes_pure _) fun _ => (takes_before _ _ _).bind fun _ => takes_pure _
  | ask x k ih =>
    exact fun s => takes_elim (takes_pure _) fun _ => (takes_boxed _).bind fun _ => ih _ _
theorem takes_enter (e : Entry G) (s : State G) : Takes G g (Numbered top n) (Numbered top n) (State.enter Sim.hooks e s) := by
  rw [enter_eq]
  refine Takes.bind (Q := Numbered top n) ?_ fun _ => takes_settle _ _ _
  unfold Entry.draw; split
  · show Takes G g _ _ (if _ then _ else _)
    split_ifs
    exacts [takes_pure _, takes_boxed _]
  · exact takes_pure _
theorem takes_answer (x : OnlineMove G) (s : State G) : Takes G g (Numbered top n) (Numbered top n) (State.answer Sim.hooks x s) := by
  cases x with
  | ora z => exact (takes_boxed _).map _
  | look => exact takes_pure _
  | next c r p =>
    rw [answer_next]; split
    · exact takes_pure _
    · split
      exacts [takes_pure _, takes_pure _, takes_settle _ _ _]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact takes_pure _
    · split
      · split_ifs
        exacts [takes_settle _ _ _, takes_pure _]
      · exact takes_pure _
theorem takes_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : Takes G g (Numbered (8 * w.committed.length) n)
    (Numbered (8 * w.committed.length + a.transcript.task.attempts / 4) (n + a.transcript.task.attempts / 4)) (firstCommit w a κ) := by
  generalize hm : a.transcript.task.attempts / 4 = m
  have same : ∀ l, Numbered (8 * w.committed.length) n l → Numbered (8 * w.committed.length + m) (n + m) l :=
    fun l hl => hl.mono (Nat.le_add_right ..) (Nat.le_add_right ..)
  unfold firstCommit
  dsimp only
  split
  · refine (takes_sample _).bind fun _ => ?_
    split
    · exact Takes.imp ((takes_call _ rfl).bind fun _ => (takes_under _ _ rfl).bind fun _ => (takes_under _ _ rfl).bind fun _ =>
        (takes_under _ _ rfl).bind fun _ => (takes_under _ _ rfl).bind fun _ => takes_pure _) same
    · next S key K ht =>
      obtain rfl : K.attempts / 4 = m := by rw [ht] at hm; exact hm
      exact (takes_sample _).bind fun _ => (takes_loop (K.attempts / 4) _ (fun i => Numbered (8 * w.committed.length + i) (n + i))
        fun i => (takes_block _ _).map _).bind fun _ => takes_pure _
    · exact (takes_pure _).imp same
  · exact (takes_pure _).imp same
theorem takes_last (o : Win) (s : State G) : Takes G g P P (Sim.last o s) := by
  cases o with
  | shareModQ no x =>
    exact takes_elim (takes_pure _) fun _ => (takes_boxed _).map _
  | _ => exact takes_pure _
end MoulinMajority.AllKeys.Totals
