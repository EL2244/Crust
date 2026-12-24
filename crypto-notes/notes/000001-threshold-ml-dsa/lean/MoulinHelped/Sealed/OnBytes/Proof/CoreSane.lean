import MoulinHelped.Sealed.OnBytes.Proof.CoreRead
import MoulinHelped.Sealed.OnBytes.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.Proof.CoreFine
/-! # The new entries of the log of hashes are read from their bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {recs : Shares G} {i : Party G} {l : Shares G} {a : Proc G} {s : Mid G}

theorem only_only {γ : Type} [Zero γ] (S : Finset (Party G)) (x : Party G → γ) : only S (only S x) = only S x := by
  funext j; unfold only; split_ifs <;> rfl
theorem sane_first {nonces list} (S : Sane D g K recs s.seen) (nm : D.wire.task (recs.map (·.2.1)) a.parts = some a.t)
    (lg : Legible D g i a (.first nonces list)) : Sane D g K recs (lefts g i (a.begin i D l nonces list) s).2.seen := by
  have S₁ {v} := S.cons (x := .inl (.part 0 0 ⟨none, none, i, []⟩)) (v := v) fun _ => .inl ⟨rfl, rfl, rfl⟩
  unfold Proc.begin
  rw [runs_then _ (lefts_hash _)]
  split_ifs
  · exact S₁
  rw [runs_then _ (lefts_hash _), runs_then _ (lefts_hash _), Mum.seen]
  · refine Sane.cons (Sane.cons S₁ fun _ => ?_) fun _ => ?_
    · exact ⟨nm, (only_only ..).symm, List.map_congr_left fun j m => (if_pos ((mem_sort _).1 m)).symm⟩
    · exact ⟨a.t, .inl ⟨rfl, lg, _, .head _⟩⟩
  · exact (mum_inner ..).bind fun _ => (Mum.want rfl).bind fun _ => Mum.bind (.mapM (fun _ => by exact .want (x := .pub _) rfl) _) fun _ =>
      Mum.bind (.mapM (fun _ => (Mum.want (x := .runKey ..) rfl).bind fun _ => by exact .want (x := .pub _) rfl) _) fun _ => .ret _
theorem sane_after {y} (S : Sane D g K recs s.seen) : Sane D g K recs (lefts g i (afterInner D i a y) s).2.seen := by
  unfold afterInner; split
  · rw [Mum.seen]; exacts [S, (Mum.want rfl).bind fun _ => (Mum.want rfl).bind fun _ => .ret _]
  · exact S
  unfold Proc.deposit; split
  swap; · exact S
  rw [runs_then _ (lefts_hash _), Mum.seen]
  exacts [S.cons fun _ => trivial, (Mum.want rfl).bind fun _ => (Mum.want rfl).bind fun _ => .ret _]
theorem sane_fast {k} {r : Request (types G V)} (S : Sane D g K recs s.seen) : Sane D g K recs (lefts g i (a.fast i D l k r) s).2.seen := by
  unfold Proc.fast; split
  swap; · exact S
  split
  · exact S
  rw [runs_then _ (lefts_hash _), Mum.seen]
  · exact S.cons fun _ => trivial
  refine mum_asked.bind fun _ => ?_
  split
  exacts [mum_padded .., .ret _]
theorem sane_reply {r h tags sm list own H} (S : Sane D g K recs s.seen) (td : Tied s.seen a.t (a.sown i) a.th H)
    (em : a.memory = (batchAt D g K recs a.t (a.sown i) H).2) (dp : a.depth = H.length + 1) (lg : Legible D g i a (.reply r h tags sm list own)) :
    Sane D g K recs (lefts g i (a.reply i D l r h tags sm list own) s).2.seen := by
  obtain ⟨l₁, l₂, p, l₃, l₄⟩ := lg
  have S₁ {v} := S.cons (x := .inl (partOf a i h tags sm own)) (v := v) fun _ => .inr ⟨a.th, a.t, a.sown i, H, p, rfl, rfl, td,
    by rw [← em, ← dp]; exact l₃, l₄.imp (fun u => ⟨List.eq_nil_of_length_eq_zero (by omega), u.2⟩) fun u => ⟨by rintro rfl; exact u.1 dp.le, u.2⟩⟩
  rw [reply_eq, runs_then _ (lefts_hash _)]
  split_ifs
  · exact S₁
  rw [runs_then _ left_due]
  split_ifs
  · exact S₁
  rw [runs_then _ (lefts_hash _), lefts, runs_bind, runs_bind]
  refine sane_after ?_
  rw [(mum_inner ..).seen, (mum_coins _).seen]
  exact S₁.cons fun _ => ⟨a.t, .inr ⟨a.sown i, H, td.mono (List.subset_cons_self ..), dp ▸ l₁, dp ▸ l₂⟩⟩
theorem sane_sign {k} {r : Request (types G V)} (S : Sane D g K recs s.seen) : Sane D g K recs (lefts g i (a.sign i D l k r) s).2.seen := by
  unfold Proc.sign; split
  swap; · exact S
  rw [runs_then _ (lefts_hash _), Mum.seen]
  exacts [S.cons fun _ => trivial, (mum_inner ..).bind fun _ => .ret _]
theorem mum_handed (marks) : Mum (a.handed i marks) := Mum.bind (.mapM (fun _ => by exact .want (x := .expects ..) rfl) _) fun _ => .ret _
theorem mum_stop : Mum (a.stop i) := by
  unfold Proc.stop; split
  exacts [.ret _, (Mum.want rfl).bind fun _ => Mum.bind (.mapM (fun _ => by exact .want (x := .runKey ..) rfl) _) fun _ => (Mum.want rfl).bind fun _ => .ret _]
/-- The number of replies of a phase shows in its transcript. -/
theorem depth_at {o t} {b : Phase G} {ts msg} (ne : ts ≠ []) (X : List (Party G → Vals)) (past : List (Broadcast G)) :
    (commons D o t b ts msg X ++ ({ request := (ts, msg) } : Broadcast G) :: past).findIdx (·.request.1 ≠ []) = X.length := by
  induction X with
  | nil => simp [commons, List.findIdx_cons, ne]
  | cons e X ih =>
    have : ((phaseAt D o t b ts msg X).2.log.head?.elim {} fun s => (shape D (phaseAt D o t b ts msg X).2 s.1 e).1).request.1 = [] := by
      cases (phaseAt D o t b ts msg X).2.log.head? with
      | none => rfl
      | some s => simp only [Option.elim, shape]; split_ifs <;> rfl
    rw [commons, List.cons_append, List.findIdx_cons, ih]; simp [this]
end MoulinHelped.Sealed.OnBytes.Core
