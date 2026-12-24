import Ogive.Proof.Three.RealRel
/-! # Commit, Open and Take on both sides -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {σ : State Γ}

variable (g a x₀ σ) in
/-- The results of a step of the keeper i on both sides. -/
def Fits (i : Γ.Party) (L : α × Keeper Γ) (R : (α × Clerk.Desk Γ) × Books Γ × Extra Γ) : Prop :=
  R.2.2.odd ∨ L.1 = R.1.1 ∧ R.1.2 = strip L.2 ∧ Rel g a x₀ R.2.1 R.2.2 { σ with keepers := update σ.keepers i L.2 }
theorem holds_iff (p c : Fin 3) : Form.three.Holds p c ↔ c ≠ p + 1 := by unfold Form.Holds; revert p c; decide
theorem partners_iff (p l : Fin 3) : Form.three.Partners p l ↔ ¬ l = p := by
  simp only [Form.Partners, holds_iff]; revert p l; decide
theorem ev_if {Z : Type} {V : Z → Type} (G : (z : Z) → V z) {c : Prop} {d : Decidable c} (x y : Prog Z V α) :
    eval G (@ite _ c d x y) = @ite _ c d (eval G x) (eval G y) := by cases d <;> rfl
theorem on_ask (h : (x : Op Γ) → α → x.Reply × α) (x : Op Γ) (t : α) : onHost (α := no_index x.Reply) h (Clerk.ask x) t = h x t := rfl
/-- An entry of another party is not changed. -/
theorem upd_other {ι β : Type} {d : DecidableEq (Γ.Party × ι)} {i j : Γ.Party} (h : j ≠ i) (f : Γ.Party × ι → β) (x y : ι) (v : β) :
    update f (i, x) v (j, y) = f (j, y) := upd_ne (fun e => h (congrArg Prod.fst e)) ..
theorem upd_key {ι β : Type} {d : DecidableEq (Γ.Party × ι)} {i : Γ.Party} {x y : ι} (h : y ≠ x) (f : Γ.Party × ι → β) (v : β) :
    update f (i, x) v (i, y) = f (i, y) := upd_ne (fun e => h (congrArg Prod.snd e)) ..
/-- No check failed, and the digests stand. -/
def Calmly (e e' : Extra Γ) : Prop := e'.Fine ∧ e'.digs = e.digs ∧ e'.lbs = e.lbs
theorem ev_open {i pid b K cm sum Q x} (fine : e.Fine) (seat : β.seat i pid = some Q) (sent : β.sent (i, pid, b) = some (K, x)) :
    let V := vaultOn a x₀ g (.open i pid b K cm sum) (β, e); let ct := contentOf (ora g) pid Q.S b K cm sum
    (x.1 ≠ cm Q.p → V = (none, β, e)) ∧ (x.1 = cm Q.p → V = (none, β, { e with odd := True }) ∨ ∃ e', Calmly e e' ∧
      V = (some (ct, eval (ora g) (gated i Q pid b K ct)), { β with opens := update β.opens (i, pid, b) (some ⟨K, cm, sum, ct⟩) }, e')) := by
  simp only [vault_fine _ _ _ _ _ _ fine, step, seat, Option.elim_some, «open», sent, Option.map_some, Option.some.injEq]
  refine ⟨fun m => by rw [if_neg m]; rfl, fun m => ?_⟩
  rw [if_pos m, eval_bind, eval_bind, eval_run, eval_H, eval_ite,
    show seen0 g (.inr (.inl (.content pid Q.S b K cm sum))) = contentOf (ora g) pid Q.S b K cm sum from rfl]
  split_ifs
  · rw [eval_bind, eval_sec, eval_map]; generalize eval (plainAns g) (complete ..) = w
    exact .inr ⟨{ e with plan := update e.plan (pid, b) (some (K, w)) }, ⟨⟨fine.1, fine.2⟩, rfl, rfl⟩, by simp only [plainAns]⟩
  · exact .inr ⟨_, ⟨fine, rfl, rfl⟩, rfl⟩
  · exact .inl rfl
theorem Kept.commit {i k pid b K e'} (h : Kept g β e i k) (calm : Calmly e e') :
    Kept g { β with sent := update β.sent (i, pid, b) (some (K, ownCell (ora g) i pid b K)) } e' i (k.setBlock (pid, b) (some (.committed K))) := by
  refine ⟨h.pools, fun pid' b' K' y => ?_, fun pid' b' K' cm sum ct y => ?_, (h.congr (β' := β) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => by rw [calm.2.1]) fun _ => by rw [calm.2.2]).lists⟩ <;> simp only [Keeper.setBlock] at y <;> by_cases c : (pid', b') = (pid, b)
  · rw [c, upd_self] at y; cases y; cases c; exact upd_self ..
  · rw [upd_ne c] at y; exact (upd_key c ..).trans (h.committed _ _ _ y)
  · rw [c, upd_self] at y; cases y
  · rw [upd_ne c] at y; exact h.opened _ _ _ _ _ _ y
variable (h : Rel g a x₀ β e σ) (i : Γ.Party) (pid : Hash) (b K : ℕ)
include h
theorem fits_commit : Fits g a x₀ σ i (eval (ora g) (Ogive.commit a.2 i (σ.keepers i) pid b K))
    (onHost (vaultOn a x₀ g) (Clerk.commit i (strip (σ.keepers i)) pid b K) (β, e)) := by
  have kept := h.kept i
  by_cases c : ∃ P, (σ.keepers i).pools pid = some P ∧ P.Room b K
  swap
  · rw [eval_commit_none _ _ _ _ _ fun P x y => c ⟨P, x, y⟩, Clerk.commit, show (strip (σ.keepers i)).pools pid = (σ.keepers i).pools pid from rfl,
      Option.filter_eq_none_iff.2 fun P x => by rw [decide_eq_true_eq]; exact fun y => c ⟨P, x, y⟩]
    exact .inr ⟨rfl, rfl, h.quiet kept⟩
  obtain ⟨P, hP, room⟩ := c
  obtain ⟨-, J, seat⟩ := kept.pools pid P hP
  have k₁ := kept.setPool (P' := { P with next := b + K }) hP ⟨rfl, rfl, rfl, rfl⟩
  have frame {k'} (own : Kept g β e i k') : Rel g a x₀ β { e with next := update e.next (i, pid) (b + K) } { σ with keepers := update σ.keepers i k' } :=
    h.update h.fine rfl rfl rfl h.empty (fun j _ => (h.kept j).congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
      (own.congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  rw [eval_commit _ _ _ _ _ hP room, Clerk.commit, show (strip (σ.keepers i)).pools pid = some P from hP, Option.filter_some,
    if_pos (by rw [decide_eq_true_eq]; exact room), Option.elim_some, on_map, on_ask, vault_fine _ _ _ _ _ _ h.fine]
  simp only [step, seat, Option.elim_some, commit, drawnOf, plain, Bool.false_eq_true, if_false, false_and, eval_bind, eval_sec, plainAns, eval_elim, eval_pure,
    eval_each, eval_ite, eval_run, blind_drawn]
  cases padsOf K (ownCell (ora g) i pid b K).2 with
  | none => exact .inr ⟨rfl, (strip_setPool ..).symm, frame k₁⟩
  | some pad =>
    simp only [Option.elim_some, bare, ← holds_iff]
    cases v : ownValues (ora g) a.2 pid P b K with
    | none =>
      obtain ⟨t, v⟩ := whole_eq_none.1 v
      rw [if_pos ⟨t, whole_eq_none.1 v⟩]
      exact .inr ⟨rfl, by rw [← strip_setPool, ← strip_drop]; rfl, frame (k₁.drop pid)⟩
    | some v' =>
      have v (t c) := whole_eq_some.1 (whole_eq_some.1 v t) c
      simp only [v, reduceCtorEq, exists_false, if_false, Option.getD_some, Option.elim_some]
      exact .inr ⟨rfl, by rw [← strip_setPool, ← strip_setBlock], h.update h.fine rfl rfl rfl h.empty (fun j ne => (h.kept j).congr rfl (fun _ => upd_other ne ..)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) (k₁.commit ⟨h.fine, rfl, rfl⟩)⟩
theorem fits_open (cm sum) : Fits g a x₀ σ i (eval (ora g) (Ogive.open i (σ.keepers i) pid b K cm sum))
    (onHost (vaultOn a x₀ g) (Clerk.open i (strip (σ.keepers i)) pid b K cm sum) (β, e)) := by
  have kept := h.kept i
  have no : Fits (α := Option (Salt × (Fin 3 → Salt))) g a x₀ σ i (none, (σ.keepers i).setBlock (pid, b) none) ((none, (strip (σ.keepers i)).setBlock (pid, b) none), β, e) :=
    .inr ⟨rfl, (strip_setBlock ..).symm, h.quiet (kept.setBlock_none _)⟩
  simp only [Clerk.open, on_orElse, on_optionBind, on_test, on_mk, on_ask, on_optionPure]
  by_cases c : ((σ.keepers i).pools pid).isSome ∧ (σ.keepers i).blocks (pid, b) = some (.committed K) ∧ sum = below K sum
  swap
  · rw [eval_open_none _ _ _ _ fun P x y => c ⟨by rw [x]; rfl, y.1, y.2.1⟩, if_neg (by exact c)]; exact no
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 c.1
  obtain ⟨-, J, seat⟩ := kept.pools pid P hP
  rw [if_pos (by exact c), Option.elim_some]
  have ev := ev_open (g := g) (a := a) (x₀ := x₀) (cm := cm) (sum := sum) h.fine seat (kept.committed _ _ _ c.2.1)
  by_cases m : (ownCell (ora g) i pid b K).1 = cm P.p
  swap
  · rw [eval_open_none _ _ _ _ fun P' x y => m (by cases hP.symm.trans x; exact y.2.2.symm), ev.1 m]; exact no
  rw [eval_open _ _ _ _ hP ⟨c.2.1, c.2.2, m.symm⟩]
  rcases ev.2 m with ev | ⟨e', calm, ev⟩ <;> rw [ev]
  · exact .inl trivial
  have fit (e' : Extra Γ) (f : e'.Fine) (d : e'.digs = e.digs) (l : e'.lbs = e.lbs) : Rel g a x₀
      { β with opens := update β.opens (i, pid, b) (some ⟨K, cm, sum, contentOf (ora g) pid P.S b K cm sum⟩) } e'
      { σ with keepers := update σ.keepers i ((σ.keepers i).setBlock (pid, b) (some (.opened K cm sum (contentOf (ora g) pid P.S b K cm sum)))) } := by
    refine h.update f rfl rfl rfl (l ▸ h.empty) (fun j ne => (h.kept j).congr rfl (fun _ => rfl) (fun _ => upd_other ne ..)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [d]) fun _ => by rw [l]) ⟨kept.pools, fun pid' b' K' y => ?_, fun pid' b' K' cm sum ct y => ?_,
        (kept.congr (β' := β) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [d]) fun _ => by rw [l]).lists⟩ <;>
      simp only [Keeper.setBlock] at y <;> by_cases c : (pid', b') = (pid, b)
    · rw [c, upd_self] at y; cases y
    · rw [upd_ne c] at y; exact kept.committed _ _ _ y
    · rw [c, upd_self] at y; cases y; cases c; exact upd_self ..
    · rw [upd_ne c] at y; exact (upd_key c ..).trans (kept.opened _ _ _ _ _ _ y)
  have reply : (eval (ora g) (sdOf i pid b K) + ∑ l, (if Form.three.Partners P.p l then gateOf (ora g) (P.S l) i (contentOf (ora g) pid P.S b K cm sum) else 0),
      fun l => if Form.three.Partners P.p l then gateOf (ora g) i (P.S l) (contentOf (ora g) pid P.S b K cm sum) else 0) =
      eval (ora g) (gated i (bare P J) pid b K (contentOf (ora g) pid P.S b K cm sum)) := by
    simp only [gated, eval_bind, eval_each, eval_pure, partners_iff, ite_not, gateOf, bare]
    refine congrArg₂ _ (congrArg _ (sum_congr rfl fun l _ => ?_)) (funext fun l => ?_) <;> exact Eq.symm ((ev_if (ora g) ..).trans rfl)
  exact .inr ⟨congrArg some reply, (strip_setBlock ..).symm, fit _ calm.1 calm.2.1 calm.2.2⟩
omit h in
theorem sums_eq (S : Seats Γ) (cm sum sd) : sums K cm sum (fun l => ora g (pt (.commit pid b K (S l) (sd l)))) =
    (takenPads (ora g) pid S b K cm sd).map fun pad t => Γ.ρ.opened (sum t - Form.three.add fun l => pad l t) := by
  unfold sums
  cases p : takenPads (ora g) pid S b K cm sd with
  | none =>
    obtain ⟨l, p⟩ := whole_eq_none.1 p
    refine if_neg fun c => ?_
    dsimp only at p; rw [if_pos (c l).1] at p
    have := (c l).2; rw [p] at this; cases this
  | some pad =>
    have p (l) := whole_eq_some.1 p l
    have q (l) : (ora g (pt (.commit pid b K (S l) (sd l)))).1 = cm l ∧ padsOf K (ora g (pt (.commit pid b K (S l) (sd l)))).2 = some (pad l) := by
      have := p l; dsimp only at this; split_ifs at this with c; exact ⟨c, this⟩
    rw [if_pos fun l => ⟨(q l).1, by rw [(q l).2]; rfl⟩]
    simp only [(q _).2, Option.getD_some, Option.map_some]
theorem fits_take (sd) : Fits g a x₀ σ i (eval (ora g) (takeBlock (σ.keepers i) pid b K sd))
    (onHost (vaultOn a x₀ g) (Clerk.take i (strip (σ.keepers i)) pid b K sd) (β, e)) := by
  have kept := h.kept i
  have no : Fits (α := Option Unit) g a x₀ σ i (none, (σ.keepers i).setBlock (pid, b) none) ((none, (strip (σ.keepers i)).setBlock (pid, b) none), β, e) :=
    .inr ⟨rfl, (strip_setBlock ..).symm, h.quiet (kept.setBlock_none _)⟩
  simp only [Clerk.take, on_orElse, on_optionBind, on_need, show (strip (σ.keepers i)).pools = (σ.keepers i).pools from rfl,
    show (strip (σ.keepers i)).blocks = (σ.keepers i).blocks from rfl]
  cases hP : (σ.keepers i).pools pid with
  | none => rw [eval_takeBlock_none _ _ _ _ (.inl hP)]; exact no
  | some P =>
  rw [Option.elim_some]
  by_cases c : ∃ cm sum ct, (σ.keepers i).blocks (pid, b) = some (.opened K cm sum ct)
  swap
  · rw [eval_takeBlock_none _ _ _ _ (.inr fun cm sum ct y => c ⟨cm, sum, ct, y⟩)]
    split
    · rename_i K' cm sum ct y
      simp only [on_optionBind, on_test]
      rw [if_neg fun m : K' = K => c ⟨cm, sum, ct, m ▸ y⟩]; exact no
    · exact no
  obtain ⟨cm, sum, ct, c⟩ := c
  obtain ⟨-, J, seat⟩ := kept.pools pid P hP
  rw [eval_takeBlock _ _ _ _ hP c]
  simp only [c, on_optionBind, on_test, if_true, Option.elim_some, on_mk, on_ask, on_optionPure, vault_fine _ _ _ _ _ _ h.fine, step, seat,
    kept.opened _ _ _ _ _ _ c, take, eval_bind, eval_each, eval_open', eval_H, bare, sums_eq]
  have fit (l) (e' : Extra Γ) (f : e'.Fine) (d : e'.digs = e.digs) (s : e'.lbs = e.lbs) {k'} (own : Kept g β e i k') :
      Rel g a x₀ { β with asked := l } e' { σ with keepers := update σ.keepers i k' } :=
    h.update f rfl rfl rfl (s ▸ h.empty) (fun j _ => (h.kept j).congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by rw [d]) fun _ => by rw [s]) (own.congr rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by rw [d]) fun _ => by rw [s])
  cases takenPads (ora g) pid P.S b K cm sd with
  | none => exact .inr ⟨rfl, (strip_setBlock ..).symm, fit _ _ h.fine rfl rfl (kept.setBlock_none _)⟩
  | some pad =>
    simp only [Option.map_some, Option.elim_some]
    split_ifs
    · simp only [eval_pure, Option.elim_some]
      exact .inr ⟨rfl, by rw [strip_release, strip_setBlock]; rfl, fit _ _ (by exact h.fine) (by rfl) (by rfl) ((kept.setBlock_none _).release _)⟩
    · exact .inl trivial
end Ogive.Three.Proof.RealStep
