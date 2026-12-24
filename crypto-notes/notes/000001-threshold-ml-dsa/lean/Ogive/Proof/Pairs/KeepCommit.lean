import Ogive.Proof.Pairs.KeepCommitValue
/-! # Commit keeps the invariant -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ₀ : Pairs.State slots Γ} {σ : State slots Γ} {t t' : Shadow (.pairs slots) Γ} {i : Γ.Party} {k : Keeper slots Γ} {pid : Hash} {b K : ℕ} {P : Pool slots Γ}

/-! ## A party of A -/
theorem commitA_acts {D : Keeper slots Γ → Act slots Γ → Prop} (h₁ : ∀ k pid P b K, D k (.commit pid P b K)) (h₂ : ∀ k pid P n, D k (.advance pid P n))
    (h₃ : ∀ k pid, D k (.drop pid)) :
    Leaves (fun r => Acts D k r.2) (commitA a.2 i pid k b K) := by
  refine Post.prog.bind (commit_commits a.2 i k pid b K) fun ⟨r, k'⟩ h => ?_
  have e : Acts D k k' := by
    rcases h with ⟨-, rfl⟩ | ⟨P, o, -, ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩⟩
    · exact .refl
    · exact .one o (h₁ ..)
    · exact .one (m := .advance pid P (b + K)) ⟨o.1, o.2.2.2.trans (Nat.le_add_right ..)⟩ (h₂ ..)
    · exact .step (.drop pid) (.one (m := .advance pid P (b + K)) ⟨o.1, o.2.2.2.trans (Nat.le_add_right ..)⟩ (h₂ ..)) trivial (h₃ ..)
  dsimp only; split
  · exact Post.skip (L := .prog) fun _ => Post.skip fun _ => e
  · exact e
theorem commitA_none (h : ∀ P, k.pools pid = some P → ¬ P.Room b K) : eval g (commitA a.2 i pid k b K) = (none, k) := by
  rw [commitA, eval_bind, eval_commit_none g a.2 i k pid h]; rfl

/-! ## A party of B -/
/-- An earlier commitment of the party lies before the counter. -/
theorem made_before (I : Blocks a s g v ℓ σ t) (hP : (σ.keepers i).pools pid = some P) (room : P.Room b K) {S p b' K'}
    (m : .make (.com pid S p b' K') ∈ ℓ) (e : S p = i) : 1 ≤ K' ∧ b' + K' ≤ b := by
  obtain ⟨-, k, past⟩ := I.made pid S p b' K' m
  have : ¬ P.next ≤ b' + K' - 1 := fun n => past (b' + K' - 1) (by omega) (.inr ⟨P, e ▸ hP, n⟩)
  have := room.2.2.1
  exact ⟨k, by omega⟩
/-- The first five calls of a Commit at B. -/
abbrev begun (g : Table slots Γ) (i : Γ.Party) (pid : Hash) (P : Pool slots Γ) (b K : ℕ) (ℓ : Trace slots Γ) : Trace slots Γ :=
  .make (.com pid P.S P.p b K) :: .mark (.token i (g (onH (.token pid b K i))) pid b K) :: .pub (onH (.token pid b K i)) :: .mark (.seat pid P.S) ::
    .check (P.S P.p = i ∧ (InB i ↔ groupOf P.p = hidden Γ)) :: ℓ
/-- The trace has grown by looks alone. -/
def Looked (ℓ ℓ' : Trace slots Γ) : Prop := ℓ ⊆ ℓ' ∧ ∀ x ∈ ℓ', x ∈ ℓ ∨ ∃ b, x = .look b
theorem Looked.refl : Looked ℓ ℓ := ⟨fun _ => id, fun _ => .inl⟩
theorem Looked.cons (h : Looked ℓ ℓ') (b) : Looked ℓ (.look b :: ℓ') :=
  ⟨fun _ m => List.mem_cons_of_mem _ (h.1 m), fun x m => (List.mem_cons.1 m).elim (fun e => .inr ⟨b, e⟩) (h.2 x)⟩
theorem good_commit (h : Good a s g v σ₀ (σ, t) ℓ) (key : σ.key = some rest) (c : Clean ℓ g v) (c' : Clean ℓ' g v) (hB : InB i)
    (hP : (σ.keepers i).pools pid = some P) (room : P.Room b K) (l : Looked (begun g i pid P b K ℓ) ℓ') {k' : Keeper slots Γ}
    (acts : Acts (Deed a s rest g v ℓ' (σ.put i k') t' i) (σ.keepers i) k') (past : ∀ j < b + K, k'.Past pid j)
    (table : t'.table = (grown g t [onH (.token pid b K i)]).table) (sent : ∀ x ≠ (i, pid, b), t'.sent x = t.sent x)
    (opens : t'.opens = t.opens) (ready : t'.ready = t.ready) (count : t'.tosses = t.tosses) : Good a s g v ((σ.put i k').read s v) (σ.put i k', t') ℓ' := by
  have I := h.inv rest key
  obtain ⟨pooled, own, -, -⟩ := I.pools.pool i pid P hP
  have sub : ℓ ⊆ ℓ' := fun x m => l.1 (by simp [m])
  refine h.frame key c.sound c' ⟨sub, fun x m => ?_, acts_update (A := Deed a s rest g v ℓ' _ t') acts, fun _ => .inl, Finset.Subset.refl _,
    fun pid' S p b' K' m => sent _ fun e => ?_, opens ▸ List.Subset.refl _, fun _ _ m => .inl (opens ▸ m), ready ▸ List.Subset.refl _, .inl count, .inl rfl,
    fun _ _ => id, fun _ _ => .inl⟩ rfl (h.table.grow (l := [onH (.token pid b K i)]) (fun z => congrFun table z) fun z => ?_) rfl rfl
  · rcases l.2 x m with m | ⟨_, rfl⟩
    swap; · exact .inr trivial
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | m
    · refine .inr ⟨⟨⟨(seated_inB pooled.1).1 (own ▸ hB), l.1 (by simp), l.1 (by rw [own]; simp)⟩, room.1, fun j hj => ?_⟩, fun b' K' m => ?_⟩
      · simp only [own, update_self]
        exact past j hj
      · rcases l.2 _ m with m | ⟨_, m⟩
        swap; · cases m
        simp only [List.mem_cons, reduceCtorEq, false_or, Op.make.injEq, Hd.com.injEq, true_and] at m
        exact m.elim (fun e => .inl ⟨e.1.symm, e.2.symm⟩) fun m => .inr (.inr (made_before I.blocks hP room m own).2)
    · exact .inr ⟨l.1 (by simp), rfl⟩
    · exact .inr trivial
    · exact .inr (pooled.mono sub)
    · exact .inr trivial
    · exact .inl m
  · obtain ⟨e', rfl, rfl⟩ : S p = i ∧ pid' = pid ∧ b' = b := by simpa using e
    have := made_before I.blocks hP room m e'; omega
  · refine ⟨fun m => (l.2 _ m).elim (fun m => ?_) nofun, fun m => l.1 ?_⟩
    · simpa using m
    · simpa using m
theorem tri_commitB (h : Good a s g v σ₀ (σ, t) ℓ) (key : σ.key = some rest) (c : Clean ℓ g v) (hB : InB i)
    (hP : (σ.keepers i).pools pid = some P) (room : P.Room b K) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (commitB i pid (σ.keepers i) b K t) ℓ fun r ℓ' =>
      r.1 = commitOf a.2 s v (σ.keepers i) pid P b K ∧ Good a s g v ((σ.put i r.1.2).read s v) (σ.put i r.1.2, r.2) ℓ' := by
  have I := h.inv rest key
  obtain ⟨pooled, own, -, -⟩ := I.pools.pool i pid P hP
  have hp := (seated_inB pooled.1).1 (own ▸ hB)
  have old {S p} (m : .make (.com pid S p b K) ∈ ℓ) (e : S p = i) : False := by have := made_before I.blocks hP room m e; omega
  have snd := I.pools.sound i
  have o₁ : (Keeper.Act.advance pid P (b + K)).Ok (σ.keepers i) := ⟨hP, room.2.2.1.trans (Nat.le_add_right ..)⟩
  have o₂ : (Keeper.Act.commit pid P b K).Ok (σ.keepers i) := ⟨hP, room.1, room.2.1, room.2.2.1⟩
  have good := fun ℓ' t' c' l k' => good_commit (ℓ' := ℓ') (t' := t') h key c c' hB hP room l (k' := k')
  rw [commitB, hP, Option.filter_some, if_pos (decide_eq_true (p := 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J) room), Option.elim_some]
  refine tri_codeBind.2 (tri_codeBind.2 (tri_check.2 ⟨⟨⟨own, iff_of_true hB hp⟩, trivial⟩, fun c₁ => tri_mark.2 ⟨⟨⟨pooled.1, fun S' m => ?_⟩, trivial⟩, fun c₂ => ?_⟩⟩))
  · exact Pooled.unique c (I.pools.seat pid S' (by simpa using m)) pooled
  refine tri_codeBind.2 (safe_run (noDraw_H _) c₂ (fun z m => by cases List.mem_singleton.1 m; trivial) fun c₃ => ?_)
  refine tri_codeBind.2 (tri_mark.2 ⟨⟨fun pid' b' K' m => ?_, trivial⟩, fun c₄ => ?_⟩)
  · obtain ⟨x, e⟩ := I.blocks.token _ _ _ _ _ (show Has ℓ (.token i (g (onH (.token pid b K i))) pid' b' K') by simpa [Ogive.H] using m)
    have := c₃.token (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))) (List.mem_append_left _ (List.mem_singleton_self _)) e
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have proper {ℓ'} (l : Looked (begun g i pid P b K ℓ) ℓ') : Proper ℓ' g (.com pid P.S P.p b K) := ⟨hp, l.1 (by simp), l.1 (by rw [own]; simp)⟩
  refine tri_codeBind.2 (tri_op.2 ⟨⟨fun _ m => old (by simpa [Ogive.H] using m) own, ⟨hp, by simp, own ▸ List.mem_cons_self⟩, fun l ct m => ?_⟩, fun c₅ => ?_⟩)
  · obtain ⟨-, -, -, S, p, _, _, e, -, -, -, m⟩ := I.blocks.opens _ _ _ _ _ _ (show Has ℓ (.opens (P.S P.p) l pid b K ct) by simpa [Ogive.H] using m)
    exact (old m.1 (e.trans own)).elim
  have l₀ : Looked (begun g i pid P b K ℓ) (begun g i pid P b K ℓ) := .refl
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, fun x m => ?_, List.mem_cons_self⟩, fun c₆ => ?_⟩)
  · simp only [Look.reads, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨_, -, rfl⟩
    exacts [proper l₀, (proper l₀).2.1]
  have l₁ := l₀.cons (.sent pid P.S P.p b K)
  refine tri_elim.2 ⟨fun e => ⟨by simp only [commitOf, show ((Look.sent pid P.S P.p b K).view a.2 s v).2 = none from e]; rfl,
    good _ _ c₆ l₁ _ (.one o₁ trivial) (fun _ => advance_past snd o₁) rfl (fun _ _ => rfl) rfl rfl rfl⟩, fun parts e => ?_⟩
  replace e : ((Look.sent pid P.S P.p b K).view a.2 s v).2 = some parts := e
  refine tri_codeBind.2 ((tri_each (fun _ t' ℓ' => t' = grown g t [onH (.token pid b K i)] ∧ Looked (begun g i pid P b K ℓ) ℓ' ∧ Clean ℓ' g v)
    (fun j y => y = true ↔ j.val < K ∧ (Look.fails pid P.S (b + j)).view a.2 s v = true) (fun j t' ℓ' ⟨e, l, c'⟩ => tri_ite.2 ⟨fun m => tri_op.2
      ⟨⟨trivial, fun x u => by cases List.mem_singleton.1 u; exact (proper l).2.1, trivial⟩, fun c'' => ⟨(and_iff_right m).symm, e, l.cons _, c''⟩⟩,
      fun m => tri_codePure.2 ⟨by simp [m], e, l, c'⟩⟩) ⟨rfl, l₁, c₆⟩).mono fun ⟨bad, t'⟩ ℓ' ⟨R, e', l, c'⟩ => ?_)
  dsimp only at R e'; subst e'
  have fails : (∃ j, bad j = true) ↔ SomeFails a.2 s v pid P.S b K := exists_congr R
  refine tri_ite.2 ⟨fun m => ⟨by simp only [commitOf, e, Option.elim_some, if_pos (fails.1 m)],
    good _ _ c' l _ (.step (.drop pid) (.one o₁ trivial) trivial trivial) (fun _ j => (advance_past snd o₁ j).act (m := .drop pid) trivial) rfl (fun _ _ => rfl) rfl rfl rfl⟩, fun m => ?_⟩
  replace m := mt fails.2 m
  have sent {ℓ'' t''} (l : Looked (begun g i pid P b K ℓ) ℓ'') (u : t''.sent (i, pid, b) = some ((v (.com pid P.S P.p b K)).1, parts)) :
      Sent a s v ℓ'' t'' pid P.S P.p b K := ⟨l.1 List.mem_cons_self, ⟨parts, e, own ▸ u⟩, fun j hj =>
    Bool.eq_false_iff.2 fun w => m ⟨⟨j, hj.trans_le room.2.1⟩, hj, w⟩⟩
  refine tri_codeBind.2 (tri_modify.2 ?_)
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, fun x u => ?_, hp⟩, fun c'' => ⟨by simp only [commitOf, e, Option.elim_some, if_neg m]; rfl, ?_⟩⟩)
  · simp only [Look.reads, List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl
    · exact (proper l).2.1
    · exact ⟨own ▸ hB, fun w => succ_ne _ ((hp ▸ group_mate P.p).symm.trans ((seated_inB pooled.1).1 w))⟩
  exact good _ _ c'' (l.cons _) _ (.one o₂ fun _ => sent (l.cons _) (update_self ..))
    (fun _ => commit_past snd o₂) rfl (fun _ x => update_of_ne x ..) rfl rfl rfl
theorem keepsCommit : KeepsCommit := by
  rintro slots Γ a s g v hs (_ | (_ | _ | _ | ⟨i, pid, b, K⟩ | _ | _ | _ | _ | _)) σ₀ ⟨σ, t⟩ ℓ p h c <;> try exact p.elim
  refine safe_at (σ := σ) (t := t) (i := i) (step := fun k => if InB i then commitB i pid k b K else run (commitA a.2 i pid k b K)) ?_
  have idle (k : σ.key = none) (P) (e : (σ.keepers i).pools pid = some P) : False := by rw [(h.idle k).2.2.1 i] at e; cases e
  have n : NoDraw (commitA a.2 i pid (σ.keepers i) b K) := by
    refine noDraw_bind (noDraw_commit ..) ?_
    rintro ⟨r, k'⟩
    dsimp only; split
    exacts [noDraw_bind (noDraw_stream _ _ _ _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial, trivial]
  refine tri_ite.2 ⟨fun hB => ?_, fun hA => keeps_run (i := i) (step₀ := fun k => Pairs.commit pid a.2 i k b K) h c (commitA_real ..) n (fun z m => ?_)
    (fun k => congrArg Prod.snd (commitA_none fun P e => (idle k P e).elim)) fun rest k c' => leaves_eval (commitA_acts (fun _ _ _ _ _ w => (hA w).elim)
      (fun _ _ _ _ => trivial) fun _ _ => trivial) g⟩
  swap
  · rcases k : σ.key with _ | rest
    · have e : (σ.keepers i).pools pid = none := Option.eq_none_iff_forall_ne_some.2 (idle k)
      simp [commitA, Ogive.commit, e] at m
    · exact (askable_commitA hA (fun pid P e => let x := (h.inv rest k).pools.pool i pid P e; ⟨x.1.1, x.2.1⟩) ..).asked g z m
  have e₀ : eval g (reply₀ a (some s) (.inr (.commit i pid b K)) σ₀) = ((eval g (commitA a.2 i pid (σ.keepers i) b K)).1,
      (σ.put i (eval g (commitA a.2 i pid (σ.keepers i) b K)).2).read s v) := by
    have e' : Pairs.commit pid a.2 i ((σ.read s v).keepers i) b K = _ := commitA_real a.2 i pid (σ.keepers i) b K (After.read v)
    refine (eval_at σ₀ fun k => Pairs.commit pid a.2 i k b K).trans ?_
    rw [read_put, h.read]; dsimp only; rw [e', eval_map]
  rw [e₀]
  by_cases r : ∃ P, (σ.keepers i).pools pid = some P ∧ P.Room b K
  · obtain ⟨P, hP, room⟩ := r
    rcases k : σ.key with _ | rest
    · exact (idle k P hP).elim
    obtain ⟨pooled, own, -, toss⟩ := (h.inv rest k).pools.pool i pid P hP
    rw [eval_commitA (s := s) hs hP room own toss ((seated_inB pooled.1).1 (own ▸ hB))]
    exact (tri_commitB h k c hB hP room).mono fun r _ ⟨e, x⟩ => ⟨congrArg Prod.fst e, e ▸ x⟩
  · have e : ((σ.keepers i).pools pid).filter (fun P => 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J) = none :=
      Option.filter_eq_none_iff.2 fun P e w => r ⟨P, e, of_decide_eq_true (p := 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J) w⟩
    rw [commitA_none fun P e w => r ⟨P, e, w⟩, commitB, e]
    exact ⟨rfl, by have := h; rw [h.read] at this; simpa only [put_self] using this⟩
end Ogive.Pairs.Sym
