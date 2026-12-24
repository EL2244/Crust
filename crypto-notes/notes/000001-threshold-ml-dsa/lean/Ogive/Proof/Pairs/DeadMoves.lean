import Ogive.Proof.Pairs.DeadTail
/-! # Each move, in both runs -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB)
variable {slots : Bool} {Γ : Setting} {α β : Type} {K : Host slots Γ} {b : Prop} {k k' : Keeper slots Γ}
variable (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key)
/-- The places are in order and lie in the range that was asked. -/
def Ranged (start n : ℕ) (l : List Place) : Prop := l.Pairwise (·.1 < ·.1) ∧ ∀ y ∈ l, start ≤ y.1 ∧ y.1 < start + n
theorem picks_ranged {Y : Type} (d₁) (l : Listed Y) (coin : Fin 2 → Key) (start n : ℕ) :
    Leaves (Ranged start n) (picks (f := .pairs slots) (Γ := Γ) A t d₁ l coin start n) := by
  refine Post.prog.map ?_
  induction n generalizing start with
  | zero => exact ⟨.nil, nofun⟩
  | succ n ih =>
    rw [List.range'_succ, List.mapM_cons]
    refine Post.prog.bind (P := fun o => ∀ y ∈ o, y.1 = start) (Post.onto fun o y e => ?_) fun o ho => Post.prog.bind (ih (start + 1)) fun l h => Post.prog.pure ?_
    · cases o <;> cases e; rfl
    have far : ∀ y ∈ l.reduceOption, start ≤ y.1 ∧ y.1 < start + (n + 1) := fun y m => by have := h.2 y m; omega
    cases o with
    | none => exact ⟨h.1, far⟩
    | some y =>
      have e := ho y rfl
      exact ⟨.cons (fun z m => by have := h.2 z m; omega) h.1, List.forall_mem_cons.2 ⟨by omega, far⟩⟩
theorem drop_filter {l : List Place} (h : l.Pairwise (·.1 < ·.1)) {Q : Place → Bool} (down : ∀ a b, a.1 < b.1 → Q b → Q a) :
    ∀ y ∈ l.drop (l.filter Q).length, ∀ z ∈ l.filter Q, z.1 ≠ y.1 := by
  induction h with
  | nil => nofun
  | @cons a l ha _ ih =>
    by_cases c : Q a
    · rw [List.filter_cons_of_pos c]
      exact fun y m => List.forall_mem_cons.2 ⟨(ha y (List.mem_of_mem_drop m)).ne, ih y m⟩
    · rw [List.filter_cons_of_neg c]
      exact fun y _ z m => (c (down a z (ha z (List.mem_filter.1 m).1) (List.mem_filter.1 m).2)).elim
theorem lists_like (h : Like b k k') (d : Hash) : Option.Rel (fun l l' => l' = l.map After.flat ∧ k.lists d = some l) (k.lists d) (k'.lists d) := by
  rw [h.1, Keeper.map_lists]; cases k.lists d; exacts [.none, .some ⟨rfl, rfl⟩]
theorem sim_enterB (d₁ node c coin) : Sim.Opt K (enterB pid S p x d₁ node c coin) (enterB pid S p x d₁ (node.map Node.origin) c coin)
    fun r r' => r' = (r.1, r.2.1, r.2.2.map Node.origin) ∧ (c = some r.2.1 ∨ c = none ∧ r.2.1.kept = fun _ => none) := by
  rcases c with _ | c <;> rcases coin with _ | coin
  · exact Sim.ofail
  · exact Sim.osame (Sim.olift (sim_pieceOf ..)) fun _ => Sim.obind (Sim.otest _) fun _ _ _ => Sim.olift <| (Sim.run _).same fun _ => (Sim.run _).same fun _ =>
      (Sim.mark _).same fun _ => (Sim.mark _).same fun _ => (Sim.op _).same fun _ => (sim_via ..).same fun _ => .ite (fun _ => (Sim.op _).same fun _ =>
        (Sim.op _).same fun _ => (sim_pairOf ..).same fun _ => (Sim.run _).same fun _ => .pure ⟨rfl, .inr ⟨rfl, rfl⟩⟩) fun _ => .pure ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · exact Sim.opure ⟨rfl, .inl rfl⟩
  · exact Sim.ofail
theorem sim_flagsB (plain : K.Plain) (h : Like True k k') (live d₁ start n coin) :
    Sim K (flagsB false A t rest i k live d₁ start n coin) (flagsB true A t rest i k' live d₁ start n coin) (Alike True) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  unfold flagsB; rw [e]
  refine .orElse (h.shut _) <| Sim.obind (Sim.oneed (lists_like h d₁)) fun l _ ⟨e, hl⟩ => ?_
  subst e
  refine Sim.osame ((Sim.oneed' _).mono fun _ _ r => by cases r; exacts [.some ‹_ ∧ _›.1, .none]) fun P =>
    Sim.obind (Sim.olift (sim_seated ..)) fun _ _ _ => Sim.osame ?_ fun live => Sim.obind (Sim.otest _) fun _ _ hs =>
    Sim.obind (sim_enterB ..) fun ⟨first, c, node⟩ _ ⟨e, hc⟩ => ?_
  · rcases live with _ | live
    · rcases coin with _ | coin
      exacts [Sim.ofail, sim_refuse _]
    · exact Sim.opure rfl
  subst e
  refine Sim.olift <| (Sim.run' (picks_ranged A t d₁ l c.coin start n)).bind fun places _ ⟨e, hp⟩ => ?_
  subst e
  refine (Sim.forM fun _ => .mark _).same fun _ => (Sim.run _).same fun κ => (sim_pieceOf ..).same fun y => ?_
  have tame : Tame c (· < start) l.more.sym l.more.gone := by
    have ok := h.2 trivial d₁ l hl
    unfold After.Ok at ok
    rcases hc with e | ⟨e, z⟩ <;> rw [e] at ok hs
    · exact hs.1 ▸ ok
    · dsimp only at z
      exact ⟨fun n c => by simp [ok.1, z] at c, fun n c => by simp [ok.2] at c, fun n e c => by simp [ok.1] at c⟩
  have := (sim_tail A rest l.pid P.S P.p (P.more.string.getD 0) l.more.w plain live
    (places.filter fun z => c.coin = coinWith Γ κ y ∧ z.1 < live.length) places (List.length_filter_le ..) c node l.more.sym l.more.gone
    (U := fun m => m < start ∨ ∃ z ∈ places.filter fun z => c.coin = coinWith Γ κ y ∧ z.1 < live.length, z.1 = m) (U' := (· < start + n))
    (fun z m => ⟨.inr ⟨z, m, rfl⟩, fun e c => by
      have := tame.below z.1 (.inl (by rw [c]; rfl)); have := (hp.2 z (List.mem_filter.1 m).1).1; omega⟩)
    ⟨fun m c => .inl (tame.below m c), tame.gone, tame.dead⟩
    (fun m c => c.elim (fun c => by omega) fun ⟨z, c, e⟩ => e ▸ (hp.2 z (List.mem_filter.1 c).1).2)
    (fun z m => ⟨fun c => c.elim (fun c => by have := (hp.2 z (List.mem_of_mem_drop m)).1; omega) fun ⟨z', c, e⟩ =>
      drop_filter hp.1 (fun _ _ l c => by simp only [decide_eq_true_eq] at c ⊢; exact ⟨c.1, l.trans c.2⟩) z m z' c e, (hp.2 z (List.mem_of_mem_drop m)).2⟩)
    _ fun _ => .rfl).bind (P := fun r r' : (Option (Key × Key) × Bodies) × Keeper slots Γ => r.1 = r'.1 ∧ Like True r.2 r'.2)
    (f := fun r => pure ((first, r.out), k.setList d₁ (some { l with more :=
      { l.more with chain := some { r.c with done := start + n }, node := r.node, sym := r.sym, gone := r.gone } })))
    (j := fun r => pure ((first, r.out), k'.setList d₁ (some { l.map After.flat with more :=
      { l.more.flat with chain := some { r.c with done := start + n }, node := r.node, sym := r.sym, gone := r.gone } }))) fun r r' z => .pure ⟨by rw [z.out], by
        rw [z.c, z.node, z.sym, z.gone]
        exact h.setList d₁ fun _ _ e => by cases e; exact ⟨z.tame.below, z.tame.gone, z.tame.dead⟩⟩
  simp only [LawfulMonad.bind_assoc, pure_bind] at this
  simp only [Bool.false_eq_true, if_false, if_true, pure_bind]
  exact this
/-- The left run tests and refuses, and the right run refuses. -/
theorem sim_refused (plain : K.Plain) (e : Test slots Γ) {R : α → β → Prop} : Sim.Opt K (refuse e) failure R := .of fun t t' ℓ ℓ' T F F' n c _ h => by
  obtain ⟨_, t₁, ℓ₁, n₁, c₁, -, e₁⟩ := ((Idle.op plain (x := .test e) id trivial).bind fun r => Idle.op plain (x := .check (r = false)) id trivial) t ℓ T
  have : (refuse e : OptionT (Code slots Γ) α).run = (op (.test e) >>= fun r => op (.check (r = false))) >>= fun _ => pure none := by
    simp only [refuse, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind]; rfl
  rw [this, ex_bind, e₁, ex_pure]
  exact (h _ _ _ _ _ _ _ .none (n₁.symm.trans n) (c₁ _ c)).trans_eq (ex_pure ..).symm
theorem sim_callB (plain : K.Plain) (h : Like True k k') (d₁ n value) : Sim K (callB k d₁ n value) (callB k' d₁ n value) (Alike True) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  unfold callB; rw [e]
  refine .orElse (h.shut _) <| Sim.obind (Sim.oneed (lists_like h d₁)) fun l _ ⟨e, hl⟩ => ?_
  subst e
  refine Sim.osame ((Sim.oneed' _).mono fun _ _ r => by cases r; exacts [.some ‹_ ∧ _›.1, .none]) fun P => Sim.obind (Sim.oneed' _) fun c _ ⟨e, hc⟩ => ?_
  subst e
  have ok := h.2 trivial d₁ l hl
  unfold After.Ok at ok; rw [hc] at ok
  dsimp only [After.flat]
  rcases hk : c.kept n with _ | y
  · rcases hg : l.more.gone n with _ | y
    · exact Sim.ofail
    obtain ⟨e, hs⟩ := ok.gone n (by rw [hg]; rfl)
    rw [hs]
    by_cases u : y.sent ∧ y.flag
    · have := sim_refused (α := Option Resp × Keeper slots Γ) plain (.shown l.pid P.S c.d (.inr e) n value)
        (R := fun r r' : Option Resp × Keeper slots Γ => r.1 = r'.1 ∧ Like True r.2 r'.2)
      refine cast (congrArg (Sim.Opt K · _ _) ?_) this
      simp only [Option.orElse_none, HOrElse.hOrElse, OrElse.orElse, need_some, test, if_pos u, Option.elim_some, refuse, LawfulMonad.bind_assoc]
      rfl
    · simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse_none, need_some, test, if_neg u]
      exact Sim.ofail
  · have : openOnly l.more.sym n = l.more.sym n := by
      rcases hs : l.more.sym n with _ | _ | e <;> simp only [openOnly, hs]
      · rfl
      · rfl
      · rw [ok.dead n e hs] at hk; cases hk
    rw [this]
    refine Sim.obind (Sim.oneed (R := Eq) (.some rfl)) fun _ _ e => e ▸ Sim.obind (Sim.otest _) fun _ _ _ => Sim.obind (R := fun _ _ => True) ?_ fun _ _ _ =>
      Sim.osame (Sim.olift (sim_response ..)) fun _ => Sim.opure ⟨rfl, (h.shut _).release _⟩
    cases l.more.sym n
    exacts [(Sim.otest _).mono fun _ _ r => by cases r; exacts [.some trivial, .none], sim_refuse _]
theorem sim_flagsA (h : Like False k k') (d₁ start n coin) :
    Sim K (flagsA A t rest i k d₁ start n coin) (flagsA A t rest i k' d₁ start n coin) (Alike False) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  unfold flagsA; rw [e]
  refine .orElse (h.shut _) <| Sim.obind (Sim.oneed (lists_like h d₁)) fun l _ ⟨e, hl⟩ => ?_
  subst e
  exact Sim.osame ((Sim.oneed' _).mono fun _ _ r => by cases r; exacts [.some ‹_ ∧ _›.1, .none]) fun P => Sim.obind (Sim.otest _) fun _ _ _ =>
    Sim.obind (Sim.olift (sim_seated ..)) fun _ _ _ => Sim.osame (sim_enterA ..) fun _ => Sim.olift <| (Sim.run _).same fun _ => (Sim.run _).same fun _ =>
    (sim_bodiesA ..).same fun _ => .pure ⟨rfl, h.setList d₁ nofun⟩
end Ogive.Pairs.Sym.Flat
