import Common.Channels.Proof.IdealBoard
/-! # The messages after a step: acts one by one, against the board that holds them all -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  {i : τ.Id} {b b' : Board ρ} {loc : τ.Id → Γ.Local}

theorem Tied.like (h : Tied loc b) (e : b.vowed = b'.vowed ∧ b.counted = b'.counted ∧ b.used = b'.used) : Tied loc b' :=
  fun j => by rw [← e.1, ← e.2.1, ← e.2.2]; exact h j
theorem Tied.set (h : Tied loc b) {l : Γ.Local} (e : l.own = (loc i).own ∧ l.got = (loc i).got ∧ l.used = (loc i).used) :
    Tied (update loc i l) b := fun j => by
  by_cases c : j = i
  · subst c; rw [update_self, e.1, e.2.1, e.2.2]; exact h j
  · rw [update_of_ne c]; exact h j
theorem after_passes (l : Γ.Local) (n e) (a : ρ.At) : let l' := l.after i n e (.passes a : Act ρ Unit Unit)
    l'.own = l.own ∧ l'.got = l.got ∧ l'.used = l.used := by
  simp only [Local.after]; (repeat' split) <;> simp
theorem leaves_emit (n) {e : Γ.Proof} {s : Sim Γ} (h : Tied s.loc b) (x : Act ρ ρ.V ρ.D)
    (hx : ∀ a, x = .release a → e.releases = some a) :
    Leaves (fun r => Tied r.2.loc (b.act bad i x).2 ∧ ∀ a, x ≠ .release a → (r.2.loc i).got a = (s.loc i).got a)
      (s.emit bad i n e x.head) := by
  cases x with
  | send a v =>
    have t : Tied s.loc (b.act bad i (.send a v)).2 := h.like ⟨rfl, rfl, rfl⟩
    simp only [Sim.emit, Act.head]; split_ifs
    · refine leaves_bind' (leaves_run bad s _ (leaves_true _)) fun r hr => leaves_bind _ fun m => ?_
      show Tied (update r.2.loc i _) _ ∧ ∀ a, _ → (update r.2.loc i _ i).got a = _
      rw [hr.2, update_self]
      exact ⟨t.set ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    · exact ⟨t, fun _ _ => rfl⟩
  | commit a v =>
    simp only [Sim.emit, Act.head]; split_ifs with ok
    · refine leaves_bind' (leaves_run bad s _ (leaves_true _)) fun r hr => leaves_bind _ fun c =>
        leaves_bind' (leaves_run bad r.2 _ (leaves_true _)) fun r' hr' => ?_
      show Tied (update r'.2.loc i _) _ ∧ ∀ a, _ → (update r'.2.loc i _ i).got a = _
      rw [hr'.2, hr.2, update_self]
      have ok' : ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1) := ⟨ok.1, fun u => ok.2 (((h i).2.2 _).2 u)⟩
      refine ⟨fun j => ?_, fun _ _ => rfl⟩
      simp only [Board.act, if_pos ok']
      by_cases c : j = i
      · subst c
        rw [update_self]
        refine ⟨fun a' => ?_, (h j).2.1, fun c => by simp only [Local.vow, (h j).2.2, ok', true_and, not_false_eq_true]⟩
        by_cases c : a' = a
        · subst c; simp [Local.vow, put_self]
        · rw [put_of_ne _ _ fun e => c e.1, ← (h j).1]; simp [Local.vow, c]
      · rw [update_of_ne c]
        exact ⟨fun a' => by rw [put_of_ne _ _ fun e => c e.2]; exact (h j).1 a', (h j).2.1, fun _ => by simp [(h j).2.2, c]⟩
    · have ok' : ¬ (ρ.Member i a ∧ ¬ b.used i (ρ.ctx a.1)) := fun k => ok ⟨k.1, fun u => k.2 (((h i).2.2 _).1 u)⟩
      exact ⟨h.like ⟨by simp only [Board.act, if_neg ok'], rfl, by simp only [Board.act, ok', false_and, or_false]⟩, fun _ _ => rfl⟩
  | release a =>
    have keep : (b.act bad i (.release a)).2.vowed = b.vowed ∧ (b.act bad i (.release a)).2.used = b.used ∧
        ∀ a' j, ¬ (a' = a ∧ j = i ∧ (b.vowed a i).isSome) → (b.act bad i (.release a)).2.counted a' j = b.counted a' j := by
      simp only [Board.act]
      split
      · split_ifs with k
        · exact ⟨rfl, rfl, fun a' j c => put_of_ne _ _ fun e => c ⟨e.1, e.2, k.2.1⟩⟩
        · exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
      · exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    obtain ⟨L, tags, rfl⟩ : ∃ L tags, e = .commitments a L tags := by
      have := hx a rfl
      cases e <;> simp only [Proof.releases, reduceCtorEq, Option.some.injEq] at this
      subst this; exact ⟨_, _, rfl⟩
    simp only [Sim.emit, Act.head]
    split
    · next hist c r₀ own =>
      refine leaves_bind _ fun m => leaves_bind _ fun r => leaves_bind' (leaves_run bad _ _ (leaves_true _)) fun r' hr' => ?_
      show Tied (update r'.2.loc i _) _ ∧ ∀ a, _ → (update r'.2.loc i _ i).got a = _
      rw [hr'.2, update_self]
      simp only [Local.after, own]
      refine ⟨fun j => ?_, fun a' c => update_of_ne (fun e => c (by rw [e])) _ _⟩
      rw [keep.1, keep.2.1]
      by_cases c : j = i
      · subst c
        rw [update_self]
        refine ⟨fun a' => ?_, fun a' g => ?_, (h j).2.2⟩
        · rw [← (h j).1]
          by_cases c : a' = a
          · subst c; simp [own]
          · simp [c]
        · by_cases c : a' = a
          · subst c; simp at g
          · rw [keep.2.2 _ _ fun e => c e.1]; exact (h j).2.1 a' (by simpa [c] using g)
      · rw [update_of_ne c]
        exact ⟨(h j).1, fun a' g => by rw [keep.2.2 _ _ fun e => c e.2.1]; exact (h j).2.1 a' g, (h j).2.2⟩
    · next own =>
      refine ⟨h.like ⟨keep.1.symm, funext₂ fun a' j => (keep.2.2 a' j fun e => ?_).symm, keep.2.1.symm⟩, fun _ _ => rfl⟩
      have := ((h i).1 a).2 e.2.2
      rw [own] at this; cases this
  | passes a =>
    have k : Tied (update s.loc i ((s.loc i).after i n e (.passes a : Act ρ Unit Unit))) (b.act bad i (.passes a)).2 ∧
        ∀ a', Act.passes a ≠ (.release a' : Act ρ ρ.V ρ.D) → (update s.loc i ((s.loc i).after i n e (.passes a : Act ρ Unit Unit)) i).got a' =
          (s.loc i).got a' := by
      refine ⟨(h.set (after_passes _ n e a)).like ?_, fun a' _ => ?_⟩
      · simp only [Board.act]; split_ifs <;> simp
      · rw [update_self]; exact congrFun (after_passes _ n e a).2.1 a'
    simp only [Sim.emit, Act.head]; split_ifs
    · refine leaves_bind' (leaves_run bad s _ (leaves_true _)) fun r hr => ?_
      show Tied (update r.2.loc i _) _ ∧ ∀ a, _ → (update r.2.loc i _ i).got a = _
      rw [hr.2]; exact k
    · exact k
  | follow m =>
    refine ⟨(h.set (l := (s.loc i).after i n e (.follow m : Act ρ Unit Unit)) ⟨rfl, rfl, rfl⟩).like ⟨rfl, rfl, rfl⟩, fun a' _ => ?_⟩
    show (update s.loc i _ i).got a' = _
    rw [update_self]; rfl
/-- Only a release and a pass read the reply. -/
theorem emit_reply (n) (e e' : Γ.Proof) (s : Sim Γ) (x : Act ρ ρ.V ρ.D) (h : e = e' ∨ ∀ a, x ≠ .release a ∧ x ≠ .passes a) :
    s.emit bad i n e x.head = s.emit bad i n e' x.head := by
  rcases h with rfl | h
  · rfl
  · cases x with
    | release a => exact absurd rfl (h a).1
    | passes a => exact absurd rfl (h a).2
    | _ => rfl
/-- The acts that remain are allowed, each at its time. -/
structure Fine (cur : Option Γ.Proof) (e : Γ.Proof) (l : Γ.Local) (t : List (Act ρ ρ.V ρ.D)) : Prop where
  release : ∀ a, .release a ∈ t → cur = some e ∧ e.releases = some a ∧ l.got a = none
  passes : ∀ a, .passes a ∈ t → cur = some e ∧ e.passes = some a
  once : t.Pairwise fun x y => ∀ a, x = .release a → y ≠ .release a

theorem emit_phase (E : Env O RO) (hi : ¬ bad i) (n : ℕ) (e : Γ.Proof) (u : E.σ) (bR : Board ρ) :
    ∀ (t : List (Act ρ ρ.V ρ.D)) (s : IdealSt Γ), Fine (s.cur i) e (s.sim.loc i) t → Tied s.sim.loc s.board → s.board.Sound →
      (s.board.acts bad i t).Like bR →
      Cp (fun r r' => r.1 = r'.1.1 ∧ r.2.1 = u ∧ r.2.2.sim = r'.1.2 ∧ r'.2 = bR ∧ r.2.2.board.Like bR ∧
          Tied r.2.2.sim.loc r.2.2.board ∧ r.2.2.board.Sound)
        (lawWith (beside E (idealCore bad)) (t.mapM fun a => (.ask (.inr (.emit i n a)) .ret : Around O RO Γ Γ.Msg)) (u, s))
        (lawWith (lookH bad) (emitAll (Sim.emit bad i n e) (t.map (Act.head ρ)) s.sim) bR)
  | [], s, _, ht, hs, hl => Coupled.pure ⟨rfl, rfl, rfl, rfl, hl, ht, hs⟩
  | x :: t, s, hf, ht, hs, hl => by
    have al : Allowed (s.cur i) (s.sim.loc i) x := by
      cases x with
      | release a => exact ⟨⟨e, (hf.release a (.head _)).1, (hf.release a (.head _)).2.1⟩, (hf.release a (.head _)).2.2⟩
      | passes a => exact ⟨e, (hf.passes a (.head _)).1, (hf.passes a (.head _)).2⟩
      | _ => trivial
    have re : s.sim.emit bad i n ((s.cur i).getD .none) x.head = s.sim.emit bad i n e x.head := emit_reply n _ _ _ _ (by
      by_cases c : s.cur i = some e
      · exact .inl (by rw [c]; rfl)
      · exact .inr fun a => ⟨fun k => c (hf.release a (k ▸ .head _)).1, fun k => c (hf.passes a (k ▸ .head _)).1⟩)
    let b1 := (s.board.act bad i x).2
    have agree (y : Look ρ) (hy : Needs i x.head y) : b1.look bad y = ((bR.look bad y).1, b1) ∧ (bR.look bad y).2 = bR := by
      cases x with
      | send a v =>
        obtain ⟨m, rfl⟩ := hy
        have : (b1.sent a i).isSome := by
          simp only [b1, Board.act]
          split_ifs with k
          · rw [put_self]; rfl
          · exact Option.isSome_iff_ne_none.2 fun z => k ⟨m, z⟩
        exact ⟨by simp only [Board.look, ← hl.1, acts_cons, acts_sent t this, b1], rfl⟩
      | release a =>
        obtain rfl : y = .check a := hy
        have no : .release a ∉ t := fun k => (List.pairwise_cons.1 hf.once).1 _ k a rfl rfl
        refine ⟨Prod.ext ?_ rfl, rfl⟩
        show b1.check bad a = bR.check bad a
        rw [← acts_check (i := i) t (hs.act _) no]
        simp only [Board.check, ← hl.2.1, ← hl.2.2.1, acts_cons]
      | _ => exact hy.elim
    rw [List.mapM_cons, List.map_cons, emitAll, lawWith_seq, lawWith_seq]
    have one : Cp (fun r r' => r.1 = r'.1 ∧ r.2 = b1 ∧ r'.2 = bR) (lawWith (lookH bad) (s.sim.emit bad i n e x.head) b1)
        (lawWith (lookH bad) (s.sim.emit bad i n e x.head) bR) :=
      Cp.run (I := fun p q => p = b1 ∧ q = bR) (fun y p q hy ⟨hp, hq⟩ => by
        subst hp hq
        exact Coupled.pure ⟨by rw [(agree y hy).1], by rw [(agree y hy).1], (agree y hy).2⟩)
        (only_emit n e s.sim x.head) ⟨rfl, rfl⟩
    have two := one.left (lawWith_leaves (leaves_emit (bad := bad) (i := i) n ht x fun a k => (hf.release a (k ▸ .head _)).2.1) b1)
    have lhs : lawWith (beside E (idealCore bad)) (.ask (.inr (.emit i n x)) .ret : Around O RO Γ Γ.Msg) (u, s) =
        (lawWith (lookH bad) (s.sim.emit bad i n e x.head) b1).map fun r => (r.1.1, u, ⟨r.1.2, s.cur, r.2⟩) := by
      show lawWith _ (call _) _ = _
      rw [lawWith_call, beside, idealCore, if_neg (not_or.2 ⟨hi, not_not.2 al⟩), law_onBoard, PMF.map_comp, re]
      rfl
    rw [lhs, PMF.bind_map]
    refine two.bind fun r r' ⟨⟨e1, e2, e3⟩, e4, e5⟩ => ?_
    obtain ⟨⟨m, s'⟩, b⟩ := r
    obtain ⟨_, _⟩ := r'
    dsimp only at e1 e2 e3 e4 e5
    subst e1 e2 e3
    simp only [comp_apply, lawWith_seq]
    refine (emit_phase E hi n e u _ t ⟨s', s.cur, b1⟩ ⟨fun a k => ?_, fun a k => hf.passes a (.tail _ k),
      (List.pairwise_cons.1 hf.once).2⟩ e4 (hs.act x) hl).bind fun r r' k => ?_
    · have := hf.release a (.tail _ k)
      exact ⟨this.1, this.2.1, (e5 a fun c => (List.pairwise_cons.1 hf.once).1 _ k a c rfl).trans this.2.2⟩
    · exact Coupled.pure ⟨congrArg _ k.1, k.2⟩
end Common.Channels
