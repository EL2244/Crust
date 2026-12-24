import KeyMoves.Bytes.Proof.KeysLeaf

/-! # Bytes and symbols: a dispute opens coins -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

/-- A test with a known result, and the rest of the step. -/
theorem Case.Ends.test {X : Case F} {S u} {γ δ : Type} {c : Code F Bool} {o : Option Bool} {Q : Store F → Prop} {P : Prop} {f : Unit → Code F γ} {o' : Option δ} {R}
    (h : X.Sim S u c o fun v a b => a = b ∧ Q v) (e : o = some true ↔ P) (no : ¬ P → o' = none) (yes : P → ∀ u', X.Next S u u' → X.Ends S u' (f ()) o' R) :
    X.Ends S u (c >>= fun b => guard (b = true) >>= f) o' R := by
  have : o' = o.bind fun b => (if b = true then some () else none).bind fun _ => o' := by
    rcases o with _ | _ | _
    exacts [no fun c => absurd (e.2 c) nofun, no fun c => absurd (e.2 c) nofun, rfl]
  rw [this]
  refine .bind h fun u₁ a b eb n r => .bind (Sim.guard (p := a = true) (q := b = true) (by rw [r.1])) fun u₂ _ _ _ n' g => ?_
  exact yes (e.1 (g.2 ▸ eb)) u₂ (n.trans n')

theorem step_openCoins' (p n l) : X.StepOk C i (.openCoins p n l) := fun k u s s' tr b₀ ev st => by
  have fine {r'} (e : (s'.place p).runs n = some r') : r'.Fine X.G.D p n := st.base.trace.fine (Was.head e)
  refine ⟨((s'.place p).runs n).bind fun r => (r.out l).bind fun a => some [.sig (r.invite.side l.new) l.index (.dispute r.invite (p, n) a)],
    fun _ => False, fun _ => True, fun _ y' _ => y' = .openCoins p n l, ?_, ?_, fun b e v hv _ _ _ => ?_, nofun, fun _ _ => Tries.pure,
    fun b e v _ _ _ _ _ => .pure fun _ _ => ⟨rfl, nofun⟩, fun _ _ _ e => e ▸ ⟨rfl, rfl⟩, fun u₁ y' e b le m _ e' _ pr => ?_⟩
  · have f := st.base.fine
    refine (Sim.need (rel_eqs ((st.base.rel.place p).runs n))).bind fun u₁ r r' _ n₁ ⟨_, er', rel⟩ =>
      (Sim.need (rel_eqs ((rel.fields f).out l))).bind fun u₂ a a' _ n₂ ⟨ea, ea', _⟩ => ?_
    obtain ⟨h₁, h₂, -, w⟩ := out_parts rel f (fine er') ea ea'
    have n₂ := n₁.trans n₂
    refine .given (nonce_gives (fine_lt (fine er'))) fun u₃ n₃ q₃ => .given (sentLeaf_gives (stays_nonce q₃ n₃.wf.fit) (h₁.up (n₂.trans n₃).le)
      (h₂.up (n₂.trans n₃).le)) fun u₄ n₄ q₄ => .pure (.cons ⟨(rel.fields f).side _, rfl, w _ ((n₂.trans n₃).trans n₄).le n₄.fine (q₃.up n₄.le) q₄, rfl⟩ .nil)
  · rcases (s'.place p).runs n with _ | r
    · exact Nat.zero_le _
    · rw [Option.bind_some]; cases r.out l <;> simp; omega
  · simp only [Book.act, Tr.needs, hv, veil_runs]
    refine .pure fun _ _ => ?_
    rcases (s'.place p).runs n with _ | r
    · rfl
    · simp only [Option.map_some, Option.elim_some, Option.bind_some, Run.veil]; cases r.out l <;> rfl
  subst e'
  have f := b.fine
  have L := b.rel.place p
  refine ⟨fun _ _ => False, .of ?_⟩
  have seated : val X.t (s'.run X.G.D p n 0 <|> s'.run X.G.D p n 1) = (val X.t (s'.seat X.G.D p)).bind fun _ => val X.t (s'.run X.G.D p n 0 <|> s'.run X.G.D p n 1) := by
    rw [val_orElse _ (plain_run ..)]
    simp only [State.run, val_bind]
    cases val X.t (s'.seat X.G.D p) <;> rfl
  simp only [Book.act, Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, openCoins, KeyMoves.openCoins, val_bind, val_guard, val_pure, val_some?]
  rw [seated, Option.bind_assoc]
  simp only [ite_bind']
  refine .bind (seat_sim b.rel) fun u₂ ⟨own, j⟩ _ _ n₂ ⟨_, sits⟩ => .bind (run01_sim b.rel f) fun u₃ r r' _ n₃ ⟨lv, h1⟩ => ?_
  have F := lv.rel.fields f
  refine .bind (Sim.need (rel_eqs (F.out l))) fun u₄ a a' _ n₄ ⟨ea, ea', _⟩ => ?_
  obtain ⟨h₁, h₂, cap, w⟩ := out_parts lv.rel f (fine lv.run') ea ea'
  have n₄ := (n₂.trans n₃).trans n₄
  refine .given (nonce_gives sits.lt) fun u₅ n₅ q₅ => .given (sentLeaf_gives (stays_nonce q₅ n₅.wf.fit) (h₁.up (n₄.trans n₅).le)
    (h₂.up (n₄.trans n₅).le)) fun u₆ n₆ q₆ => ?_
  have n₆' := (n₄.trans n₅).trans n₆
  obtain ⟨o, sim, pass, -⟩ := signed_sim (X := X) (S := X.Calm s' tr) (u := u₆) (K := r.invite.side l.new) (j := l.index) (ev := ev)
    (w _ n₆'.le n₆.fine (q₅.up n₆.le) q₆) (Easy.of _ rfl)
  simp only [lv.run', ea', Option.bind_some, Option.getD_some, List.mem_singleton, forall_eq, F.side] at pr ⊢
  rw [n₆'.signed] at pass
  have sec := lv.rel.out l a a' ea ea'
  rw [F.side] at sec
  refine .test sim pass (fun c => by simp only [if_neg c, Option.bind_fun_none]) fun c u₇ n₇ => ?_
  simp only [if_pos c, if_pos (show s'.Signed X.G.D _ _ _ from pr c), Option.bind_some]
  have n₇ := n₆'.trans n₇
  refine .given (coins_any sits.lt (sec ▸ cap.up n₇.le)) fun u₈ n₈ _ => .pure ?_
  have nx := n₇.trans n₈
  have L' := L.up nx.fine nx.le
  have R := lv.rel.up nx.le
  refine .unsigned b nx.le nx.signed rfl (Rel.logs (s' := (s'.put p _).putRun p n (some _)) (Rel.putRun (Rel.put (b.rel.up nx.fine nx.le) ?_) (.some ?_)) _)
    rfl rfl nofun (.inl nofun) (by simp [Tr.join]) fun e _ => ?_
  · refine { L' with kept := fun K' j' => ?_, caps := fun K' j' a e => L'.caps _ _ _ (Option.filter_eq_some_iff.1 e).1 }
    simp only [L.kept, sec, ne_eq, Key.kept.injEq, X.G.com_inj.eq_iff, Prod.mk.injEq, true_and]
  · exact ⟨fun c l' g => congrArg (fun z : Run (On T) => { z with opened := (X.G.com (r.invite.side l.new), l.index) :: z.opened }) (R.all c l' g), R.node, R.out⟩
  · simp only [Tr.form, veil_runs, lv.run', Option.map_some, Option.bind_some, Run.veil, ea', Option.elim_some, ← sec]
    split
    · exact .pure fun _ _ => ⟨rfl, nofun⟩
    · exact (Says.read nx.fine (cap.up nx.le) trivial nofun).map fun _ _ _ q => ⟨by rw [q.1]; rfl, nofun⟩

end KeyMoves.Bytes
