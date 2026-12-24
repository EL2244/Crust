import Refine.GyreHelpedBatch.Statement.Moves
import Refine.GyreHelpedBatch.Proof.SoundRun
/-! # Each part of a round as moves of the model -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

variable {p : Setup} {α : Type} {L : GyreHelped.Layer.LockField} {O : Oracles} {w : Part p.toGeometry α} {mk : Marks p p.κ}
  {y y' : Helper p.toGeometry} {x : Proc p p.κ} {said : Log p} {b r : Bytes}

theorem Moves.trans {rid s s' s'' out out'} (h : Moves L O w mk rid s out s') (h' : Moves L O w mk rid s' out' s'') :
    Moves L O w mk rid s (out ++ out') s'' := by
  induction h with
  | none => exact h'
  | more mv h1 _ ih => rw [List.append_assoc]; exact .more mv h1 (ih h')
theorem Moves.one {rid s s' out} (mv : Move p L) (h : move L O w mk rid mv s.1 s.2 = pure (out, s')) : Moves L O w mk rid s out s' := by
  have := Moves.more (s := s) mv (by rw [h]; exact fun h => h rfl) (.none s')
  rwa [List.append_nil] at this
/-- The move of a process that mirrors `y` reads the node, covers and streams of `y`. -/
theorem Mirrors.move (h : Mirrors y x) (mv : Move p L) : move L O w mk y.rid mv x said = stepPlan mk w.me (fun k => (y.held O w k).2)
    (fun k _ c => (List.finRange p.M).map (Deal.sent p.toGeometry c (y.streams O w k) w.me)) (y.node O w) mv x said := by
  unfold GyreHelpedBatch.move
  rw [h.view, h.counts.1, h.got]
  rfl
theorem Mirrors.ne (h : Mirrors y x) : ¬ x.halted = true := by simp [h.live]
theorem node_after {g : Geometry} {w : Part g α} {y y' : Helper g} {e : Input g.κ} (he : e ≠ .taken) (h1 : y'.rid = y.rid)
    (h2 : y'.got = y.got) (h3 : y'.view = y.view ++ [e]) : y'.node O w = (y.node O w).after e := by
  have ht : takesIn y'.view = takesIn y.view := by rw [h3, takes_append]; cases e <;> first | rfl | exact absurd rfl he
  have e' (k) : (y'.held O w k).1 = (y.held O w k).1 := by
    unfold Helper.held Helper.streams
    rw [ht, h1, h2]
    split_ifs <;> rfl
  rw [node_plan, node_plan, Helper.plan, e', e', h3, Plan.run_concat]
  rfl

theorem move_take (h : Mirrors y x) {k} (hn : y.node O w = .take k) (v : Fin p.M → List Fq) :
    ∃ x', Moves L O w mk y.rid (x, said) [] (x', said) ∧ Mirrors { y.after [.taken] with got := y.got ++ [v] } x' :=
  ⟨{ x with view := x.view ++ [.taken], takeNamed := x.takeNamed ++ [0], got := x.got ++ [Sum.elim v fun _ => []] },
    .one (.take (.inl 0) 0 (Sum.elim v fun _ => [])) (by rw [h.move, hn]; exact if_neg h.ne),
    ⟨congrArg (· ++ _) h.view, h.counts, by simp [← h.got], h.live⟩⟩
theorem move_pass (h : Mirrors y x) {k} (hn : y.node O w = .echo k) (hs : ∀ a ∉ p.Ch, (a, mk.echo x.view) ∈ said) :
    ∃ x', Moves L O w mk y.rid (x, said) [] (x', said) ∧ Mirrors (y.after [.echoed]) x' :=
  ⟨{ x with view := x.view ++ [.echoed] }, .one (.pass (.inl 0))
    (by rw [h.move, hn]; refine (if_neg h.ne).trans ?_; dsimp only; rw [if_pos hs]), ⟨congrArg (· ++ _) h.view, h.counts, h.got, h.live⟩⟩
theorem moves_hear (h : Mirrors y x) (hy : y.hear O w b = .ok y')
    (hs : (∃ k, y.node O w = .echo k) → ∀ a ∉ p.Ch, (a, mk.echo x.view) ∈ said) :
    y'.rid = y.rid ∧ ∃ x', Moves L O w mk y.rid (x, said) [] (x', said) ∧ Mirrors y' x' := by
  rcases hear_cases hy with ⟨k, v, t, hn, -, rfl⟩ | ⟨k, v, t, hn, -, -, rfl⟩ | ⟨k, v, t, hn, -, -, -, rfl⟩ | ⟨v, k, o, hn, ho, rfl⟩ |
    ⟨v, k, Ls, hn, hL, h1, h2, rfl⟩ <;> refine ⟨rfl, ?_⟩
  · exact move_take h hn v
  · obtain ⟨x₁, m₁, h₁⟩ := move_pass (L := L) h hn (hs ⟨_, hn⟩)
    have hn' : (y.after [.echoed]).node O w = .take k := by
      rw [node_after (y := y) (y' := y.after [.echoed]) (e := .echoed) (by simp) rfl rfl rfl, hn]; rfl
    obtain ⟨x₂, m₂, h₂⟩ := move_take (L := L) (mk := mk) (said := said) (k := k) h₁ 
      hn' v
    exact ⟨x₂, m₁.trans m₂, ⟨h₂.view.trans (List.append_assoc _ _ _), h₂.counts, h₂.got, h₂.live⟩⟩
  · exact move_pass h hn (hs ⟨_, hn⟩)
  · obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.1 ho
    have e : (o'.1.map ofFn).map lanesOf = o'.1 := by
      rw [List.map_map]
      exact List.map_id'' (fun f => _root_.funext fun s => by simp [lanesOf]) _
    exact ⟨{ x with view := x.view ++ [.shown o'.1] }, .one (.shown (.inl 0) (o'.1.map ofFn))
      (by rw [h.move, hn]; refine (if_neg h.ne).trans ?_; dsimp only; rw [if_pos ((List.length_map _).trans o'.2), e]), ⟨congrArg (· ++ _) h.view, h.counts, h.got, h.live⟩⟩
  · have ho : Opens w.me v Ls := ⟨readLists_length hL, h1, h2⟩
    exact ⟨{ x with view := x.view ++ [.listed (polysOf p.M v.length Ls)] }, .one (.lists (.inl 0) Ls)
      (by rw [h.move, hn]; refine (if_neg h.ne).trans ?_; dsimp only; rw [if_pos ho]), ⟨congrArg (· ++ _) h.view, h.counts, h.got, h.live⟩⟩
theorem moves_toss (h : Mirrors y x) : (y.toss O w).rid = y.rid ∧
    ∃ x', Moves L O w mk y.rid (x, said) [] (x', said) ∧ Mirrors (y.toss O w) x' := by
  rcases toss_cases (O := O) (w := w) y with ⟨t, k, hn, e⟩ | ⟨-, e⟩ <;> rw [e] <;> refine ⟨rfl, ?_⟩
  · refine ⟨{ x with view := x.view ++ [.coin (y.coin O t)] }, ?_, ⟨congrArg (· ++ _) h.view, h.counts, h.got, h.live⟩⟩
    refine .more (out := []) (.toss (.inl 0)) ?_ (.none _)
    rw [h.move, hn]
    unfold stepPlan
    dsimp only
    rw [if_neg h.ne]
    exact fun hl => hl (y.coin O t) rfl
  · exact ⟨x, .none _, h⟩
theorem moves_echo (h : Mirrors y x) : Moves L O w mk y.rid (x, said) []
    (x, if ∃ k, y.node O w = .echo k then (w.me, mk.echo x.view) :: said else said) := by
  split_ifs with hk
  · obtain ⟨k, hn⟩ := hk
    exact .one (.echo (.inl 0)) (by rw [h.move, hn]; exact if_neg h.ne)
  · exact .none _
theorem route_tags (O : Oracles) {g : Geometry} {α : Type} (w : Part g α) (y : Helper g) (v : Fin g.M → List Fq) (s : Option ℕ) :
    ∃ t : Fin g.M → Bytes, (∀ a, (t a).length = 32) ∧ y.route O w v s = 2 :: Rust.le 4 g.M ++ routed v t := by
  refine ⟨_, fun a => ?_, rfl⟩
  cases s with
  | none => exact List.length_replicate
  | some s =>
    dsimp only
    split_ifs
    · exact List.length_replicate
    · exact List.length_ofFn
theorem moves_speak (h : Mirrors y x) (hy : y.speak O w = .ok (r, y')) : y'.rid = y.rid ∧
    ∃ x' out, Moves L O w mk y.rid (x, said) out (x', said) ∧ Mirrors y' x' ∧ Carries p.M r out := by
  rcases speak_cases hy with ⟨a, c, k, hn, rfl, rfl⟩ | ⟨v, k, hn, rfl, rfl⟩ | ⟨k, hn, rfl, rfl⟩ | ⟨v, k, hn, rfl, rfl⟩ | ⟨a, hn, rfl, rfl⟩ <;>
    refine ⟨rfl, ?_⟩
  · exact ⟨{ x with view := x.view ++ [.dealt], dealNamed := x.dealNamed ++ [0], counts := x.counts ++ [⟨a, c⟩] }, _, .one (.deal (.inl 0) 0)
      (by rw [h.move, hn]; exact if_neg h.ne),
      ⟨congrArg (· ++ _) h.view, ⟨congrArg (· ++ _) h.counts.1, by simp [h.counts.2]⟩, h.got, h.live⟩, 
      .inl (let ⟨t, h1, h2⟩ := route_tags O w _ _ _; ⟨_, t, h1, by rw [h.counts.2], h2⟩)⟩
  · exact ⟨x, _, .one (.send (.inl 0)) (by rw [h.move, hn]; exact if_neg h.ne), h,
      .inr (.inl ⟨_, by rw [h.view], .inl rfl⟩)⟩
  · exact ⟨x, [], .none _, h, .inr (.inr ⟨rfl, .inr (route_tags O w _ _ _)⟩)⟩
  · exact ⟨x, _, .one (.send (.inl 0)) (by rw [h.move, hn]; exact if_neg h.ne), h, .inr (.inl ⟨_, rfl, .inr rfl⟩)⟩
  · exact ⟨x, [], .none _, ⟨h.view, h.counts, h.got, h.live⟩, .inr (.inr ⟨rfl, .inl rfl⟩)⟩

theorem moved_holds : Moved := by
  intro p L O α w mk y x said b r y' hs h hr he
  rcases round_cases O w y b with ⟨e, h1⟩ | ⟨-, h1⟩ | ⟨h0, -⟩ | ⟨-, r₁, y₁, h1, h2⟩ | ⟨-, y₁, r₂, y₂, h1, h2, h3⟩
  · cases h1.symm.trans hr
  · cases h1.symm.trans hr
  · rcases hs with hs | hs <;> cases h0.symm.trans hs
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (h2.symm.trans hr)
    obtain rfl := Except.ok.inj e
    obtain ⟨e1, x', out, m, h', c⟩ := moves_speak (L := L) (mk := mk) (said := said) (y := namedAs O w y b) ⟨h.view, h.counts, h.got, h.live⟩ h1
    exact ⟨x', _, (e1 ▸ m).trans (moves_echo h'), h', by rwa [List.append_nil]⟩
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (h3.symm.trans hr)
    obtain rfl := Except.ok.inj e
    obtain ⟨e1, x₁, m₁, h₁⟩ := moves_hear (L := L) h h1 he
    obtain ⟨e2, x₂, m₂, h₂⟩ := moves_toss (L := L) (O := O) (w := w) (mk := mk) (said := said) h₁
    obtain ⟨e3, x₃, out, m₃, h₃, c⟩ := moves_speak (L := L) (mk := mk) (said := said) h₂ h2
    rw [← e1] at m₁
    rw [← e2] at m₁ m₂
    rw [← e3] at m₁ m₂ m₃
    exact ⟨x₃, _, (m₁.trans (m₂.trans m₃)).trans (moves_echo h₃), h₃, by simpa using c⟩
end Refine.GyreHelpedBatch
