import Gyre.Party.Bridge.Proof.DeliverRunC
/-! # A vote, and answers to objections that reach a member that runs -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
set_option linter.unusedSectionVars false
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x : Member} {wl : Drawn.Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
/-- Equal replies that change nothing. -/
theorem Follows.reply (A : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) {m : Tr p κ (Except Abort Bytes)} {out}
    (g : Gives gt gp z H E sign m w (.ok out) w) (ho : out.head? ≠ some 6) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (.ok (out, x)) m :=
  ⟨_, w, g, fun _ => (if_neg fun h => ho (congrArg List.head? h)).symm, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, id, y, (Gyre.Keyed.Typed.set_same A.shade).symm⟩, ⟨rfl, rfl, rfl, rfl, t, (Gyre.Keyed.Typed.set_same A.proc).symm⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩, y, t, A⟩
theorem Runner.ready (A : Runner gt gp z H E sign w n t B v c c₀ x wl D r y u l₀) (hp : p.Ok) (hs : Sizes κ) (l : r.locked = false) :
    Ready gt gp z sign w n t B v c c₀ x wl D r y u l₀ := by
  obtain ⟨-, hb, hs', hD, -, hsh, hv, hst, hea, -, t₁, t₂, -⟩ := A.pub
  have past := A.noted.past
  simp only [A.phase, l] at past
  exact ⟨A.setting hp hs, (List.getElem?_eq_some_iff.1 A.shade).1, A.proc, A.live.said, A.live.view,
    fun e he => ⟨(past e he).1, by simpa using (past e he).2⟩, A.noted.apart, A.noted.log, A.shaded.who, A.shaded.same, ⟨hb, hs'⟩,
    hD, hsh, hv, hst, hea, t₁, t₂⟩
theorem said_cons (h : ∀ a, a ∈ x.stated ∨ a ∈ x.earlier → ∃ e ∈ t.said, a = digestBytes e) (e a) (q : a ∈ some (digestBytes e) ∨ a ∈ x.stated) :
    ∃ e' ∈ e :: t.said, a = digestBytes e' :=
  q.elim (fun q => ⟨e, List.mem_cons_self, (Option.some.inj q).symm⟩) fun q => (h a (.inl q)).imp fun _ q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
theorem run_locked {O : Oracles} {b k} (hk : k = 8 ∨ k = 12) (l : r.locked = true) : x.run O E Ends (some id) r k b = .error .outOfTurn := by
  unfold Member.run; rw [if_neg (by simp), l]
  rcases hk with rfl | rfl <;> cases r.plan <;> rfl
theorem runT_locked {b last k} (hk : k = 8 ∨ k = 12) (l : u.locked = true) : runT κ wd H E Ends y last u k b = pure (.error .outOfTurn) := by
  unfold runT; rw [l]
  obtain ⟨c, _⟩ := skeleton H E y u
  rcases hk with rfl | rfl <;> cases c <;> rfl
theorem run_eight {O : Oracles} {b} (l : r.locked = false) : x.run O E Ends (some id) r 8 b = .ok (x.echo O { r with vote := .cast } 7) := by
  unfold Member.run; rw [if_neg (by simp)]
  obtain ⟨_, _, _, c, _, _, _⟩ := r
  cases l; cases c <;> rfl
theorem runT_eight {b last} (l : u.locked = false) : runT κ wd H E Ends y last u 8 b = (do
    let o ← moveT κ (.vote y.n)
    let s ← statementT κ wd y u 7 (zeros 64)
    let τ ← tagsT κ wd y u s o.tags
    setShade κ { y with phase := .running { u with
      vote := .cast, halted := true, stated := some s, earlier := u.stated, text := statementText y u 7 (zeros 64), earlierText := u.text } }
    pure (pure (4 :: τ))) := by
  unfold runT
  generalize skeleton H E y u = c
  obtain ⟨c, _⟩ := c
  cases u; cases l; cases c <;> rfl
/-- A vote. -/
theorem runs_eight (F : Facts) : Handles 8 Unvoted := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  have lock := A.pub.2.2.2.2.1
  refine A.handle ?_
  rcases l : r.locked with _ | _; swap
  · rw [run_locked (.inl rfl) l, runT_locked (.inl rfl) (lock.trans l)]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  have R := A.ready hp hs l
  have pl : (place su H E t).2 = false := by
    rcases A.live.place with ⟨-, -, -, h⟩ | ⟨rest, V, at', -, -, -, lk, -⟩
    · exact h
    · rw [place_marks A.dealt.batch at'.seen, ← lk, l]
  obtain rfl := A.shaded.who.1
  obtain ⟨e, he⟩ : ∃ e, e = gt (.hash (.statement 7 B.sid 0 0)) := ⟨_, rfl⟩
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := R.pub
  obtain ⟨e₁, e₂, g⟩ := gives_tagged (H := H) (E := E) F R (u' := u) (r' := { r with vote := .cast, view := u.view })
    (w' := w.put y.n (say { t with halted := true } e)) rfl rfl rfl ⟨u₁, rfl⟩ ⟨rfl, rfl⟩ (kind := 7) (V := 0) (a := 0) (e := e) (by omega)
    (fun h => absurd rfl h) he (f := fun s τ => do
      setShade κ { y with phase := .running { u with
        vote := .cast, halted := true, stated := some s, earlier := u.stated, text := statementText y u 7 (digestBytes 0), earlierText := u.text } }
      pure (pure (4 :: τ) : Except Abort Bytes)) ((Gives.setShade _).bind (.pure _))
  have e₁ : x.statement (ora κ gt gp c v x wl sign) { r with vote := .cast } 7 (digestBytes 0) = digestBytes e := e₁
  rw [run_eight l, runT_eight (lock.trans l)]
  simp only [Member.echo, ← digestBytes_zero]
  refine ⟨_, w.ends y.n _ (say { t with halted := true } e) w.s.first, (gives_vote ⟨⟨_, A.record.2⟩, A.proc, A.dealt.batch⟩ pl he).bind g,
    fun _ => (if_neg (by simp)).symm, rfl, effect_ends (fun _ q => q) (fun _ q => by cases q; simp) (.inl rfl), _, _,
    R.ends (r' := { r with vote := .cast }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨⟨A.live.members, A.live.got⟩, fun a q => said_cons A.live.said e a (e₁ ▸ q), fun _ => ⟨l, rfl, he ▸ List.mem_cons_self⟩, A.live.view,
        .inl ⟨rfl, l, .inr (by simp), pl⟩⟩
      ⟨u₁, lock, u₂, rfl, congrArg some e₁.symm, u₄, rfl, fun a q => ⟨(Option.some.inj q).symm.trans e₂.symm, ?_⟩, u₆, fun q => by cases q⟩⟩
  simp [statementText, A.pub.2.1, A.dealt.sid, zeros]
theorem run_twelve {O : Oracles} {b} (l : r.locked = false) : x.run O E Ends (some id) r 12 b =
    (parties b 0 x.batch.listed).elim (.error .malformed) fun l =>
      if r.plan.front.1 = 0 then (request b (1 + l.length * (1 + sealBytes)) r.members x.batch.f).elim (.error .malformed) fun req =>
        .ok (x.answerParts O r r.plan.front.2.1 req, x)
      else if r.plan.front.1 = 2 then .ok (x.echo O r 1) else if r.plan.front.1 = 3 then .error .outOfTurn else .ok ([3], x) := by
  unfold Member.run; rw [if_neg (by simp)]
  obtain ⟨D, _, _, c, _, _, _⟩ := r
  cases l
  rcases parties b 0 x.batch.listed with _ | l <;> cases c <;> try rfl
  dsimp only [Option.elim]
  cases request b (1 + l.length * (1 + sealBytes)) D x.batch.f <;> rfl
theorem runT_twelve {b last} (l : u.locked = false) : runT κ wd H E Ends y last u 12 b =
    (parties b 0 y.batch.listed).elim (pure (.error .malformed)) fun l =>
      let c := (skeleton H E y u).1.front
      if c.1 = 0 then (request b (1 + l.length * (1 + sealBytes)) u.D y.batch.f).elim (pure (.error .malformed)) fun req =>
        if ¬ last then pure (pure [2]) else do
          let o ← moveT κ (.parts y.n (groupsOf req))
          pure (pure (2 :: pack ((req.blocks.flatMap fun k => if y.me ∈ req.group p.f k then
            (o.values.take (k * c.2.1.length / u.D.length)).drop ((k - 1) * c.2.1.length / u.D.length) else []))))
      else if c.1 = 2 then do
        let o ← moveT κ (.vouch y.n)
        let s ← statementT κ wd y u 1 (zeros 64)
        let τ ← tagsT κ wd y u s o.tags
        setShade κ { y with phase := .running { u with
          stated := some s, earlier := u.stated, text := statementText y u 1 (zeros 64), earlierText := u.text } }
        pure (pure (4 :: τ))
      else if c.1 = 3 then pure (.error .outOfTurn) else pure (pure [3]) := by
  unfold runT
  generalize skeleton H E y u = c
  obtain ⟨c, _⟩ := c
  obtain ⟨D, _, _, _, _, _, _, _, _, _, _, _, _⟩ := u
  cases l
  rcases parties b 0 y.batch.listed with _ | l <;> cases c <;> try rfl
  dsimp only [Option.elim]
  cases request b (1 + l.length * (1 + sealBytes)) D y.batch.f <;> rfl
/-- Answers to objections that reach a member in its program: it sends its parts or its tags again. -/
theorem runs_twelve (F : Facts) : Handles 12 Unvoted := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  have lock := A.pub.2.2.2.2.1
  refine A.handle ?_
  rcases l : r.locked with _ | _; swap
  · rw [run_locked (.inr rfl) l, runT_locked (.inr rfl) (lock.trans l)]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  have R := A.ready hp hs l
  rw [run_twelve l, runT_twelve (lock.trans l), congrArg Batch.listed A.pub.2.1, congrArg Batch.f A.pub.2.1]
  rcases parties b 0 x.batch.listed with _ | ps
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  dsimp only [Option.elim]
  rcases A.node with ⟨s, -, sk⟩ | ⟨rest, V, at', keys, ev, pl, plan, lk, sh, f₁, f₂, said, -⟩
  · rw [s, sk]; exact .reply A.toHere (.pure _) (by simp)
  have same {k} (h : k < 7) : (skeleton H E y u).1.front.1 = k ↔ r.plan.front.1 = k := by
    rw [f₁, plan, kept_at (by omega) (by omega)]
  simp only [same (k := 0) (by omega), same (k := 2) (by omega), same (k := 3) (by omega)]
  have short := (neat_at (H := H) (E := E) (B := B) neat A.base ⟨D, rest, V⟩ rest).1
  have node (h : r.plan.front.1 < 7) : r.plan = (marks (t.plan su H E B ⟨D, rest, V⟩) rest).1 := by
    rw [plan, kept] at h ⊢; split_ifs at h ⊢; exacts [absurd h (by decide), rfl]
  obtain rfl := A.shaded.who.1
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := R.pub
  by_cases q₀ : r.plan.front.1 = 0
  · rw [if_pos q₀, if_pos q₀]
    obtain ⟨a, k, e⟩ : ∃ a k, r.plan = .sum a k := by revert q₀; cases r.plan <;> simp [Plan.front]
    rw [← node (by omega), e] at pl short f₂
    rw [u₁, A.dealt.size.1, f₂, e, A.shaded.who.2.1]
    rcases hq : request b (1 + ps.length * (1 + sealBytes)) r.members p.f with _ | req
    · exact .refuse A.toHere (.pure _) (.inl rfl)
    dsimp only [Plan.front]
    unfold Member.answerParts
    rcases x.last with _ | _
    · exact .reply A.toHere (.pure _) (by simp)
    obtain ⟨o, g, eo⟩ := F.parts p κ gt gp z H E sign w y.n t B v c c₀ x wl r D rest V a k _ req b _ R.toSetting (A.going at') at'.view keys pl short (.inr hq)
    exact .reply A.toHere (g.bind (eo ▸ .pure _)) (by simp [Member.parts])
  rw [if_neg q₀, if_neg q₀]
  by_cases q₂ : r.plan.front.1 = 2
  · rw [if_pos q₂, if_pos q₂]
    obtain ⟨k, e⟩ := front_echo.1 q₂
    rw [← node (by omega), e, l] at pl
    obtain ⟨s, he⟩ : ∃ s, s = gt (.hash (.statement 1 B.sid V 0)) := ⟨_, rfl⟩
    obtain ⟨uv, ue, uo⟩ := A.pub.2.2.2.2.2.2.2.2.2.2.2.2 at'.live
    obtain ⟨e₁, e₂, g⟩ := gives_tagged (H := H) (E := E) F R (u' := u) (r' := r) (w' := w.put y.n (say t s)) rfl rfl rfl ⟨u₁, uv⟩ ⟨rfl, rfl⟩
      (kind := 1) (V := V) (a := 0) (e := s) (by omega) (fun _ => at'.view) he (f := fun s τ => do
        setShade κ { y with phase := .running { u with
          stated := some s, earlier := u.stated, text := statementText y u 1 (digestBytes 0), earlierText := u.text } }
        pure (pure (4 :: τ) : Except Abort Bytes)) ((Gives.setShade _).bind (.pure _))
    simp only [Member.echo, ← digestBytes_zero]
    refine ⟨_, w.ends y.n _ (say t s) w.s.first, (gives_vouch (A.going at') pl he).bind g, fun _ => (if_neg (by simp)).symm, rfl,
      effect_ends (fun _ q => q) (fun _ q => by cases q; simp [hv]) (.inl rfl), _, _,
      R.ends (r' := r) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨⟨A.live.members, A.live.got⟩, fun a q => said_cons A.live.said s a (e₁ ▸ q), fun q => absurd hv q, A.live.view,
          .inr ⟨rest, V, ⟨at'.live, at'.seen, at'.view, at'.tame⟩, hv, keys, plan, lk, sh, fun q => List.mem_cons_of_mem _ (said q),
            fun _ _ _ q => by rw [e] at q; cases q⟩⟩
        ⟨u₁, lock, u₂, u₃, congrArg some e₁.symm, u₄, A.pub.2.2.2.2.2.2.2.2.2.1,
          fun a q => ⟨(Option.some.inj q).symm.trans e₂.symm, length_text R (uv ▸ A.live.view) _ _⟩, u₆, fun _ => ⟨uv, ue, uo⟩⟩⟩
  rw [if_neg q₂, if_neg q₂]
  split_ifs
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  · exact .reply A.toHere (.pure _) (by simp)
end Gyre.Party.Bridge
