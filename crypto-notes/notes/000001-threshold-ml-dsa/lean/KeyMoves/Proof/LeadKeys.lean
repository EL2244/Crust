import KeyMoves.Proof.LeadSure

/-! # The run of a good role in rounds 0 and 1 -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {v : Invite T} {good : Role → Bool} {s s' : State T} {i j l : Role} {r r' : Run T} {k : ℕ → T.V} {tr : List (State T)} {n : ℕ} {S : Prop}

theorem signed_own {p K a w} {ws : List (Word T)} (h : Trace D C k (s :: tr)) (sits : s.Sits D p K a) (e : w ∈ ws) (logs : s'.logs.sigs = s.logs.sigs ++ ws.map fun w => (p, D.H w)) :
    s'.Signed D K a w := ⟨_, (h.seat_ok (.head _) sits.seat).2.1, .inr (logs ▸ List.mem_append_right _ (List.mem_map.2 ⟨w, e, rfl⟩))⟩
theorem update_self_run {p ws x r₀} {y : Local T} : (((s.put p { y with runs := update x n r₀ }).sign D p ws).place p).runs n = r₀ := by simp

/-- The role has taken the invitation and signed its leaves. -/
structure Opened (D : Design T) (v : Invite T) (j : Role) (n : ℕ) (s : State T) (r : Run T) : Prop where
  (live : s.Live D (v.owner j) n r) (step : r.step = 0) (invite : r.invite = v) (me : r.me = j) (opened : r.opened = [])
  sides : (∀ b, (v.side b).Admissible D) ∧ ∀ l ∈ v.invited, ((v.side l.new).line l.index).isSome
  signed : ∀ l a, r.out l = some a → s.Signed D (v.side j.new) j.index (.leaf v (v.owner j, n) a)
theorem Opened.later (a : Opened D v j n s r) (k : Before s s') (live : s'.Live D (v.owner j) n r) : Opened D v j n s' r :=
  { a with live, signed := fun l b e => k.signed (a.signed l b e) }
theorem Opened.kept (a : Opened D v j n s r) (k : Kept (v.owner j) (some n) s s') : Opened D v j n s' r := a.later k.toBefore (k.live a.live)
theorem Did.opens (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s (.invite (v.owner j) v j.new) s') (hj : j ∈ v.invited) : ∃ r, Opened D v j (s.place (v.owner j)).count s' r := by
  have kept := d.kept hH h (p := v.owner j) (n := none) ⟨nofun, nofun⟩
  cases d with | invite sits _ old young lines loads run =>
  obtain ⟨x, line⟩ := Option.isSome_iff_exists.1 (lines j hj)
  obtain ⟨-, own, -, adm⟩ := h.seat_ok (.head _) sits.seat
  cases adm.1.line_inj own line (by rw [Invite.owner, Com.owner, line]; rfl)
  subst run
  refine ⟨_, ⟨⟨_, _, kept.sits sits⟩, update_self_run⟩, rfl, rfl, rfl, rfl, ⟨fun | false => old | true => young, lines⟩, fun l a e => ?_⟩
  dsimp only [Local.fresh] at e
  split at e <;> cases e
  exact signed_own h sits (List.mem_map.2 ⟨l, ‹_›, rfl⟩) rfl
theorem Opened.leaf (h : Trace D C k (s :: tr)) (o : Opened D v j n s r) {a} (e : r.out l = some a) : a.src = j ∧ a.dst = l ∧ a.ek = v.owner l ∧
    a.ct = ⟨v.owner l, a.ct.secret⟩ ∧ (a.half, a.tagKey) = halves D a.ct.secret v (v.owner j, n) j l a.ct := by
  obtain ⟨u₁, u₂, u₃, ⟨x, hx, u₄⟩, -, u₅⟩ := (h.fine (.head o.live.run)).out l a e
  rw [o.invite] at hx u₅; rw [o.me] at u₁ u₅
  have : v.owner l = a.ct.target := by rw [u₄, Invite.owner, Com.owner, show _ = some x from hx]; rfl
  exact ⟨u₁, u₂, u₃.trans this.symm, by rw [this], u₅⟩
/-- All good roles that are not late take the invitation, or refuse it if `S` fails. -/
theorem Goes.opens (hH : Injective D.H) {ls : List Role} {out} (e : Goes ok (ls.mapM fun j => do
      let n := ((← KeyMoves.now).place (v.owner j)).count; Pure.pure (j, n, ← KeyMoves.doAct D C (.invite (v.owner j) v j.new))) z out z')
    (h : Reached D C z.2) (c : S → Troupe D v good z.2.1) (sub : ∀ j ∈ ls, j ∈ v.invited ∧ good j = true) :
    Reached D C z'.2 ∧ Calm v good (fun _ => none) z.2.1 z'.2.1 ∧ (∀ j ∈ ls, (out.lookup j).isSome) ∧
      ∀ j b, out.lookup j = some b → (b.2 = none ∧ ¬ S) ∨ b.2.isSome ∧ ∃ r, Opened D v j b.1 z'.2.1 r := by
  obtain ⟨⟨a, b⟩, all⟩ := Goes.mapM (R := fun _ _ => True) (I := fun w => Reached D C w.2 ∧ Calm v good (fun _ => none) z.2.1 w.2.1) (P := fun _ _ => True)
    (Q := fun j a w => a.1 = j ∧ ((a.2.2 = none ∧ ¬ S) ∨ a.2.2.isSome ∧ ∃ r, Opened D v j a.2.1 w.2.1 r)) (List.pairwise_of_forall fun _ _ => trivial)
    (fun j hj w a w' ⟨i₁, i₂⟩ _ e => by
      obtain ⟨o, w₁, e₁, e₂⟩ := e.now.bind
      obtain ⟨rfl, rfl⟩ := e₂.pure
      obtain ⟨hj, g⟩ := sub j hj
      obtain ⟨tr, t⟩ := id i₁
      obtain ⟨j₁, -, -, ⟨rfl, rfl, no⟩ | ⟨out, rfl, e₃⟩⟩ := e₁.doAct i₁ rfl
      · exact ⟨⟨i₁, i₂⟩, ⟨rfl, .inl ⟨rfl, fun s => have c' := (c s).calm i₂; no (let ⟨_, lo⟩ := c'.loads j hj g
          sure_invite (c'.sits j hj g) hj c'.sides c'.lines lo)⟩⟩, fun _ _ => ⟨fun _ _ => trivial, fun _ _ h => h⟩⟩
      have d := Can.did e₃.can
      exact ⟨⟨j₁, i₂.trans ⟨d.before, fun _ _ _ => d.kept hH t ⟨nofun, nofun⟩⟩⟩, ⟨rfl, .inr ⟨rfl, d.opens hH t hj⟩⟩,
        fun _ _ => ⟨fun _ _ => trivial, fun _ _ ⟨u, w⟩ => ⟨u, w.imp_right fun ⟨w, r, q⟩ => ⟨w, r, q.kept (d.kept hH t ⟨nofun, fun _ _ h => h⟩)⟩⟩⟩⟩) e ⟨h, .refl⟩ fun _ _ => trivial
  obtain ⟨u, w⟩ := lookup_forall₂ (Q := fun j (a : ℕ × Option (List (Val T))) => (a.2 = none ∧ ¬ S) ∨ a.2.isSome ∧ ∃ r, Opened D v j a.1 z'.2.1 r) all
  exact ⟨a, b, fun j hj => let ⟨_, e, _⟩ := u j hj; by rw [e]; rfl, fun j b e => (w _ (mem_of_lookup e)).2⟩

/-- The role has taken the reply of round 1, and it disputes the roles `Z`. It has shown coins only toward places that meet `O`. -/
structure Heard (D : Design T) (v : Invite T) (list : List (Role × Nonce)) (leaf : Role → Role → Leaf T) (j : Role) (n : ℕ) (Z : List Role)
    (O : Com T × ℕ → Prop) (s : State T) (r : Run T) : Prop where
  (live : s.Live D (v.owner j) n r) (step : r.step = 1) (invite : r.invite = v) (me : r.me = j) (list_eq : r.list = list) (disputed : r.disputed = Z)
  (out : ∀ l ∈ v.peers j, r.out l = some (leaf j l)) (opened : ∀ y ∈ r.opened, O y)
  got : ∀ l ∈ list.map Prod.fst, l ∈ v.peers j → l ∉ Z → r.got l = some (leaf l j)
  fails : ∀ i ∈ Z, ∃ nc, (i, nc) ∈ list ∧ i ∈ v.peers j ∧ s.Signed D (v.side j.new) j.index (.dispute v nc (leaf i j)) ∧
    ((leaf i j).half, (leaf i j).tagKey) ≠ halves D ((leaf i j).ct.open (v.owner j)) v nc i j (leaf i j).ct
variable {list : List (Role × Nonce)} {leaf : Role → Role → Leaf T} {Z : List Role} {O : Com T × ℕ → Prop}
theorem Heard.later (a : Heard D v list leaf j n Z O s r) (k : Before s s') (live : s'.Live D (v.owner j) n r) : Heard D v list leaf j n Z O s' r :=
  { a with live, fails := fun i hi => let ⟨nc, b, c, d, e⟩ := a.fails i hi; ⟨nc, b, c, k.signed d, e⟩ }
theorem Heard.kept (a : Heard D v list leaf j n Z O s r) (k : Kept (v.owner j) (some n) s s') : Heard D v list leaf j n Z O s' r :=
  a.later k.toBefore (k.live a.live)
theorem Did.hears (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s (.hear (v.owner j) n list (leaf · j)) s') (a : Opened D v j n s r)
    (out : ∀ l ∈ v.peers j, r.out l = some (leaf j l)) : ∃ r Z, Heard D v list leaf j n Z O s' r := by
  have kept := d.kept hH h (p := v.owner j) (n := none) ⟨nofun, nofun⟩
  cases d with | hear live next =>
  cases a.live.run.symm.trans live.run
  cases next
  obtain ⟨K, b, sits⟩ := a.live.sits
  have seat := sits.seat.symm.trans (h.seat_of_run (.head a.live.run))
  rw [a.invite, a.me] at seat; cases seat
  refine ⟨_, _, kept.lives live putRun_run, rfl, a.invite, a.me, rfl, rfl, out, by simp [a.opened], fun l hl p no => ?_, fun i hi => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact if_pos ⟨List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by rw [a.invite, a.me]; exact decide_eq_true p⟩, rfl⟩, no⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
    obtain ⟨u, w⟩ := List.mem_filter.1 hy
    obtain ⟨u₁, u₂⟩ := List.mem_filter.1 u
    rw [a.invite, a.me] at u₂ w
    exact ⟨y.2, u₁, of_decide_eq_true u₂, signed_own h sits (List.mem_map.2 ⟨y, hy, by rw [a.invite]⟩) rfl, of_decide_eq_true w⟩
theorem Did.showsCoins (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s (.openCoins (v.owner j) n l) s') (a : Heard D v list leaf j n Z O s r)
    (p : l ∈ v.peers j) (o : O (v.side l.new, l.index)) : s'.Knows D (leaf j l).ct.secret ∧ ∃ r, Heard D v list leaf j n Z O s' r := by
  have kept := d.kept hH h (p := v.owner j) (n := none) ⟨nofun, nofun⟩
  cases d with | openCoins live next out =>
  cases a.live.run.symm.trans live.run
  cases out.symm.trans (a.out l p)
  cases next
  refine ⟨knows_iff.2 (.inl (List.mem_append_right _ (.head _))), { r with opened := (r.invite.side l.new, l.index) :: r.opened }, { a with
    live := kept.lives live (by simp), opened := fun y hy => ?_
    fails := fun i hi => let ⟨nc, b, c, d, e⟩ := a.fails i hi; ⟨nc, b, c, kept.signed d, e⟩ }⟩
  exact (List.mem_cons.1 hy).elim (fun e => by rw [e, a.invite]; exact o) (a.opened y)
/-- The good roles show the coins of their disputed leaves. -/
theorem Goes.coins (hH : Injective D.H) {ps : List (Role × Role)} {fine : List Role} {n : Role → ℕ} {Z : Role → List Role} {O : Role → Com T × ℕ → Prop} {out}
    (e : Goes ok (ps.mapM fun w => (w, ·) <$> KeyMoves.doAct D C (.openCoins (v.owner w.1) (n w.1) w.2)) z out z') (h : Reached D C z.2)
    (apart : Apart v good fine n) (heard : ∀ j ∈ fine, good j = true → ∃ r, Heard D v list leaf j (n j) (Z j) (O j) z.2.1 r)
    (due : ∀ w ∈ ps, w.1 ∈ fine ∧ good w.1 = true ∧ w.2 ∈ v.peers w.1 ∧ O w.1 (v.side w.2.new, w.2.index) ∧
      z.2.1.Signed D (v.side w.2.new) w.2.index (.dispute v (v.owner w.1, n w.1) (leaf w.1 w.2))) :
    Reached D C z'.2 ∧ Calm v good (fun _ => none) z.2.1 z'.2.1 ∧ (∀ j ∈ fine, good j = true → ∃ r, Heard D v list leaf j (n j) (Z j) (O j) z'.2.1 r) ∧
      (∀ w ∈ ps, (out.lookup w).isSome) ∧ ∀ w b, out.lookup w = some b → ∃ o, b = some o ∧ z'.2.1.Knows D (leaf w.1 w.2).ct.secret := by
  obtain ⟨⟨a, b, c⟩, all⟩ := Goes.mapM (R := fun _ _ => True) (I := fun w => Reached D C w.2 ∧ Calm v good (fun _ => none) z.2.1 w.2.1 ∧
      ∀ j ∈ fine, good j = true → ∃ r, Heard D v list leaf j (n j) (Z j) (O j) w.2.1 r) (P := fun _ _ => True)
    (Q := fun i a w => a.1 = i ∧ ∃ o, a.2 = some o ∧ w.2.1.Knows D (leaf i.1 i.2).ct.secret) (List.pairwise_of_forall fun _ _ => trivial)
    (fun i hi w a w' ⟨i₁, i₂, i₃⟩ _ e => by
      replace e := e.map
      obtain ⟨o, e, rfl⟩ := e
      obtain ⟨m, g, p, o, signed⟩ := due i hi
      obtain ⟨r, u⟩ := i₃ _ m g
      obtain ⟨tr, t⟩ := id i₁
      obtain ⟨j₁, -, -, ⟨-, -, no⟩ | ⟨out, rfl, e₃⟩⟩ := e.doAct i₁ rfl
      · exact (no (sure_openCoins u.live u.step (u.out _ p) (by rw [u.invite]; exact i₂.signed signed))).elim
      have d := Can.did e₃.can
      obtain ⟨kn, next⟩ := d.showsCoins hH t u p o
      refine ⟨⟨j₁, i₂.trans ⟨d.before, fun _ _ _ => d.kept hH t ⟨nofun, nofun⟩⟩, fun j hj gj => ?_⟩, ⟨rfl, _, rfl, kn⟩,
        fun _ _ => ⟨fun _ _ => trivial, fun _ _ ⟨u, o, w, q⟩ => ⟨u, o, w, d.before.knows q⟩⟩⟩
      by_cases same : j = i.1
      · exact same ▸ next
      · exact (i₃ j hj gj).imp fun _ u => u.kept (d.kept hH t ⟨nofun, fun _ e f => same (apart j hj _ m gj g (by cases e; rw [f.1, f.2]))⟩))
    e ⟨h, .refl, heard⟩ fun _ _ => trivial
  obtain ⟨u, w⟩ := lookup_forall₂ (Q := fun (i : Role × Role) (a : Option (List (Val T))) => ∃ o, a = some o ∧ z'.2.1.Knows D (leaf i.1 i.2).ct.secret) all
  exact ⟨a, b, c, fun j hj => let ⟨_, e, _⟩ := u j hj; by rw [e]; rfl, fun j b e => (w _ (mem_of_lookup e)).2⟩

end KeyMoves
