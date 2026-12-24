import KeyMoves.Proof.LeadQuit
import KeyMoves.Proof.LeadKeys

/-! # Rounds 0 and 1 beside an honest coordinator -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {v : Invite T} {good : Role → Bool} {s s' : State T} {y : Talk T} {t : Task T} {i j l : Role} {r r' : Run T} {S : Prop}

/-- No good role is identified, and each that goes on can take a task on the roles that go on. -/
theorem Goes.talk (hH : Injective D.H) (e : Goes ok (talk D C A v good) z y z') (h : Reached D C z.2) (c : S → Troupe D v good z.2.1)
    (steady : S → A.faults = false) : Reached D C z'.2 ∧ Still D S v good (fun _ => none) z.2.1 z'.2.1 ∧ Talked D A S v good y z'.2.1 := by
  unfold KeyMoves.talk at e
  extract_lets blank at e
  replace e := e.bind; obtain ⟨_, z₀, g₀, e⟩ := e
  replace e := e.memory.bind; obtain ⟨opened, z₁, g₁, e⟩ := e
  extract_lets n num at e
  replace e := e.bind; obtain ⟨_, z₂, g₂, e⟩ := e
  replace e := e.now.memory
  extract_lets sent nc leaf out₀ here list at e
  replace e := e.bind; obtain ⟨r, z₃, g₃, e⟩ := e
  replace e := e.bind; obtain ⟨_, z₄, g₄, e⟩ := e
  replace e := e.now.memory
  extract_lets disputes out₁ fine pairs at e
  replace e := e.bind; obtain ⟨r', z₅, g₅, e⟩ := e
  replace e := e.bind; obtain ⟨_, z₆, g₆, e⟩ := e
  replace e := e.now.memory
  extract_lets out₂ out twins at e
  replace e := e.pure
  obtain ⟨rfl, rfl⟩ := e
  -- Round 0.
  obtain ⟨h₀, c₀⟩ := g₀.gapMay hH h steady
  obtain ⟨h₁, c₁, all₁, op₁⟩ := g₁.opens hH h₀ (fun s => (c s).calm (c₀.calm s)) fun j hj => ⟨(List.mem_filter.1 hj).1, (of_decide_eq_true (List.mem_filter.1 hj).2).1⟩
  obtain ⟨h₂, c₂⟩ := g₂.gapMay hH h₁ steady
  obtain ⟨tr₂, t₂⟩ := id h₂
  have sends (j) (hj : j ∈ v.invited) (g : good j = true) : (sent j = none ∧ (S → ∃ x j, A.late x j = true)) ∨ ((sent j).isSome ∧ num j = some (n j) ∧
      nc j = (v.owner j, n j) ∧ ∃ r, Opened D v j (n j) z₂.2.1 r ∧ ∀ l ∈ v.peers j, r.out l = some (leaf j l)) := by
    rcases e : opened.lookup j with _ | b
    · refine .inl ⟨by simp [sent, g, e], fun _ => ⟨z₀.1, j, by_contra fun l => ?_⟩⟩
      simpa [e] using all₁ j (List.mem_filter.2 ⟨hj, by simpa [g] using l⟩)
    obtain ⟨no, s⟩ | ⟨s, r, o⟩ := op₁ j b e
    · exact .inl ⟨by simp [sent, g, e, no], (absurd · s)⟩
    have hn : b.1 = n j := by simp [n, e]
    have hnum : num j = some (n j) := by simp [num, n, e]
    obtain live | ⟨no, dead⟩ := Alive.lasts (.inl (hn ▸ o).live) (hnum ▸ c₂.lasts j hj g)
    swap; · exact .inl ⟨by cases b.2 <;> simp [sent, g, e, dead.1], (absurd · no)⟩
    have o₂ := (hn ▸ o).later c₂.toBefore live
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 s
    have hs : sent j = some ((v.owner j, n j), fun l => (r.out l).getD blank) := by simp [sent, g, e, hw, o₂.live.run]
    refine .inr ⟨by simp [hs], hnum, by simp [nc, hs], r, o₂, fun l hl => ?_⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (((t₂.fine (.head o₂.live.run)).outs l).2 (by rwa [o₂.invite, o₂.me]))
    simp [leaf, hs, ha]
  have fair₀ : Just S A good v.invited out₀ := .judge fun j hj g => (sends j hj g).imp_right fun ⟨s, _, hnc, r, o, out⟩ =>
    let ⟨a, ha⟩ := Option.isSome_iff_exists.1 s
    ⟨a, ha, decide_eq_true fun l hl => let ⟨u₁, u₂, u₃, _⟩ := o.leaf t₂ (out l hl); ⟨u₁, u₂, u₃, hnc ▸ o.signed l _ (out l hl)⟩⟩
  have inv {j} (hj : j ∈ here) : j ∈ v.invited := (List.mem_filter.1 hj).1
  have passed {j} (hj : j ∈ here) := (passes_judge (inv hj)).1 (of_decide_eq_true (List.mem_filter.1 hj).2)
  have runs {j} (hj : j ∈ here) (g : good j = true) := ((sends j (inv hj) g).resolve_left fun e => by obtain ⟨_, a, -⟩ := passed hj; simp [a] at e).2
  have apart : Apart v good here n := fun i hi j hj gi gj e => by
    obtain ⟨-, -, a, o, -⟩ := runs hi gi; obtain ⟨-, -, b, o', -⟩ := runs hj gj
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    cases o.live.run.symm.trans (e₁ ▸ e₂ ▸ o'.live.run)
    exact o.me.symm.trans o'.me
  have listed {i x} (e : (i, x) ∈ list) : i ∈ here ∧ x = nc i := by obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 e; exact ⟨a, rfl⟩
  have firsts : list.map Prod.fst = here := by simp [list, Function.comp_def]
  have nd : here.Nodup := v.invited_nodup.filter _
  -- Round 1.
  let O (j : Role) (y : Com T × ℕ) : Prop := ∃ l, (j, l) ∈ pairs ∧ y = (v.side l.new, l.index)
  obtain ⟨h₃, -, c₃, -, done₃⟩ := g₃.doAll hH h₂ apart nd (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun j s => ∃ r, Opened D v j (n j) s r ∧ (∀ l ∈ v.peers j, r.out l = some (leaf j l)) ∧
      ∀ i ∈ here, i ∈ v.peers j → s.Signed D (v.side i.new) i.index (.leaf v (nc i) (leaf i j)))
    (Q := fun j _ s => ∃ r Z, Heard D v list leaf j (n j) Z (O j) s r)
    (fun j hj g _ => let ⟨_, _, r, o, out⟩ := runs hj g
      ⟨r, o, out, fun i hi p => let ⟨_, _, a⟩ := passed hi; (of_decide_eq_true a j (peers_symm p (inv hj))).2.2.2⟩)
    (fun _ _ _ k ⟨r, a, b, d⟩ => ⟨r, a.kept k, b, fun i hi p => k.signed (d i hi p)⟩) (fun _ _ _ _ k ⟨r, Z, a⟩ => ⟨r, Z, a.kept k⟩)
    fun j hj g _ _ _ t ⟨r, o, out, signed⟩ => ⟨sure_hear (leaf := (leaf · j)) o.live o.step (firsts ▸ nd) (fun y hy => o.invite ▸ inv (listed hy).1)
      (by rw [o.me, ← (runs hj g).2.1]; exact List.mem_map.2 ⟨j, hj, rfl⟩) (fun y hy p => by
        rw [o.invite, o.me] at p ⊢
        obtain ⟨_, -, a⟩ := passed (listed hy).1
        obtain ⟨u₁, u₂, u₃, -⟩ := of_decide_eq_true a j (peers_symm p (inv hj))
        exact ⟨u₁, u₂, u₃, (listed hy).2 ▸ signed _ (listed hy).1 p⟩), fun _ _ e => (Can.did e.can).hears hH t o out⟩
  obtain ⟨h₄, c₄⟩ := g₄.gapMay hH h₃ steady
  have hears (j) (hj : j ∈ here) (g : good j = true) : (disputes j = none ∧ (S → ∃ x j, A.late x j = true)) ∨
      ∃ Z r, disputes j = some Z ∧ Heard D v list leaf j (n j) Z (O j) z₄.2.1 r := by
    have := done₃ j hj g
    split at this
    · exact .inl ⟨by simp [disputes, g, this], fun _ => ⟨_, _, ‹_›⟩⟩
    · obtain ⟨o, e, r, Z, a⟩ := this
      obtain live | ⟨no, dead⟩ := Alive.lasts (.inl a.live) ((runs hj g).1 ▸ c₄.lasts j (inv hj) g)
      swap; · exact .inl ⟨by simp [disputes, g, e, dead.1], (absurd · no)⟩
      have a₄ := a.later c₄.toBefore live
      exact .inr ⟨Z, r, by simp [disputes, g, e, a₄.live.run, a.disputed], a₄⟩
  have fair₁ : Just S A good here out₁ := .judge fun j hj g => (hears j hj g).imp_right fun ⟨Z, r, e, a⟩ =>
    ⟨Z, e, decide_eq_true fun i hi => let ⟨_, u, p, s, _⟩ := a.fails i hi; ⟨(listed u).1, p, (listed u).2 ▸ s⟩⟩
  have came {j} (hj : j ∈ fine) : j ∈ here := (List.mem_filter.1 hj).1
  have tested {j} (hj : j ∈ fine) := (passes_judge (came hj)).1 (of_decide_eq_true (List.mem_filter.1 hj).2)
  have paired {i j} : (i, j) ∈ pairs ↔ j ∈ fine ∧ i ∈ (disputes j).getD [] ∧ i ∈ fine := by simp [pairs]
  have heard (j) (hj : j ∈ fine) (g : good j = true) : ∃ r, Heard D v list leaf j (n j) ((disputes j).getD []) (O j) z₄.2.1 r := by
    obtain ⟨_, a, -⟩ := tested hj
    obtain ⟨Z, r, e, b⟩ := (hears j (came hj) g).resolve_left (by simp [a])
    exact ⟨r, e ▸ b⟩
  have disputed {i j} (e : (i, j) ∈ pairs) : i ∈ v.peers j ∧ z₄.2.1.Signed D (v.side j.new) j.index (.dispute v (nc i) (leaf i j)) := by
    obtain ⟨a, b, -⟩ := paired.1 e
    obtain ⟨Z, u, w⟩ := tested a
    rw [u] at b
    exact (of_decide_eq_true w i b).2
  -- Shown coins.
  obtain ⟨h₅, c₅, heard₅, shown⟩ := g₅.coins hH h₄ (fun i hi j hj => apart i (came hi) j (came hj)) heard fun w hw => by
    obtain ⟨hw, g⟩ := List.mem_filter.1 hw
    replace g := (of_decide_eq_true g).1
    obtain ⟨a, -, b⟩ := paired.1 hw
    exact ⟨b, g, peers_symm (disputed hw).1 (inv (came a)), ⟨_, hw, rfl⟩, (runs (came b) g).2.1 ▸ (disputed hw).2⟩
  obtain ⟨h₆, c₆⟩ := g₆.gapMay hH h₅ steady
  have ends {i j} (e : (i, j) ∈ pairs) : i ∈ out.map (·.1) ∨ j ∈ out.map (·.1) := by
    have : ∃ w ∈ out₂, w.1 = i ∨ w.1 = j := ⟨_, List.mem_map.2 ⟨_, e, rfl⟩, by dsimp only; split <;> [simp; (split <;> simp)]⟩
    obtain ⟨w, hw, a⟩ := this
    exact a.imp (fun a => List.mem_map.2 ⟨w, List.mem_append_right _ hw, a⟩) fun a => List.mem_map.2 ⟨w, List.mem_append_right _ hw, a⟩
  have fair₂ : Fair A good v.invited out₂ := fun w hw => by
    obtain ⟨⟨i, j⟩, e, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b, d⟩ := paired.1 e
    have late (g : good i = true) : (∃ x j, A.late x j = true) ∧ r'.lookup (i, j) = none ∨
        ∃ o, r'.lookup (i, j) = some (some o) ∧ z₅.2.1.Knows D (leaf i j).ct.secret := by
      rcases f : r'.lookup (i, j) with _ | o
      · refine .inl ⟨⟨z₄.1, i, by_contra fun l => ?_⟩, rfl⟩
        simpa [f] using shown.1 (i, j) (List.mem_filter.2 ⟨e, by simpa [g] using l⟩)
      · exact .inr (let ⟨o, u, w⟩ := shown.2 _ _ f; ⟨o, congrArg _ u, w⟩)
    dsimp only
    split
    · next f => exact ⟨inv (came d), fun g => ⟨rfl, ((late g).resolve_right fun ⟨o, u, _⟩ => by simp [g, u] at f).1⟩⟩
    rename_i s f
    dsimp only
    split
    · next u =>
      refine ⟨inv (came a), fun g => ?_⟩
      obtain ⟨r, hr⟩ := heard j a g
      obtain ⟨x, m, -, -, no⟩ := hr.fails i b
      exact (no (by rw [(listed m).2, u.2.2, Ct.open, u.2.1, if_pos rfl])).elim
    · next u =>
      refine ⟨inv (came d), fun g => (u ?_).elim⟩
      obtain ⟨o, w, kn⟩ := (late g).resolve_left fun w => by simp [g, w.2] at f
      obtain rfl : (leaf i j).ct.secret = s := by simpa [g, w] using f
      obtain ⟨-, hnc, r, o, out⟩ := runs (came d) g
      obtain ⟨-, -, -, u₁, u₂⟩ := o.leaf t₂ (out j (peers_symm (disputed e).1 (inv (came a))))
      exact ⟨c₆.knows kn, u₁, hnc ▸ u₂⟩
  have fair : Just S A good v.invited out := (fair₀.append (fair₁.mono fun _ => inv)).append fair₂.just
  have stays {j} (hj : j ∈ v.invited.filter (· ∉ out.map (·.1) ++ twins)) : j ∈ fine ∧ j ∉ out.map (·.1) ∧ j ∉ twins := by
    obtain ⟨a, b⟩ := List.mem_filter.1 hj
    simp only [out, List.map_append, List.mem_append, not_or, decide_eq_true_eq] at b ⊢
    exact ⟨List.mem_filter.2 ⟨List.mem_filter.2 ⟨a, decide_eq_true b.1.1.1⟩, decide_eq_true b.1.1.2⟩, b⟩
  refine ⟨h₆, (c₀.trans c₁.still).trans (c₂.none.trans (c₃.none.still.trans (c₄.none.trans (c₅.still.trans c₆.none)))), v.invited_nodup.filter _,
    fun _ h => (List.mem_filter.1 h).1, fun i hi j hj => apart i (came (stays hi).1) j (came (stays hj).1), fair.append fun w hw => ?_,
    List.filter_sublist, fun l hl => by simp [hl, Function.comp_def], fun j hj g => let ⟨_, _, _, o, _⟩ := runs (came (stays hj).1) g; o.sides, fun j hj g => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b⟩ := List.mem_filter.1 hi
    obtain ⟨-, l, hl, e⟩ := of_decide_eq_true b
    exact ⟨a, fun g => ⟨rfl, fun s => ((fair l hl).2 ((c s).both i a _ (fair l hl).1 g e)).2 s⟩⟩
  · obtain ⟨a, b, -⟩ := stays hj
    obtain ⟨r, u⟩ := heard₅ j a g
    have calm (l) (hl : l ∈ v.invited.filter (· ∉ out.map (·.1) ++ twins)) : l ∉ (disputes j).getD [] :=
      fun m => (ends (paired.2 ⟨a, m, (stays hl).1⟩)).elim (stays hl).2.1 b
    refine ⟨r, Alive.lasts (.inl u.live) ((runs (came a) g).1 ▸ c₆.lasts j (inv (came a)) g), u.step,
      ⟨u.invite, u.me, u.list_eq, u.out, fun l hl p => u.got l (firsts ▸ came (stays hl).1) p (calm l hl)⟩,
      fun l hl => ⟨firsts ▸ came (stays hl).1, u.disputed ▸ calm l hl, fun m => ?_⟩⟩
    obtain ⟨i, e, same⟩ := u.opened _ m
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ((ends e).resolve_left b)
    exact (stays hl).2.2 (List.mem_filter.2 ⟨(List.mem_filter.1 hl).1, decide_eq_true ⟨(stays hl).2.1, w, hw, same.symm⟩⟩)

end KeyMoves
