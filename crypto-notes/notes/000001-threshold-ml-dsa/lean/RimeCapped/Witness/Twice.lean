import RimeCapped.Witness.TwiceCalls
import RimeCapped.Witness.ControlLone
import RimeCapped.Witness.AlgebraCombine
import RimeCapped.Proof.Counts.Holds
import Common.Tools.Encoding
/-! # Without fresh bytes, two sessions share their nonces -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

/-! ## The inputs of H that a party has read -/
theorem can_osome {p : Step D α} {f : α → Step D β} {b} (c : Can O.rel (p >>= f).run (some b)) :
    ∃ v, Can O.rel p.run (some v) ∧ Can O.rel (f v).run (some b) := (can_obind.1 c).resolve_left nofun
theorem can_take {s : State ρ} {h} {step : Session ρ → Step D (β × State ρ)} {r} (c : Can O.rel (s.take D h step) r) :
    (r.2.key = s.key ∧ r.2.approved = s.approved ∧ r.2.flagged = s.flagged) ∨
      ∃ v u, Can O.rel (step u).run (some (v, r.2)) := by
  obtain ⟨_ | w, d, rfl⟩ := can_map.1 c
  exacts [.inl ⟨rfl, rfl, rfl⟩, .inr ⟨_, _, d⟩]
variable (O a) in
/-- H was asked for the μ of each approved message, at each flagged input, and for its challenge. -/
def Asks (s : State ρ) : Prop := (∀ m ∈ s.approved, ∃ t ∈ s.key, take 64 (O.H (PK.of a t).encode) ++ m ∈ O.dom) ∧
  ∀ y ∈ s.flagged, y ∈ O.dom ∧ take 48 (O.H y) ∈ O.dom
theorem Asks.same {s s' : State ρ} (k : Asks O a s) (e : s'.key = s.key ∧ s'.approved = s.approved ∧ s'.flagged = s.flagged) : Asks O a s' := by
  rw [Asks, e.1, e.2.1, e.2.2]; exact k
theorem Asks.answer {m s r} (k : Asks O a s) (c : Can O.rel (answer D i a x m s) r) : Asks O a r.2 := by
  cases m <;> rw [RimeCapped.answer] at c
  case hash => obtain ⟨_, -, rfl⟩ := can_map.1 c; exact k
  case ask => obtain ⟨_, -, rfl⟩ := can_map.1 c; exact k
  case deal =>
    obtain rfl := can_pure.1 c
    split_ifs with h
    · exact k
    · exact ⟨fun m hm => let ⟨_, e, _⟩ := k.1 m hm; absurd (Option.isSome_of_mem e) h, k.2⟩
  case name => obtain rfl := can_pure.1 c; split_ifs <;> exact k
  case commit =>
    cases e : s.gid <;> rw [e] at c
    · obtain rfl := can_pure.1 c; exact k
    · obtain ⟨_, -, rfl⟩ := can_map.1 c; exact k
  case expire =>
    obtain ⟨_, d, rfl⟩ := can_map.1 c
    exact k.same ((can_take d).resolve_right nofun)
  all_goals
    rcases can_take c with e | ⟨v, u, d⟩
    · exact k.same e
    cases u <;> try cases can_fail.1 d
    obtain ⟨g, d₁, d₂⟩ := can_osome d
    obtain ⟨w, d₃, d₄⟩ := can_osome d₂
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj (can_opure.1 d₄))
    rw [e]
    try exact k
  case reveal.inr.refined =>
    obtain ⟨_, -, d₅⟩ := can_osome d₃
    obtain ⟨_, d₆, -⟩ := can_lbind.1 d₅
    obtain ⟨_, e₁, d₇⟩ := can_bind.1 d₆
    obtain ⟨_, e₂, -⟩ := can_bind.1 d₇
    cases (can_hash.1 e₁).1
    exact ⟨List.forall_mem_cons.2 ⟨⟨g, (can_need.1 d₁).symm, (can_hash.1 e₂).2⟩, k.1⟩, k.2⟩
  case sign.inr.revealed =>
    obtain ⟨_, -, d₅⟩ := can_osome d₃
    obtain ⟨_, d₆, e₀⟩ := can_lift.1 d₅
    cases e₀
    refine ⟨k.1, fun y hy => (List.mem_append.1 hy).elim (fun hy => ?_) (k.2 y)⟩
    obtain ⟨o, ho, e₁⟩ := List.mem_filterMap.1 hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn ..).1 ho
    obtain ⟨z, e₂, rfl⟩ := Option.map_eq_some_iff.1 e₁
    have d₇ := can_each.1 d₆ j
    rw [e₂] at d₇
    obtain ⟨_, -, d₈⟩ := can_osome d₇
    obtain ⟨_, -, d₉⟩ := can_osome d₈
    obtain ⟨_, f₁, f₂⟩ := can_lbind.1 d₉
    obtain ⟨_, f₃, f₄⟩ := can_bind.1 f₁
    obtain ⟨_, f₅, -⟩ := can_bind.1 f₄
    obtain ⟨_, -, f₆⟩ := can_lbind.1 f₂
    obtain ⟨_, -, f₇⟩ := can_osome f₆
    cases Option.some.inj (can_opure.1 f₇)
    exact ⟨(can_hash.1 f₃).2, (can_hash.1 f₃).1 ▸ (can_hash.1 f₅).2⟩
theorem Runs.asks {p : Lead D α} {u u' : Mem ρ} {v} (c : Runs O .fresh i a x p u v u') (k : Asks O a u.1) : Asks O a u'.1 := by
  induction p generalizing u with
  | ret b => rwa [c.pure.2]
  | draw μ f ih => obtain ⟨b, -, c⟩ := c; exact ih b c k
  | ask m f ih =>
    obtain ⟨b, w, d, c⟩ := Runs.bind (p := Common.call m) c
    exact ih b c (k.answer d.call.2)

/-! ## One session -/
theorem Runs.steady {n s l u' gid h t msg e j o} (S : Steady D n) (f : O.Fits) (p : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome)
    (g : s.gid = some gid) (key : s.key = some t) (len : s.sessions.length = h) (room : Room s.books) (res : s.books.res < ρ.Q)
    (c : Runs O .fresh i a x (Wit.lone D i .fresh a t gid h msg e j).run (s, l) o u') :
    ∃ fresh tk b u, ∃ v : Ready ρ, O.F (O.C (.token gid i fresh)) tk ∧ O.commit i a.2 gid tk = some (b, u) ∧
      o = some ((u.y j).1 + scale v.c (whole x).1) ∧ Peak ρ.P v.c ∧ (∃ w, v.input = O.mu (.of a t) msg ++ w1Encode w) ∧
      v.c = sampleInBall (O.H (take 48 (O.H v.input))) ∧ v.input ∈ u'.1.flagged ∧ s.flagged ⊆ u'.1.flagged ∧ u'.1.gid = s.gid ∧ u'.1.key = s.key ∧
      u'.1.sessions.length = h + 1 ∧ u'.1.approved = msg :: s.approved ∧ s.books.next + j % ρ.ns ∈ (s.books.opened ρ.ns).slots ∧
      u'.1.books = ((s.books.opened ρ.ns).drawn ρ.K).answered (s.books.next + j % ρ.ns) v.I v.c := by
  rcases c.lone (by decide) g key len with ⟨-, -, k⟩ | ⟨τ, k, -⟩
  · exact absurd k (S.not_stuck f room)
  obtain ⟨v, hv, y, o', ho⟩ := τ.ready_some x t msg e S p j
  have slot : s.books.next + j % ρ.ns ∈ (s.books.opened ρ.ns).slots :=
    mem_union_right _ (mem_Ico.2 ⟨le_self_add, Nat.add_lt_add_left (Nat.mod_lt _ S.room.2.2.1) _⟩)
  have may : (τ.signed x t msg e).books.MayAnswer (s.books.next + j % ρ.ns) := ⟨res, slot⟩
  simp only [Trace.last, hv, Option.bind_some, if_pos may, State.took, Option.elim] at k
  obtain ⟨rfl, k'⟩ := Prod.mk.inj k
  have shape : (∃ w, v.input = O.mu (.of a t) msg ++ w1Encode w) ∧ v.c = sampleInBall (O.H (take 48 (O.H v.input))) := by
    simp only [Trace.ready, Ora.ready, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hv
    simp only [Trace.revealed, Ora.ch, Ora.ct, and_true]
    exact ⟨_, rfl⟩
  refine ⟨τ.fresh, τ.tk, τ.reply, τ.u, v, τ.own, τ.commit, by rw [y], ho ▸ (S.tests.2 v.I o').2, shape.1, shape.2, ?_, ?_, ?_⟩ <;> rw [k']
  · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨_, (List.mem_ofFn ..).2 ⟨j, rfl⟩, by rw [hv]; rfl⟩)
  · exact List.subset_append_right _ _
  · exact ⟨rfl, rfl, by simp [Trace.signed, len], rfl, slot, rfl⟩

/-! ## Two sessions -/
theorem take_take (o : Out) : (take 64 o).take 48 = take 48 o := List.take_take
theorem both_sessions {gid msg msg' e j} (S : Steady D 2) (p : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (ne : msg ≠ msg') (f : O.Fits)
    {v : View ρ (List (Option (Vec 5 ℤ)))} (en : Ends O (without D i .fresh) (sessions D i .fresh gid [msg, msg'] e j) v) :
    ∃ z z' I I' c c', v.out = [some z, some z'] ∧ v.state.books.charged = [(I', c'), (I, c)] ∧ z - z' = scale (c - c') (whole v.x).1 ∧
      ((∀ y ∈ O.dom, ∀ y' ∈ O.dom, y ≠ y' → take 48 (O.H y) ≠ take 48 (O.H y') ∧ sampleInBall (O.H y) ≠ sampleInBall (O.H y')) → c ≠ c') := by
  obtain ⟨l, -, c⟩ := en.wire
  have f := f.wire .fresh
  have asks := Runs.asks c ⟨nofun, nofun⟩
  obtain ⟨L, -, -, -, hK, hQ, hH⟩ := S.room
  obtain ⟨_, w₁, c₁, c⟩ := Runs.bind c
  obtain ⟨rfl, rfl⟩ := c₁.deal
  obtain ⟨_, w₂, c₂, c⟩ := Runs.bind c
  obtain rfl := c₂.name
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil, add_zero, Option.getD_some, zero_add] at c
  obtain ⟨o, ⟨s, l₁⟩, c₃, c⟩ := Runs.bind c
  obtain ⟨_, w₄, c₄, c⟩ := Runs.bind c
  obtain ⟨o', w₅, c₅, c₄⟩ := Runs.bind c₄
  obtain ⟨_, w₆, c₆, c₄⟩ := Runs.bind c₄
  obtain ⟨rfl, rfl⟩ := c₆.pure
  obtain ⟨rfl, rfl⟩ := c₄.pure
  obtain ⟨out, rfl⟩ := c.pure
  have two : (Books.empty : Books ρ).Holds (ρ.ns + ρ.ns) := by rw [← two_mul]; exact_mod_cast hH
  obtain ⟨fr, tk, b, u, r, own, cm, rfl, pk, ⟨w, inp⟩, ch, fl, -, g, key, len, ap, slot, bk⟩ :=
    c₃.steady S f p rfl rfl rfl ⟨by simp only [Books.empty]; omega, two.fewer L (by omega)⟩ (by simp only [Books.empty]; omega)
  simp only at g key len ap bk fl
  obtain ⟨fr', tk', b', u', r', own', cm', rfl, -, ⟨w', inp'⟩, ch', fl', sub, -, key', -, ap', -, bk'⟩ :=
    c₅.steady S f p g key len (bk ▸ ⟨by simp only [Books.empty, Books.answered, Books.drawn, Books.opened]; omega,
      ((two.open L).drawn _).answer L slot _ pk⟩) (by simp only [bk, Books.empty, Books.answered, Books.drawn, Books.opened]; omega)
  simp only at key' ap' bk' fl' sub asks
  cases f.2 _ _ _ own (wire_token gid i fr fr' ▸ own')
  cases cm.symm.trans cm'
  refine ⟨_, _, r.I, r'.I, r.c, r'.c, out, by rw [bk', bk]; rfl, by rw [sub_scale, add_sub_add_left_eq_sub], fun free => ?_⟩
  obtain ⟨t, ht, m₁⟩ := asks.1 msg (by simp [ap', ap])
  obtain ⟨t', ht', m₂⟩ := asks.1 msg' (by simp [ap'])
  cases (key'.trans key).symm.trans ht
  cases (key'.trans key).symm.trans ht'
  have mu := (free _ m₁ _ m₂ fun e => ne (List.append_cancel_left e)).1
  have input : r.input ≠ r'.input := fun e => mu <| by
    have := congrArg (List.take 48) (List.append_inj_left (inp.symm.trans (e.trans inp')) (by simp only [Ora.mu, length_take64]))
    rwa [Ora.mu, Ora.mu, take_take, take_take] at this
  rw [ch, ch']
  exact (free _ (asks.2 _ (sub fl)).2 _ (asks.2 _ fl').2 (free _ (asks.2 _ (sub fl)).1 _ (asks.2 _ fl').1 input).1).2

theorem twice : Twice := by
  refine ⟨fun ρ D i gid msg msg' e j S p ne => ⟨odds_one S.search fun O f v en b k => ?_, fun hK => ?_⟩, scale_sub_injective⟩
  · obtain ⟨z, z', I, I', c, c', h⟩ := both_sessions S p ne f en
    exact can_pure.1 k ▸ ⟨z, z', I, I', c, c', h.1, h.2.1, h.2.2.1, trivial⟩
  · rw [odds_eq]
    refine pr_near (calls_watch hK gid msg msg' e j _) fun O f free b k => ?_
    rcases can_watch.1 k with k | ⟨v, en, k⟩
    · exact absurd k.1 S.search
    obtain ⟨z, z', I, I', c, c', h⟩ := both_sessions S p ne f en
    exact can_pure.1 k ▸ ⟨z, z', I, I', c, c', h.1, h.2.1, h.2.2.1, h.2.2.2 free⟩
end RimeCapped.Wit
