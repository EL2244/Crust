import Pingo.Game.Wire.Step.AnswerReads

/-! # Pingo: a view that closes and clears may release -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {s : Mir Γ} {L : Rec Γ} {h : Ghost Γ}

theorem publicOf_c (c : Challenge) (w : Γ.tw.W) (o : Score) : (publicOf c w o).c = c := rfl
/-- The item in the own slot is the own proof. -/
theorem own (P : Plain g L) {Y j pid tr b ct k c o π m v p x mu cm d} (B : BlockOk g s L Y j pid tr b (.proved ct k c o π))
    (K : Kappas s pid j (m j)) (t : L.Turned tr pid Y m) (e : L.Gave (.content tr b mu cm d) v.ct) (r : L.Reads Y v p x)
    (hp : x.p = j) (κ : (m x.p).kappa (turnOf x.p b) = some x.κ) (hct : v.ct = ct) (hk : v.k = k) (hc : c.ct = v.pick)
    (ho : v.o p = o) (hπ : v.π p = π) : s.ledger.Own pid b ct k j x := by
  obtain ⟨-, ⟨-, tw⟩, -, -, lt, sc, cc, pr, D, w, u, f, lv, we, fo⟩ := B
  obtain ⟨-, -, n, π', -, R, ch⟩ := P.reads_on r t e
  obtain ⟨ω, hω, mω⟩ := tw k lt
  subst hp hct hk ho hπ
  rw [← hc, ← cc, ← P.mints _ _ mω] at R
  rw [n, π', ← hc] at ch
  have first := (P.calls ch.1).trans (P.mints _ _ f).symm
  have step : ∀ l : Fin 9, x.coins.h l.castSucc = D l.castSucc → (x.coins.h l.succ, x.coins.s l) = (D l.succ, u l) := fun l e =>
    (P.calls (ch.2.1 l)).trans (e ▸ (P.mints _ _ (lv l)).symm)
  have all : ∀ l : Fin 10, x.coins.h l = D l := fun l =>
    Fin.induction (congrArg Prod.fst first) (fun l e => congrArg Prod.fst (step l e)) l
  have hs : x.coins.s = u := funext fun l => congrArg Prod.snd (step l (all _))
  have hw : x.coins.w = w := congrArg Prod.snd first
  refine ⟨⟨ω, _, hω, by rw [R]; exact sc, by rw [R]; rfl⟩, K _ _ κ, ?_, ?_, ?_⟩
  · rw [π']; exact pr
  · rw [π', hw]; exact we
  · rw [π', hs]; exact fo

/-- If all honest active signers are bound and have responded under a view that clears, then the view may release. -/
theorem releasable (row : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (T : Tabs g C key s L) (N : Names g C key s L h)
    (nf : ¬ L.Flaw C s.truth.tapes) {vw x y} (hx : s.ledger.scene vw = some x) (hy : s.ledger.place x.ct = some y)
    (all : ∀ j, y.2.2.S j ∉ C → Γ.Active y.2.1 j → s.ledger.Has (.bind x.ct j) ∧ s.ledger.Has (.respond vw j))
    (clear : x.Clears s.truth.tapes y.2.2 C) : s.ledger.Releasable C s.truth.tapes s.truth.pick y.1 y.2.1 y.2.2 x := by
  have P := plain T nf
  obtain ⟨pid, b, Y⟩ := y
  obtain ⟨y', hy', v, tr, m, hv, vct, vk, lt, t, ⟨mu, cm, d, e⟩, win, it⟩ := (N.viewed vw).2 x hx
  obtain rfl : (pid, b, Y) = y' := Option.some.inj (hy.symm.trans hy')
  dsimp only at all clear lt t e win it ⊢
  have rd p := P.reads_on (it p).1 t (vct ▸ e)
  have hc p : (x.item p).P.c = sampleInBall (hashOn g (List.ofFn v.pick)) :=
    (congrArg Relation.Public.c (rd p).2.2.2.2.2.1).trans (publicOf_c _ _ _)
  have ho p : (x.item p).P.sent = v.o p := congrArg Relation.Public.sent (rd p).2.2.2.2.2.1
  -- each honest active signer has opened on the content, and has scored at the challenge of the view
  have each : ∀ j, Y.S j ∉ C → Γ.Active b j → s.book.opened x.ct j ∧ ∃ sum sd, L.Gave (.sum pid b sum) d ∧
      (∀ a, L.Gave (.commit pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a)) ∧
      (pickOn g key mu (openedOn g Y j pid b x.k sd sum)).map (·.c) = some (sampleInBall (hashOn g (List.ofFn v.pick))) := by
    intro j hj a
    obtain ⟨bd, rs⟩ := all j hj a
    obtain ⟨x', hx', y', hy', p, -, ⟨w, o, -, sc, -⟩, -⟩ := N.respond vw j rs
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    obtain rfl : (pid, b, Y) = y' := Option.some.inj (hy.symm.trans hy')
    obtain ⟨ct, tr', mu', cm', d', sum, sd, Y', hY', pl, op, e', su, co, pk⟩ := N.scored _ _ _ _ _ _ sc
    obtain rfl : Y = Y' := Option.some.inj ((Ledger.place_layout hy).symm.trans hY')
    obtain ⟨y', hy', one, -⟩ := (N.bound x.ct j).2 bd
    obtain rfl : (pid, b, Y) = y' := Option.some.inj (hy.symm.trans hy')
    obtain rfl : ct = x.ct := one ct pl ((N.replied ct j).2 ((N.opened ct j).2 op).1).1
    cases P.gave e e'
    exact ⟨op, sum, sd, su, co, by rw [pk, hc]⟩
  obtain ⟨j₀, a₀, h₀⟩ := exists_honest_active row few Y b
  obtain ⟨-, sum, sd, su, co, pk⟩ := each j₀ h₀ a₀
  have shut : ∃ j z, s.ledger.Has (.opens x.ct j (some z)) := by
    refine (N.closed x.ct _ hy fun p hp a => (each p hp a).1).resolve_right ?_
    rintro ⟨tr', mu', cm', d', j, a, e', no⟩
    cases P.gave e e'
    exact no L List.suffix_rfl P.clash P.once ⟨_, co a⟩
  obtain ⟨j, z, op⟩ := shut
  obtain ⟨y', hy', -, tr', mu', cm', d', sum', sd', e', su', co', live, pk'⟩ := N.picks _ _ _ op
  obtain rfl : (pid, b, Y) = y' := Option.some.inj (hy.symm.trans hy')
  cases P.gave e e'
  cases P.gave su su'
  obtain rfl : sd = sd' := funext fun a => by injection P.gave (co a) (co' a)
  have toss : s.ledger.tossed pid b x.k ≠ none := by
    obtain ⟨-, _, _, _, Y', hY', -, -, -, -, -, ts⟩ := N.live _ _ live
    obtain rfl : Y = Y' := Option.some.inj ((Ledger.place_layout hy).symm.trans hY')
    exact ts b ((N.content _).2 _ hy).1 _ lt
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 toss
  obtain ⟨tr', m', Y', hY', live', t', co⟩ := N.tossed _ _ _ _ hω
  obtain rfl : tr = tr' := Option.some.inj (live.symm.trans live')
  obtain ⟨-, rfl, rfl⟩ := P.turned t t'
  refine ⟨⟨j, z, op⟩, fun p => ?_, ?_, ω, hω, fun p bad => ?_⟩
  · rw [pk' _ lt, hc]; exact pk
  · obtain ⟨D, hD, win⟩ := win
    refine ⟨D, hD, ?_⟩
    rwa [show (fun p => (x.item p).P.sent) = v.o from funext ho]
  · obtain ⟨-, len, opens, κ, w, hw, void⟩ := it p
    obtain ⟨tw, fix⟩ := co _ bad
    refine ⟨fix _ _ κ L List.suffix_rfl P.clash P.once opens, len, P.same hw tw ▸ void, ?_, ?_⟩
    · rw [P.mints _ _ tw, hc, ho, ← vk]; exact (rd p).2.2.2.2.2.1
    · by_contra no
      refine nf (.inr (.inr (.inr (.inr ⟨Y, vw, v, x.γ, x.item, hv, fun p => (it p).1, ?_, p, bad, no⟩))))
      rw [vct, vk]; exact clear
end Pingo.Game.Answer
