import Refine.GlazeJoined.Proof.Join.Through
/-! # The steps of a run that ends, for any engine -/
noncomputable section
namespace Refine.GlazeJoined.Pooled.Join
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form Request Abort
variable {ε ω : Type} {H : Glaze.Hash} {O : Calls} {E : Engine ε ω} {run : Run ω} {p q : Party (Pooling ε ω)} {w₄ : ω}

theorem gone {α β : Type} {a : Go α} {f : α → β} {b} (h : (f <$> a).run = some (.ok b)) : ∃ y, a.run = some (.ok y) ∧ b = f y := by
  rcases e : a.run with _ | _ | y
  · obtain rfl : a = ExceptT.mk none := e; cases h
  · obtain rfl : a = ExceptT.mk (some (.error _)) := e; cases h
  · obtain rfl : a = ExceptT.mk (some (.ok y)) := e; cases h; exact ⟨y, rfl, rfl⟩
theorem shape {α : Type} (a b c d : α) (l : List α) (e f g h i j k : α) :
    a :: b :: c :: d :: (l ++ [e, f, g, h, i, j, k]) = [a, b, c, d] ++ l ++ [e, f, g] ++ [h, i, j, k] := by simp
attribute [local irreducible] Member.listing Member.toss Member.link Member.settle packMod Ask.entry Ask.tied Ask.quartets in
theorem trace {tr μ} (party : p.ch.party) (old : ¬ p.ch.parties.IsNew p.ch.place) (start : p.state.phase = .nonces) (own : p.state.own = some μ)
    (th : Through O (pooling H O E run) p tr q) (hq : q.state.phase = .final 4 w₄) :
    ∃ w up key mul prog list tossed link two com three res, tr = [w, up, key, mul] ++ prog ++ [list, tossed, link] ++ [two, com, three, res] ∧
    ∃ t₁ t₂ t₃ f₁ f₂ f₃ f₆ pad e₃ e₄ e₅ e₆ b₃ sh b₆ b₈ y₁ y₂ trp, ∃ (s s' : Prep ε) (ch : Chan),
      let m := p.ch.parties.signers.length; let a := p.state.ask
      let u := E.upload p.ch.crs p.ch.parties.signers p.ch.place f₁; let k := E.jointKey u.1 up.2 1 f₂ pad
      let sat (y : Party (Pooling ε ω) × Landed) fs d := Came y.1 y.2 ∧ y.1.waiting = withFirst fs d ∧
        y.1.ch.parties = p.ch.parties ∧ y.1.ch.place = p.ch.place
      (∀ z ∈ [(f₁, w), (f₂, up), (f₃, key), (f₆, two)], up.1.state.coins.stream O .early "engine" z.2.1.ch.next [] = .ok z.1) ∧
      (toss O up.1.ch.sid up.2 0 0 key.2 0 1 = .ok t₁ ∧ toss O up.1.ch.sid up.2 0 1 two.2 0 2 = .ok t₂ ∧
        toss O up.1.ch.sid up.2 0 2 three.2 0 3 = .ok t₃) ∧
      (E.multiply k.1 key.2 1 t₁ f₃ = .ok (e₃, b₃, sh) ∧ E.projected e₃ mul.2 0 = .ok e₄ ∧ E.commit e₄ t₂ w₄ f₆ = .ok (e₅, b₆) ∧
        E.respond e₅ com.2 0 t₃ = .ok (e₆, b₈) ∧ E.check e₆ res.2 0 = .ok ()) ∧
      (sat up ([commitments 3 .signers .signers] ++ E.fields .upload m) (y₁ :: u.2.1) ∧
        sat key ([tossing' 1 .signers .signers] ++ E.fields .jointKey m) (y₂ :: k.2) ∧ sat mul ([] ++ E.fields .multiply m) b₃ ∧
        sat com (E.fields .commit m) b₆ ∧ sat res (E.fields .respond m) b₈) ∧
      (s.products = sh ∧ s.takeProducts E ch mul.2 0 = .ok s' ∧ ch.party ∧ ch.parties = p.ch.parties ∧ ch.place = p.ch.place) ∧
      ∃ out μ₁ μ₂ μ₃ μ₄ lam entry, Goes (run (some (u.2.2, s'.products, decide (p.ch.place = 0))) (mul.2.values P 0)) trp out ∧
      (∀ z ∈ trp, z.2.length = z.1.length) ∧
      List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch v) prog (trp.map (·.1)) ∧
      prog.map (·.2.values P 0) = trp.map (·.2) ∧
      (μ.listing H a up.1.ch.sid out.e out.mu = some μ₁ ∧ μ₁.toss a (list.2.common.getD 0 []) (list.1.ch.absorb O list.2).dg = .ok μ₂ ∧
        (μ₂.link H a (tossed.2.common.getD 0 [])).run = some (.ok (μ₃, lam, entry)) ∧
        (μ₃.settle H a (link.2.values P 0) (link.2.common.getD 1 [])).run = some (.ok μ₄)) ∧
      (list.1.waiting = withFirst [listed a.entry] [μ₁.entry] ∧ tossed.1.waiting = withFirst [listed a.secret] [μ₂.secret] ∧
        link.1.waiting = withFirst [.values (4 * a.quartets), listed a.tied] [packMod (μ₃.pool.own.flatMap List.ofFn), entry]) ∧
      w₄ = out.weighed lam (link.2.values P 0) ∧ (link.2.values P 0).length = 4 * a.quartets ∧ q.state.own = some μ₄ ∧
      q.waiting.fields = [echo "final" [] .all .signers] := by
  obtain ⟨l₀, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [start]; nofun)
  generalize hc : p.ch.absorb O l₀ = c₁ at e th
  have at₁ : c₁.parties = p.ch.parties ∧ c₁.place = p.ch.place ∧ c₁.party = true ∧ c₁.task = none ∧ c₁.crs = p.ch.crs := by
    rw [← hc]
    unfold Chan.absorb
    cases e : p.ch.task <;> exact ⟨rfl, rfl, party, by simp [e], rfl⟩
  obtain ⟨a1, a2, a3, a4, a6⟩ := at₁
  have a7 : c₁.next = p.ch.next := hc ▸ absorb_next ..
  have on₁ : On c₁ c₁.sent := ⟨rfl, rfl, a3, rfl, a4⟩
  simp only [Pooling.step, start, a3, if_true] at e
  replace e := sure e
  obtain ⟨c, -, e⟩ := bound e
  obtain ⟨_, e₀, e⟩ := bound e
  obtain ⟨⟨p₁, d₁⟩, e₁, rfl⟩ := mapped e₀
  cases e
  obtain ⟨⟨y₁, rnds⟩, -, e₁⟩ := bound e₁
  obtain ⟨f₁, h₁, e₁⟩ := bound e₁
  cases e₁
  -- the upload
  obtain ⟨l₁, _, r, s, rfl, came₁, e, th⟩ := adv th hq nofun
  obtain ⟨n₁, on₂⟩ := on₁.next (O := O) l₁
  simp only [Pooling.step, n₁.party, if_true] at e th
  replace e := sure e
  obtain ⟨⟨p₂, d₂⟩, e₂, e⟩ := bound e
  cases e
  obtain ⟨_, d, e₂⟩ := bound e₂
  cases d
  obtain ⟨f₂, k₂, e₂⟩ := bound e₂
  cases e₂
  -- the key
  obtain ⟨l₂, _, r, s, rfl, came₂, e, th⟩ := adv th hq nofun
  obtain ⟨n₂, on₃⟩ := on₂.next (O := O) l₂
  simp only [Pooling.step, n₂.party, if_true] at e th
  replace e := sure e
  obtain ⟨⟨p₃, d₃⟩, e₃, e⟩ := bound e
  cases e
  obtain ⟨t₁, h₂, e₃⟩ := bound e₃
  obtain ⟨_, d, e₃⟩ := bound e₃
  cases d
  obtain ⟨f₃, k₃, e₃⟩ := bound e₃
  obtain ⟨⟨g₃, b₃, sh⟩, m₃, e₃⟩ := bound e₃
  cases e₃
  -- the products
  obtain ⟨l₃, _, r, s, rfl, came₃, e, th⟩ := adv th hq nofun
  obtain ⟨n₃, -⟩ := on₃.next (O := O) l₃
  simp only [Pooling.step, n₃.party, if_true] at e th
  obtain ⟨s', took, e⟩ := goes e
  replace took := sure took
  have took' := took
  rw [Prep.takeProducts, if_pos n₃.party] at took'
  obtain ⟨_, d, took'⟩ := bound took'
  cases d
  obtain ⟨g₄, m₄, took'⟩ := bound took'
  have es := (Except.ok.inj took').symm
  obtain ⟨prog, rest, trp, out, μ₁, p₄, rfl, go, same, sent, got, th, on₄, hlist, wlist, st₄⟩ :=
    walks (by rw [a1, a2]; exact old) hq _ _ _ _ _ _ n₃ (by exact own) e th
  -- List, Toss and Link
  obtain ⟨la, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [st₄]; nofun)
  obtain ⟨na, ona⟩ := on₄.next (O := O) la
  simp only [Pooling.step, st₄, es, Option.mapM_some] at e
  obtain ⟨_, eo, e⟩ := bound (sure e)
  obtain ⟨μ₂, htoss, rfl⟩ := mapped eo
  cases e
  obtain ⟨lb, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨nb, onb⟩ := ona.next (O := O) lb
  simp only [Pooling.step, Option.mapM_some] at e
  obtain ⟨_, eo, e⟩ := goes e
  obtain ⟨⟨μ₃, lam, entry⟩, hlink, rfl⟩ := gone eo
  cases e
  obtain ⟨lc, _, r, s, rfl, camec, e, th⟩ := adv th hq nofun
  obtain ⟨nc, on₅⟩ := onb.next (O := O) lc
  simp only [Pooling.step, Option.map_some, Option.mapM_some] at e
  obtain ⟨_, eo, e⟩ := goes e
  obtain ⟨μ₄, hsettle, rfl⟩ := gone eo
  replace e := sure e
  simp only [Pooling.final, Prep.finalCheck, nc.party, if_false, if_true, Nat.reduceEqDiff, not_true] at e
  cases e
  obtain ⟨yc, hyc⟩ := camec.form
  have lenc := values_len (by rw [onb.1, onb.2, a1, a2]; exact old) hyc
  -- the final check
  obtain ⟨l₅, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨n₅, on₆⟩ := on₅.next (O := O) l₅
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₅.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff] at e th
  obtain ⟨_, e₅, e⟩ := bound (sure e)
  obtain ⟨t₂, h₅, e₅⟩ := bound e₅
  obtain ⟨_, d, e₅⟩ := bound e₅
  cases d
  obtain ⟨f₆, k₆, e₅⟩ := bound e₅
  obtain ⟨⟨g₅, b₆⟩, m₅, e₅⟩ := bound e₅
  cases e₅; cases e
  obtain ⟨l₆, _, r, s, rfl, came₆, e, th⟩ := adv th hq nofun
  obtain ⟨n₆, on₇⟩ := on₆.next (O := O) l₆
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₆.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  cases sure e
  obtain ⟨l₇, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨n₇, on₈⟩ := on₇.next (O := O) l₇
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₇.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₇, e⟩ := bound (sure e)
  obtain ⟨t₃, h₇, e₇⟩ := bound e₇
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨⟨g₆, b₈⟩, m₆, e₇⟩ := bound e₇
  cases e₇; cases e
  obtain ⟨l₈, _, r, s, rfl, came₈, e, th⟩ := adv th hq nofun
  obtain ⟨n₈, on₉⟩ := on₈.next (O := O) l₈
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₈.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₈, e⟩ := bound (sure e)
  obtain ⟨_, d, e₈⟩ := bound e₈
  cases d
  obtain ⟨_, m₈, e₈⟩ := bound e₈
  cases e₈; cases e
  obtain ⟨rfl, rfl⟩ := stay th rfl
  cases hq
  rw [Prep.draws, a7] at h₁
  rw [Prep.draws, absorb_next] at k₂ k₃ k₆
  rw [← a1, ← a2, ← a6]
  have go := go
  rw [n₃.place, es] at go
  exact ⟨_, _, _, _, prog, _, _, _, _, _, _, _, shape .., t₁, t₂, t₃, f₁, f₂, f₃, f₆, _, g₃, g₄, g₅, g₆, _, sh, _, _, y₁, _, trp, _, s', _,
    by simp only [List.forall_mem_cons]; exact ⟨h₁, k₂, k₃, k₆, fun _ h => (List.not_mem_nil h).elim⟩,
    ⟨n₂.sid ▸ h₂, n₅.sid ▸ h₅, n₇.sid ▸ h₇⟩,
    ⟨m₃, m₄, m₅, m₆, m₈⟩, ⟨⟨came₁, rfl, rfl, rfl⟩,
      ⟨came₂, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₁.parties, on₂.1, on₂.2⟩,
      ⟨came₃, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₂.parties, on₃.1, on₃.2⟩,
      ⟨came₆, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₅.parties, on₆.1, on₆.2⟩,
      ⟨came₈, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₇.parties, on₈.1, on₈.2⟩⟩,
    ⟨rfl, took, n₃.party, n₃.1, n₃.2⟩, out, μ₁, μ₂, μ₃, μ₄, lam, entry, es ▸ go, same, sent, got,
    ⟨hlist, htoss, hlink, hsettle⟩, ⟨wlist, rfl, rfl⟩, rfl, lenc, rfl, rfl⟩

end Refine.GlazeJoined.Pooled.Join
