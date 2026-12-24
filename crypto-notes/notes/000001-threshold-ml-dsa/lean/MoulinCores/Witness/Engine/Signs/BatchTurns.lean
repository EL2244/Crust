import MoulinCores.Witness.Engine.Signs.Plan

/-! # Moves of a batch with a sampler, behind any ports -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {c : p.Crew} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
  {Q Z β σ α : Type} {A : Q → Type} {R : Z → Type} {E : Ports F ∅ C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} {key : Key} {all : Bool}
  {s : F.Home ∅ C'} {u : σ} {k : Program} {n : ℕ} {g g₁ : F.Dg} {ν : Vec 5 Short → PMF Pair}

theorem stepWith_turn (x s u) : stepWith ν N H T E h key (.inr x) (s, u) =
    (lawWith h (plainOn H T (turnWith ν N E key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem stepWith_engine (z s u) : stepWith ν N H T E h key (.inr (.engine z)) (s, u) = (lawWith h (E.pass z) u).map fun r => (r.1, s, r.2) :=
  stepOn_engine (N := N) (H := H) (T := T) (key := key) z s u
theorem stepWith_draw (j) (hk : s.desk.book.key ≠ none) : stepWith ν N H T E h key (.inr (.draw j)) (s, u) = (lawWith h (E.draw j) u).map fun r =>
    (r.1, if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s, r.2) :=
  stepOn_draw (N := N) (H := H) (T := T) (key := key) j hk
theorem stepWith_signer {o : F.Order} {j s'} {b : β} {u' : (F.Index → Vec 6 Fq) → σ} (hj : j ∈ p.signers o.crew)
    (hs : s.join N ∅ j o = some s') (hf : ∀ w, lawWith h (E.start j (.inl o) w) u = .pure (some b, u' w)) :
    stepWith ν N H T E h key (.inr (.start j (.inl o))) (s, u) = (each F.most fun a => if o.Has .attempts a then
      ν (s.share j (p.signers o.crew) ((s'.desk.book.requests[s.number o]?.getD (s.request o)).nonce a)) else pure 0 : PMF (F.Index → Pair)).map fun y => (some b, { s with
      toFront := s', noise := fun a => if h : a.1 = s.number o ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a },
      u' fun a => image key.1.2 (y a)) := by
  rw [stepWith_turn, turnWith, if_pos hj]
  simp only [hs, plainOn_bind, plainOn_port]
  rw [show plainOn H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq, hf, PMF.pure_bind]
  exact PMF.pure_map ..
theorem stepWith_helper {o : F.Order} {j b u'} (hj : j ∉ p.signers o.crew) (hf : lawWith h (E.start j (.inl o) 0) u = .pure (some b, u')) :
    stepWith ν N H T E h key (.inr (.start j (.inl o))) (s, u) = .pure (some b, s, u') := by
  rw [stepWith_turn, turnWith, if_neg hj, plainOn_map, plainOn_port, lawWith_map, hf, PMF.pure_map, PMF.pure_map]
theorem collects_eq (m : ℕ) (l : List p.Party) (x) :
    lawWith (stepWith ν N H T E h key) (l.forM fun j => do let _ ← askOn β R (.inr (.collect j m))) x =
      lawWith (stepOn N H T E h key) (l.forM fun j => do let _ ← askOn β R (.inr (.collect j m))) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    exact congrArg₂ PMF.bind rfl (funext fun r => ih r.2)

/-- The joins, on the path with the noises `y₀`. The invariant `I` follows the host, and the answers that `add` gathers. -/
theorem startsWith {γ : Type} (most : 0 < F.most) {salt} (y₀ : p.Party → Pair) (keyed : s.desk.book.key = some key.pub)
    (sizes : s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ F.preparers c, s.salts j = n + 1)
    (drawn : k = .attempts → ∀ j ∈ p.signers c, y₀ j ∈ (ν (s.share j (p.signers c) ((s.batch g₁).getD n, 0))).support) (add : γ → p.Party → β → γ) (t₀ : γ)
    (I : List p.Party → γ → σ → (p.Party → F.Index → Vec 6 Fq) → Prop) (i₀ : I [] t₀ u 0)
    (next : ∀ l j t u w, j ∈ F.preparers c → j ∉ l → I l t u w → ∃ b, ∃ u' : (F.Index → Vec 6 Fq) → σ, ∀ w',
      lawWith h (E.start j (.inl (order c k g₁ salt)) w') u = .pure (some b, u' w') ∧ I (l ++ [j]) (add t j b) (u' w') (update w j w')) :
    let o := order c k g₁ salt
    Meet false (lawWith (stepWith ν N H T E h key)
      ((F.preparers c).toList.foldlM (fun t j => (fun a : Option β => a.elim t (add t j)) <$> askOn β R (.inr (.start j (.inl o)))) t₀) (s, u))
      fun x => ∃ w, I (F.preparers c).toList x.1 x.2.2 w ∧
        JoinedOn key o n (reqOf F c k ((s.batch g₁).getD n)) y₀ s (F.preparers c).toList x.2.1 w := by
  intro o
  set r := reqOf F c k ((s.batch g₁).getD n) with hr
  have out : o ∉ s.orders := fun e => new o e rfl
  refine (Meet.foldlM (Inv := fun l t x => ∃ w, I l t x.2 w ∧ JoinedOn key o n r y₀ s l x.1 w)
    (F.preparers c).toList [] (fun l j rest t x e ⟨w, i, B, os, ru, no, hs, same, lst, lo, run⟩ => ?_)
    ⟨0, i₀, s.desk.book, s.orders, s.runs, s.noise, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono fun _ _ h => by simpa using h
  obtain ⟨hj, hl, -⟩ := split_toList e
  obtain ⟨x, x'⟩ := x
  dsimp only at i hs
  obtain ⟨b, u', nx⟩ := next l j t x' w hj hl i
  refine .fmap (.call ?_)
  by_cases sg : j ∈ p.signers c
  swap
  · rw [stepWith_helper sg (nx 0).1]
    refine .pure ⟨update w j 0, (nx 0).2, B, os, ru, no, hs, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩
    · simpa [show j ∉ p.signers o.crew from sg] using lst
    · rw [lo]; exact if_congr ⟨fun z => ⟨by simp [z.1], z.2⟩, fun z => ⟨by
        rcases List.mem_append.1 z.1 with u | u
        exacts [u, (sg (List.mem_singleton.1 u ▸ z.2)).elim], z.2⟩⟩ rfl rfl
    · have ne : i ≠ j := fun z => sg (z ▸ hi')
      rw [update_of_ne ne]; exact run i (by simpa [ne] using hi) hi'
  have num : x.number o = n := by
    subst hs
    show os.idxOf o = n
    split_ifs at lst
    all_goals rw [lst.1]; simp [List.idxOf_append, out, sizes.1, List.idxOf_eq_length_iff.2 out]
  have req : x.request o = r := by rw [request_order, num, hs]; rfl
  let B₁ : Book p := { B with requests := s.desk.book.requests ++ [r], tries := s.desk.book.tries + if k = .attempts then 1 else 0 }
  have listed : x.list o = { x.book B₁ with orders := s.orders ++ [o] } := by
    unfold Front.list
    rw [req]
    subst hs
    by_cases z : ∃ j ∈ l, j ∈ p.signers o.crew
    · obtain ⟨rfl, e₂, e₃⟩ := (if_pos z).symm ▸ lst
      have : B₁ = B := by simp only [B₁, ← e₂]; erw [← e₃]
      rw [if_pos (by simp), this]; rfl
    · obtain ⟨rfl, e₂, e₃⟩ := (if_neg z).symm ▸ lst
      rw [if_neg out]; simp only [B₁, Front.book, ← e₂, ← e₃]; rfl
  have lj := lo j
  rw [if_neg fun z => hl z.1] at lj
  have at₁ : B₁.requests[n]? = some r := by simp [B₁, ← sizes.2]
  have loc' : (x.list o).local' N ∅ (.act n (.join j)) = (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
    have : Book.step ∅ N (.act n (.join j)) B₁ = pure (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
      rw [step_act (B := B₁) (same.1.trans keyed) at₁, Book.act]
      refine if_pos ⟨mem_sdiff.2 ⟨sg, notMem_empty _⟩, (congrArg (·.status n) lj).trans (idle j), fun i i' y a b => ?_, fun y hy => ?_⟩
      · have := a.1; have := b.1; simp only [hr, reqOf] at *; omega
      · obtain ⟨⟨u₁, q, u₂, u₃⟩, u₄⟩ := free j sg y hy
        exact ⟨(congrArg (·.held y) lj).trans u₁, q, by rw [← u₂]; exact List.getElem?_append_left (sizes.2 ▸ u₄), u₃⟩
    rw [Front.local', show (x.list o).desk.book = B₁ by rw [listed]; rfl, this]; rfl
  have jn : x.join N ∅ j o = some { ({ x.book ((B₁.mark j r.Carries (.locked n)).setStatus j n .joined) with orders := s.orders ++ [o] } : F.Front) with
      runs := update x.runs j (update (x.runs j) (x.salts j) (some n)) } := by
    unfold Front.join
    dsimp only
    rw [num, loc', if_pos ⟨rfl, by rw [listed]; exact room⟩, listed]; rfl
  rw [stepWith_signer (o := o) sg jn fun w' => (nx w').1]
  refine .map ⟨fun a => if o.Has .attempts a then y₀ j else 0, mem_each fun a => ?_, update w j _, (nx _).2,
    (B₁.mark j r.Carries (.locked n)).setStatus j n .joined, s.orders ++ [o], update x.runs j (update (x.runs j) (x.salts j) (some n)),
    fun a => if h : a.1 = x.number o ∧ a.2 < F.most then update (x.noise a) j (modq (if o.Has .attempts ⟨a.2, h.2⟩ then y₀ j else 0).1) else x.noise a,
    by subst hs; rfl, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩
  · split_ifs with has
    · have a0 : a.val = 0 := Nat.lt_one_iff.1 has.2
      have rq : (((B₁.mark j r.Carries (.locked n)).setStatus j n .joined).requests[x.number o]?.getD (x.request o)).nonce a = ((s.batch g₁).getD n, 0) := by
        rw [num, show ((B₁.mark j r.Carries (.locked n)).setStatus j n .joined).requests[n]? = some r from at₁, Option.getD_some, hr, reqOf]
        simp only [a0, if_pos most]
      refine (congrArg (fun z => y₀ j ∈ (ν (x.share j (p.signers c) z)).support) rq).mpr ?_
      rw [hs]; exact drawn has.1 j sg
    · exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [if_pos ⟨j, by simp, sg⟩]; exact ⟨rfl, rfl, rfl⟩
  · by_cases z : i = j
    · subst z
      rw [if_pos ⟨by simp, sg⟩]
      simp only [loc, Loc.mk.injEq] at lj
      simp only [loc, Book.setStatus, Book.mark, update_self, B₁, lj]
    · rw [loc_setStatus _ z, loc_mark _ z]
      exact (lo i).trans (if_congr (by simp [z]) rfl rfl)
  · by_cases z : i = j
    · subst z
      refine ⟨by rw [hs]; simp [Front.book, ready i hj], fun pr a ha => ?_⟩
      have has (a : F.Index) (ha : a.val = 0) : o.Has .attempts a := ⟨pr, by simp [o, Honest.order, ha]⟩
      rw [update_self, num]
      simp [has a ha, has ⟨0, most⟩ rfl, most]
    · obtain ⟨u₁, u₂⟩ := run i (by simpa [z] using hi) hi'
      refine ⟨by rw [hs]; simpa [z] using u₁, fun pr a ha => ?_⟩
      rw [update_of_ne z, num, hs]
      simpa [most, z] using u₂ pr a ha

end MoulinCores.Run.Signs
