import MoulinCores.Witness.Engine.Runs.Plan

/-! # Joins and passes of the signers, behind any ports -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {c : p.Crew} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
  {Q Z β σ α : Type} {A : Q → Type} {R : Z → Type} {E : Ports F ∅ C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} {key : Key} {all : Bool}
  {s : F.Home ∅ C'} {u : σ} {k : Program} {n : ℕ} {g g₁ : F.Dg}

theorem plainOn_port (m : Prog Q A α) : plainOn H T (port m) = m := by
  rw [plainOn, port, via_via]; simp only [via_call]; exact via_self m
theorem plainOn_bind {γ : Type} (m : F.Code Q A α) (f : α → F.Code Q A γ) : plainOn H T (m >>= f) = plainOn H T m >>= fun a => plainOn H T (f a) := via_bind ..
theorem plainOn_map {γ : Type} (m : F.Code Q A α) (f : α → γ) : plainOn H T (f <$> m) = f <$> plainOn H T m := via_map ..
theorem stepOn_turn (x s u) : stepOn N H T E h key (.inr x) (s, u) =
    (lawWith h (plainOn H T (turn N E key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem stepOn_engine (z s u) : stepOn N H T E h key (.inr (.engine z)) (s, u) = (lawWith h (E.pass z) u).map fun r => (r.1, s, r.2) := by
  rw [stepOn_turn, turn, plainOn_map, plainOn_port, lawWith_map, PMF.map_comp]; rfl
theorem stepOn_draw (j) (hk : s.desk.book.key ≠ none) : stepOn N H T E h key (.inr (.draw j)) (s, u) = (lawWith h (E.draw j) u).map fun r =>
    (r.1, if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s, r.2) := by
  rw [stepOn_turn, turn, if_neg hk, plainOn_map, plainOn_port, lawWith_map, PMF.map_comp]; rfl
theorem stepOn_signer {o : F.Order} {j s'} {b : β} {u' : (F.Index → Vec 6 Fq) → σ} (hj : j ∈ p.signers o.crew)
    (hs : s.join N ∅ j o = some s') (hf : ∀ w, lawWith h (E.start j (.inl o) w) u = .pure (some b, u' w)) :
    stepOn N H T E h key (.inr (.start j (.inl o))) (s, u) = (noiseLaw s s' j o).map fun y => (some b, { s with
      toFront := s', noise := fun a => if h : a.1 = s.number o ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a },
      u' fun a => image key.1.2 (y a)) := by
  rw [stepOn_turn, turn, if_pos hj]
  simp only [hs, plainOn_bind, plainOn_port]
  rw [show plainOn H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq, hf, PMF.pure_bind]
  exact PMF.pure_map ..
theorem stepOn_helper {o : F.Order} {j b u'} (hj : j ∉ p.signers o.crew) (hf : lawWith h (E.start j (.inl o) 0) u = .pure (some b, u')) :
    stepOn N H T E h key (.inr (.start j (.inl o))) (s, u) = .pure (some b, s, u') := by
  rw [stepOn_turn, turn, if_neg hj, plainOn_map, plainOn_port, lawWith_map, hf, PMF.pure_map, PMF.pure_map]
theorem stepOn_collect {j m n r out} (h₁ : s.runs j m = some n) (h₂ : s.desk.book.requests[n]? = some r) (h₃ : s.desk.book.status j n = .joined)
    (h₄ : lawWith h (E.result j m) u = .pure (some out, u)) : stepOn N H T E h key (.inr (.collect j m)) (s, u) =
    .pure (True, { s with toFront := s.pass j n r out.digest, results := update s.results j (update (s.results j) n (some out)) }, u) := by
  rw [stepOn_turn, turn]
  simp only [h₁, h₂, Option.bind_some, Option.map_some, if_pos h₃, plainOn_bind, plainOn_port]
  rw [lawWith_seq, h₄, PMF.pure_bind]
  exact PMF.pure_map ..

/-- The signers take their results. -/
theorem collectsOn {r : MoulinCores.Request p} {out : p.Party → (F.setting ∅ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (fr : s.batch g = none) (one : r.size = 1) (hs : ∀ j ∈ p.signers c, s.runs j (n + 1) = some n ∧ s.desk.book.status j n = .joined ∧
      lawWith h (E.result j (n + 1)) u = .pure (some (out j), u) ∧ (out j).digest = g) (ne : (p.signers c).Nonempty) :
    Meet all (lawWith (stepOn N H T E h key) ((p.signers c).toList.forM fun j => do let _ ← askOn β R (.inr (.collect j (n + 1)))) (s, u)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some n) }, results := rs }, u) ∧
        (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
          B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded) ∧
        (∀ j, loc B j = if j ∈ p.signers c then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ p.signers c ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, u) ∧
      (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
        B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some n) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded)) ∧
      (∀ j, loc B j = if j ∈ l then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
      ∀ j m, rs j m = if j ∈ l ∧ m = n then some (out j) else s.results j m) (p.signers c).toList []
    (fun l j rest x e ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?a)
    ⟨s.desk.book, s.batch, s.results, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono
    fun x _ ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?b
  case a =>
    obtain ⟨hj, hl, -⟩ := split_toList e
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
    have lj := lo j
    rw [if_neg hl] at lj
    subst hx
    rw [lawWith_seq, askOn, lawWith_call, stepOn_collect (n := n) (r := r) (out := out j) (by exact h₁)
      (by exact (congrArg (·[n]?) same.2.2.2.2.1).trans at') (by exact (congrArg (·.status n) lj).trans h₂) h₃, PMF.pure_bind]
    refine .ret ⟨{ B.pass n r j with rounded := (B.pass n r j).rounded ∪ {a | a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size} },
      update bt (out j).digest (some ((bt (out j).digest).getD n)), update rs j (update (rs j) n (some (out j))), rfl, same, ?_, fun i => ?_,
      fun i m => ?_⟩
    · rw [if_neg (by simp), h₄]
      refine ⟨?_, fun e => .inr ⟨rfl, e, by simp [one]⟩⟩
      split_ifs at hb
      · simp [hb, fr]
      · simp [hb.1]
    · by_cases z : i = j
      · subst z; rw [if_pos (by simp)]; exact loc_pass_congr lj n r
      · exact (loc_pass _ z n r).trans ((lo i).trans (if_congr (by simp [z]) rfl rfl))
    · by_cases z : i = j
      · subst z
        by_cases z' : m = n
        · simp [z']
        · simp [z', res]
      · simp [z, res]
  case b =>
    rw [List.nil_append, if_neg (by simpa using ne.ne_empty)] at hb
    exact ⟨B, rs, hb.1 ▸ hx, same, hb.2, by simpa using lo, by simpa using res⟩

variable (key) in
/-- The memory after the parties in `l` have joined the request `o` with the private values `w`, on the noises `y₀`. -/
def JoinedOn (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (y₀ : p.Party → Pair) (s : F.Home ∅ C') (l : List p.Party) (s' : F.Home ∅ C')
    (w : p.Party → F.Index → Vec 6 Fq) : Prop :=
  ∃ B os ru no, s' = { s with toFront := { s.book B with orders := os, runs := ru }, noise := no } ∧
    (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases) ∧
    (if ∃ j ∈ l, j ∈ p.signers o.crew then os = s.orders ++ [o] ∧ B.requests = s.desk.book.requests ++ [r] ∧
        B.tries = s.desk.book.tries + if o.program = .attempts then 1 else 0
      else os = s.orders ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
    (∀ j, loc B j = if j ∈ l ∧ j ∈ p.signers o.crew then loc ((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined) j
      else loc s.desk.book j) ∧
    ∀ j ∈ l, j ∈ p.signers o.crew → ru j (n + 1) = some n ∧ (o.program = .attempts → ∀ a : F.Index, a.val = 0 →
      w j a = image key.1.2 (y₀ j) ∧ no (n, 0) j = modq (y₀ j).1)

/-- The joins, on the path with the noises `y₀`. The invariant `I` follows the host, and the answers that `add` gathers. -/
theorem startsOn {γ : Type} (ok : p.Ok) (most : 0 < F.most) {salt} (y₀ : p.Party → Pair) (keyed : s.desk.book.key = some key.pub)
    (sizes : s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ F.preparers c, s.salts j = n + 1) (add : γ → p.Party → β → γ) (t₀ : γ)
    (I : List p.Party → γ → σ → (p.Party → F.Index → Vec 6 Fq) → Prop) (i₀ : I [] t₀ u 0)
    (next : ∀ l j t u w, j ∈ F.preparers c → j ∉ l → I l t u w → ∃ b, ∃ u' : (F.Index → Vec 6 Fq) → σ, ∀ w',
      lawWith h (E.start j (.inl (order c k g₁ salt)) w') u = .pure (some b, u' w') ∧ I (l ++ [j]) (add t j b) (u' w') (update w j w')) :
    let o := order c k g₁ salt
    Meet false (lawWith (stepOn N H T E h key)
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
  · rw [stepOn_helper sg (nx 0).1]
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
  rw [stepOn_signer (o := o) sg jn fun w' => (nx w').1]
  refine .map ⟨fun a => if o.Has .attempts a then y₀ j else 0, mem_each fun a => ?_, update w j _, (nx _).2,
    (B₁.mark j r.Carries (.locked n)).setStatus j n .joined, s.orders ++ [o], update x.runs j (update (x.runs j) (x.salts j) (some n)),
    fun a => if h : a.1 = x.number o ∧ a.2 < F.most then update (x.noise a) j (modq (if o.Has .attempts ⟨a.2, h.2⟩ then y₀ j else 0).1) else x.noise a,
    by subst hs; rfl, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩
  · split_ifs
    exacts [full_noise ok _ _ _, (PMF.mem_support_pure_iff ..).2 rfl]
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
      have has (a : F.Index) (ha : a.val = 0) : o.Has .attempts a := ⟨pr, by simp [o, order, ha]⟩
      rw [update_self, num]
      simp [has a ha, has ⟨0, most⟩ rfl, most]
    · obtain ⟨u₁, u₂⟩ := run i (by simpa [z] using hi) hi'
      refine ⟨by rw [hs]; simpa [z] using u₁, fun pr a ha => ?_⟩
      rw [update_of_ne z, num, hs]
      simpa [most, z] using u₂ pr a ha

end MoulinCores.Run.Honest
