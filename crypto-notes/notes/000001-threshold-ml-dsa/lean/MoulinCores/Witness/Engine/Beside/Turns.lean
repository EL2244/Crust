import MoulinCores.Witness.Engine.Beside.Sides
import MoulinCores.Witness.Engine.Beside.Post

/-! # Draws, joins and passes of a set of parties, on one side -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C C₀ D : Finset p.Party} {C' : Sets p.Party p.f} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {all : Bool} {k : Program} {n : ℕ} {g g₁ : F.Dg}

section Ports
variable {Q Z β σ α : Type} {A : Q → Type} {R : Z → Type} {E : Ports F C₀ C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} {s : F.Home C₀ C'} {u : σ}
/-- The noise of a signer that joins. -/
def noiseIn (s : F.Home C₀ C') (s' : F.Front) (j : p.Party) (o : F.Order) : PMF (F.Index → Pair) :=
  each F.most fun a => if o.Has .attempts a then
    p.noise (s.share j (p.signers o.crew) ((s'.desk.book.requests[s.number o]?.getD (s.request o)).nonce a)) 0 else pure 0
theorem stepIn_engine (z s u) : stepIn N H T E h key (.inr (.engine z)) (s, u) = (lawWith h (E.pass z) u).map fun r => (r.1, s, r.2) := by
  rw [stepIn_turn, turn, plainOn_map, plainOn_port, lawWith_map, PMF.map_comp]; rfl
theorem stepIn_draw (j) (hk : s.desk.book.key ≠ none) : stepIn N H T E h key (.inr (.draw j)) (s, u) = (lawWith h (E.draw j) u).map fun r =>
    (r.1, if r.1.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s, r.2) := by
  rw [stepIn_turn, turn, if_neg hk, plainOn_map, plainOn_port, lawWith_map, PMF.map_comp]; rfl
theorem stepIn_signer {o : F.Order} {j s'} {b : β} {u' : (F.Index → Vec 6 Fq) → σ} (hj : j ∈ p.signers o.crew)
    (hs : s.join N C₀ j o = some s') (hf : ∀ w, lawWith h (E.start j (.inl o) w) u = .pure (some b, u' w)) :
    stepIn N H T E h key (.inr (.start j (.inl o))) (s, u) = (noiseIn s s' j o).map fun y => (some b, { s with
      toFront := s', noise := fun a => if h : a.1 = s.number o ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a },
      u' fun a => image key.1.2 (y a)) := by
  rw [stepIn_turn, turn, if_pos hj]
  simp only [hs, plainOn_bind, plainOn_port]
  rw [show plainOn H T (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq, hf, PMF.pure_bind]
  exact PMF.pure_map ..
theorem stepIn_helper {o : F.Order} {j b u'} (hj : j ∉ p.signers o.crew) (hf : lawWith h (E.start j (.inl o) 0) u = .pure (some b, u')) :
    stepIn N H T E h key (.inr (.start j (.inl o))) (s, u) = .pure (some b, s, u') := by
  rw [stepIn_turn, turn, if_neg hj, plainOn_map, plainOn_port, lawWith_map, hf, PMF.pure_map, PMF.pure_map]
theorem stepIn_collect {j m n r out} (h₁ : s.runs j m = some n) (h₂ : s.desk.book.requests[n]? = some r) (h₃ : s.desk.book.status j n = .joined)
    (h₄ : lawWith h (E.result j m) u = .pure (some out, u)) : stepIn N H T E h key (.inr (.collect j m)) (s, u) =
    .pure (True, { s with toFront := s.pass j n r out.digest, results := update s.results j (update (s.results j) n (some out)) }, u) := by
  rw [stepIn_turn, turn]
  simp only [h₁, h₂, Option.bind_some, Option.map_some, if_pos h₃, plainOn_bind, plainOn_port]
  rw [lawWith_seq, h₄, PMF.pure_bind]
  exact PMF.pure_map ..

/-- The signers take their results. -/
theorem collectsIn {r : MoulinCores.Request p} {out : p.Party → (F.setting C₀ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (fr : s.batch g = none) (one : r.size = 1) (hs : ∀ j ∈ D, s.runs j (n + 1) = some n ∧ s.desk.book.status j n = .joined ∧
      lawWith h (E.result j (n + 1)) u = .pure (some (out j), u) ∧ (out j).digest = g) (ne : D.Nonempty) :
    Meet all (lawWith (stepIn N H T E h key) (D.toList.forM fun j => do let _ ← askOn β R (.inr (.collect j (n + 1)))) (s, u)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some n) }, results := rs }, u) ∧
        (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
          B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded) ∧
        (∀ j, loc B j = if j ∈ D then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ D ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, u) ∧
      (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
        B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some n) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded)) ∧
      (∀ j, loc B j = if j ∈ l then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
      ∀ j m, rs j m = if j ∈ l ∧ m = n then some (out j) else s.results j m) D.toList []
    (fun l j rest x e ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?a)
    ⟨s.desk.book, s.batch, s.results, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono
    fun x _ ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?b
  case a =>
    obtain ⟨hj, hl, -⟩ := split_toList e
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs j hj
    have lj := lo j
    rw [if_neg hl] at lj
    subst hx
    rw [lawWith_seq, askOn, lawWith_call, stepIn_collect (n := n) (r := r) (out := out j) (by exact h₁)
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
def JoinedIn (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (y₀ : p.Party → Pair) (s : F.Home C₀ C') (l : List p.Party) (s' : F.Home C₀ C')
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
theorem startsIn {γ : Type} (ok : p.Ok) (most : 0 < F.most) {salt} (y₀ : p.Party → Pair) {pk : Public} (keyed : s.desk.book.key = some pk)
    (sizes : (∃ j ∈ D, j ∈ p.signers c) → s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (dis : Disjoint D C₀) (free : ∀ j ∈ D, j ∈ p.signers c → ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ D, s.salts j = n + 1) (add : γ → p.Party → β → γ) (t₀ : γ) (w₀ : p.Party → F.Index → Vec 6 Fq)
    (I : List p.Party → γ → σ → (p.Party → F.Index → Vec 6 Fq) → Prop) (i₀ : I [] t₀ u w₀)
    (next : ∀ l j t u w, j ∈ D → j ∉ l → I l t u w → ∃ b, ∃ u' : (F.Index → Vec 6 Fq) → σ, ∀ w',
      lawWith h (E.start j (.inl (order c k g₁ salt)) w') u = .pure (some b, u' w') ∧ I (l ++ [j]) (add t j b) (u' w') (update w j w')) :
    let o := order c k g₁ salt
    Meet false (lawWith (stepIn N H T E h key)
      (D.toList.foldlM (fun t j => (fun a : Option β => a.elim t (add t j)) <$> askOn β R (.inr (.start j (.inl o)))) t₀) (s, u))
      fun x => ∃ w, I D.toList x.1 x.2.2 w ∧
        JoinedIn key o n (reqOf F c k ((s.batch g₁).getD n)) y₀ s D.toList x.2.1 w := by
  intro o
  set r := reqOf F c k ((s.batch g₁).getD n) with hr
  have out : o ∉ s.orders := fun e => new o e rfl
  refine (Meet.foldlM (Inv := fun l t x => ∃ w, I l t x.2 w ∧ JoinedIn key o n r y₀ s l x.1 w)
    D.toList [] (fun l j rest t x e ⟨w, i, B, os, ru, no, hs, same, lst, lo, run⟩ => ?_)
    ⟨w₀, i₀, s.desk.book, s.orders, s.runs, s.noise, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono fun _ _ h => by simpa using h
  obtain ⟨hj, hl, -⟩ := split_toList e
  obtain ⟨x, x'⟩ := x
  dsimp only at i hs
  obtain ⟨b, u', nx⟩ := next l j t x' w hj hl i
  refine .fmap (.call ?_)
  by_cases sg : j ∈ p.signers c
  swap
  · rw [stepIn_helper sg (nx 0).1]
    refine .pure ⟨update w j 0, (nx 0).2, B, os, ru, no, hs, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩
    · simpa [show j ∉ p.signers o.crew from sg] using lst
    · rw [lo]; exact if_congr ⟨fun z => ⟨by simp [z.1], z.2⟩, fun z => ⟨by
        rcases List.mem_append.1 z.1 with u | u
        exacts [u, (sg (List.mem_singleton.1 u ▸ z.2)).elim], z.2⟩⟩ rfl rfl
    · have ne : i ≠ j := fun z => sg (z ▸ hi')
      rw [update_of_ne ne]; exact run i (by simpa [ne] using hi) hi'
  replace sizes := sizes ⟨j, hj, sg⟩
  have num : x.number o = n := by
    subst hs
    show os.idxOf o = n
    split_ifs at lst
    all_goals rw [lst.1]; simp [List.idxOf_append, out, sizes.1]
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
  have loc' : (x.list o).local' N C₀ (.act n (.join j)) = (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
    have : Book.step C₀ N (.act n (.join j)) B₁ = pure (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
      rw [step_act (B := B₁) (same.1.trans keyed) at₁, Book.act]
      refine if_pos ⟨mem_sdiff.2 ⟨sg, disjoint_left.1 dis hj⟩, (congrArg (·.status n) lj).trans (idle j), fun i i' y a b => ?_, fun y hy => ?_⟩
      · have := a.1; have := b.1; simp only [hr, reqOf] at *; omega
      · obtain ⟨⟨u₁, q, u₂, u₃⟩, u₄⟩ := free j hj sg y hy
        exact ⟨(congrArg (·.held y) lj).trans u₁, q, by rw [← u₂]; exact List.getElem?_append_left (sizes.2 ▸ u₄), u₃⟩
    rw [Front.local', show (x.list o).desk.book = B₁ by rw [listed]; rfl, this]; rfl
  have jn : x.join N C₀ j o = some { ({ x.book ((B₁.mark j r.Carries (.locked n)).setStatus j n .joined) with orders := s.orders ++ [o] } : F.Front) with
      runs := update x.runs j (update (x.runs j) (x.salts j) (some n)) } := by
    unfold Front.join
    dsimp only
    rw [num, loc', if_pos ⟨rfl, by rw [listed]; exact room⟩, listed]; rfl
  rw [stepIn_signer (o := o) sg jn fun w' => (nx w').1]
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
      have has (a : F.Index) (ha : a.val = 0) : o.Has .attempts a := ⟨pr, by simp [o, Honest.order, ha]⟩
      rw [update_self, num]
      simp [has a ha, has ⟨0, most⟩ rfl, most]
    · obtain ⟨u₁, u₂⟩ := run i (by simpa [z] using hi) hi'
      refine ⟨by rw [hs]; simpa [z] using u₁, fun pr a ha => ?_⟩
      rw [update_of_ne z, num, hs]
      simpa [most, z] using u₂ pr a ha

end Ports

/-- The parties in `D` draw salts. -/
theorem drawsIn {Q Z β : Type} {A : Q → Type} {R : Z → Type} {E : Ports F C₀ C' Q A Z β R}
    {h : (z : Q) → (F.setting C C').Real → PMF (A z × (F.setting C C').Real)} {s : F.Home C₀ C'} {u : (F.setting C C').Real}
    (hd : ∀ j ∈ D, ∀ u' : (F.setting C C').Real, u'.known = u.known → lawWith h (E.draw j) u' = (unif F.Dg).map fun a => (some a, { u' with
      count := update u'.count j (u'.count j + 1), salt := update u'.salt j (some a), stood := update u'.stood j u'.store }))
    (keyed : s.desk.book.key ≠ none) (counts : ∀ j ∈ D, s.salts j = n ∧ u.count j = n) (t₀ : p.Party → F.Dg) :
    Meet false (lawWith (stepIn N H T E h key)
      (D.toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> askOn β R (.inr (.draw j))) t₀) (s, u))
    fun r => ∃ a b d e, r.2 = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      (∀ j ∉ D, r.1 j = t₀ j) ∧ ∀ j ∈ D, a j = n + 1 ∧ b j = n + 1 ∧ d j = some (r.1 j) ∧ e j = u.store := by
  refine (Meet.foldlM (Inv := fun l t r => ∃ a b d e, r = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      (∀ j ∉ D, t j = t₀ j) ∧
      ∀ j ∈ D, if j ∈ l then a j = n + 1 ∧ b j = n + 1 ∧ d j = some (t j) ∧ e j = u.store else a j = n ∧ b j = n)
    D.toList [] (fun l j rest t r e ⟨a, b, d, e', hr, out, i⟩ => ?_)
    ⟨s.salts, u.count, u.salt, u.stood, rfl, fun _ _ => rfl, fun j hj => by simpa using counts j hj⟩).mono fun r _ ⟨a, b, d, e, hr, out, i⟩ =>
      ⟨a, b, d, e, hr, out, fun j hj => by simpa [hj] using i j hj⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hr
  refine .fmap (.call ?_)
  rw [stepIn_draw j (by exact keyed), hd j hj _ (by rfl)]
  refine .map (.map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l' hl' => (update_of_ne (fun z : l' = j => hl' (z ▸ hj)) ..).trans (out l' hl'), fun l' hl' => ?_⟩))
  have := i l' hl'; have := i j hj
  by_cases z : l' = j
  · subst z; simp_all
  · simp_all

variable {X : F.Rules C C'} {hash : (z : (F.setting C C').Hash) → Hash.Ans _ z} {s : F.Home C C'} {u : (F.setting C C').Real}
theorem draw_game {j} (hj : j ∉ C) (hu : u.known.isSome) : lawWith (parties X hash) ((F.mailPorts C C').draw j) u = (unif F.Dg).map fun a => (some a, { u with
    count := update u.count j (u.count j + 1), salt := update u.salt j (some a), stood := update u.stood j u.store }) := by
  erw [lawWith_call]
  rw [parties, engine, if_pos ⟨hj, hu⟩, Threshold.Witness.fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
theorem draw_own (j) : lawWith (owned X hash) ((ownPorts F C C').draw j) u = (unif F.Dg).map fun a => (some a, { u with
    count := update u.count j (u.count j + 1), salt := update u.salt j (some a), stood := update u.stood j u.store }) := by
  erw [lawWith_call]
  rw [owned, anyone, Threshold.Witness.fixed_map, show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
theorem mail_key (ht : KeyTest key.2.1) (hu : u.store = fun _ _ => none) : onMail X N hash H T key (.inr (.key default 0)) ({}, u) =
    .pure (some key.pub, { desk := { book := { key := some key.pub, keyed := True } } }, { u with store := keyStore F C C' key }) := by
  let v (i : F.Position × Entry) := F.short.alg (key.2.1 i.2)
  let y (i : F.Position × Entry) := F.short.pts.fill (F.short.slot i.1) C'.1 (v i) 0
  have loop (l : List (F.Position × Entry)) (u : (F.setting C C').Real) : lawWith (parties X hash) (l.forM fun i => (F.mailPorts C C').store i (v i) (y i)) u =
      .pure ((), { u with store := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) u.store }) := by
    induction l generalizing u with
    | nil => rfl
    | cons i l ih =>
      erw [lawWith_seq, lawWith_call, PMF.pure_bind]
      exact ih _
  let I (t : (F.setting C C').Store) := (∀ k, k ≠ .short ⟨16, by omega⟩ → ∀ i, t k i = none) ∧
    ∀ i, t (.short ⟨16, by omega⟩) i = none ∨ t (.short ⟨16, by omega⟩) i = some (v i, y i)
  have put (l : List (F.Position × Entry)) (t : (F.setting C C').Store) (h : I t) :
      let t' := l.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) t
      I t' ∧ ∀ i, (i ∈ l ∨ (t (.short ⟨16, by omega⟩) i).isSome) → (t' (.short ⟨16, by omega⟩) i).isSome := by
    induction l generalizing t with
    | nil => exact ⟨h, fun i hi => hi.resolve_left List.not_mem_nil⟩
    | cons i l ih =>
      have ap := put_apply t (.short ⟨16, by omega⟩) i (v i) (y i) ⟨_, rfl⟩ (shares_fill _ _)
      have := ih (t.put (.short ⟨16, by omega⟩) i (v i) (y i)) ⟨fun k e i' => by rw [put_other t e]; exact h.1 k e i', fun i' => by
        rw [ap]; split_ifs with z
        exacts [.inr (by rw [z.1]), h.2 _]⟩
      refine ⟨this.1, fun i' hi => this.2 i' ?_⟩
      by_cases e : i' ∈ l
      · exact .inl e
      refine .inr ?_
      rw [ap]; split_ifs with z
      · rfl
      · by_cases e' : i' = i
        · subst e'; exact Option.isSome_iff_ne_none.2 fun x => z ⟨rfl, x⟩
        · simpa [e, e'] using hi
  have eq : univ.toList.foldl (fun t i => t.put (.short ⟨16, by omega⟩) i (v i) (y i)) u.store = keyStore F C C' key := by
    have := put univ.toList u.store (by rw [hu]; exact ⟨fun _ _ _ => rfl, fun _ => .inl rfl⟩)
    funext k i
    cases k with
    | short n =>
      obtain ⟨n, hn⟩ := n
      by_cases e : n = 16
      · subst e
        rcases this.1.2 i with x | x
        · have := this.2 i (.inl (mem_toList.2 (mem_univ i))); rw [x] at this; cases this
        · exact x
      · exact (this.1.1 (.short ⟨n, hn⟩) (fun x => e (by cases x; rfl)) i).trans (if_neg e).symm
    | low => exact this.1.1 .low nofun i
    | high => exact this.1.1 .high nofun i
    | _ => exact i.elim
  rw [onMail, stepIn_turn, turn, if_neg not_false]
  simp only [if_pos ht, Option.isSome_some, if_true, plainOn_bind]
  rw [lawWith_seq, show plainOn H T (univ.toList.forM fun i => port _) =
    univ.toList.forM fun i => (F.mailPorts C C').store i (v i) (y i) from ?_, loop, eq, PMF.pure_bind]
  · exact PMF.pure_map ..
  · induction (univ : Finset (F.Position × Entry)).toList with
    | nil => rfl
    | cons i l ih => erw [plainOn_bind, plainOn_port]; exact congrArg _ (funext fun _ => ih)

/-! ## From one side to both -/
section Lift
variable {Q σ τ β ι : Type} {R : Q → Type} {V : (x : Q) → τ → PMF (R x × τ)} {h : (x : Q) → σ → PMF (R x × σ)} (i : σ → τ)
theorem lift_fold (l : List ι) (f : β → ι → Prog Q R β) (hf : ∀ b, ∀ j ∈ l, ∀ s, lawWith V (f b j) (i s) = (lawWith h (f b j) s).map fun r => (r.1, i r.2))
    (b : β) (s : σ) : lawWith V (l.foldlM f b) (i s) = (lawWith h (l.foldlM f b) s).map fun r => (r.1, i r.2) := by
  induction l generalizing b s with
  | nil => rw [List.foldlM_nil, lawWith_pure, lawWith_pure, PMF.pure_map]
  | cons j l ih =>
    rw [List.foldlM_cons, lawWith_seq, lawWith_seq, hf b j (by simp), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih (fun b j hj => hf b j (by simp [hj])) r.1 r.2)
theorem lift_for (l : List ι) (f : ι → Prog Q R Unit) (hf : ∀ j ∈ l, ∀ s, lawWith V (f j) (i s) = (lawWith h (f j) s).map fun r => (r.1, i r.2))
    (s : σ) : lawWith V (l.forM f) (i s) = (lawWith h (l.forM f) s).map fun r => (r.1, i r.2) := by
  induction l generalizing s with
  | nil => erw [lawWith_pure, lawWith_pure, PMF.pure_map]
  | cons j l ih =>
    erw [lawWith_seq, lawWith_seq, hf j (by simp), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih (fun j hj => hf j (by simp [hj])) r.2)
theorem lift_ask {x : Q} {s : σ} (e : V x (i s) = (h x s).map fun r => (r.1, i r.2)) (f : R x → β) :
    lawWith V (f <$> call x) (i s) = (lawWith h (f <$> call x) s).map fun r => (r.1, i r.2) := by
  rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call, e, PMF.map_comp, PMF.map_comp]; rfl
theorem lift_drop {x : Q} {s : σ} (e : V x (i s) = (h x s).map fun r => (r.1, i r.2)) :
    lawWith V (do let _ ← call x) (i s) = (lawWith h (do let _ ← call x) s).map fun r => (r.1, i r.2) := lift_ask i e fun _ => ()
end Lift

variable (X hash) in
/-- The calls of a batch on the two engines, the adversary's first. -/
def pairHost : (z : (F.setting C C').Call) → (F.setting C C').Real × (F.setting C C').Real →
    PMF (Call.Ans _ z × (F.setting C C').Real × (F.setting C C').Real)
  | .hash z, a => .pure (hash z, a)
  | .join j n y _, a => Both.acts X.profile hash j (.join j n y fun _ => ()) a
  | .reply j n e _, a => Both.acts X.profile hash j (.reply j n e ()) a
  | .verdict j n y, a => Both.acts X.profile hash j (.verdict j n y) a
  | .fix _, a | .store .., a | .aside .., a => .pure ((), a)
  | .draw _, a | .start .., a | .result .., a | .peek .., a => .pure (none, a)
theorem pair_acts : Both.Acts X.profile hash (pairHost X hash) () := fun _ => ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem both_engine {M a j} (z : F.Mail C C') (hz : mover (.inr (.engine z)) = some j) (e : anyone X.profile z.call = engine X.profile z.call) :
    lawWith (both X N hash H T key) (mail (.inr (.engine z))) ((M, a), s, u) =
      (Both.acts X.profile hash j z.call (a, u)).map fun r => (r.1, (M, r.2.1), s, r.2.2) := by
  rw [mail, askOn, lawWith_call, Both.acts, Both.side, PMF.map_comp]
  by_cases hj : j ∈ C
  · rw [both_own hj hz, onOwn, stepIn_engine, PMF.map_comp]
    erw [lawWith_call]
    simp only [show j ∈ (F.setting C C').corrupt from hj, if_true, owned, e]; rfl
  · rw [both_game (fun l hl z' => hj (Option.some.inj (hz.symm.trans z') ▸ hl)), game_engine, PMF.map_comp]
    simp only [show j ∉ (F.setting C C').corrupt from hj, if_false, parties]; rfl
theorem law_toMail {α : Type} {M} (q : Prog (F.setting C C').Call (Call.Ans _) α) (a u) :
    lawWith (both X N hash H T key) (q.via toMail) ((M, a), s, u) = (lawWith (pairHost X hash) q (a, u)).map fun r => (r.1, (M, r.2.1), s, r.2.2) := by
  have one (z a u) : lawWith (both X N hash H T key) (toMail z) ((M, a), s, u) = (pairHost X hash z (a, u)).map fun r => (r.1, (M, r.2.1), s, r.2.2) := by
    cases z
    case hash z =>
      have e : lawWith (both X N hash H T key) (mail (.inr (.engine (.hash z)))) ((M, a), s, u) = .pure (hash z, (M, a), s, u) := by
        rw [mail, askOn, lawWith_call, both_game (by simp [mover]), game_engine, PMF.map_comp]; exact PMF.pure_map ..
      exact e.trans (by rw [pairHost, PMF.pure_map]; rfl)
    case join j n y _ => exact both_engine (.join j n y) rfl rfl
    case reply j n y _ => exact both_engine (.reply j n y) rfl rfl
    case verdict j n y => exact both_engine (.verdict j n y) rfl rfl
    all_goals rw [toMail, pairHost, lawWith_pure, PMF.pure_map]
  induction q using Prog.induction_do generalizing a u with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    simp only [via_bind, via_call]
    rw [lawWith_seq, lawWith_seq, lawWith_call, one, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2.1 r.2.2)

/-- A signature under fixed functions beside the engine is a possible result beside random oracles. -/
theorem mem_signing {P : F.MailPlayer C C' (Option Sig)} {msg} (hk : key ∈ (ideal Stock.key).support) {r sg}
    (hr : r ∈ (lawWith (onMail X N hash H T key) P ({}, u)).support) (e : r.1 = some sg) (hv : Valid H key.pub.pk msg sg)
    (hs : msg ∈ r.2.1.desk.book.signed) : (True, r.2.2) ∈ (lawWith (parties X hash) (signing N P msg) u).support := by
  have eq {α : Type} (m : F.Code (F.setting C C').Call (Call.Ans _) α) : (m.via (answered T)).via (answered (V' := fun _ => Out) H) = plainOn H T m := by
    rw [via_via, plainOn]; congr 1; funext x
    rcases x with (x | x) | x <;> simp only [answered, via_call, via_pure]
  refine mem_aside (g := H) (fun _ => PMF.mem_support_uniformOfFintype _) _ ?_
  rw [lawWith_via]
  refine mem_aside (law_full T) _ ?_
  rw [← lawWith_via, eq, plainOn, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨key, hk, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨((r.1, r.2.1), r.2.2), ?_, ?_⟩
  · rw [via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    convert hr using 3
    funext x s
    cases x <;> rfl
  · simp only [Valid, accepts, verify_fixed, pure_bind] at hv
    simp only [e, via_bind, accepts, via_pure]
    exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true ⟨of_eq_true (Prog.ret.inj hv), hs⟩).symm)

end MoulinCores.Run.Mixed
