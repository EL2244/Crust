import MoulinCores.Witness.Engine.Beside.Batch

/-! # One side of a batch, on all paths -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
section Turns
variable {p : Profile} {F : Frame p} {C C₀ D : Finset p.Party} {C' : Sets p.Party p.f} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {key : Key} {all : Bool} {k : Program} {n : ℕ} {g g₁ : F.Dg}

section Ports
variable {Q Z β σ α : Type} {A : Q → Type} {R : Z → Type} {E : Ports F C₀ C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} {s : F.Home C₀ C'} {u : σ}
/-- The signers take their results, under any digest. -/
theorem collectsAll {r : MoulinCores.Request p} {out : p.Party → (F.setting C₀ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (one : r.size = 1) (hs : ∀ j ∈ D, s.runs j (n + 1) = some n ∧ s.desk.book.status j n = .joined ∧
      lawWith h (E.result j (n + 1)) u = .pure (some (out j), u) ∧ (out j).digest = g) (ne : D.Nonempty) :
    Meet true (lawWith (stepIn N H T E h key) (D.toList.forM fun j => do let _ ← askOn β R (.inr (.collect j (n + 1)))) (s, u)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some ((s.batch g).getD n)) }, results := rs }, u) ∧
        (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
          B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded) ∧
        (∀ j, loc B j = if j ∈ D then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ D ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, u) ∧
      (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
        B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some ((s.batch g).getD n)) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded)) ∧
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
      · simp [hb]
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

/-- The memory after the parties in `l` have joined the request `o`. -/
def Entered (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (s : F.Home C₀ C') (l : List p.Party) (s' : F.Home C₀ C') : Prop :=
  ∃ B os ru no, s' = { s with toFront := { s.book B with orders := os, runs := ru }, noise := no } ∧
    (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases) ∧
    (if ∃ j ∈ l, j ∈ p.signers o.crew then os = s.orders ++ [o] ∧ B.requests = s.desk.book.requests ++ [r] ∧
        B.tries = s.desk.book.tries + if o.program = .attempts then 1 else 0
      else os = s.orders ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
    (∀ j, loc B j = if j ∈ l ∧ j ∈ p.signers o.crew then loc ((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined) j
      else loc s.desk.book j) ∧
    ∀ j ∈ l, j ∈ p.signers o.crew → ru j (n + 1) = some n
/-- The joins, for all noises. -/
theorem startsAll {γ : Type} (most : 0 < F.most) {salt} {pk : Public} (keyed : s.desk.book.key = some pk)
    (sizes : (∃ j ∈ D, j ∈ p.signers c) → s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (dis : Disjoint D C₀) (free : ∀ j ∈ D, j ∈ p.signers c → ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ D, s.salts j = n + 1) (add : γ → p.Party → β → γ) (t₀ : γ) (w₀ : p.Party → F.Index → Vec 6 Fq)
    (I : List p.Party → γ → σ → (p.Party → F.Index → Vec 6 Fq) → Prop) (i₀ : I [] t₀ u w₀)
    (next : ∀ l j t u w, j ∈ D → j ∉ l → I l t u w → ∃ b, ∃ u' : (F.Index → Vec 6 Fq) → σ, ∀ w',
      lawWith h (E.start j (.inl (order c k g₁ salt)) w') u = .pure (some b, u' w') ∧ I (l ++ [j]) (add t j b) (u' w') (update w j w')) :
    let o := order c k g₁ salt
    Meet true (lawWith (stepIn N H T E h key)
      (D.toList.foldlM (fun t j => (fun a : Option β => a.elim t (add t j)) <$> askOn β R (.inr (.start j (.inl o)))) t₀) (s, u))
      fun x => ∃ w, I D.toList x.1 x.2.2 w ∧
        Entered o n (reqOf F c k ((s.batch g₁).getD n)) s D.toList x.2.1 := by
  intro o
  set r := reqOf F c k ((s.batch g₁).getD n) with hr
  have out : o ∉ s.orders := fun e => new o e rfl
  refine (Meet.foldlM (Inv := fun l t x => ∃ w, I l t x.2 w ∧ Entered o n r s l x.1)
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
      exact run i (by simpa [ne] using hi) hi'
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
  refine .map (.of_all fun y _ => ⟨update w j _, (nx _).2,
    (B₁.mark j r.Carries (.locked n)).setStatus j n .joined, s.orders ++ [o], update x.runs j (update (x.runs j) (x.salts j) (some n)),
    fun a => if h : a.1 = x.number o ∧ a.2 < F.most then update (x.noise a) j (modq (y ⟨a.2, h.2⟩).1) else x.noise a,
    by subst hs; rfl, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩)
  · rw [if_pos ⟨j, by simp, sg⟩]; exact ⟨rfl, rfl, rfl⟩
  · by_cases z : i = j
    · subst z
      rw [if_pos ⟨by simp, sg⟩]
      simp only [loc, Loc.mk.injEq] at lj
      simp only [loc, Book.setStatus, Book.mark, update_self, B₁, lj]
    · rw [loc_setStatus _ z, loc_mark _ z]
      exact (lo i).trans (if_congr (by simp [z]) rfl rfl)
  · by_cases z : i = j
    · subst z; rw [hs]; simp [Front.book, ready i hj]
    · rw [hs]; simpa [z] using run i (by simpa [z] using hi) hi'
end Ports

/-- The parties in `D` draw salts. -/
theorem drawsAll {Q Z β : Type} {A : Q → Type} {R : Z → Type} {E : Ports F C₀ C' Q A Z β R}
    {h : (z : Q) → (F.setting C C').Real → PMF (A z × (F.setting C C').Real)} {s : F.Home C₀ C'} {u : (F.setting C C').Real}
    (hd : ∀ j ∈ D, ∀ u' : (F.setting C C').Real, u'.known = u.known → lawWith h (E.draw j) u' = (unif F.Dg).map fun a => (some a, { u' with
      count := update u'.count j (u'.count j + 1), salt := update u'.salt j (some a), stood := update u'.stood j u'.store }))
    (keyed : s.desk.book.key ≠ none) (counts : ∀ j ∈ D, s.salts j = n ∧ u.count j = n) (t₀ : p.Party → F.Dg) :
    Meet true (lawWith (stepIn N H T E h key)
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

end Turns

variable {p : Profile} {F : Frame p} {C C₀ : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'} {c : p.Crew} {write : ℕ → (F.setting C C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V}
  {hash : (z : (F.setting C C').Hash) → Hash.Ans _ z} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {key key' : Key}
  {s : F.Home C₀ C'} {u : (F.setting C C').Real} {k : Program} {n : ℕ} {g rid : F.Dg} {hid : (F.setting C C').Table} {st : (F.setting C C').Store}
  {D D' : Finset p.Party} {pk : Public}
  {E : Ports F C₀ C' (F.setting C C').Call (Call.Ans _) (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call}
  {h : (z : (F.setting C C').Call) → (F.setting C C').Real → PMF (Call.Ans _ z × (F.setting C C').Real)}


variable (c D' k n g rid) in
/-- What batch `n` changes in the memory of one side, for its signers `D'`, under any last digest. -/
structure Took (s s' : F.Home C₀ C') : Prop where
  orders : ∀ x ∈ s'.orders, x ∈ s.orders ∨ x.program = k
  book : let r := reqOf F c k ((s.batch g).getD n)
    (D'.Nonempty → s'.desk.book.requests = s.desk.book.requests ++ [r]) ∧ s'.desk.book.tries ≤ s.desk.book.tries + (if k = .attempts then 1 else 0) ∧
    (D'.Nonempty → k = .attempts → (n, 0) ∈ s'.desk.book.rounded) ∧
    ∀ j ∈ D', loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ (D'.Nonempty → s'.batch = update s.batch rid (some ((s.batch rid).getD n)))

/-- The preparers of one side join. -/
theorem all_starts (plain : F.tagged = false) (most : 0 < F.most) {salt}
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (w : Waiting c n hid st D pk s u) (sub : D ⊆ F.preparers c)
    (dis : Disjoint D C₀) (new : ∀ o ∈ s.orders, o.program ≠ k) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ D, j ∈ p.signers c → ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (name : hash (.name (.inl (order c k g salt))) = rid) (hE : ∀ j x v u, lawWith h (E.start j x v) u = parties X hash (.start j x v) u)
    (hst : (∀ i, (st (.short ⟨16, by omega⟩) i).isSome) ∧ ∀ j ∈ D, st.at (some j) = (keyStore F C C' key).at (some j))
    {b₁ b₂ d e} (hd : ∀ j ∈ D, b₁ j = n + 1 ∧ b₂ j = n + 1 ∧ d j = some (salt j) ∧ e j = u.store) (t₀ : F.Dg × (p.Party → p.Party → F.Mac)) 
    (w₀ : p.Party → F.Index → Vec 6 Fq) :
    Meet true (lawWith (stepIn N H T E h key') (D.toList.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) =>
      a.elim t fun y => (y.1, update t.2 j y.2)) <$> mail (C := C) (C' := C') (.inr (.start j (.inl (order c k g salt))))) t₀)
      ({ s with salts := b₁ }, { u with count := b₂, salt := d, stood := e })) fun x => ∃ v, (∀ j ∉ D, v j = w₀ j ∧ x.1.2 j = t₀.2 j) ∧
      (∃ d' ru, x.2.2 = { u with count := b₂, salt := d', stood := e, runs := ru } ∧
        ∀ j ∈ D, ru j (n + 1) = .joining ((truePlan X c write lead back key k g v).live salt j ⟨rid, []⟩)) ∧ (D.Nonempty ∨ t₀.1 = rid → x.1.1 = rid) ∧
      (∀ j ∈ D, ∀ i ∈ F.preparers c, i ≠ j → x.1.2 j i = (hid.mix (blank F C C')).join rid j i) ∧
      Entered (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) { s with salts := b₁ } D.toList x.2.1 := by
  let tb := hid.mix (blank F C C')
  let I (l : List p.Party) (t : F.Dg × (p.Party → p.Party → F.Mac)) (u' : (F.setting C C').Real) (v : p.Party → F.Index → Vec 6 Fq) : Prop :=
    (∀ j ∉ D, v j = w₀ j ∧ t.2 j = t₀.2 j) ∧ (∃ d' ru, u' = { u with count := b₂, salt := d', stood := e, runs := ru } ∧ (∀ j ∉ l, d' j = d j) ∧
      ∀ j ∈ l, ru j (n + 1) = .joining ((truePlan X c write lead back key k g v).live salt j ⟨rid, []⟩)) ∧ (l ≠ [] ∨ t₀.1 = rid → t.1 = rid) ∧
    ∀ j ∈ l, ∀ i ∈ F.preparers c, i ≠ j → t.2 j i = tb.join rid j i
  refine (startsAll (s := { s with salts := b₁ }) (E := E) (h := h) (g₁ := g) (salt := salt) most w.keyed.1 w.sizes new
    (fun j => w.idle j n le_rfl) room dis free (fun j hj => (hd j hj).1) (fun t j y => (y.1, update t.2 j y.2)) t₀ w₀ I
    ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨d, u.runs, rfl, fun _ _ => rfl, nofun⟩, fun z => z.resolve_left fun y => y rfl, nofun⟩
    fun l j t u' v hj hl ⟨out, ⟨d', ru, hu, hd', hru⟩, _, mc⟩ => ?_).mono fun x _ ⟨v, ⟨out, ⟨d', ru, hu, _, hru⟩, hr, mc⟩, jn⟩ =>
      ⟨v, out, ⟨d', ru, hu, fun j hj => hru j (mem_toList.2 hj)⟩, fun z => hr (z.imp_left fun z => by simpa using z.ne_empty), fun j hj => mc j (mem_toList.2 hj), jn⟩
  subst hu
  have tbl (P) : Real.table { u with count := b₂, salt := d', stood := e, runs := ru } P = tb := by
    simp only [Real.table, w.known.1, w.known.2.1]; rfl
  refine ⟨(rid, fun i => if i ∈ F.preparers c ∧ i ≠ j then tb.join rid j i else 0), fun w' => { u with
    count := b₂, salt := update d' j none, stood := e
    runs := put ru j (n + 1) (.joining ((truePlan X c write lead back key k g (update v j w')).live salt j ⟨rid, []⟩)) }, fun w' => ⟨?_,
      fun i hi => ?_, ⟨_, _, rfl, fun i hi => ?_, fun i hi => ?_⟩, fun _ => rfl, fun i hi i' hv ne => ?_⟩⟩
  · rw [hE]
    have pa : X.profile.parse (.inl (order c k g salt)) = some ⟨(truePlan X c write lead back key k g 0).prog, salt, (truePlan X c write lead back key k g 0).source⟩ :=
      (if_pos most).trans (by rw [lay]; rfl)
    simp only [parties, engine, pa]
    rw [if_pos ⟨sub hj, (hd' j hl).trans (hd j hj).2.2.1, trivial, fun k' l z => by
        rw [(hd j hj).2.2.2, w.known.2.2]
        cases k' with
        | short m => obtain ⟨m, hm⟩ := m; obtain rfl : m = 16 := z.2; exact hst.1 l
        | low | high => exact absurd z.1 (by simp [plain])
        | _ => exact l.elim,
      fun k x a z => (nomatch (reads_none _ _ k x).symm.trans z), fun k x _ z => by erw [reads_none] at z; cases z⟩]
    refine congrArg PMF.pure ?_
    simp only [name, tbl, (hd j hj).2.1, Plan.live, lasting_plan]
    congr 5
    · exact (update_self j w' v).symm
    · funext k x; erw [reads_none]; rfl
    · funext k x; erw [reads_none]; rfl
    · rw [w.known.2.2, hst.2 j hj]
  · have ne : i ≠ j := fun z => hi (z ▸ hj)
    exact ⟨(update_of_ne ne ..).trans (out i hi).1, (update_of_ne ne ..).trans (out i hi).2⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hi
    exact (update_of_ne hi.2 ..).trans (hd' i hi.1)
  · by_cases z : i = j
    · subst z; exact Proof.Honest.put_self ..
    · rw [Proof.Honest.put_ne _ z, hru i (by simpa [z] using hi), live_congr (update_of_ne z ..)]
  · by_cases z : i = j
    · subst z; simp [hv, ne]
    · exact (congrFun (update_of_ne z ..) i').trans (mc i (by simpa [z] using hi) i' hv ne)

/-- The signers of one side take their results. -/
theorem all_collects {salt b₁ s₂} {u₃ : (F.setting C C').Real} {out : p.Party → (F.setting C₀ C').Result}
    (w : Waiting c n hid st D pk s u) (two : k = .attempts → n = 2) (hD : ∀ j, j ∈ D' ↔ j ∈ D ∧ j ∈ p.signers c)
    (jn : Entered (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) { s with salts := b₁ } D.toList s₂)
    (hb : ∀ j ∈ D, b₁ j = n + 1 ∧ u₃.count j = n + 1) (kn : u₃.hid = u.hid ∧ u₃.known = u.known ∧ u₃.store = u.store)
    (res : ∀ j ∈ D', lawWith h (E.result j (n + 1)) u₃ = .pure (some (out j), u₃) ∧ (out j).digest = rid) :
    Meet true (lawWith (stepIn N H T E h key') (D'.toList.forM fun j => do let _ ← mail (C := C) (C' := C') (.inr (.collect j (n + 1)))) (s₂, u₃))
      fun x => x.2.2 = u₃ ∧ Waiting c (n + 1) hid st D pk x.2.1 u₃ ∧ Took c k n g rid D' s x.2.1 ∧ ∀ j ∈ D', x.2.1.results j n = some (out j) := by
  obtain ⟨B, os, ru', no, hs, same, lst, lo, run⟩ := jn
  obtain rfl | ne := D'.eq_empty_or_nonempty
  · have no' : ¬ ∃ j ∈ D, j ∈ p.signers c := fun ⟨j, z⟩ => notMem_empty j ((hD j).2 z)
    rw [if_neg fun ⟨j, a, b⟩ => no' ⟨j, mem_toList.1 a, b⟩] at lst
    have lj (j) : loc B j = loc s.desk.book j := (lo j).trans (if_neg fun z => no' ⟨j, mem_toList.1 z.1, z.2⟩)
    subst hs
    rw [toList_empty]
    exact .ret ⟨rfl, ⟨⟨same.1.trans w.keyed.1, w.keyed.2⟩, fun z => (no' z).elim, hb, fun j m hm => (congrArg (·.status m) (lj j)).trans (w.idle j m (by omega)),
      ⟨same.2.1.trans w.calm.1, same.2.2.1.trans w.calm.2.1, same.2.2.2.trans w.calm.2.2.1, w.calm.2.2.2.1, w.calm.2.2.2.2.1,
        fun j a z => (congrArg (·.phase a) (lj j)).trans (w.calm.2.2.2.2.2 j a z)⟩, kn.1.trans w.known.1, kn.2.1.trans w.known.2.1, kn.2.2.trans w.known.2.2⟩,
      ⟨fun x z => .inl (lst.1 ▸ z), ⟨nofun, lst.2.2.le.trans (Nat.le_add_right ..), nofun, nofun⟩, fun _ _ _ => rfl, nofun⟩, nofun⟩
  obtain ⟨j₀, hj₀⟩ := id ne
  have sz := w.sizes ⟨j₀, (hD j₀).1 hj₀⟩
  have mem (j) (hj : j ∈ D') : j ∈ D.toList ∧ j ∈ p.signers c := ⟨mem_toList.2 ((hD j).1 hj).1, ((hD j).1 hj).2⟩
  rw [if_pos ⟨j₀, mem j₀ hj₀⟩] at lst
  subst hs
  have lo' (j) (hj : j ∈ D') := (lo j).trans (if_pos (mem j hj))
  refine (collectsAll (s := { ({ s with salts := b₁ } : F.Home C₀ C') with
      toFront := { ({ s with salts := b₁ } : F.Home C₀ C').book B with orders := os, runs := ru' }, noise := no }) (n := n)
      (r := reqOf F c k ((s.batch g).getD n)) (g := rid) (out := out) (by simp [Front.book, lst.2.1, ← sz.2]) rfl
    (fun j hj => ⟨run j (mem j hj).1 (mem j hj).2, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]), res j hj⟩) ne).mono
    fun x _ ⟨B', rs, hx, same', ro, lo₂, res⟩ => ?_
  rw [hx]
  have other (j) (hj : j ∉ D') : loc B' j = loc s.desk.book j :=
    ((lo₂ j).trans (if_neg hj)).trans ((lo j).trans (if_neg fun z => hj ((hD j).2 ⟨mem_toList.1 z.1, z.2⟩)))
  have mine (j) (hj : j ∈ D') := ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n _)
  refine ⟨rfl, ⟨⟨same'.1.trans (same.1.trans w.keyed.1), w.keyed.2⟩, fun _ => ⟨by simp [Front.book, lst.1, sz.1], ?_⟩, hb, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans w.calm.1), same'.2.2.1.trans (same.2.2.1.trans w.calm.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans w.calm.2.2.1), w.calm.2.2.2.1, w.calm.2.2.2.2.1, fun j a ne => ?_⟩,
      kn.1.trans w.known.1, kn.2.1.trans w.known.2.1, kn.2.2.trans w.known.2.2⟩,
    ⟨fun x z => (List.mem_append.1 (lst.1 ▸ z)).imp_right fun y => by rw [List.mem_singleton.1 y]; rfl, ⟨fun _ => same'.2.2.2.2.1.trans lst.2.1,
      (same'.2.2.2.2.2.trans lst.2.2).le, fun _ => ro, mine⟩, fun j m hm => (res j m).trans (if_neg fun z => hm z.2), fun _ => rfl⟩,
    fun j hj => (res j n).trans (if_pos ⟨hj, rfl⟩)⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [sz.2])
  · have ne : m ≠ n := by omega
    have := w.idle j m (by omega)
    by_cases hj : j ∈ D'
    · refine (congrArg (·.status m) (mine j hj)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) (other j hj)).trans this
  · have := w.calm.2.2.2.2.2 j a ne
    by_cases hj : j ∈ D'
    · refine (congrArg (·.phase a) (mine j hj)).trans ?_
      simp only [loc, Book.pass, update_self]
      refine (if_neg fun z => ne (Prod.ext (z.1.trans (two z.2.1)) (Nat.lt_one_iff.1 z.2.2.1))).trans this
    · exact (congrArg (·.phase a) (other j hj)).trans this

end MoulinCores.Run.Mixed
