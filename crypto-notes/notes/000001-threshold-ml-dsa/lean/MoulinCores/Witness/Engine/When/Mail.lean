import MoulinCores.Witness.Engine.When.Booked

/-! # Three batches on the messages of the engine, on all paths -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Proof.Honest (Hits)
namespace Paths

section Ports
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {c : p.Crew} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
  {Q Z β σ : Type} {A : Q → Type} {R : Z → Type} {E : Ports F ∅ C' Q A Z β R} {h : (z : Q) → σ → PMF (A z × σ)} {key : Key}
  {s : F.Home ∅ C'} {u : σ} {k : Program} {n : ℕ} {g g₁ : F.Dg}
/-- The signers take their results, under any digest. -/
theorem collects {r : MoulinCores.Request p} {out : p.Party → (F.setting ∅ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (one : r.size = 1) (hs : ∀ j ∈ p.signers c, s.runs j (n + 1) = some n ∧ s.desk.book.status j n = .joined ∧
      lawWith h (E.result j (n + 1)) u = .pure (some (out j), u) ∧ (out j).digest = g) (ne : (p.signers c).Nonempty) :
    Meet true (lawWith (stepOn N H T E h key) ((p.signers c).toList.forM fun j => do let _ ← askOn β R (.inr (.collect j (n + 1)))) (s, u)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some ((s.batch g).getD n)) }, results := rs }, u) ∧
        (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
          B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded) ∧
        (∀ j, loc B j = if j ∈ p.signers c then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ p.signers c ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, u) ∧
      (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
        B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some ((s.batch g).getD n)) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded)) ∧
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
def Entered (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (s : F.Home ∅ C') (l : List p.Party) (s' : F.Home ∅ C') : Prop :=
  ∃ B os ru no, s' = { s with toFront := { s.book B with orders := os, runs := ru }, noise := no } ∧
    (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases) ∧
    (if ∃ j ∈ l, j ∈ p.signers o.crew then os = s.orders ++ [o] ∧ B.requests = s.desk.book.requests ++ [r] ∧
        B.tries = s.desk.book.tries + if o.program = .attempts then 1 else 0
      else os = s.orders ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
    (∀ j, loc B j = if j ∈ l ∧ j ∈ p.signers o.crew then loc ((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined) j
      else loc s.desk.book j) ∧
    ∀ j ∈ l, j ∈ p.signers o.crew → ru j (n + 1) = some n
/-- The joins, for all noises. -/
theorem starts {γ : Type} (most : 0 < F.most) {salt} (keyed : s.desk.book.key = some key.pub)
    (sizes : s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ F.preparers c, s.salts j = n + 1) (add : γ → p.Party → β → γ) (t₀ : γ)
    (I : List p.Party → γ → σ → (p.Party → F.Index → Vec 6 Fq) → Prop) (i₀ : I [] t₀ u 0)
    (next : ∀ l j t u w, j ∈ F.preparers c → j ∉ l → I l t u w → ∃ b, ∃ u' : (F.Index → Vec 6 Fq) → σ, ∀ w',
      lawWith h (E.start j (.inl (order c k g₁ salt)) w') u = .pure (some b, u' w') ∧ I (l ++ [j]) (add t j b) (u' w') (update w j w')) :
    let o := order c k g₁ salt
    Meet true (lawWith (stepOn N H T E h key)
      ((F.preparers c).toList.foldlM (fun t j => (fun a : Option β => a.elim t (add t j)) <$> askOn β R (.inr (.start j (.inl o)))) t₀) (s, u))
      fun x => ∃ w, I (F.preparers c).toList x.1 x.2.2 w ∧ Entered o n (reqOf F c k ((s.batch g₁).getD n)) s (F.preparers c).toList x.2.1 := by
  intro o
  set r := reqOf F c k ((s.batch g₁).getD n) with hr
  have out : o ∉ s.orders := fun e => new o e rfl
  refine (Meet.foldlM (Inv := fun l t x => ∃ w, I l t x.2 w ∧ Entered o n r s l x.1)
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
      exact run i (by simpa [ne] using hi) hi'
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

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {write : ℕ → (F.setting ∅ C').Msg → F.Str}
  {lead : p.Party} {back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V}
  {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
  {key : Key} {s : F.Home ∅ C'} {u : (F.setting ∅ C').Real} {k : Program} {n m : ℕ} {g : F.Dg} {hid : (F.setting ∅ C').Table}
theorem draws (h : Waiting c key n hid s u) : Meet true (lawWith (onMail X hash N H T key)
    ((F.preparers c).toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g) (s, u))
    fun r => ∃ a b d e, r.2 = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      ∀ j ∈ F.preparers c, a j = n + 1 ∧ b j = n + 1 ∧ d j = some (r.1 j) ∧ e j = u.store := by
  refine (Meet.foldlM (Inv := fun l t r => ∃ a b d e, r = ({ s with salts := a }, { u with count := b, salt := d, stood := e }) ∧
      ∀ j ∈ F.preparers c, if j ∈ l then a j = n + 1 ∧ b j = n + 1 ∧ d j = some (t j) ∧ e j = u.store else a j = n ∧ b j = n)
    (F.preparers c).toList [] (fun l j rest t r e ⟨a, b, d, e', hr, i⟩ => ?_)
    ⟨s.salts, u.count, u.salt, u.stood, rfl, fun j hj => by simpa using h.counts j hj⟩).mono fun r _ ⟨a, b, d, e, hr, i⟩ =>
      ⟨a, b, d, e, hr, fun j hj => by simpa [hj] using i j hj⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hr
  refine .fmap (.call ?_)
  rw [onMail, stepOn_draw j (by simp [h.keyed.1])]
  erw [lawWith_call]
  rw [parties, engine, if_pos ⟨notMem_empty _, by simp [h.known.2.1]⟩, Threshold.Witness.fixed_map,
    show fixed hash (sample (unif F.Dg)) = unif F.Dg from PMF.bind_pure _]
  refine .map (.map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l' hl' => ?_⟩))
  have := i l' hl'; have := i j hj
  by_cases z : l' = j
  · subst z; simp_all
  · simp_all [update_of_ne z]

variable (X c write lead back key k n g hid) in
/-- All preparers have joined batch `n` under the name `t.1`, with the private values `w`. -/
def Mid (s : F.Home ∅ C') (u : (F.setting ∅ C').Real) (w : p.Party → F.Index → Vec 6 Fq) (t : F.Dg × (p.Party → p.Party → F.Mac))
    (s' : F.Home ∅ C') (u' : (F.setting ∅ C').Real) : Prop :=
  ∃ salt b₁ b₂ d e ru, u' = { u with count := b₂, salt := d, stood := e, runs := ru } ∧
    (∀ j ∈ F.preparers c, b₁ j = n + 1 ∧ b₂ j = n + 1 ∧ ru j (n + 1) = .joining ((truePlan X c write lead back key k g w).live salt j ⟨t.1, []⟩) ∧
      ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = (hid.mix (blankTable F C')).join t.1 j v) ∧
    Entered (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) { s with salts := b₁ } (F.preparers c).toList s'
theorem joins {γ : Type} (J : Joined X m) (plain : F.tagged = false) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (h : Waiting c key n hid s u) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    {f : F.Dg × (p.Party → p.Party → F.Mac) → F.MailPlayer ∅ C' γ} {Ψ}
    (next : ∀ w t s' u', Mid X c write lead back key k n g hid s u w t s' u' → Meet true (lawWith (onMail X hash N H T key) (f t) (s', u')) Ψ) :
    Meet true (lawWith (onMail X hash N H T key) (do
      let salt ← (F.preparers c).toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> mail (.inr (.draw j))) fun _ => g
      let b ← (F.preparers c).toList.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
        mail (.inr (.start j (.inl (order c k g salt))))) (g, 0)
      f b) (s, u)) Ψ := by
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  refine (draws h).seq fun ⟨salt, x⟩ ⟨b₁, b₂, d, e, hx, hd⟩ => ?_
  dsimp only at hx hd ⊢
  subst hx
  generalize name : hash (.name (.inl (order c k g salt))) = rid
  let tb := hid.mix (blankTable F C')
  let I (l : List p.Party) (t : F.Dg × (p.Party → p.Party → F.Mac)) (u' : (F.setting ∅ C').Real) (w : p.Party → F.Index → Vec 6 Fq) : Prop :=
    (∃ d' ru, u' = { u with count := b₂, salt := d', stood := e, runs := ru } ∧ (∀ j ∉ l, d' j = d j) ∧
      ∀ j ∈ l, ru j (n + 1) = .joining ((truePlan X c write lead back key k g w).live salt j ⟨rid, []⟩)) ∧ (l ≠ [] → t.1 = rid) ∧
    ∀ j ∈ l, ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = tb.join rid j v
  refine (starts (s := { s with salts := b₁ }) (E := F.mailPorts ∅ C') (h := parties X hash) (g₁ := g) (salt := salt) most h.keyed.1 h.sizes new
    (fun j => h.idle j n le_rfl) room free (fun j hj => (hd j hj).1) (fun t j y => (y.1, update t.2 j y.2)) (g, 0) I
    ⟨⟨d, u.runs, rfl, fun _ _ => rfl, nofun⟩, fun z => (z rfl).elim, nofun⟩ fun l j t u' w hj hl ⟨⟨d', ru, hu, hd', hru⟩, _, mc⟩ => ?_).seq
    fun ⟨t, s₂, u₂⟩ ⟨w, ⟨⟨d', ru, hu, _, hru⟩, hr, mc⟩, en⟩ => next w t s₂ u₂ ⟨salt, b₁, b₂, d', e, ru, hu, fun j hj =>
      ⟨(hd j hj).1, (hd j hj).2.1, (hr ne').symm ▸ hru j (mem_toList.2 hj), (hr ne').symm ▸ mc j (mem_toList.2 hj)⟩, en⟩
  subst hu
  have tbl (P) : Real.table { u with count := b₂, salt := d', stood := e, runs := ru } P = tb := by
    simp only [Real.table, h.known.1, h.known.2.1]; rfl
  refine ⟨(rid, fun v => if v ∈ F.preparers c ∧ v ≠ j then tb.join rid j v else 0), fun w' => { u with
    count := b₂, salt := update d' j none, stood := e
    runs := put ru j (n + 1) (.joining ((truePlan X c write lead back key k g (update w j w')).live salt j ⟨rid, []⟩)) }, fun w' => ⟨?_,
      ⟨_, _, rfl, fun i hi => ?_, fun i hi => ?_⟩, fun _ => rfl, fun i hi v hv ne => ?_⟩⟩
  · erw [lawWith_call]
    have pa : X.profile.parse (.inl (order c k g salt)) = some ⟨(truePlan X c write lead back key k g 0).prog, salt, (truePlan X c write lead back key k g 0).source⟩ :=
      (if_pos most).trans (by rw [lay]; rfl)
    simp only [parties, engine, pa]
    rw [if_pos ⟨hj, (hd' j hl).trans (hd j hj).2.2.1, trivial, by
      rw [(hd j hj).2.2.2, h.known.2.2, ← lasting_plan (X := X) (c := c) (write := write) (lead := lead) (back := back) (k := k) (g := g) (w := 0)]
      exact (fits_plan (key := key) (w := 0) (lead := lead) (back := back) plain most lay rd bk).needs,
      fun k x a z => (nomatch (reads_none _ _ k x).symm.trans z), fun k x _ z => by erw [reads_none] at z; cases z⟩]
    refine congrArg PMF.pure ?_
    simp only [name, tbl, (hd j hj).2.1, Plan.live, lasting_plan]
    congr 5
    · exact (update_self j w' w).symm
    · funext k x; erw [reads_none]; rfl
    · funext k x; erw [reads_none]; rfl
    · rw [h.known.2.2]
  · simp only [List.mem_append, List.mem_singleton, not_or] at hi
    exact (update_of_ne hi.2 ..).trans (hd' i hi.1)
  · by_cases z : i = j
    · subst z; exact Proof.Honest.put_self ..
    · rw [Proof.Honest.put_ne _ z, hru i (by simpa [z] using hi)]
      simp only [Plan.live, plan, update_of_ne z]
  · by_cases z : i = j
    · subst z; simp [hv, ne]
    · exact (congrFun (update_of_ne z ..) v).trans (mc i (by simpa [z] using hi) v hv ne)

variable (X c write lead back key k n g hid) in
/-- The state after batch `n`, with the last digest and the replies `out`. -/
structure Shut (w : p.Party → F.Index → Vec 6 Fq) (s : F.Home ∅ C') (out : F.Dg × F.Values) (s' : F.Home ∅ C') (u' : (F.setting ∅ C').Real) : Prop where
  before : Waiting c key n.succ hid s' u'
  took : Took c k n ((s.batch g).getD n) s s'
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ s'.batch = update s.batch out.1 (some ((s.batch out.1).getD n)) ∧
    ∃ salt, s'.orders = s.orders ++ [order c k g salt]
  run : ∃ a, ∃ z : (F.setting ∅ C').Outs, let q := truePlan X c write lead back key k g w; let P := q.prog
    q.Follows (pick (G := F.setting ∅ C') a fun _ => (default, 0)) out.2 P.depth ∧ P.TrueRun (handOf key a) w out.2 ∧
    ∀ j ∈ p.signers c, ∃ r, s'.results j n = some r ∧ r.shown = P.showing j out.2 (fun x => some (out.2 x)) ∧ ∀ κ o sl, (∀ v, P.out κ o = some v → v.wire.slot = sl) →
      ((r.held κ o).map (·.point)).getD 0 = (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1 (((P.out κ o).map fun v => P.wire v.wire none (handOf key a) out.2).getD 0) (z κ o) j
theorem closes {γ : Type} (J : Joined X m) (plain : F.tagged = false) (good : X.profile.Ok X.matching) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (off : ∀ d, Misses X c hash k g d) (h : Waiting c key n hid s u) {w t s₂ u₂}
    (md : Mid X c write lead back key k n g hid s u w t s₂ u₂) (f : F.Dg × F.Values → γ) :
    Meet true (lawWith (onMail X hash N H T key) (do
      let q := plan X c k g 0 (blankTable F C') 0 write lead (back k)
      let r ← (Post.post q.prog q.gather write (n + 1) () t.1 t.2).via toMail
      (p.signers c).toList.forM fun j => do let _ ← mail (.inr (.collect j (n + 1)))
      pure (f r)) (s₂, u₂)) fun x => ∃ r, x.1 = f r ∧ Shut X c write lead back key k n g hid w s r x.2.1 x.2.2 := by
  obtain ⟨salt, b₁, b₂, d', e, ru, hu, hd, B, os, ru', no, hs, same, lst, lo, run⟩ := md
  obtain ⟨rid, mac⟩ := t
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  obtain ⟨j₀, hj₀⟩ := id ne
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  let tb := hid.mix (blankTable F C')
  let q := truePlan X c write lead back key k g w
  have gd : q.prog.Good (X.matching q.prog) X.profile := (good.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have sr : tb.src rid = pick (G := F.setting ∅ C') (hid.src rid C') fun _ => (default, 0) := rfl
  have tbl : u₂.table q.prog = tb := by subst hu; simp only [Real.table, h.known.1, h.known.2.1]; rfl
  have ps := Post.posts (p := q) (hid := hid) (ν := salt) (s₀ := u₂) (n := n + 1) (rid := rid) (mac := mac) (Z := fun _ _ _ => True) rfl tbl
    (fun _ _ _ _ => rfl) (acts (N := N) (H := H) (T := T) (key := key) (s := s₂)) J.setting gd (fits_plan plain most lay rd bk)
    (fun e => by erw [sr]; exact not_refused plain J.frame gd _ e) (fun r d e => off d r e) (fun _ _ _ _ _ _ _ _ => trivial) (untargeted plain)
    trivial (fun j hj v hv z => by rw [tbl]; exact (hd j hj).2.2.2 v hv z) fun j hj => by rw [hu]; exact (hd j hj).2.2.1
  refine Meet.seq (Φ := fun x => x.2.1 = s₂ ∧ Post.Same u₂ x.2.2 ∧
      ∃ out : p.Party → (F.setting ∅ C').Result, q.Passed (tb.src rid) rid x.1.2 (fun j => some (out j)) ∧
        ∀ j ∈ q.prog.targets, x.2.2.runs j (n + 1) = .passed rid (out j) ∧ (out j).digest = x.1.1)
    (by
      rw [law_toMail, post_plan (key := key) (w := w)]
      exact .map (.of_all fun r hr => ⟨rfl, (ps r hr).1, (ps r hr).2.2⟩)) fun ⟨r, s₃, u₃⟩ ⟨e₃, sm, out, pa, ru₃⟩ => ?_
  dsimp only at e₃ sm pa ru₃ ⊢
  subst e₃ hs hu
  have lo' (j) (hj : j ∈ p.signers c) := (lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩)
  refine (collects (s := { ({ s with salts := b₁ } : F.Home ∅ C') with
      toFront := { ({ s with salts := b₁ } : F.Home ∅ C').book B with orders := os, runs := ru' }, noise := no }) (n := n)
      (r := reqOf F c k ((s.batch g).getD n)) (g := r.1) (out := out) (by simp [Front.book, lst.2.1, ← h.sizes.2]) rfl
    (fun j hj => ⟨run j (mem_toList.2 (roles.1 hj)) hj, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]), by
      erw [lawWith_call]; exact congrArg (fun z => PMF.pure (Run.result z, u₃)) (ru₃ j (roles.1 hj)).1, (ru₃ j (roles.1 hj)).2⟩) ne).seq
    fun x ⟨B', rs, hx, same', ro, lo₂, res⟩ => .ret ⟨r, rfl, ?_⟩
  rw [hx]
  obtain ⟨fo, eq, g', y, sh, ou⟩ := pa
  rw [sr] at fo eq sh ou
  rw [show q.prog.span = q.prog.depth from congrArg (q.prog.depth + ·) (Depth.flat _ (.inl plain))] at fo
  rw [← eq, view_plan plain, hand_plan] at sh ou
  refine ⟨⟨⟨same'.1.trans (same.1.trans h.keyed.1), h.keyed.2⟩, ⟨by simp [Front.book, lst.1, h.sizes.1], ?_⟩,
      fun j hj => ⟨(hd j hj).1, sm.2.2.2 ▸ (hd j hj).2.1⟩, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans h.still.1), same'.2.2.1.trans (same.2.2.1.trans h.still.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans h.still.2.2.1), h.still.2.2.2⟩, sm.1.trans h.known.1, sm.2.1.trans h.known.2.1, sm.2.2.1.trans h.known.2.2⟩,
    ⟨same'.2.2.2.2.1.trans lst.2.1, same'.2.2.2.2.2.trans lst.2.2, ro, fun j hj => ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n _)⟩,
    ⟨fun j m hm => (res j m).trans (if_neg fun z => hm z.2), rfl, salt, lst.1⟩,
    ⟨hid.src rid C', fun κ o => if (q.prog.out κ o).isSome then y κ o else 0, fo, true_of_follows plain J.frame gd fo,
      fun j hj => ⟨out j, (res j n).trans (if_pos ⟨hj, rfl⟩), ?_⟩⟩⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [h.sizes.2])
  · refine (congrArg (·.status m) (lo₂ j)).trans ?_
    have ne : m ≠ n := by omega
    have := h.idle j m (by omega)
    split_ifs with hj
    · refine (congrArg (·.status m) (loc_pass_congr (lo' j hj) n _)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) ((lo j).trans (if_neg fun z => hj z.2))).trans this
  · rw [Option.some.inj (ou j ⟨roles.1 hj, notMem_empty _⟩)]
    refine ⟨rfl, fun κ o sl hsl => ?_⟩
    cases z : q.prog.out κ o with
    | none => simp [z, Points.fill]
    | some v =>
      have := (Proof.fills _ _ (F.kind κ).pts _ ((F.kind κ).isSlot v.wire.slot) C'.1 _ (y κ o)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh κ o v z) j trivial
      simpa [z, ← hsl v z] using this
/-- Honest replies give the terms, their sum and the notes. -/
theorem termed (plain : F.tagged = false) {a₀ : F.Index} (ha : a₀.val = 0) {w a e} {M}
    (gd : (truePlan X c write lead back key .attempts g w).prog.Good M X.profile)
    (fo : (truePlan X c write lead back key .attempts g w).Follows (pick (G := F.setting ∅ C') a fun _ => (default, 0)) e
      (truePlan X c write lead back key .attempts g w).prog.depth) {W} (hW : ∀ j ∈ p.signers c, W j = w j) :
    Termed c (order c .attempts g fun _ => g) (truePlan X c write lead back key .attempts g w).prog (handOf key a) a₀ W e := by
  have has : (order (F := F) c .attempts g fun _ => g).Has .attempts a₀ := ⟨rfl, by simp [order, ha]⟩
  obtain ⟨d, -, fo⟩ := fo
  have ro : (truePlan X c write lead back key .attempts g w).prog.role (.terms a₀) = _ := role_terms has
  have t := fo (.terms a₀) (Depth.unloose gd.shape (not_loose plain _))
  rw [view_plan plain, hand_plan, ro] at t
  refine ⟨fun j => d j (.terms a₀), t.2, t.1.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_), fun j hj => ?_⟩
  · rw [hW j hj]; exact privately_terms has ..
  · exact (summed_terms _ _ has).trans (summed_terms _ _ has).symm
  · have rv : (truePlan X c write lead back key .attempts g w).prog.role (.void a₀ j) = _ := role_void ⟨has, hj⟩
    have v := fo (.void a₀ j) (Depth.unloose gd.shape (not_loose plain _))
    have rr : (truePlan X c write lead back key .attempts g w).prog.round (.terms a₀) = (truePlan X c write lead back key .attempts g w).prog.round (.void a₀ j) :=
      (round_uses (x := .terms a₀) has).trans (round_uses (x := .void a₀ j) ⟨has, hj⟩).symm
    rw [rv] at v
    simpa only [if_pos rr] using v
end Paths
open Paths

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew) (write : ℕ → (F.setting ∅ C').Msg → F.Str)
  (lead : p.Party) (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)
theorem mail_cut (a₀ : F.Index) (g : F.Dg) (msg : Bytes) :
    mailCoordinator X c write lead back a₀ g msg = mailOpening X c write lead back g >>= mailEnding X c write lead back a₀ msg := by
  simp only [mailCoordinator, mailOpening, LawfulMonad.bind_assoc]
  congr 1; funext k
  cases k with
  | none => rfl
  | some k =>
    dsimp only
    refine Eq.symm ((LawfulMonad.bind_assoc _ _ _).trans ?_)
    congr 1; funext _
    simp only [mailBatch, mailEnding, LawfulMonad.bind_assoc, pure_bind]
/-- The batch of attempts from the reply to Join on. -/
def mailClosing (g : F.Dg) (b : F.Dg × (p.Party → p.Party → F.Mac)) : F.MailPlayer ∅ C' F.Values := do
  let u := plan X c .attempts g 0 (blankTable F C') 0 write lead (back .attempts)
  let e ← (Post.post u.prog u.gather write 3 () b.1 b.2).via toMail
  (p.signers c).toList.forM fun j => do let _ ← mail (.inr (.collect j 3))
  pure e.2
theorem mailEnding_eq (a₀ msg k g₀ g b) : mailEnding X c write lead back a₀ msg (some (k, g₀, g, b)) = mailClosing X c write lead back g b >>= fun e =>
    (afterAt c 2 k msg fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _) := by
  simp only [mailEnding, mailClosing, LawfulMonad.bind_assoc, pure_bind]
/-- The private value of a party that waits for the reply to Join. -/
def privOf : (F.setting ∅ C').Run → F.Index → Vec 6 Fq | .joining L => L.priv | _ => 0
theorem privOf_apply (a₀ : F.Index) (r : (F.setting ∅ C').Run) : privOf r a₀ = entryOf a₀ r := by cases r <;> rfl

variable {X c write lead back} in
theorem mail_closed (good : ProgramsGood) {k ε N H T hash key hid a₀} (g : F.Dg) (fit : Fit X k ε N key a₀)
    (lay : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y)
    (bk : ReadsBack X c write lead back) (off : ∀ k g d, Misses X c hash k g d) :
    ∀ m ∈ (lawWith (onMail X hash N H T key) (mailOpening X c write lead back g) ({}, Real.first hid)).support, ∃ g₀ g₁ b,
      m.1 = some (key.pub, g₀, g₁, b) ∧ (g₀ ≠ g₁ → ∀ x ∈ (lawWith (onMail X hash N H T key) (mailClosing X c write lead back g₁ b) m.2).support,
        Closed X c key a₀ (fun j => privOf (m.2.2.runs j 3)) x.1 x.2.1) := by
  obtain ⟨J, plain, -, ha, hN, -, -, -, ht⟩ := fit
  have ok := (good p F ∅ C' X J.profile J.frame J.rules (empty_subset _)).1
  have most : 0 < F.most := ha ▸ a₀.2
  have roles := J.frame.roles c
  change Meet true _ _
  rw [mailOpening, lawWith_seq, mail, askOn, lawWith_call, mail_key ht rfl, PMF.pure_bind]
  dsimp only
  erw [lawWith_seq, beside_mail, PMF.pure_map, PMF.pure_bind]
  generalize hs : ({ desk := { book := { key := some key.pub, keyed := True } } } : F.Home ∅ C') = s₀
  generalize hu : ({ ({ Real.first hid with store := keyStore F C' key } : (F.setting ∅ C').Real) with known := some _ } : (F.setting ∅ C').Real) = u₀
  have first : Waiting c key 0 hid s₀ u₀ ∧ s₀.orders = [] ∧ s₀.desk.book.tries = 0 ∧ s₀.desk.book.requests = [] ∧ s₀.batch = fun _ => none := by
    subst hs hu
    exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  clear hs hu
  obtain ⟨bt, q₁, q₂, q₀, b₀⟩ := first
  have whole {k n s u} (h : Waiting c key n hid s u) (new) (room) (free) : Meet true (lawWith (onMail X hash N H T key) (mailBatch X c write lead back k n g) (s, u))
      fun x => ∃ w, Shut X c write lead back key k n g hid w s x.1 x.2.1 x.2.2 :=
    joins J plain most (lay _ _) rd bk h new room free fun w t s' u' md =>
      (closes J plain ok most (lay _ _) rd bk (off _ _) h md id).mono fun x _ ⟨r, e, z⟩ => ⟨w, (show x.1 = r from e) ▸ z⟩
  refine (whole (k := .kits) bt (by simp [q₁]) (by simp [q₂]) fun _ _ y h => nomatch ((carries_of most).1 h).1).seq fun ⟨o₀, s₁, u₁⟩ ⟨w₀, a₀'⟩ => ?_
  dsimp only at a₀' ⊢
  obtain ⟨salt₀, os₀⟩ := a₀'.kept.2.2
  refine (whole (k := .nonces) a₀'.before (by rw [os₀]; simp [order, q₁]) (by rw [a₀'.took.2.1]; simp [q₂])
    fun _ _ y h => nomatch ((carries_of most).1 h).1).seq fun ⟨o₁, s₂, u₂⟩ ⟨w₁, a₁⟩ => ?_
  dsimp only at a₁ ⊢
  by_cases ne : o₀.1 = o₁.1
  · exact .seq (Φ := fun _ => True) (.of_all fun _ _ => trivial) fun _ _ => .seq (Φ := fun _ => True) (.of_all fun _ _ => trivial)
      fun b _ => .ret ⟨_, _, b.1, rfl, fun z => (z ne).elim⟩
  obtain ⟨salt₁, os₁⟩ := a₁.kept.2.2
  have b₁ : s₂.batch o₁.1 = some 1 := by rw [a₁.kept.2.1, update_self, a₀'.kept.2.1, update_of_ne (Ne.symm ne), b₀]; rfl
  refine joins (k := .attempts) J plain most (lay _ _) rd bk a₁.before (by rw [os₁, os₀]; simp [order, q₁])
    (by rw [a₁.took.2.1, a₀'.took.2.1]; simpa [q₂] using hN) (fun j hj y h => ?_) fun w₂ t s' u' md => .ret ⟨_, _, t, rfl, fun _ => ?_⟩
  · obtain rfl := ((carries_of most).1 h).2
    rw [b₁, Option.getD_some]
    refine ⟨⟨(congrArg (·.held (.nonce (1, 0))) (a₁.took.2.2.2 j hj)).trans ?_, _, by rw [a₁.took.1, a₀'.took.1, q₀]; rfl, rfl, nofun⟩, Nat.one_lt_two⟩
    simp [loc, Book.pass, new_nonce, show (reqOf F c .nonces _).program = .nonces from rfl]
  have hW : ∀ j ∈ p.signers c, privOf (u'.runs j 3) = w₂ j := fun j hj => by
    obtain ⟨salt, _, _, _, _, ru, hu, hd, -⟩ := md
    rw [hu]; exact congrArg privOf (hd j (roles.1 hj)).2.2.1
  refine (closes (N := N) (H := H) (T := T) J plain ok most (lay _ _) rd bk (off _ _) a₁.before md Prod.snd).mono fun x _ ⟨o₂, e, a₂⟩ => ?_
  obtain ⟨c₀, z₀, -, tr₀, r₀⟩ := a₀'.run
  obtain ⟨c₁, z₁, -, tr₁, r₁⟩ := a₁.run
  obtain ⟨c₂, z₂, fo, tr₂, r₂⟩ := a₂.run
  have has : (order (F := F) c .attempts o₁.1 fun _ => o₁.1).Has .attempts a₀ := ⟨rfl, by simp [order, ha]⟩
  refine ⟨booked_of most q₀ a₀'.took a₁.took (by have := a₂.took; rwa [b₁] at this) a₂.before.keyed a₂.before.still,
    (fun | .kits | .nonces => g | .attempts => o₁.1), (fun | .kits | .nonces => fun _ => g | .attempts => fun _ => o₁.1),
    (fun | .kits => c₀ | .nonces => c₁ | .attempts => c₂), (fun | .kits => w₀ | .nonces => w₁ | .attempts => w₂),
    (fun | .kits => o₀.2 | .nonces => o₁.2 | .attempts => o₂.2), (fun | .kits => z₀ | .nonces => z₁ | .attempts => z₂),
    (fun | .kits => tr₀ | .nonces => tr₁ | .attempts => tr₂), congrFun e _,
    termed plain ha (ok.good (.inl (order c .attempts o₁.1 fun _ => o₁.1)) _ (if_pos most)).1 fo hW, fun j hj k => ?_⟩
  cases k with
  | kits =>
    obtain ⟨r, e₁, -, e₂⟩ := r₀ j hj
    exact ⟨r, (a₂.kept.1 j 0 (by decide)).trans ((a₁.kept.1 j 0 (by decide)).trans e₁), nofun, e₂⟩
  | nonces =>
    obtain ⟨r, e₁, -, e₂⟩ := r₁ j hj
    exact ⟨r, (a₂.kept.1 j 1 (by decide)).trans e₁, nofun, e₂⟩
  | attempts =>
    obtain ⟨r, e₁, sh, e₂⟩ := r₂ j hj
    refine ⟨r, e₁, fun _ => ⟨?_, fun l hl => ?_⟩, e₂⟩
    · have ro : (truePlan X c write lead back key .attempts o₁.1 w₂).prog.role _ = _ := role_terms has
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .terms a₀) has (by simp [cls]) _
    · have ro : (truePlan X c write lead back key .attempts o₁.1 w₂).prog.role _ = _ := role_void ⟨has, hl⟩
      simp only [sh, Program.showing, ro]
      exact pub_uses (x := .void a₀ l) ⟨has, hl⟩ (by simp [cls]) _

end MoulinCores.Run.Honest
