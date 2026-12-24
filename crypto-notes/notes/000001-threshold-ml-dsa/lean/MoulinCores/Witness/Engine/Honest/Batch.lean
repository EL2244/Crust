import MoulinCores.Witness.Engine.Honest.Turns
import MoulinCores.Proof.Engine.Wired.Truth

/-! # One batch of the honest coordinator -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {all : Bool}
  {s : F.Home ∅ C'} {f : (F.setting ∅ C').Func} {k : Program} {n : ℕ} {g g₁ : F.Dg}

variable (F c) in
/-- The request in the book, where `m` is the batch of the nonce. -/
def reqOf (k : Program) (m : ℕ) : MoulinCores.Request p := ⟨k, c, 1, fun a => if a < F.most then (m, a) else 0, fun _ _ => none⟩
theorem request_order (s : F.Front) (salt) : s.request (order c k g₁ salt) = reqOf F c k ((s.batch g₁).getD (s.number (order c k g₁ salt))) := by
  simp only [Front.request, order, reqOf, Option.map_none, dite_eq_ite, ite_self]
/-- Nothing has happened after a message. -/
def Still (s : F.Home ∅ C') : Prop := s.desk.book.tops = (fun _ _ => none) ∧ s.desk.book.opens = (fun _ _ _ => none) ∧
  s.desk.book.releases = (fun _ _ => none) ∧ s.desk.marks = (fun _ _ => none) ∧ s.desk.tested = ∅
variable (c key n) in
/-- The state before batch `n`. -/
structure Between (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) : Prop where
  keyed : s.desk.book.key = some key.pub ∧ s.named = default
  sizes : s.orders.length = n ∧ s.desk.book.requests.length = n
  counts : ∀ j ∈ F.preparers c, s.salts j = n ∧ f.count j = n
  idle : ∀ j m, n ≤ m → s.desk.book.status j m = .idle
  still : Still s
  known : f.known = some (fun _ _ _ => (default, 0)) ∧ Filled key f.store

/-- The salts. -/
theorem meet_draws (h : Between c key n s f) : Meet all (lawWith (step X N H T hash key)
    ((F.preparers c).toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> ask (.inr (.draw j))) fun _ => g) (s, f))
    fun r => ∃ a b d e, r.2 = ({ s with salts := a }, { f with count := b, salt := d, stood := e }) ∧
      ∀ j ∈ F.preparers c, a j = n + 1 ∧ b j = n + 1 ∧ d j = some (r.1 j) ∧ e j = f.store := by
  refine (Meet.foldlM (Inv := fun l t r => ∃ a b d e, r = ({ s with salts := a }, { f with count := b, salt := d, stood := e }) ∧
      ∀ j ∈ F.preparers c, if j ∈ l then a j = n + 1 ∧ b j = n + 1 ∧ d j = some (t j) ∧ e j = f.store else a j = n ∧ b j = n)
    (F.preparers c).toList [] (fun l j rest t r e ⟨a, b, d, e', hr, i⟩ => ?_)
    ⟨s.salts, f.count, f.salt, f.stood, rfl, fun j hj => by simpa using h.counts j hj⟩).mono fun r _ ⟨a, b, d, e, hr, i⟩ =>
      ⟨a, b, d, e, hr, fun j hj => by simpa [hj] using i j hj⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hr
  refine .fmap (.call ?_)
  rw [step_draw j (by simp [h.keyed.1]) (by simp [h.known.1])]
  refine .map (.of_all fun x _ => ⟨_, _, _, _, rfl, fun l' hl' => ?_⟩)
  have := i l' hl'; have := i j hj
  by_cases z : l' = j
  · subst z; simp_all
  · simp_all [update_of_ne z]

variable (key) in
/-- The state after the parties in `l` have joined the request `o` with the private values `w`. -/
structure Joining (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (rid : F.Dg) (B₀ : (F.setting ∅ C').Record) (y₀ : Option (p.Party → Pair))
    (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) (l : List p.Party) (s' : F.Home ∅ C') (f' : (F.setting ∅ C').Func)
    (w : p.Party → F.Index → Vec 6 Fq) : Prop where
  func : ∃ d e a, f' = { f with salt := d, records := e, stand := a } ∧ (∀ j ∉ l, d j = f.salt j) ∧ (∀ x, x ≠ rid → e x = f.records x) ∧
    (e rid).getD B₀ = { B₀ with priv := fun j => if j ∈ l then some (w j) else none } ∧ (l ≠ [] → e rid ≠ none) ∧
    (∀ j ∈ l, a j (n + 1) = .joined rid) ∧ ∀ j m, m ≠ n + 1 → a j m = f.stand j m
  home : ∃ B os ru no, s' = { s with toFront := { s.book B with orders := os, runs := ru }, noise := no } ∧
    (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases) ∧
    (if ∃ j ∈ l, j ∈ p.signers o.crew then os = s.orders ++ [o] ∧ B.requests = s.desk.book.requests ++ [r] ∧
        B.tries = s.desk.book.tries + if o.program = .attempts then 1 else 0
      else os = s.orders ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
    (∀ j, loc B j = if j ∈ l ∧ j ∈ p.signers o.crew then loc ((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined) j
      else loc s.desk.book j) ∧
    ∀ j ∈ l, j ∈ p.signers o.crew → ru j (n + 1) = some n ∧ ∀ y, y₀ = some y → o.program = .attempts → ∀ a : F.Index, a.val = 0 →
      w j a = image key.1.2 (y j) ∧ no (n, 0) j = modq (y j).1

theorem full_noise (ok : p.Ok) (a u y) : y ∈ (p.noise a u).support := by
  have pos : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := by
    have hs : (0 : ℝ) < p.sure := by exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have w := ok.widths
    simp only [deviation] at w
    exact ⟨(lt_of_lt_of_le (Real.sqrt_pos.2 (by unfold smoothing; positivity)) w.1).ne', (lt_of_lt_of_le (by positivity) w.2).ne'⟩
  rw [PMF.mem_support_iff, Profile.noise, Gauss.indep₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.1 _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.2 _ _).ne')
theorem mem_each {α : Type} {m : ℕ} {l : Fin m → PMF α} {x : Fin m → α} (h : ∀ i, x i ∈ (l i).support) : x ∈ (each m l).support := by
  induction m with
  | zero => exact (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | succ m ih =>
    rw [each_succ]
    exact (PMF.mem_support_bind_iff ..).2 ⟨x 0, h 0, (PMF.mem_support_bind_iff ..).2 ⟨Fin.tail x, ih fun i => h i.succ,
      (PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail x).symm⟩⟩
theorem reads_none (salt L k' x) : ((order (F := F) c k g₁ salt).program' (C := ∅) (C' := C') L).reads k' x = none := by
  cases k' <;> first | exact x.elim | exact ite_self _

/-- The joins. -/
theorem meet_starts (ok : p.Ok) (most : 0 < F.most) {salt} (y₀ : p.Party → Pair) (keyed : s.desk.book.key = some key.pub)
    (sizes : s.orders.length = n ∧ s.desk.book.requests.length = n) (new : ∀ o ∈ s.orders, o.program ≠ k)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ F.preparers c, s.salts j = n + 1 ∧ f.count j = n + 1 ∧ f.salt j = some (salt j) ∧ Filled key (f.stood j))
    (fr : f.records (hash (.name (.inl (order c k g₁ salt)))) = none) : let o := order c k g₁ salt; let rid := hash (.name (.inl o))
    Meet all (lawWith (step X N H T hash key)
      ((F.preparers c).toList.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) g) (s, f))
      fun x => ((F.preparers c).toList ≠ [] → x.1 = rid) ∧ ∃ w, Joining key o n (reqOf F c k ((s.batch g₁).getD n)) rid (fresh X f o)
        (if all then none else some y₀) s f (F.preparers c).toList x.2.1 x.2.2 w := by
  intro o rid
  set r := reqOf F c k ((s.batch g₁).getD n) with hr
  have out : o ∉ s.orders := fun e => new o e rfl
  refine (Meet.foldlM (Inv := fun l t x => (l ≠ [] → t = rid) ∧ ∃ w, Joining key o n r rid (fresh X f o) (if all then none else some y₀) s f l x.1 x.2 w)
    (F.preparers c).toList [] (fun l j rest t x e ⟨_, w, ⟨d, re, st, hf, hd, ho, hB, _, hst, hsm⟩, B, os, ru, no, hs, same, lst, lo, run⟩ => ?_)
    ⟨fun e => (e rfl).elim, 0, ⟨f.salt, f.records, f.stand, rfl, fun _ _ => rfl, fun _ _ => rfl, by rw [fr]; rfl, fun e => (e rfl).elim, by simp, fun _ _ _ => rfl⟩,
      s.desk.book, s.orders, s.runs, s.noise, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono fun _ _ h => by simpa using h
  obtain ⟨hj, hl, -⟩ := split_toList e
  obtain ⟨x, x'⟩ := x
  dsimp only at hf hs
  obtain ⟨r₁, r₂, r₃, r₄⟩ := ready j hj
  have hst' (w') := host_start (X := X) (hash := hash) (f := x') (o := o) (j := j) (w := w') most (reads_none _ _) hj
    (by rw [hf]; exact (hd j hl).trans r₃) (by rw [hf]; exact r₄.1.1) (by rw [hf]; exact r₄.2)
    (B := { fresh X f o with priv := fun j => if j ∈ l then some (w j) else none }) (by rw [hf]; exact hB) rfl (if_neg hl)
  have fn (w') : ∃ d e a, joined x' rid { fresh X f o with priv := fun j => if j ∈ l then some (w j) else none } j w' =
      { f with salt := d, records := e, stand := a } ∧ (∀ i ∉ l ++ [j], d i = f.salt i) ∧ (∀ y, y ≠ rid → e y = f.records y) ∧
      (e rid).getD (fresh X f o) = { fresh X f o with priv := fun i => if i ∈ l ++ [j] then some (update w j w' i) else none } ∧
      (l ++ [j] ≠ [] → e rid ≠ none) ∧ (∀ i ∈ l ++ [j], a i (n + 1) = .joined rid) ∧ ∀ i m, m ≠ n + 1 → a i m = f.stand i m := by
    subst hf
    refine ⟨_, _, _, rfl, fun i hi => ?_, fun y hy => ?_, ?_, fun _ => by simp, fun i hi => ?_, fun i m hm => ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or] at hi
      exact (update_of_ne hi.2 ..).trans (hd i hi.1)
    · exact (update_of_ne hy ..).trans (ho y hy)
    · erw [update_self, Option.getD_some]
      congr 1; funext i
      by_cases z : i = j
      · subst z; simp
      · simp [z]
    · by_cases z : i = j
      · subst z; simp [Setting.put, r₂]
      · simpa [Setting.put, z] using hst i (by simpa [z] using hi)
    · rw [← hsm i m hm]
      by_cases z : i = j
      · subst z; simp [Setting.put, r₂, hm]
      · simp [Setting.put, z]
  refine .fmap (.call ?_)
  by_cases sg : j ∈ p.signers c
  swap
  · rw [step_start_helper sg (hst' 0)]
    refine .pure ⟨fun _ => rfl, update w j 0, fn 0, B, os, ru, no, hs, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩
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
  rw [step_start_signer (o := o) sg jn hst']
  refine .map ((Meet.pick (Φ := fun _ => True) (Ψ := fun y => y = fun a => if o.Has .attempts a then y₀ j else 0) (fun _ _ => trivial) fun _ =>
    ⟨_, mem_each fun a => ?_, rfl⟩).mono fun y _ ⟨_, hy⟩ => ⟨fun _ => rfl, update w j _, fn _, (B₁.mark j r.Carries (.locked n)).setStatus j n .joined,
      s.orders ++ [o], update x.runs j (update (x.runs j) (x.salts j) (some n)),
      fun a => if h : a.1 = x.number o ∧ a.2 < F.most then update (x.noise a) j (modq (y ⟨a.2, h.2⟩).1) else x.noise a,
      by subst hs; rfl, same, ?_, fun i => ?_, fun i hi hi' => ?_⟩)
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
      refine ⟨by rw [hs]; simp [Front.book, r₁], fun y' e' pr a ha => ?_⟩
      cases all
      · obtain rfl := Option.some.inj e'
        have has (a : F.Index) (ha : a.val = 0) : o.Has .attempts a := ⟨pr, by simp [o, order, ha]⟩
        rw [update_self, hy rfl, num]
        simp [has a ha, has ⟨0, most⟩ rfl, most]
      · cases e'
    · obtain ⟨u₁, u₂⟩ := run i (by simpa [z] using hi) hi'
      refine ⟨by rw [hs]; simpa [z] using u₁, fun y' e' pr a ha => ?_⟩
      rw [update_of_ne z, num, hs]
      simpa [most, z] using u₂ y' e' pr a ha

end MoulinCores.Run.Honest
