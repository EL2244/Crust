import MoulinCores.Witness.Engine.Honest.Passes
import MoulinCores.Witness.Engine.Runs.CarriedDrive

/-! # A batch of one attempt, on new blocks or on carried ones -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)

/-- The request for one attempt. It names the first nonce of the batch with the digest `g₁`. Its blocks are new, or those of the batch with the
digest and the name `cd`. -/
def orderOn (g₁ : F.Dg) (cd : Option (F.Dg × F.Dg)) (salt : p.Party → F.Dg) : F.Order :=
  { program := .attempts, crew := c, size := 1, turn := 0, nonce a := (g₁, a), carried a _ := cd.map fun y => (y.1, y.2, a), salt
    pool := some g₁ }
/-- Batch number `n`, which ends with the digest `g`. It returns the public values and the name. -/
def batchOn (n : ℕ) (g g₁ : F.Dg) (cd : Option (F.Dg × F.Dg)) : F.RunPlayer ∅ C' (F.Values × F.Dg) := do
  let M := (F.preparers c).toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> ask (.inr (.draw j))) fun _ => g
  let o := orderOn c g₁ cd salt
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) g
  let e ← (drive (o.program' (X.layout o)) (rule F C') rid (n + 1) g).via fun z => ask (.inr (.engine z))
  (p.signers c).toList.forM fun j => do let _ ← ask (.inr (.collect j (n + 1)))
  pure (e, rid)

variable {X c} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z}
  {key : Key} {all : Bool} {s : F.Home ∅ C'} {f : (F.setting ∅ C').Func} {n : ℕ} {g g₁ : F.Dg} {cd : Option (F.Dg × F.Dg)}
variable (F c) in
/-- The request in the book, where `m` is the batch of the nonce and `b` that of the blocks. -/
def reqOn (m : ℕ) (b : Option ℕ) : MoulinCores.Request p :=
  ⟨.attempts, c, 1, fun a => if a < F.most then (m, a) else 0, fun a _ => if a < F.most then b.map (·, a) else none⟩
variable (c g₁ cd) in
def reqFor (bt : F.Dg → Option ℕ) (n : ℕ) : MoulinCores.Request p := reqOn F c ((bt g₁).getD n) (cd.map fun y => (bt y.1).getD n)
theorem request_orderOn (s : F.Front) (salt) : s.request (orderOn c g₁ cd salt) = reqFor c g₁ cd s.batch (s.number (orderOn c g₁ cd salt)) := by
  simp only [Front.request, orderOn, reqFor, reqOn, Option.map_map, dite_eq_ite]; rfl
variable (c key n) in
/-- The state before batch `n`. -/
structure Before (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) : Prop where
  keyed : s.desk.book.key = some key.pub ∧ s.named = default
  sizes : s.orders.length = n ∧ s.desk.book.requests.length = n
  counts : ∀ j ∈ F.preparers c, s.salts j = n ∧ f.count j = n
  idle : ∀ j m, n ≤ m → s.desk.book.status j m = .idle
  known : f.known = some (fun _ _ _ => (default, 0)) ∧ Stored key f.store
theorem Between.before (h : Between c key n s f) : Before c key n s f := ⟨h.keyed, h.sizes, h.counts, h.idle, h.known.1, h.known.2.1⟩
/-- The records after the message, and the signed messages. -/
def Same (B B' : Book p) : Prop := B'.key = B.key ∧ B'.tops = B.tops ∧ B'.opens = B.opens ∧ B'.releases = B.releases ∧ B'.signed = B.signed

theorem meet_salts (h : Before c key n s f) : Meet all (lawWith (step X N H T hash key)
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

variable (X) in
/-- Party `j` holds each carried wire at its address, and no wire is named twice. -/
def Holding (o : F.Order) (f : (F.setting ∅ C').Func) (j : p.Party) : Prop := let y := o.request (X.layout o)
  (∀ k x a, y.prog.reads k x = some a →
    (if f.holds j (y.source k x).1 then ((f.made (y.source k x).1).bind (· k (y.source k x).2)).bind (·.1) else none) = some a) ∧
  ∀ k x x', (y.prog.reads k x).isSome → (y.prog.reads k x').isSome → y.source k x = y.source k x' → x = x'
theorem host_join (bare : F.tagged = false) {o : F.Order} {j w} (ho : o.size ≤ F.most) (pr : o.program = .attempts) (rd : Holding X o f j)
    (hj : j ∈ F.preparers o.crew) (hs : f.salt j = some (o.salt j))
    {B} (hB : (f.records (hash (.name (.inl o)))).getD (fresh X f o) = B) (hx : B.x = .inl o) (hp : B.priv j = none) :
    host X.profile X.matching hash (.inl (.start j (.inl o) w)) f =
      .pure (some (hash (.name (.inl o)), f.count j), joined f (hash (.name (.inl o))) B j w) := by
  have fits : (o.request (X.layout o)).Fits j (f.salt j) w
      (fun g k o => if f.holds j g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood j) := by
    refine ⟨hj, hs, trivial, fun k l h => ?_, rd.1, rd.2⟩
    cases k with
    | short n => exact nomatch pr.symm.trans h.1
    | low | high => exact absurd h.1 (by simp [bare])
    | _ => exact l.elim
  simp only [host, user, Rules.profile, if_pos ho, if_pos fits]
  subst hB
  exact congrArg PMF.pure (if_pos ⟨hx, hp⟩)

variable (key) in
/-- The state after the parties in `l` have joined. -/
structure Joins (o : F.Order) (n : ℕ) (r : MoulinCores.Request p) (rid : F.Dg) (B₀ : (F.setting ∅ C').Record) (y₀ : p.Party → Pair)
    (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) (l : List p.Party) (s' : F.Home ∅ C') (f' : (F.setting ∅ C').Func)
    (w : p.Party → F.Index → Vec 6 Fq) : Prop where
  func : ∃ d e a, f' = { f with salt := d, records := e, stand := a } ∧ (∀ j ∉ l, d j = f.salt j) ∧ (∀ x, x ≠ rid → e x = f.records x) ∧
    (e rid).getD B₀ = { B₀ with priv := fun j => if j ∈ l then some (w j) else none } ∧ (l ≠ [] → e rid ≠ none) ∧
    ∀ j ∈ l, a j (n + 1) = .joined rid
  home : ∃ B os ru no, s' = { s with toFront := { s.book B with orders := os, runs := ru }, noise := no } ∧ Same s.desk.book B ∧
    (if ∃ j ∈ l, j ∈ p.signers o.crew then os = s.orders ++ [o] ∧ B.requests = s.desk.book.requests ++ [r] ∧ B.tries = s.desk.book.tries + 1
      else os = s.orders ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
    (∀ j, loc B j = if j ∈ l ∧ j ∈ p.signers o.crew then loc ((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined) j
      else loc s.desk.book j) ∧
    ∀ j ∈ l, j ∈ p.signers o.crew → ru j (n + 1) = some n ∧ ∀ a : F.Index, a.val = 0 →
      w j a = image key.1.2 (y₀ j) ∧ no (n, 0) j = modq (y₀ j).1

theorem meet_joins (bare : F.tagged = false) (ok : p.Ok) (most : 0 < F.most) {salt} (y₀ : p.Party → Pair) (keyed : s.desk.book.key = some key.pub)
    (sizes : s.orders.length = n ∧ s.desk.book.requests.length = n) (out : orderOn c g₁ cd salt ∉ s.orders)
    (idle : ∀ j, s.desk.book.status j n = .idle) (room : s.desk.book.tries + 1 ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqFor c g₁ cd s.batch n).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (ready : ∀ j ∈ F.preparers c, s.salts j = n + 1 ∧ f.count j = n + 1 ∧ f.salt j = some (salt j) ∧ Holding X (orderOn c g₁ cd salt) f j)
    (fr : f.records (hash (.name (.inl (orderOn c g₁ cd salt)))) = none) : let o := orderOn c g₁ cd salt; let rid := hash (.name (.inl o))
    Meet false (lawWith (step X N H T hash key)
      ((F.preparers c).toList.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inr (.start j (.inl o)))) g) (s, f))
      fun x => ((F.preparers c).toList ≠ [] → x.1 = rid) ∧ ∃ w, Joins key o n (reqFor c g₁ cd s.batch n) rid (fresh X f o)
        y₀ s f (F.preparers c).toList x.2.1 x.2.2 w := by
  intro o rid
  set r := reqFor c g₁ cd s.batch n with hr
  refine (Meet.foldlM (Inv := fun l t x => (l ≠ [] → t = rid) ∧ ∃ w, Joins key o n r rid (fresh X f o) y₀ s f l x.1 x.2 w)
    (F.preparers c).toList [] (fun l j rest t x e ⟨_, w, ⟨d, re, st, hf, hd, ho, hB, _, hst⟩, B, os, ru, no, hs, same, lst, lo, run⟩ => ?_)
    ⟨fun e => (e rfl).elim, 0, ⟨f.salt, f.records, f.stand, rfl, fun _ _ => rfl, fun _ _ => rfl, by rw [fr]; rfl, fun e => (e rfl).elim, by simp⟩,
      s.desk.book, s.orders, s.runs, s.noise, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono fun _ _ h => by simpa using h
  obtain ⟨hj, hl, -⟩ := split_toList e
  obtain ⟨x, x'⟩ := x
  dsimp only at hf hs
  obtain ⟨r₁, r₂, r₃, r₄⟩ := ready j hj
  have hst' (w') := host_join (X := X) (hash := hash) (f := x') (o := o) (j := j) (w := w') bare most rfl (by rw [hf]; exact r₄) hj
    (by rw [hf]; exact (hd j hl).trans r₃)
    (B := { fresh X f o with priv := fun j => if j ∈ l then some (w j) else none }) (by rw [hf]; exact hB) rfl (if_neg hl)
  have fn (w') : ∃ d e a, joined x' rid { fresh X f o with priv := fun j => if j ∈ l then some (w j) else none } j w' =
      { f with salt := d, records := e, stand := a } ∧ (∀ i ∉ l ++ [j], d i = f.salt i) ∧ (∀ y, y ≠ rid → e y = f.records y) ∧
      (e rid).getD (fresh X f o) = { fresh X f o with priv := fun i => if i ∈ l ++ [j] then some (update w j w' i) else none } ∧
      (l ++ [j] ≠ [] → e rid ≠ none) ∧ ∀ i ∈ l ++ [j], a i (n + 1) = .joined rid := by
    subst hf
    refine ⟨_, _, _, rfl, fun i hi => ?_, fun y hy => ?_, ?_, fun _ => by simp, fun i hi => ?_⟩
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
    all_goals rw [lst.1]; simp [List.idxOf_append, show o ∉ s.orders from out, sizes.1, List.idxOf_eq_length_iff.2 (show o ∉ s.orders from out)]
  have req : x.request o = r := by rw [request_orderOn, num, hs]; rfl
  let B₁ : Book p := { B with requests := s.desk.book.requests ++ [r], tries := s.desk.book.tries + 1 }
  have listed : x.list o = { x.book B₁ with orders := s.orders ++ [o] } := by
    unfold Front.list
    rw [req]
    subst hs
    by_cases z : ∃ j ∈ l, j ∈ p.signers o.crew
    · obtain ⟨rfl, e₂, e₃⟩ := (if_pos z).symm ▸ lst
      have : B₁ = B := by simp only [B₁, ← e₂]; erw [← e₃]
      rw [if_pos (by simp), this]; rfl
    · obtain ⟨rfl, e₂, e₃⟩ := (if_neg z).symm ▸ lst
      rw [if_neg out, if_pos (show o.program = .attempts from rfl)]; simp only [B₁, Front.book, ← e₂, ← e₃]; rfl
  have lj := lo j
  rw [if_neg fun z => hl z.1] at lj
  have at₁ : B₁.requests[n]? = some r := by simp [B₁, ← sizes.2]
  have loc' : (x.list o).local' N ∅ (.act n (.join j)) = (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
    have : Book.step ∅ N (.act n (.join j)) B₁ = pure (some (), (B₁.mark j r.Carries (.locked n)).setStatus j n .joined) := by
      rw [step_act (B := B₁) (same.1.trans keyed) at₁, Book.act]
      refine if_pos ⟨mem_sdiff.2 ⟨sg, notMem_empty _⟩, (congrArg (·.status n) lj).trans (idle j), fun i i' y a b => ?_, fun y hy => ?_⟩
      · have := a.1; have := b.1; simp only [hr, reqFor, reqOn] at *; omega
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
      refine ⟨by rw [hs]; simp [Front.book, r₁], fun a ha => ?_⟩
      have has (a : F.Index) (ha : a.val = 0) : o.Has .attempts a := ⟨rfl, by simp [o, orderOn, ha]⟩
      rw [update_self, hy rfl, num]
      simp [has a ha, has ⟨0, most⟩ rfl, most]
    · obtain ⟨u₁, u₂⟩ := run i (by simpa [z] using hi) hi'
      refine ⟨by rw [hs]; simpa [z] using u₁, fun a ha => ?_⟩
      rw [update_of_ne z, num, hs]
      simpa [most, z] using u₂ a ha

/-- The signers take their results. -/
theorem meet_takes {r : MoulinCores.Request p} {out : p.Party → (F.setting ∅ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (fr : s.batch g = none) (one : r.size = 1) (pr : r.program = .attempts) (h : ∀ j ∈ p.signers c, s.runs j (n + 1) = some n ∧
      s.desk.book.status j n = .joined ∧ f.stand j (n + 1) = .passed (out j) ∧ (out j).digest = g) (ne : (p.signers c).Nonempty) :
    Meet all (lawWith (step X N H T hash key) ((p.signers c).toList.forM fun j => do let _ ← ask (.inr (.collect j (n + 1)))) (s, f)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some n) }, results := rs }, f) ∧
        (Same s.desk.book B ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (n, 0) ∈ B.rounded ∧
        (∀ j, loc B j = if j ∈ p.signers c then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ p.signers c ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, f) ∧
      (Same s.desk.book B ∧ B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some n) ∧ (n, 0) ∈ B.rounded) ∧
      (∀ j, loc B j = if j ∈ l then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
      ∀ j m, rs j m = if j ∈ l ∧ m = n then some (out j) else s.results j m) (p.signers c).toList []
    (fun l j rest x e ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?a)
    ⟨s.desk.book, s.batch, s.results, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, by simp, by simp, by simp⟩).mono
    fun x _ ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?b
  case a =>
    obtain ⟨hj, hl, -⟩ := split_toList e
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
    have lj := lo j
    rw [if_neg hl] at lj
    subst hx
    rw [lawWith_seq, ask, lawWith_call, step_collect (n := n) (r := r) (out := out j) (by exact h₁)
      (by exact (congrArg (·[n]?) same.2.1).trans at') (by exact (congrArg (·.status n) lj).trans h₂) h₃, PMF.pure_bind]
    refine .ret ⟨{ B.pass n r j with rounded := (B.pass n r j).rounded ∪ {a | a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size} },
      update bt (out j).digest (some ((bt (out j).digest).getD n)), update rs j (update (rs j) n (some (out j))), rfl, same, ?_, fun i => ?_,
      fun i m => ?_⟩
    · rw [if_neg (by simp), h₄]
      refine ⟨?_, .inr ⟨rfl, pr, by simp [one]⟩⟩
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

variable (X key) in
/-- The values of a batch: the hidden stream `a`, known streams zero, the carried values from the outputs in `f`, and the key. -/
def handOn' (f : (F.setting ∅ C').Func) (o : F.Order) (a : F.Sources × F.Values) : (F.setting ∅ C').Hand :=
  let B := fresh X f o
  ⟨(handOf (C' := C') key a).t, fun k x => ((o.program' (X.layout o)).reads k x).map fun _ => B.car k x, B.car, lasOf F C' key⟩
variable (X c hash key n g g₁ cd) in
/-- The state after batch `n`. The signers have drawn the noises `y₀`, and all terms are zero. -/
structure Done (y₀ : p.Party → Pair) (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) (out : F.Values × F.Dg) (s' : F.Home ∅ C')
    (f' : (F.setting ∅ C').Func) : Prop where
  before : Before c key (n + 1) s' f'
  run : ∃ salt w e, let o := orderOn c g₁ cd salt; let P := o.program' (X.layout o); let rid := hash (.name (.inl o))
    let h := handOn' X key f o (f.hid rid)
    out.2 = rid ∧ P.pub out.1 = P.pub e ∧ P.TrueRun h w e ∧ Summed P (rule F C') h w (fun _ => ()) True e ∧ s'.orders = s.orders ++ [o] ∧
    (∀ j ∈ p.signers c, s'.results j n = some (resultOf P rid h e g j)) ∧ (∀ x, x ≠ rid → f'.records x = f.records x) ∧
    (f'.made g = some (outputsOf P rid h e) ∧ ∀ j ∈ F.preparers c, f'.holds j g) ∧
    ∀ j ∈ p.signers c, ∀ a : F.Index, a.val = 0 → w j a = image key.1.2 (y₀ j) ∧ s'.noise (n, 0) j = modq (y₀ j).1
  book : let r := reqFor c g₁ cd s.batch n
    s'.desk.book.requests = s.desk.book.requests ++ [r] ∧ s'.desk.book.tries = s.desk.book.tries + 1 ∧ (n, 0) ∈ s'.desk.book.rounded ∧
    (∀ j ∈ p.signers c, loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j) ∧
    Same s.desk.book s'.desk.book ∧ s'.desk.marks = s.desk.marks ∧ s'.desk.tested = s.desk.tested
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ s'.batch = update s.batch g (some n) ∧ f'.hid = f.hid ∧ ∀ g', g' ≠ g → f'.made g' = f.made g'

theorem meet_batchOn {m : ℕ} (J : Joined X m) (bare : F.tagged = false) (good : X.profile.Ok X.matching) (most : 0 < F.most) (y₀ : p.Party → Pair)
    (h : Before c key n s f) (new : ∀ salt, orderOn c g₁ cd salt ∉ s.orders) (room : s.desk.book.tries + 1 ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqFor c g₁ cd s.batch n).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (held : ∀ salt, ∀ j ∈ F.preparers c, Holding X (orderOn c g₁ cd salt) f j)
    (fr : ∀ salt, f.records (hash (.name (.inl (orderOn c g₁ cd salt)))) = none) (dg : f.made g = none ∧ s.batch g = none)
    (bits : ∀ salt x, (fresh X f (orderOn c g₁ cd salt)).car .bit x ∈ (F.kind .bit).W)
    (zero : ∀ salt (w : p.Party → F.Index → Vec 6 Fq) (a : F.Index), a.val = 0 →
      (∀ j ∈ p.signers c, w j a = image key.1.2 (y₀ j)) → let o := orderOn c g₁ cd salt; let P := o.program' (X.layout o)
      let h := handOn' X key f o (f.hid (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a) + P.summed h e' (.terms a) = 0) :
    Meet false (lawWith (step X N H T hash key) (batchOn X c n g g₁ cd) (s, f)) fun x => Done X c hash key n g g₁ cd y₀ s f x.1 x.2.1 x.2.2 := by
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  refine (meet_salts h).seq fun ⟨salt, x⟩ ⟨a, b, d, e, hx, hd⟩ => ?_
  dsimp only at hx hd ⊢
  subst hx
  refine (meet_joins (s := { s with salts := a }) (f := { f with count := b, salt := d, stood := e }) bare J.profile most y₀ h.keyed.1 h.sizes (new salt)
    (fun j => h.idle j n le_rfl) room free (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1, (hd j hj).2.2.1, held salt j hj⟩) (fr salt)).seq
    fun ⟨rid', s₂, f₂⟩ ⟨hr, w, ⟨d₂, re, st, hf, _, ho, hB, some', hst⟩, B, os, ru, no, hs, same, lst, lo, run⟩ => ?_
  dsimp only at hr hf hs ⊢
  obtain rfl := hr ne'
  set o := orderOn c g₁ cd salt with ho'
  set rid := hash (.name (.inl o)) with hrid
  set P := o.program' (X.layout o) with hP
  set r := reqFor c g₁ cd s.batch n with hr'
  let B₀ : (F.setting ∅ C').Record := { fresh X f o with priv := fun j => if j ∈ (F.preparers c).toList then some (w j) else none }
  have rec' : re rid = some B₀ := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (some' ne')
    rw [hz] at hB ⊢; exact congrArg some hB
  have gd := (good.good (.inl o) _ (if_pos most)).1
  have hand : B₀.hand (f₂.streams B₀.req.prog rid) = handOn' X key f o (f.hid rid) := by
    subst hf
    simp only [Record.hand, handOn', handOf, Func.streams, h.known.1, Option.getD_some, B₀]
    congr 1
    exact h.known.2.2
  have hV : P.Values (handOn' X key f o (f.hid rid)) := ⟨fun k' x => ⟨by
    cases k' with
    | bit => exact bits salt x
    | residue => trivial
    | _ => exact x.elim, rfl⟩, fun k' l => by
    cases k' with
    | short n => show (if n.val = 16 then _ else _) ∈ _; split_ifs; exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
  obtain ⟨j₀, hj₀⟩ := id ne
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  have dr := drives_made (X := X.profile) (M := X.matching) (hash := hash) (P := P) (rule := rule F C') (rid := rid) (g := g) (n := n + 1) (y := fun _ => ())
    (s₀ := f₂) (B₀ := B₀) (w := w) (all := false) rfl gd.shape gd.meets rfl (flat_of bare _)
    ⟨⟨by rw [hf]; exact rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩,
      fun j hj => ⟨if_pos (mem_toList.2 hj), by rw [hf]; exact hst j (mem_toList.2 hj)⟩, by rw [hf]; exact dg.1⟩ hand
    hV (fun _ _ => trivial) (fun e st _ => gap_zero J.frame st) (fun e tr su r _ _ => tests_hold J.frame hV r (fun x _ => tr x) fun x _ => su x)
    fun z x S term ws cut b hx e e' => by
      have u := uses_of_role (x := x) (by rw [hx]; nofun)
      have cl := class_role (L := X.layout o) u
      rw [hx] at cl
      cases x <;> cases b <;> simp [roleClass, cls] at cl
      rename_i a
      obtain rfl : S = p.signers c := by have := (role_terms u).symm.trans hx; cases this; rfl
      have ha : a.val = 0 := Nat.lt_one_iff.1 u.2
      exact zero salt w a ha (fun j hj => ((run j (mem_toList.2 (roles.1 hj)) hj).2 a ha).1) e e'
  refine Meet.seq (Φ := fun x => x.2.1 = s₂ ∧ Made P (rule F C') rid (n + 1) f₂ x.2.2 (handOn' X key f o (f.hid rid)) w (fun _ => ()) g (false = false) x.1)
    (by rw [law_engine]; exact .map (dr.mono fun _ _ z => ⟨rfl, z⟩)) fun ⟨out, s₃, f₃⟩ ⟨e₃, ⟨e', pb, tr, su, ps, md⟩, sm, ot⟩ => ?_
  dsimp only at e₃ pb ps sm ot md ⊢
  subst e₃ hs hf
  have lo' (j) (hj : j ∈ p.signers c) := (lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩)
  refine (meet_takes (s := { ({ s with salts := a } : F.Home ∅ C') with
      toFront := { ({ s with salts := a } : F.Home ∅ C').book B with orders := os, runs := ru }, noise := no }) (n := n) (r := r) (g := g)
      (out := resultOf P rid (handOn' X key f o (f.hid rid)) e' g) (by simp [Front.book, lst.2.1, ← h.sizes.2]) dg.2 rfl rfl
    (fun j hj => ⟨(run j (mem_toList.2 (roles.1 hj)) hj).1, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]),
      (ps j (roles.1 hj)).1, rfl⟩) ne).seq fun x ⟨B', rs, hx, same', ro, lo₂, res⟩ => .ret ?_
  rw [hx]
  obtain ⟨⟨k₁, k₂, k₃, k₄, k₅⟩, k₆, k₇⟩ := same'
  refine ⟨⟨⟨k₁.trans (same.1.trans h.keyed.1), h.keyed.2⟩, ⟨by simp [Front.book, lst.1, h.sizes.1], ?_⟩,
      fun j hj => ⟨(hd j hj).1, sm.2.2.2.1 ▸ (hd j hj).2.1⟩, fun j m hm => ?_, sm.2.1.trans h.known.1, sm.2.2.1 ▸ h.known.2⟩,
    ⟨salt, w, e', rfl, pb, tr, by simpa using su, lst.1, fun j hj => (res j n).trans (if_pos ⟨hj, rfl⟩), fun x hx => (ot.1 x hx).trans (ho x hx),
      ⟨md, fun j hj => (ps j hj).2⟩, fun j hj a ha => (run j (mem_toList.2 (roles.1 hj)) hj).2 a ha⟩,
    ⟨k₆.trans lst.2.1, k₇.trans lst.2.2, ro, fun j hj => ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n r),
      ⟨k₁.trans same.1, k₂.trans same.2.1, k₃.trans same.2.2.1, k₄.trans same.2.2.2.1, k₅.trans same.2.2.2.2⟩, rfl, rfl⟩,
    fun j m hm => (res j m).trans (if_neg fun z => hm z.2), rfl, sm.1, ot.2.2⟩
  · exact (congrArg List.length (k₆.trans lst.2.1)).trans (by simp [h.sizes.2])
  · refine (congrArg (·.status m) (lo₂ j)).trans ?_
    have ne : m ≠ n := by omega
    have := h.idle j m (by omega)
    split_ifs with hj
    · refine (congrArg (·.status m) (loc_pass_congr (lo' j hj) n r)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) ((lo j).trans (if_neg fun z => hj z.2))).trans this

end MoulinCores.Run.Honest
