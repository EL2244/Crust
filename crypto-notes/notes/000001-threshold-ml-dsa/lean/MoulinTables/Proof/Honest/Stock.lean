import MoulinTables.Proof.Honest.Guided

/-! # The stock: its calls of the vault, and the book after it -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Finset Function Classical
open Moulin (Digits)
variable {p : Profile} {α β : Type}

/-- A host for the hash and the vault. -/
abbrev Keeper (p : Profile) := (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)
/-- A program that calls the vault alone. -/
abbrev OnVault (p : Profile) := Prog (Ask p) Ask.Reply
variable (w : Keeper p) (C C' : Finset p.Party) (Q : ℕ)
/-- From a book that meets `Pre`, the part `m` makes the calls of `c` and ends in a book that meets `Post`. -/
def Tri (Pre : Book p → Prop) (m : Adversary p α) (c : OnVault p α) (Post : α → Book p → Prop) : Prop := ∀ B V, Pre B →
  (lawWith (under w (parties C C' Q)) m (B, V)).map (fun r => (r.1, r.2.2)) = lawWith (fun x => w (.inr x)) c V ∧
  ∀ r ∈ (lawWith (under w (parties C C' Q)) m (B, V)).support, Post r.1 r.2.1
variable {w C C' Q} {Pre : Book p → Prop}
theorem Tri.pure {a : α} {Post} (h : ∀ B, Pre B → Post a B) : Tri w C C' Q Pre (pure a) (pure a) Post := fun B V hB =>
  ⟨PMF.pure_map _ _, fun r hr => by rw [mem_lawWith_pure.1 hr]; exact h B hB⟩
theorem Tri.bind {m : Adversary p β} {c} {f : β → Adversary p α} {c' : β → OnVault p α} {Mid Post} (h : Tri w C C' Q Pre m c Mid)
    (h' : ∀ b, Tri w C C' Q (Mid b) (f b) (c' b) Post) : Tri w C C' Q Pre (m >>= f) (c >>= c') Post := fun B V hB => by
  obtain ⟨a, b⟩ := h B V hB
  refine ⟨?_, fun r hr => ?_⟩
  · rw [lawWith_seq, lawWith_seq, ← a, PMF.bind_map, PMF.map_bind]
    exact bind_congr_support _ fun r hr => (h' r.1 r.2.1 r.2.2 (b r hr)).1
  · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    exact (h' y.1 y.2.1 y.2.2 (b y hy)).2 r hr
theorem Tri.weaken {m : Adversary p α} {c} {Pre' Post Post'} (h : Tri w C C' Q Pre m c Post) (i : ∀ B, Pre' B → Pre B) (o : ∀ a B, Post a B → Post' a B) :
    Tri w C C' Q Pre' m c Post' := fun B V hB => ⟨(h B V (i B hB)).1, fun r hr => o _ _ ((h B V (i B hB)).2 r hr)⟩
theorem law_ask {x : Call p} {k : Public} {B : Book p} (hk : B.key = some k) (V) :
    lawWith (under w (parties C C' Q)) (ask x) (B, V) = (lawWith w (B.act C C' Q k x) V).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [MoulinTables.ask, lawWith_call]
  have : parties C C' Q (.inr x) B = B.act C C' Q k x := by simp only [parties, Book.step, hk]
  rw [← this]; rfl
theorem Tri.quiet {x : Call p} {k : Public} {a : x.Reply} {Post} (h : ∀ B, Pre B → B.key = some k ∧ ∃ B', B.act C C' Q k x = Pure.pure (a, B') ∧ Post a B') :
    Tri w C C' Q Pre (ask x) (Pure.pure a) Post := fun B V hB => by
  obtain ⟨hk, B', e, o⟩ := h B hB
  rw [law_ask hk, e, lawWith_pure, PMF.pure_map]
  exact ⟨PMF.pure_map _ _, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact o⟩
theorem Tri.one {x : Call p} {k : Public} {y : Ask p} {f : y.Reply → x.Reply} {Post}
    (h : ∀ B, Pre B → B.key = some k ∧ ∃ B', B.act C C' Q k x = (fun r => (f r, B')) <$> vault y ∧ ∀ a, Post a B') :
    Tri w C C' Q Pre (ask x) (f <$> call y) Post := fun B V hB => by
  obtain ⟨hk, B', e, o⟩ := h B hB
  rw [law_ask hk, e, lawWith_map, lawWith_map, vault, lawWith_call, lawWith_call]
  refine ⟨by erw [PMF.map_comp, PMF.map_comp]; rfl, fun r hr => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact o (f u.1)
theorem Tri.forM {ι : Type} {f : ι → Adversary p Unit} {c : ι → OnVault p Unit} {Inv : List ι → Book p → Prop} (l done : List ι)
    (step : ∀ d j rest, done ++ l = d ++ j :: rest → Tri w C C' Q (Inv d) (f j) (c j) fun _ => Inv (d ++ [j])) :
    Tri w C C' Q (Inv done) (l.forM f) (l.forM c) fun _ => Inv (done ++ l) := by
  induction l generalizing done with
  | nil => exact .pure fun B h => by simpa using h
  | cons j l ih => exact (step done j l rfl).bind fun _ => by simpa using ih (done ++ [j]) fun d j' rest e => step d j' rest (by simpa using e)
theorem Tri.mapM {ι : Type} {f : ι → Adversary p α} {c : ι → OnVault p α} {Inv : List ι → List α → Book p → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o, done ++ l = d ++ j :: rest → Tri w C C' Q (Inv d o) (f j) (c j) fun a => Inv (d ++ [j]) (o ++ [a])) :
    Tri w C C' Q (Inv done out) (l.mapM f) (l.mapM c) fun o => Inv (done ++ l) (out ++ o) := by
  induction l generalizing done out with
  | nil => rw [List.mapM_nil, List.mapM_nil]; exact .pure fun B h => by simpa using h
  | cons j l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (step done j l out rfl).bind fun a => (ih (done ++ [j]) (out ++ [a]) fun d j' rest o e => step d j' rest o (by simpa using e)).bind
      fun o => .pure fun B h => by simpa using h
theorem forM_pure {ι : Type} (l : List ι) : l.forM (fun _ => (pure () : OnVault p Unit)) = pure () := by
  induction l with
  | nil => rfl
  | cons j l ih => exact ih

variable (C) in
/-- All honest preparers hold the marks `m` and the values `t`. -/
structure Level (k : Public) (m : Item → Option Mark) (t : Name → Digits) (made : Set Item) (done : Set Name) (tries : ℕ) (B : Book p) : Prop where
  (key : B.key = some k) (mark : ∀ j ∈ p.preparers \ C, B.mark j = m ∧ B.took j = t)
  (made : B.made = made) (done : B.committed = done) (tries : B.tries = tries) (called : ∀ j, B.called j = ∅)
variable {k : Public} {m m' : Item → Option Mark} {t t' : Name → Digits} {made : Set Item} {done : Set Name} {n : ℕ}
/-- Each honest preparer makes one call that changes its own memory alone. -/
theorem Tri.everyone {x : p.Party → Call p} {a : ∀ j, (x j).Reply}
    (h : ∀ j (B : Book p), j ∈ p.preparers \ C → B.mark j = m → B.took j = t → B.made = made → B.committed = done →
      B.act C C' Q k (x j) = Pure.pure (a j, { B with mark := update B.mark j m', took := update B.took j t' })) :
    Tri w C C' Q (Level C k m t made done n) ((p.preparers \ C).toList.forM fun j => do let _ ← ask (x j)) (Pure.pure ())
      fun _ => Level C k m' t' made done n := by
  rw [← forM_pure (p.preparers \ C).toList]
  refine (Tri.forM (Inv := fun d B => B.key = some k ∧ (∀ j ∈ p.preparers \ C, if j ∈ d then B.mark j = m' ∧ B.took j = t' else B.mark j = m ∧ B.took j = t) ∧
      B.made = made ∧ B.committed = done ∧ B.tries = n ∧ ∀ j, B.called j = ∅) _ [] fun d j rest e => ?_).weaken
    (fun B i => ⟨i.key, by simpa using i.mark, i.made, i.done, i.tries, i.called⟩)
    fun _ B i => ⟨i.1, fun j hj => by simpa only [List.nil_append, mem_toList, hj, if_true] using i.2.1 j hj, i.2.2.1, i.2.2.2.1, i.2.2.2.2.1, i.2.2.2.2.2⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  refine Tri.bind (c := Pure.pure (a j)) (c' := fun _ => Pure.pure ()) (.quiet (k := k) fun B i => ⟨i.1, ?_⟩) fun _ => .pure fun _ => id
  have := i.2.1 j hj
  rw [if_neg hd] at this
  refine ⟨_, h j B hj this.1 this.2 i.2.2.1 i.2.2.2.1, i.1, fun l hl => ?_, i.2.2⟩
  by_cases c : l = j
  · subst c; simp
  · simpa only [List.mem_append, List.mem_singleton, c, or_false, update_of_ne c] using i.2.1 l hl
def firstMark : Item → Mark | .attempt _ => .waits | _ => .free
theorem Tri.hold {y : Item} (hy : y ∈ made) (hm : m y = none) : Tri w C C' Q (Level C k m t made done n)
    ((p.preparers \ C).toList.forM fun j => do let _ ← ask (.hold j y)) (Pure.pure ())
    fun _ => Level C k (update m y (some (firstMark y))) t made done n :=
  .everyone (a := fun _ => ()) fun j B hj a b c _ => by
    subst a b c
    simp only [Book.act]
    rw [if_pos ⟨hj, hy, hm⟩, update_eq_self]
    cases y <;> rfl
theorem Tri.take {a : Name} {x : Digits} (ha : a ∈ done) (hm : m (.attempt a) = some .waits) : Tri w C C' Q (Level C k m t made done n)
    ((p.preparers \ C).toList.forM fun j => do let _ ← ask (.take j a x)) (Pure.pure ())
    fun _ => Level C k (update m (.attempt a) (some .free)) (update t a x) made done n :=
  .everyone (a := fun _ => ()) fun j B _ a' b _ d => by
    subst a' b d
    simp only [Book.act]
    rw [if_pos ⟨hm, ha⟩]; rfl
theorem Tri.make {x : Call p} {y : Ask p} {f : y.Reply → x.Reply} {z : Item} (hz : z ∉ made)
    (h : ∀ B : Book p, z ∉ B.made → B.act C C' Q k x = (fun r => (f r, { B with made := insert z B.made })) <$> vault y) :
    Tri w C C' Q (Level C k m t made done n) (ask x) (f <$> call y) fun _ => Level C k m t (insert z made) done n :=
  .one (k := k) fun B i => ⟨i.key, _, h B (i.made ▸ hz), fun _ => ⟨i.key, i.mark, congrArg (insert z) i.made, i.done, i.tries, i.called⟩⟩
theorem Tri.commit {a : Name} {s : Split p} (ha : .attempt a ∈ made) (hd : a ∉ done) (hn : n < Q) (hs : s.Sums C a) :
    Tri w C C' Q (Level C k m t made done n) (ask (.commit a s)) (some <$> call (Ask.commit a C s)) fun _ => Level C k m t made (insert a done) (n + 1) :=
  .one (k := k) fun B i => ⟨i.key, { B with committed := insert a B.committed, tries := B.tries + 1 }, by
    simp only [Book.act]; rw [if_pos ⟨i.made ▸ ha, i.done ▸ hd, i.tries ▸ hn, hs⟩],
    fun _ => ⟨i.key, i.mark, i.made, congrArg (insert a) i.done, congrArg (· + 1) i.tries, i.called⟩⟩

variable (C) (v : Choices p)
/-- The calls of the vault that the stock makes. -/
def stockCalls : OnVault p (List Sums) := do
  [0, 1].forM fun n => call (Ask.coin n)
  (List.range (2 * v.stock)).forM fun κ => do let _ ← call (Ask.kit κ (v.pool κ))
  (List.range v.stock).mapM fun a => do
    let _ ← call (Ask.nonce a (v.cover a))
    (· + (modq (v.help a).1, modq (v.help a).2)) <$> call (Ask.commit a C (v.points a))
/-- The items that were made are free. -/
def free (made : Set Item) (y : Item) : Option Mark := if y ∈ made then some .free else none
theorem free_insert (made : Set Item) (y : Item) : update (free made) y (some .free) = free (insert y made) := funext fun z => by
  by_cases e : z = y <;> simp [free, e]
/-- The book after the stock. -/
def Stocked (k : Public) (sums : List Sums) (B : Book p) : Prop := B.key = some k ∧ (∀ j, B.called j = ∅) ∧ ∀ j ∈ p.preparers \ C,
  (∀ n < 2, B.mark j (.coin n) = some .free) ∧ (∀ κ < 2 * v.stock, B.mark j (.kit κ) = some .free) ∧
  ∀ a < v.stock, B.mark j (.attempt a) = some .free ∧ B.took j a = v.commit k.1.2 a (sums.getD a 0)
theorem split_range {n j : ℕ} {d rest : List ℕ} (e : [] ++ List.range n = d ++ j :: rest) : d = List.range j ∧ j < n := by
  have l : d.length < n := by have := congrArg List.length e; simp at this; omega
  have a : j = d.length := by
    have := congrArg (·[d.length]?) e
    simpa [List.getElem?_range l, eq_comm] using this
  refine ⟨?_, a ▸ l⟩
  have := congrArg (List.take d.length) e
  simpa [List.take_range, l.le, a, eq_comm] using this
variable {C v}
theorem stock_run (hQ : v.stock ≤ Q) (hs : ∀ a, (v.points a).Sums C a) :
    Tri w C C' Q (Level C k (free ∅) 0 ∅ ∅ 0) (stock C v k) (stockCalls C v) (Stocked C v k) := by
  let I (f : ℕ → Item) (d : List ℕ) : Set Item := {y | ∃ n ∈ d, y = f n}
  have ins (M : Set Item) (f d n) : M ∪ I f (d ++ [n]) = insert (f n) (M ∪ I f d) := by ext y; simp [I, or_and_right, exists_or, or_assoc, or_comm, or_left_comm]
  have none' {M : Set Item} {y} (h : y ∉ M) : free M y = none := if_neg h
  refine Tri.bind (Mid := fun _ => Level C k (free (∅ ∪ I .coin [0, 1])) 0 (∅ ∪ I .coin [0, 1]) ∅ 0) ((Tri.forM (Inv := fun d =>
      Level C k (free (∅ ∪ I .coin d)) 0 (∅ ∪ I .coin d) ∅ 0) (List.range 2) [] fun d n rest e => ?_).weaken (fun B i => by simpa [I] using i) fun _ _ => id)
    fun _ => ?_
  · obtain ⟨rfl, -⟩ := split_range e
    have new : Item.coin n ∉ ∅ ∪ I .coin (List.range n) := by simp [I]
    rw [ins, ← free_insert]
    exact Tri.bind (c := id <$> call (Ask.coin n)) (c' := fun _ => Pure.pure ()) (.make new fun B h => by simp only [Book.act, if_neg h])
      fun _ => .hold (Set.mem_insert _ _) (none' new)
  set M₀ := ∅ ∪ I .coin [0, 1] with hM₀
  refine Tri.bind (Mid := fun _ => Level C k (free (M₀ ∪ I .kit (List.range (2 * v.stock)))) 0 (M₀ ∪ I .kit (List.range (2 * v.stock))) ∅ 0)
    ((Tri.forM (Inv := fun d => Level C k (free (M₀ ∪ I .kit d)) 0 (M₀ ∪ I .kit d) ∅ 0) _ [] fun d n rest e => ?_).weaken
      (fun B i => by simpa [I] using i) fun _ _ => id) fun _ => ?_
  · obtain ⟨rfl, -⟩ := split_range e
    have new : Item.kit n ∉ M₀ ∪ I .kit (List.range n) := by simp [I, hM₀]
    rw [ins, ← free_insert]
    have := Tri.bind (w := w) (C := C) (C' := C') (Q := Q) (c := some <$> call (Ask.kit n (v.pool n))) (c' := fun _ => Pure.pure ())
      (m := ask (.kit n (v.pool n))) (.make (k := k) (t := 0) (done := ∅) (n := 0) new fun B h => by simp only [Book.act, if_neg h])
      fun _ => .hold (Set.mem_insert _ _) (none' new)
    simpa only [bind_map_left, firstMark] using this
  set M₁ := M₀ ∪ I .kit (List.range (2 * v.stock)) with hM₁
  refine (Tri.mapM (Inv := fun d o B => o.length = d.length ∧ ∃ t, (∀ a ∈ d, t a = v.commit k.1.2 a (o.getD a 0)) ∧
      Level C k (free (M₁ ∪ I .attempt d)) t (M₁ ∪ I .attempt d) {a | a ∈ d} d.length B) _ [] [] fun d a rest o e => ?_).weaken
    (fun B i => ⟨rfl, 0, by simp, by simpa [I] using i⟩) fun o B ⟨_, t, ht, i⟩ => ⟨i.key, i.called, fun j hj => ?_⟩
  swap
  · obtain ⟨a, b⟩ := i.mark j hj
    refine ⟨fun n hn => ?_, fun κ hκ => ?_, fun x hx => ⟨?_, b ▸ by simpa using ht x (by simpa using hx)⟩⟩ <;> rw [a] <;> refine if_pos ?_
    · rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hn)) with rfl | rfl <;> simp [hM₁, hM₀, I]
    · simp [hM₁, hM₀, I, hκ]
    · simp [I, hx]
  obtain ⟨rfl, ha⟩ := split_range e
  intro B V ⟨len, t, ht, i⟩
  have new : Item.attempt a ∉ M₁ ∪ I .attempt (List.range a) := by simp [I, hM₁, hM₀]
  set M := M₁ ∪ I .attempt (List.range a) with hM
  let u : Sums := (modq (v.help a).1, modq (v.help a).2)
  have := Tri.bind (w := w) (C := C) (C' := C') (Q := Q) (c := some <$> call (Ask.nonce a (v.cover a))) (m := ask (.nonce a (v.cover a)))
    (.make (k := k) (t := t) (done := {x | x ∈ List.range a}) (n := (List.range a).length) new fun B h => by simp only [Book.act, if_neg h])
    fun _ => (Tri.hold (Set.mem_insert _ _) (none' new)).bind fun _ =>
    (Tri.commit (Set.mem_insert _ _) (by simp) (by rw [List.length_range]; exact ha.trans_le hQ) (hs a)).bind fun s =>
      (Tri.take (x := v.commit k.1.2 a (s.getD 0 + u)) (Set.mem_insert _ _) (update_self ..)).bind fun _ => Tri.pure (a := s.getD 0 + u)
        (Post := fun x B => (o ++ [x]).length = (List.range a ++ [a]).length ∧ ∃ t, (∀ y ∈ List.range a ++ [a], t y = v.commit k.1.2 y ((o ++ [x]).getD y 0)) ∧
          Level C k (free (M₁ ∪ I .attempt (List.range a ++ [a]))) t (M₁ ∪ I .attempt (List.range a ++ [a])) {y | y ∈ List.range a ++ [a]}
            (List.range a ++ [a]).length B) fun B i => ⟨by simp [len], _, fun y hy => ?_, by
          rw [update_idem, free_insert] at i
          rw [ins]; convert i using 1
          · ext; simp [or_comm]
          · simp⟩
  · simpa only [bind_map_left, pure_bind, map_eq_pure_bind, bind_assoc, Option.getD_some] using this B V i
  · simp only [List.length_range] at len
    rcases List.mem_append.1 hy with hy | hy
    · have : y < a := by simpa using hy
      rw [update_of_ne this.ne, ht y hy]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ this : y < o.length)]
    · obtain rfl := List.mem_singleton.1 hy
      simp [List.getD_eq_getElem?_getD, ← len]

end MoulinTables.Honest
