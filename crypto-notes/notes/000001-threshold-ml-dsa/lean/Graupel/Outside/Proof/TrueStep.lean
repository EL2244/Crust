import Graupel.Outside.Proof.Cases
import Graupel.Outside.Proof.TrueBase
/-! What a light signer took is backed by vouchers in the book -/
noncomputable section
namespace Graupel.Outside.Truth
open Classical Finset Function Common Common.Threshold Common.Hop Form
variable {Λ : Form} {α β : Type} (f : (c : Call Λ.E) → c.Ans) (test : Λ.Test → Prop) (i : Party)

def answers : (c : Call Λ.E ⊕ Λ.Test) → Two Call.Ans (fun _ => Prop) c | .inl c => f c | .inr c => test c
def notes' : (Call Λ.E ⊕ Λ.Test) → Λ.W.Book → Λ.W.Book
  | .inl _, b => b | .inr c, b => b.note (.test c.1 i c.2.1 c.2.2) (test c)
/-- The law of a signer's code with the book. -/
def booked (p : Λ.Code α) (b : Λ.W.Book) : PMF (α × Λ.W.Book) :=
  lawWith (fun c b => PMF.pure (answers f test c, notes' test i c b)) p b
def Grows (b b' : Λ.W.Book) : Prop := b'.1 = b.1 ∧ b.2 ⊆ b'.2
theorem Grows.refl (b : Λ.W.Book) : Grows b b := ⟨rfl, List.Subset.refl _⟩
theorem Grows.trans {b b' b'' : Λ.W.Book} (h : Grows b b') (h' : Grows b' b'') : Grows b b'' :=
  ⟨h'.1.trans h.1, List.Subset.trans h.2 h'.2⟩
variable {f test i}
theorem mem_pure {a : α} {b : Λ.W.Book} {z} (h : z ∈ (booked f test i (pure a) b).support) : z = (a, b) := mem_lawWith_pure.1 h
theorem mem_bind {p : Λ.Code α} {k : α → Λ.Code β} {b : Λ.W.Book} {z} (h : z ∈ (booked f test i (p >>= k) b).support) :
    ∃ y ∈ (booked f test i p b).support, z ∈ (booked f test i (k y.1) y.2).support := mem_lawWith_seq.1 h
theorem mem_map {p : Λ.Code α} {k : α → β} {b : Λ.W.Book} {z} (h : z ∈ (booked f test i (k <$> p) b).support) :
    ∃ y ∈ (booked f test i p b).support, (k y.1, y.2) = z := mem_lawWith_map.1 h
theorem booked_up (p : Graupel.Code Λ.E α) (b : Λ.W.Book) : booked f test i (up p) b = (fixed f p).map (·, b) := by
  unfold booked up
  rw [lawWith_via]
  simp only [lawWith_call]
  exact lawWith_still f p b
theorem mem_up {p : Graupel.Code Λ.E α} {k : α → Λ.Code β} {b : Λ.W.Book} {z} (h : z ∈ (booked f test i (up p >>= k) b).support) :
    ∃ a ∈ (fixed f p).support, z ∈ (booked f test i (k a) b).support := by
  obtain ⟨y, hy, hz⟩ := mem_bind h
  rw [booked_up, PMF.support_map] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a, ha, hz⟩
theorem mem_hash {y : HashInput Λ.E} {k : Digest → Λ.Code β} {b : Λ.W.Book} {z}
    (h : z ∈ (booked f test i (up (Graupel.hash y) >>= k) b).support) : z ∈ (booked f test i (k (f (.hash y))) b).support := by
  obtain ⟨a, ha, hz⟩ := mem_up h
  have : a = f (.hash y) := (PMF.mem_support_pure_iff _ _).1 ha
  exact this ▸ hz
/-- The code only adds to the book, and its result meets P in each later book. -/
def Ends (f : (c : Call Λ.E) → c.Ans) (test : Λ.Test → Prop) (i : Party) (p : Λ.Code α) (P : α → Λ.W.Book → Prop) : Prop :=
  ∀ b, ∀ z ∈ (booked f test i p b).support, Grows b z.2 ∧ ∀ b', Grows z.2 b' → P z.1 b'
theorem Ends.each {n : ℕ} {p : Fin n → Λ.Code α} {P : Fin n → α → Λ.W.Book → Prop} (h : ∀ j, Ends f test i (p j) (P j)) :
    Ends f test i (each n p) fun v b => ∀ j, P j (v j) b := by
  induction n with
  | zero => intro b z hz; rw [mem_pure hz]; exact ⟨.refl _, fun _ _ j => j.elim0⟩
  | succ n ih =>
    intro b z hz
    rw [each_succ] at hz
    obtain ⟨y, hy, hz⟩ := mem_bind hz
    obtain ⟨y', hy', hz⟩ := mem_bind hz
    rw [mem_pure hz]
    have a := h 0 b y hy
    have a' := ih (fun j => h j.succ) _ y' hy'
    refine ⟨a.1.trans a'.1, fun b' g j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact a.2 b' (a'.1.trans g)
    · exact a'.2 b' g j
theorem Ends.map {p : Λ.Code α} {P : α → Λ.W.Book → Prop} {P' : β → Λ.W.Book → Prop} {k : α → β} (h : Ends f test i p P)
    (e : ∀ a b, P a b → P' (k a) b) : Ends f test i (k <$> p) P' := fun b z hz => by
  obtain ⟨y, hy, rfl⟩ := mem_map hz
  exact ⟨(h b y hy).1, fun b' g => e _ _ ((h b y hy).2 b' g)⟩
theorem Ends.pure {a : α} {P : α → Λ.W.Book → Prop} (h : ∀ b, P a b) : Ends f test i (pure a) P := fun b z hz => by
  rw [mem_pure hz]; exact ⟨.refl _, fun b' _ => h b'⟩
variable (D : Finset Member)
/-- A voucher of an honest evaluator passed on the string. -/
def Passed (i : Party) (b : Λ.W.Book) (s : Vouched Λ.V) : Prop := ∃ e ∉ D, ∃ w, (e, i, s, w) ∈ b.2
def Few (Λ : Form) : Prop := #(Λ.lists.outside ∩ D) < Λ.lists.n₁ ∨ #(Λ.lists.inside ∩ D) < Λ.lists.n₂
variable {D}
theorem honest {l : Finset Member} {n : ℕ} {ok : Member → Prop} (few : #(l ∩ D) < n) (many : n ≤ #{e ∈ l | ok e}) :
    ∃ e ∉ D, ok e := by
  by_contra h
  push Not at h
  have : ({e ∈ l | ok e} : Finset Member) ⊆ l ∩ D := fun e he =>
    mem_inter.2 ⟨(mem_filter.1 he).1, by_contra fun d => h e d (mem_filter.1 he).2⟩
  exact absurd (many.trans (card_le_card this)) (not_le.2 few)
theorem ends_vouched (few : Few D Λ) (s : Vouched Λ.V) (words : Member → Option Λ.W.Word) :
    Ends f test i (vouched s words) fun ok b => ok → Passed D i b s := by
  refine Ends.map (Ends.each (P := fun e (ok : Prop) b => ok → ∃ w, (e, i, s, w) ∈ b.2) fun e => ?_) fun ok b h pass => ?_
  · split_ifs
    · cases words e with
      | none => exact .pure fun _ => False.elim
      | some w =>
        intro b z hz
        have : z = (test (e, s, w), b.note (.test e i s w) (test (e, s, w))) := by
          have e' : booked f test i (call (Sum.inr (e, s, w))) b = PMF.pure (test (e, s, w), b.note (.test e i s w) (test (e, s, w))) :=
            lawWith_call _ _ _
          exact (PMF.mem_support_pure_iff _ _).1 (e' ▸ hz)
        subst this
        by_cases t : test (e, s, w)
        · simp only [Vouchers.Book.note, if_pos t]
          exact ⟨⟨rfl, List.subset_cons_self _ _⟩, fun b' g _ => ⟨w, g.2 (List.mem_cons_self ..)⟩⟩
        · simp only [Vouchers.Book.note, if_neg t]
          exact ⟨.refl _, fun _ _ h => absurd h t⟩
    · exact .pure fun _ => False.elim
  · obtain ⟨e, he, ok'⟩ := few.elim (honest · pass.1) (honest · pass.2)
    exact ⟨e, he, h e ok'⟩
theorem ends_blocks (few : Few D Λ) (j : Party) (t : Task) (sid : Digest) (y : Λ.Added) :
    Ends f test i (blocksPass j t sid y) fun ok b => ok → ∀ n, (givenOf t y n).Meets j t ∧
      Passed D i b (.block sid (n.castLE t.extra.2) (givenOf t y n).digests) :=
  Ends.map (Ends.each (P := fun n (ok : Prop) b => ok → (givenOf t y n).Meets j t ∧
      Passed D i b (.block sid (n.castLE t.extra.2) (givenOf t y n).digests)) fun _ =>
    Ends.map (ends_vouched few _ _) fun _ _ h ok => ⟨ok.2, h ok.1⟩) fun _ _ h ok n => h n (ok n)
theorem ends_cts (few : Few D Λ) (string : ByAttempt (Digest × Digest → Vouched Λ.V)) (y : Λ.Added) :
    Ends f test i (ctsPass string y) fun ok b => ok → ∀ a, ∀ s ∈ string a, Passed D i b (s (Λ.both (y.cts a).ct)) := by
  refine Ends.map (Ends.each (P := fun a (ok : Prop) b => ok → ∀ s ∈ string a, Passed D i b (s (Λ.both (y.cts a).ct))) fun a => ?_)
    fun _ _ h ok a => h a (ok a)
  cases string a with
  | none => exact .pure fun _ _ _ h => by simp at h
  | some s => exact fun b z hz => ⟨(ends_vouched few _ _ b z hz).1, fun b' g ok s' e => by
      obtain rfl : s = s' := by simpa using e
      exact (ends_vouched few _ _ b z hz).2 b' g ok⟩

/-! ## Graupel's steps -/
def Tids (f : (c : Call Λ.E) → c.Ans) (s : Graupel.State Λ.E) : Prop := ∀ r t string tid o,
  (∀ c, s.run r = .coinCommitted t string tid o c → tid = f (.hash (.task s.secrets.handle t))) ∧
  ∀ L, s.run r = .coinOpened t string tid o L → tid = f (.hash (.task s.secrets.handle t))
/-- The step keeps the secrets and the names of tasks, and opens no batch. -/
def Keeps (f : (c : Call Λ.E) → c.Ans) (s s' : Graupel.State Λ.E) : Prop :=
  s'.secrets = s.secrets ∧ (Tids f s → Tids f s') ∧ ∀ rid, s'.batch rid ≠ none → s.batch rid ≠ none
variable {s : Graupel.State Λ.E} {r : ℕ}
theorem Keeps.refl : Keeps f s s := ⟨rfl, id, fun _ => id⟩
theorem tids_put {x : Run Λ.E} (h : Tids f s) (hx : ∀ t string tid o,
    (∀ c, x = .coinCommitted t string tid o c → tid = f (.hash (.task s.secrets.handle t))) ∧
    ∀ L, x = .coinOpened t string tid o L → tid = f (.hash (.task s.secrets.handle t))) : Tids f (s.put r x) := fun r' t string tid o => by
  by_cases e : r' = r
  · subst e; simpa only [State.put, update_self] using hx t string tid o
  · simpa only [State.put, update_of_ne e] using h r' t string tid o
theorem Keeps.put {x : Run Λ.E} (hx : ∀ t string tid o, (∀ c, x ≠ .coinCommitted t string tid o c) ∧ ∀ L, x ≠ .coinOpened t string tid o L) :
    Keeps f s (s.put r x) :=
  ⟨rfl, fun h => tids_put h fun t st tid o => ⟨fun c e => absurd e ((hx t st tid o).1 c), fun L e => absurd e ((hx t st tid o).2 L)⟩,
    fun _ => id⟩
theorem Keeps.store {s' : Graupel.State Λ.E} (h : Keeps f s s') {rid} (x) (e : s.batch rid ≠ none) : Keeps f s (s'.store rid x) :=
  ⟨h.1, h.2.1, fun rid' e' => by
    by_cases c : rid' = rid
    · exact c ▸ e
    · exact h.2.2 _ (by simpa only [State.store, update_of_ne c] using e')⟩
theorem alive_ne {rid} (h : s.Alive rid) : s.batch rid ≠ none := by obtain ⟨_, _, _, _, e⟩ := h; simp [e]
theorem keeps_step {x : Input} (h : ∀ t string tid o L o', ¬ (s.run r = .coinOpened t string tid o L ∧ x = .coinOpeners o')) :
    ∀ z ∈ (fixed f (Graupel.step s r x)).support, Keeps f s z.2 := by
  have idle : Keeps f s (s.put r .idle) := .put fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩
  by_cases fits : Fits (s.run r) x
  swap
  · rw [at_other fits]; exact mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) Keeps.refl
  rcases e : s.run r with _ | ⟨t, string, tid, o, c⟩ | _ | ⟨rid⟩ | ⟨t, rid, view, μ, b, kept⟩ | ⟨t, rid, view, live⟩ <;>
    rw [e] at fits <;> cases x <;> try exact fits.elim
  · rw [at_start e]
    split_ifs
    · intro z hz
      rw [fixed_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨string, -, hz⟩ := hz
      have : z.2 = s.put r (.coinCommitted _ string _ _ _) := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hz)
      rw [this]
      refine ⟨rfl, fun h => tids_put h fun _ _ _ _ => ⟨fun _ e => ?_, fun _ => nofun⟩, fun _ => id⟩
      cases e; rfl
    · exact mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) Keeps.refl
  · rename_i S rid I msg
    rcases e' : s.batch rid with _ | _ | ⟨t, view, b, kept⟩ | _
    case some.ready =>
      rw [at_sign e e']
      refine mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) ?_
      split_ifs
      · refine leaves_bind (leaves_true _) fun μ _ => leaves_bind (leaves_true _) fun view' _ => leaves_bind (leaves_true _) fun _ _ => ?_
        exact (Keeps.put (x := .opened t rid view' μ b fun a => if a ∈ I then kept a else none)
          fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩).store _ (by simp [e'])
      · exact Keeps.refl
    all_goals rw [at_sign' e (by simp [e'])]; exact mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) Keeps.refl
  · rw [at_list e]
    refine mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) ?_
    show Keeps f s _
    split_ifs
    · refine ⟨rfl, fun h => tids_put h fun _ _ _ _ => ⟨fun _ => nofun, fun _ e' => ?_⟩, fun _ => id⟩
      cases e'; exact (h r _ _ _ _).1 _ e
    · exact idle
  · exact absurd ⟨e, rfl⟩ (h _ _ _ _ _ _)
  · rcases e' : s.batch rid with _ | ⟨t, kept⟩ | _ | _
    case some.committed =>
      rw [at_bodies e e']
      refine mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) ?_
      split_ifs
      · exact leaves_map _ fun _ => idle.store _ (by simp [e'])
      · exact idle.store _ (by simp [e'])
    all_goals rw [at_bodies' e (by simp [e'])]; exact mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) Keeps.refl
  · rw [at_open e]
    refine mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) ?_
    split_ifs with a
    · exact leaves_bind (leaves_true _) fun _ _ => by
        split_ifs
        · exact idle.store _ (alive_ne a)
        · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => Keeps.put fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩
    · exact idle.store _ (alive_ne a)
    · exact Keeps.refl
  · rw [at_tell e]
    refine mem_fixed_leaves f (P := fun z : Output × Graupel.State Λ.E => Keeps f s z.2) ?_
    split_ifs with a
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => idle
    · exact idle.store _ (alive_ne a)
    · exact Keeps.refl

/-! ## The light signer -/
abbrev Line (Λ : Form) := Query × (Λ.GivenBlock ⊕ Ciphertext)
def sidOf (f : (c : Call Λ.E) → c.Ans) (p : Secrets) (t : Task) (L : ByParty Digest) (coin : Digest) : Digest :=
  f (.hash (.batch (f (.hash (.task p.handle t))) L coin))
/-- The batch rid was formed from blocks that stand in the list. -/
def Formed (f : (c : Call Λ.E) → c.Ans) (p : Secrets) (took : List (Line Λ)) (rid : Digest) (t : Task) (L : ByParty Digest)
    (coin : Digest) : Prop := ∃ gs : Fin (t.extra + 1) → Λ.GivenBlock,
  (∀ n, (⟨t, L, coin, .block (n.castLE t.extra.2)⟩, .inl (gs n)) ∈ took) ∧
  rid = f (.hash (.blocks (sidOf f p t L coin) (List.ofFn fun n => Λ.hash (.block (gs n).digests))))
def Backed (f : (c : Call Λ.E) → c.Ans) (D : Finset Member) (p : Secrets) (took : List (Line Λ)) (b : Λ.W.Book) : Line Λ → Prop
  | (x, .inl g) => ∃ n, x.step = .block n ∧ g.Meets p.id x.t ∧ Passed D p.id b (.block (sidOf f p x.t x.L x.coin) n g.digests)
  | (x, .inr ct) => ∃ rid, Formed f p took rid x.t x.L x.coin ∧
      ((∃ a c, x.step = .value a c ∧ Passed D p.id b (.value rid a c (Λ.both ct))) ∨
        ∃ a c v, x.step = .verdict a c v ∧ Passed D p.id b (.verdict rid a c v (Λ.both ct)))
structure Good (f : (c : Call Λ.E) → c.Ans) (D : Finset Member) (p : Secrets) (u : Λ.State) (b : Λ.W.Book) : Prop where
  secrets : u.base.secrets = p
  tids : Tids f u.base
  batches : ∀ rid, u.base.batch rid ≠ none → ∃ t L coin, u.source rid = Query.mk t L coin ∧ Formed f p u.took rid t L coin
  took : ∀ x ∈ u.took, Backed f D p u.took b x
variable {p : Secrets} {u : Λ.State} {b b' : Λ.W.Book} {took took' : List (Line Λ)}
theorem Passed.mono {s} (h : Passed D i b s) (g : b.2 ⊆ b'.2) : Passed D i b' s := let ⟨e, he, w, hw⟩ := h; ⟨e, he, w, g hw⟩
theorem Formed.mono {rid t L coin} (h : Formed f p took rid t L coin) (g : took ⊆ took') : Formed f p took' rid t L coin :=
  let ⟨gs, a, e⟩ := h; ⟨gs, fun n => g (a n), e⟩
theorem Backed.mono {x} (h : Backed f D p took b x) (g : took ⊆ took') (g' : b.2 ⊆ b'.2) : Backed f D p took' b' x := by
  rcases x with ⟨x, y | ct⟩
  · obtain ⟨n, a, m, h⟩ := h; exact ⟨n, a, m, h.mono g'⟩
  · obtain ⟨rid, a, h⟩ := h
    exact ⟨rid, a.mono g, h.imp (fun ⟨a, c, e, h⟩ => ⟨a, c, e, h.mono g'⟩) fun ⟨a, c, v, e, h⟩ => ⟨a, c, v, e, h.mono g'⟩⟩
theorem Good.mono (h : Good f D p u b) (g : b.2 ⊆ b'.2) : Good f D p u b' :=
  ⟨h.1, h.2, h.3, fun x hx => (h.4 x hx).mono (List.Subset.refl _) g⟩
/-- A step that keeps the sources and adds backed lines. -/
theorem Good.next (h : Good f D p u b) {s' kept more} (k : Keeps f u.base s') (g : b.2 ⊆ b'.2)
    (m : ∀ x ∈ more, Backed f D p (u.took ++ more) b' x) :
    Good f D p { u with base := s', kept := kept, took := u.took ++ more } b' :=
  ⟨k.1.trans h.1, k.2.1 h.2, fun rid e => let ⟨t, L, coin, a, c⟩ := h.3 rid (k.2.2 rid e)
      ⟨t, L, coin, a, c.mono (List.subset_append_left _ _)⟩,
    fun x hx => (List.mem_append.1 hx).elim (fun hx => (h.4 x hx).mono (List.subset_append_left _ _) g) (m x)⟩
theorem Good.base (h : Good f D p u b) {s'} (k : Keeps f u.base s') (g : b.2 ⊆ b'.2) : Good f D p { u with base := s' } b' := by
  simpa only [List.append_nil] using h.next (kept := u.kept) (more := []) k g nofun
theorem mem_asBase {x z} (hz : z ∈ (booked f test i (asBase u r x) b).support) :
    ∃ y ∈ (fixed f (Graupel.step u.base r x)).support, z = ((y.1, { u with base := y.2 }), b) := by
  obtain ⟨y, hy, rfl⟩ := mem_map hz
  rw [booked_up, PMF.support_map] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a, ha, rfl⟩
theorem good_asBase (h : Good f D p u b) {x} (hx : ∀ t string tid o L o', ¬ (u.base.run r = .coinOpened t string tid o L ∧ x = .coinOpeners o')) :
    ∀ z ∈ (booked f test i (asBase u r x) b).support, Grows b z.2 ∧ Good f D p z.1.2 z.2 ∧ z.1.2.entries = u.entries := fun z hz => by
  obtain ⟨y, hy, rfl⟩ := mem_asBase hz
  exact ⟨.refl _, h.base (keeps_step hx y hy) (List.Subset.refl _), rfl⟩
theorem backed_lines {rid} {steps : ByAttempt Step} {y : Λ.Added} (h : Good f D p u b) (alive : u.base.Alive rid)
    (m : ∀ a, ∀ z ∈ steps a, (∃ a' c, z = .value a' c ∧ Passed D p.id b' (.value rid a' c (Λ.both (y.cts a).ct))) ∨
      ∃ a' c v, z = .verdict a' c v ∧ Passed D p.id b' (.verdict rid a' c v (Λ.both (y.cts a).ct))) :
    ∀ x ∈ lines u rid steps y, Backed f D p (u.took ++ lines u rid steps y) b' x := fun x hx => by
  obtain ⟨a, -, e⟩ := List.mem_filterMap.1 hx
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨t, L, coin, e', c⟩ := h.3 rid (alive_ne alive)
  rw [e']
  exact ⟨rid, c.mono (List.subset_append_left _ _), m a z hz⟩
theorem good_step (few : Few D Λ) (h : Good f D p u b) (id : p.id = i) (x : Input) (y : Λ.Added) :
    ∀ z ∈ (booked f test i (Form.step u r x y) b).support, Grows b z.2 ∧ Good f D p z.1.2 z.2 ∧ z.1.2.entries = u.entries := by
  have idle : Keeps f u.base (u.base.put r .idle) := .put fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩
  have out {o s' b' z} (hz : z ∈ (booked f test i (pure (o, { u with base := s' }) : Λ.Code (Output × Λ.State)) b').support)
      (k : Keeps f u.base s') (g : Grows b b') : Grows b z.2 ∧ Good f D p z.1.2 z.2 ∧ z.1.2.entries = u.entries := by
    rw [mem_pure hz]; exact ⟨g, h.base k g.2, rfl⟩
  by_cases d : Departs Λ (u.base.run r) x
  swap
  · rw [light_other d]
    exact good_asBase h fun _ _ _ _ _ _ e => d (by rw [e.1, e.2]; trivial)
  obtain rfl := h.secrets
  rcases e : u.base.run r with _ | _ | ⟨t, string, tid, own, L⟩ | _ | ⟨t, rid, view, μ, bs, kept⟩ | ⟨t, rid, view, live⟩ <;>
    rw [e] at d <;> cases x <;> try exact d.elim
  · rw [light_coin e]
    intro z hz
    split_ifs at hz
    swap; · exact out hz idle (.refl _)
    obtain ⟨_ | coin, -, hz⟩ := mem_up hz
    · exact out hz idle (.refl _)
    obtain ⟨ok, hok, hz⟩ := mem_bind (mem_hash hz)
    obtain ⟨g, pass⟩ := ends_blocks few _ _ _ _ _ _ hok
    by_cases c : ok.1
    swap; · rw [if_pos c] at hz; exact out hz idle g
    rw [if_neg (not_not.2 c)] at hz
    replace hz := mem_hash hz
    have tid' := (h.tids r _ _ _ _).2 _ e
    have m : ∀ x ∈ List.ofFn fun n => ((⟨t, L, coin, .block (n.castLE t.extra.2)⟩, .inl (givenOf t y n)) : Line Λ),
        Backed f D u.base.secrets (noted u t L coin y).took ok.2 x := fun x hx => by
      obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hx
      have := pass _ (.refl _) c n
      exact ⟨_, rfl, this.1, by rw [id, sidOf, ← tid']; exact this.2⟩
    split_ifs at hz with c'
    · obtain ⟨v, -, hz⟩ := mem_up hz
      rw [mem_pure hz]
      have n := h.next (kept := u.kept) (Keeps.put (r := r) (x := .idle) fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩) g.2 m
      refine ⟨g, ⟨rfl, (Keeps.put (f := f) (x := .bound _) fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩).2.1 h.2, fun rid' e' => ?_, n.4⟩, rfl⟩
      dsimp only at e' ⊢
      by_cases same : rid' = f (.hash (.blocks (f (.hash (.batch tid L coin))) (List.ofFn fun n => Λ.hash (.block (givenOf t y n).digests))))
      · refine ⟨t, L, coin, by rw [same, update_self], givenOf t y, fun n => List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩), ?_⟩
        rw [same, sidOf, ← tid']
      · rw [update_of_ne same]
        exact n.3 rid' (by simpa only [State.store, State.put, update_of_ne same] using e')
    · rw [mem_pure hz]
      exact ⟨g, h.next (kept := u.kept) idle g.2 m, rfl⟩
  · rw [light_open e d]
    intro z hz
    split_ifs at hz with a
    · obtain ⟨c, -, hz⟩ := mem_up hz
      split_ifs at hz
      · exact out hz (idle.store _ (alive_ne a)) (.refl _)
      obtain ⟨ok, hok, hz⟩ := mem_bind hz
      obtain ⟨g, pass⟩ := ends_cts few _ _ _ _ hok
      by_cases c' : ok.1
      swap; · rw [if_pos c'] at hz; exact out hz (idle.store _ (alive_ne a)) g
      rw [if_neg (not_not.2 c')] at hz
      obtain ⟨v, -, hz⟩ := mem_up (mem_hash hz)
      rw [mem_pure hz]
      refine ⟨g, h.next (.put fun _ _ _ _ => ⟨fun _ => nofun, fun _ => nofun⟩) g.2 (backed_lines h a fun n s hs => ?_), rfl⟩
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact .inl ⟨n, _, rfl, id ▸ pass _ (.refl _) c' n _ (Option.map_eq_some_iff.2 ⟨k, hk, rfl⟩)⟩
    · exact out hz (idle.store _ (alive_ne a)) (.refl _)
    · exact out hz .refl (.refl _)
  · rw [light_tell e d]
    intro z hz
    split_ifs at hz with a
    · obtain ⟨ok, hok, hz⟩ := mem_bind hz
      obtain ⟨g, pass⟩ := ends_cts few _ _ _ _ hok
      by_cases c' : ok.1
      swap; · rw [if_pos c'] at hz; exact out hz (idle.store _ (alive_ne a)) g
      rw [if_neg (not_not.2 c')] at hz
      obtain ⟨v, -, hz⟩ := mem_up (mem_hash hz)
      rw [mem_pure hz]
      refine ⟨g, h.next (kept := u.kept) idle g.2 (backed_lines h a fun n s hs => ?_), rfl⟩
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact .inr ⟨n, _, _, rfl, id ▸ pass _ (.refl _) c' n _ (Option.map_eq_some_iff.2 ⟨k, hk, rfl⟩)⟩
    · exact out hz (idle.store _ (alive_ne a)) (.refl _)
    · exact out hz .refl (.refl _)
end Graupel.Outside.Truth
