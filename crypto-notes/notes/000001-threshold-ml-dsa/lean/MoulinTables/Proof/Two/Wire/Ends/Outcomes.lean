import MoulinTables.Proof.Two.Wire.Ends.Defs
import Common.KeyOnly.Proof.Top
import Common.Tools.Law

/-! # The outcomes of one step of the book in two rounds, under a fixed function in place of the hash -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} (g : Bytes → Out) (key : Key)

/-- Answers of a vault. -/
abbrev Answers (p : Profile) := (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
/-- The function `g` beside the answers. -/
def beside (ans : Answers p) : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (g z, V)
  | .inr z, V => ans z V
/-- The answers on messages. -/
def half : Answers p := fun z V => if Stays z then Vault.answer key z V else .pure (blank z, V)
/-- The steps that stay are the true ones, and the others change nothing. -/
structure Fair (ans : Answers p) : Prop where
  stays : ∀ z V, Stays z → ans z V = Vault.answer key z V
  still : ∀ z V, ¬ Stays z → ∀ r ∈ (ans z V).support, r.2 = V
theorem fair_half : Fair key (half (p := p) key) :=
  ⟨fun _ _ h => if_pos h, fun z V h r e => by rw [half, if_neg h] at e; rw [(PMF.mem_support_pure_iff ..).1 e]⟩
theorem fair_true : Fair key (Vault.answer (p := p) key) := ⟨fun _ _ _ => rfl, fun z V h r e => by
  cases z with
  | commit =>
    obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    rw [(PMF.mem_support_pure_iff ..).1 e]
  | complete | answer => rw [(PMF.mem_support_pure_iff ..).1 e]
  | _ => exact (h rfl).elim⟩
theorem ran_eq {α : Type} (d : Code p α) (V) : ran g key d V = lawWith (beside g (half key)) d V := by
  rw [ran, fixed_lawWith]
  congr 1
  funext z V
  rcases z with z | z
  · rfl
  · simp only [early, beside, half]; split
    · exact PMF.bind_pure _
    · rfl
theorem stepped_eq (C F : Finset p.Party) (Q x B V) : stepped C Q g key F x B V = lawWith (beside g (half key)) (Book.step C F Q x B) V :=
  ran_eq ..

/-- Only the table of shifts has grown. -/
def Grown (V V' : Vault p) : Prop := V' = { V with shifts := V'.shifts } ∧ ∀ z y, V.shifts z = some y → V'.shifts z = some y
theorem Grown.refl (V : Vault p) : Grown V V := ⟨rfl, fun _ _ e => e⟩
theorem Grown.trans {V V' V'' : Vault p} (h : Grown V V') (h' : Grown V' V'') : Grown V V'' :=
  ⟨by rw [h'.1, h.1], fun z y e => h'.2 z y (h.2 z y e)⟩
theorem plus_grown {κ l i} {V : Vault p} {r} (e : r ∈ (Vault.answer key (.plus κ l i) V).support) :
    Grown V r.2 ∧ r.2.shifts (κ, l, i) = some r.1 := by
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  clear e; rename' hs => e
  unfold lookUp at e
  cases z : V.shifts (κ, l, i) with
  | some y => rw [z] at e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨.refl _, z⟩
  | none =>
    rw [z] at e
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    refine ⟨⟨rfl, fun w y' u => ?_⟩, by simp⟩
    have : w ≠ (κ, l, i) := fun a => by simp [a, z] at u
    exact (dif_neg this).trans u
/-- Pick gave `c` at position `i`, on a shift that stands in the vault. -/
def PickAt (V : Vault p) (l : Listing p) (κ : Toss) (i : ℕ) (c : Option Chal) : Prop :=
  ∀ x, l.positions[i]? = some x → ∃ y, V.shifts (κ, l, i) = some y ∧ pickOn g key l x.commit y = c
theorem PickAt.grown {V V' : Vault p} {l κ i c} (h : PickAt g key V l κ i c) (e : Grown V V') : PickAt g key V' l κ i c :=
  fun x hx => (h x hx).imp fun y a => ⟨e.2 _ _ a.1, a.2⟩

variable {g key} {ans : Answers p}
theorem law_each {β : Type} {n : ℕ} {f : Fin n → Code p β} {v : Fin n → β} {V : Vault p} (h : ∀ i, lawWith (beside g ans) (f i) V = .pure (v i, V)) :
    lawWith (beside g ans) (each n f) V = .pure (v, V) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, V)) (Fin.cons_self_tail v)
/-- The law of Pick: a shift, and then the challenge. -/
theorem law_pick (fair : Fair key ans) {l : Listing p} {κ i x} (hx : l.positions[i]? = some x) (V : Vault p) :
    lawWith (beside g ans) (pick key.pub l κ i) V = (Vault.answer key (.plus κ l i) V).map fun r => (pickOn g key l x.commit r.1, r.2) := by
  simp only [pick, hx]
  rw [vault, lawWith_call_seq, beside, fair.stays _ _ rfl, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  have hs (z : Bytes) (W : Vault p) : lawWith (beside g ans) (Two.hash z) W = .pure (g z, W) := lawWith_call ..
  simp only [digest, lawWith_seq, hs, PMF.pure_bind, lawWith_pure]
  rw [lawWith_map, law_each (v := fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.candidate key.1.2 x.commit r.1 j)))))) fun j => by
      simp only [challengeOf, lawWith_map, lawWith_seq, hs, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl, PMF.pure_map]
  simp only [comp_apply, pickOn]
theorem picks_run (fair : Fair key ans) (l : Listing p) (κ) (m a : ℕ) (V : Vault p) {r}
    (e : r ∈ (lawWith (beside g ans) ((List.range' a m).mapM (pick key.pub l κ)) V).support) :
    Grown V r.2 ∧ r.1.length = m ∧ ∀ i c, r.1[i]? = some c → PickAt g key r.2 l κ (a + i) c := by
  induction m generalizing a V r with
  | zero => rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨.refl _, rfl, by simp⟩
  | succ m ih =>
    rw [List.range'_succ, List.mapM_cons] at e
    obtain ⟨s, hs, e⟩ := mem_lawWith_seq.1 e
    obtain ⟨t, ht, e⟩ := mem_lawWith_seq.1 e
    rw [(PMF.mem_support_pure_iff ..).1 e]
    obtain ⟨t₁, t₂, t₃⟩ := ih _ _ ht
    have one : Grown V s.2 ∧ PickAt g key s.2 l κ a s.1 := by
      cases hx : l.positions[a]? with
      | none =>
        simp only [pick, hx] at hs
        rw [(PMF.mem_support_pure_iff ..).1 hs]; exact ⟨.refl _, fun x u => by simp [hx] at u⟩
      | some x =>
        rw [law_pick fair hx] at hs
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
        exact ⟨(plus_grown key hu).1, fun x' w => ⟨u.1, (plus_grown key hu).2, by rw [Option.some.inj (w.symm.trans hx)]⟩⟩
    refine ⟨one.1.trans t₁, by simp [t₂], fun i c u => ?_⟩
    cases i with
    | zero => obtain rfl := Option.some.inj u; exact one.2.grown g key t₁
    | succ i => rw [show a + (i + 1) = a + 1 + i by omega]; exact t₃ i c u
/-- On shifts that stand, picking again gives the same challenges and changes nothing. -/
theorem law_again (fair : Fair key ans) (l : Listing p) (κ) (V : Vault p) (is : List ℕ) (c : ℕ → Chal)
    (h : ∀ i ∈ is, ∃ x ∈ l.positions[i]?, ∃ y, V.shifts (κ, l, i) = some y ∧ pickOn g key l x.commit y = some (c i)) :
    lawWith (beside g ans) (is.mapM fun i => (·.getD 0) <$> pick key.pub l κ i) V = .pure (is.map c, V) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨x, hx, y, a, b⟩ := h i (by simp)
    have e : Vault.answer key (.plus κ l i) V = .pure (y, V) := by
      simp only [Vault.answer, lookUp, a, Option.elim]
      exact PMF.pure_map ..
    rw [List.mapM_cons, lawWith_seq, lawWith_map, law_pick fair hx, e, PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_seq,
      ih fun i u => h i (by simp [u]), PMF.pure_bind, lawWith_pure, b]
    rfl
theorem law_picks {R : Rings p} (fair : Fair key ans) {W : Desk R} (hk : W.book.key = some key.pub) {V : Vault p} {v : View p} {c}
    (h : Picked g key V v c) : lawWith (beside g ans) (W.picks (.step v)) V = .pure (c, V) := by
  rw [Desk.picks, hk, Option.elim, law_again fair _ _ _ _ (c.getD · 0) fun i u => ?_, ← h.1]
  · congr 2
    exact List.ext_getElem (by simp) fun i a b => by simp [List.getElem?_eq_getElem b]
  · have u : i < c.length := h.1 ▸ List.mem_range.1 u
    simpa [List.getElem?_eq_getElem u] using h.2 i u
theorem some_picks {v : List (Option Chal)} (h : none ∉ v) : (v.filterMap id).map some = v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    cases c with
    | none => simp at h
    | some c => simpa using ih fun e => h (List.mem_cons_of_mem _ e)

variable (g key ans) (C F : Finset p.Party) (Q : ℕ)
/-- The guard of List. -/
def Lists (B : Book p) (j : p.Party) (l : Listing p) : Prop := Formed l ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧
  B.mark j (.coin l.coin) = some .free ∧ ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit
/-- The guard of a later request. -/
def Steps (o : Open p) (more : ℕ) : Prop := o.sent + more ≤ o.view.list.positions.length ∧ 0 < more
/-- The book after a later request. -/
abbrev answered (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (more : ℕ) : Book p :=
  B.send j n ⟨next o toss more, o.sent + more⟩
/-- The outcomes of a call: reply, book and vault. -/
inductive Goes (B : Book p) (V : Vault p) : (x : Call p) → x.Reply → Book p → Vault p → Prop
  /-- A refusal, or a call that changes nothing. -/
  | refused (x) : Goes B V x x.refuse B V
  | known : B.key = some key.pub → Goes B V .key (some key.pub) B V
  | key : B.key = none → Goes B V .key (if KeyTest key.2 then some key.pub else none)
      { B with key := if KeyTest key.2 then some key.pub else none, keyed := True } V
  | attempt {a known e n} : B.key ≠ none → .attempt a ∉ B.made →
      Goes B V (.attempt a known) (some e) { B with made := insert (.attempt a) B.made } { V with attempts := update V.attempts a n }
  | coin {n t} : B.key ≠ none → .coin n ∉ B.made → Goes B V (.coin n) () { B with made := insert (.coin n) B.made } { V with coins := update V.coins n t }
  | commit {a split e} : B.key ≠ none → .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q → split.Sums C a →
      (e, V) ∈ (ans (.commit a C split) V).support →
      Goes B V (.commit a split) (some e) { B with committed := insert a B.committed, tries := B.tries + 1 } V
  | plus {κ l i y V'} : B.key ≠ none → Grown V V' → V'.shifts (κ, l, i) = some y → Goes B V (.plus κ l i) y B V'
  | hold {j y} : B.key ≠ none → j ∈ p.preparers \ C → y ∈ B.made → B.mark j y = none →
      Goes B V (.hold j y) () (B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free)))) V
  | take {j a w} : B.mark j (.attempt a) = some .waits → a ∈ B.committed → Goes B V (.take j a w) ()
      { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a w) } V
  | list {j l} : Lists B j l → ¬ (B.listing j l).Agreed C { list := l } → Goes B V (.list j l) (some none) (B.listing j l) V
  | complete {j l κ} : Lists B j l → (B.listing j l).Agreed C { list := l } → (κ, V) ∈ (ans (.complete l) V).support →
      Goes B V (.list j l) (some (some κ)) { (B.listing j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed } V
  /-- Pick gave no challenge at some position. -/
  | shut {j n toss more o V'} : B.lists j n = some o → Steps o more → Grown V V' →
      Goes B V (.step j n toss more) none (B.leave j n fun _ => False) V'
  | step {j n toss more o V'} {chals : List Chal} : B.lists j n = some o → Steps o more → Grown V V' → chals.length = more →
      (∀ i c, chals[i]? = some c → PickAt g key V' o.view.list (next o toss more).toss (o.sent + i) (some c)) →
      (∀ r, B.records n = some r → ¬ ((answered B j n o toss more).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss)) →
      Goes B V (.step j n toss more) (some ()) (answered B j n o toss more) V'
  | ready {j n toss more o V' r} {chals : List Chal} : B.lists j n = some o → Steps o more → Grown V V' → chals.length = more →
      (∀ i c, chals[i]? = some c → PickAt g key V' o.view.list (next o toss more).toss (o.sent + i) (some c)) →
      B.records n = some r → (answered B j n o toss more).Agreed C (next o toss more) → (next o toss more).toss = r.toss →
      Goes B V (.step j n toss more) (some ()) ((answered B j n o toss more).note n { r with ready := r.ready ++ chals }) V'
  | ask {n r x c z} : B.records n = some r → r.list.positions[r.asked]? = some x → r.ready[r.asked]? = some c → ¬ r.passed →
      (z, V) ∈ (ans (.answer x.attempt c) V).support →
      Goes B V (.ask n) (some z) { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with
        passed := if z.2.isSome then insert x.attempt B.passed else B.passed } V
  | reclaim {j n i o} : B.lists j n = some o → i < o.sent → (j ∈ F ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed) →
      Goes B V (.reclaim j n i) () (B.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt) V
  | close {j n} : Goes B V (.close j n) () (B.leave j n fun _ => False) V
  | spendIn {j y n} : B.mark j y = some (.listed n) → Goes B V (.spend j y) () (B.leave j n fun _ => False) V
  | spend {j y} : B.mark j y ≠ none → (∀ n, B.mark j y ≠ some (.listed n)) → Goes B V (.spend j y) () (B.setMarks j (update (B.mark j) y (some .spent))) V
  | restart {j} : Goes B V (.restart j) () { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none } V

variable {g key ans C F Q}
/-- **Each outcome of a step is one of these.** -/
theorem goes (fair : Fair key ans) {B : Book p} (hk : ∀ k ∈ B.key, k = key.pub) (x : Call p) (V : Vault p) {o}
    (e : o ∈ (lawWith (beside g ans) (Book.step C F Q x B) V).support) : Goes g key ans C F Q B V x o.1.1 o.1.2 o.2 := by
  have ret {α : Type} {a : α} {o : α × Vault p} {V} (e : o ∈ (lawWith (beside g ans) (pure a) V).support) : o = (a, V) :=
    (PMF.mem_support_pure_iff ..).1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} (e : o ∈ (lawWith (beside g ans) (f <$> vault z) V).support) :
      ∃ r ∈ (ans z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, vault, lawWith_call] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have late {z : Ask p} (h : Stays z = false) {r} (e : r ∈ (ans z V).support) : ∃ y, r = (y, V) :=
    ⟨r.1, Prod.ext rfl (fair.still _ _ (by simp [h]) r e)⟩
  unfold Book.step at e
  cases hB : B.key with
  | none =>
    rw [hB] at e
    cases x with
    | key =>
      dsimp only at e
      split_ifs at e
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        rw [(PMF.mem_support_pure_iff ..).1 a]; exact .key hB
    | _ => rw [ret e]; exact .refused _
  | some k =>
    obtain rfl := hk k hB
    have ne : B.key ≠ none := by simp [hB]
    rw [hB] at e
    cases x with
    | key => rw [ret e]; exact .known hB
    | attempt a known =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
        obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := a
        exact .attempt ne u
    | coin n =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
        obtain ⟨_, -, rfl⟩ := a
        exact .coin ne u
    | commit a split =>
      simp only [Book.act] at e
      split_ifs at e with u
      · obtain ⟨r, a, rfl⟩ := ask e
        obtain ⟨y, rfl⟩ := late rfl a; exact .commit ne u.1 u.2.1 u.2.2.1 u.2.2.2 a
      · rw [ret e]; exact .refused _
    | plus κ l i =>
      obtain ⟨r, a, rfl⟩ := ask e
      rw [fair.stays _ _ rfl] at a
      exact .plus ne (plus_grown key a).1 (plus_grown key a).2
    | hold j y =>
      rw [ret e]; dsimp only
      split_ifs with u
      exacts [.hold ne u.1 u.2.1 u.2.2, .refused _]
    | take j a w =>
      rw [ret e]; dsimp only
      split_ifs with u
      exacts [.take u.1 u.2, .refused _]
    | list j l =>
      simp only [Book.act] at e
      generalize hB' : Book.send _ j l.coin _ = B' at e
      obtain rfl : B' = B.listing j l := by rw [← hB']; unfold Book.listing; congr!
      split_ifs at e with u w
      · obtain ⟨r, a, rfl⟩ := ask e
        obtain ⟨y, rfl⟩ := late rfl a
        obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := u
        exact .complete ⟨⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩, e₃, by simpa using e₄, e₇, fun x z => (e₈ x z).2⟩ w a
      · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := u
        rw [ret e]; exact .list ⟨⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩, e₃, by simpa using e₄, e₇, fun x z => (e₈ x z).2⟩ w
      · rw [ret e]; exact .refused _
    | step j n toss more =>
      simp only [Book.act] at e
      cases ho : B.lists j n with
      | none => rw [ho] at e; rw [ret e]; exact .refused _
      | some s =>
        rw [ho, Option.elim] at e
        by_cases u : Steps s more
        swap
        · erw [if_neg u] at e; rw [ret e]; exact .refused _
        erw [if_pos u] at e
        obtain ⟨t, ht, e⟩ := mem_lawWith_seq.1 e
        obtain ⟨t₁, t₂, t₃⟩ := picks_run fair _ _ _ _ _ ht
        by_cases hn : none ∈ t.1
        · rw [if_pos hn] at e; rw [ret e]; exact .shut ho u t₁
        rw [if_neg hn] at e
        have ch := some_picks hn
        have hc : (t.1.filterMap id).length = more := by simpa [← t₂] using congrArg List.length ch
        have pk (i c) (z : (t.1.filterMap id)[i]? = some c) := t₃ i (some c) (by rw [← ch, List.getElem?_map, z]; rfl)
        have rc (m) : (B.send j n m).records n = B.records n := rfl
        rw [ret e, rc]
        cases hr : B.records n with
        | none => exact .step ho u t₁ hc pk (by simp [hr])
        | some r =>
          by_cases w : (answered B j n s toss more).Agreed C (next s toss more) ∧ (next s toss more).toss = r.toss
          · erw [Option.elim, if_pos w]; exact .ready ho u t₁ hc pk hr w.1 w.2
          · erw [Option.elim, if_neg w]; exact .step ho u t₁ hc pk fun r' z => Option.some.inj (hr.symm.trans z) ▸ w
    | ask n =>
      simp only [Book.act] at e
      cases hr : B.records n with
      | none => rw [hr] at e; rw [ret e]; exact .refused _
      | some r =>
        rw [hr, Option.elim] at e
        split at e
        · next x y hx hy =>
          split_ifs at e with u
          · rw [ret e]; exact .refused _
          · obtain ⟨z, a, rfl⟩ := ask e
            obtain ⟨y, rfl⟩ := late rfl a; exact .ask hr hx hy u a
        · rw [ret e]; exact .refused _
    | reclaim j n i =>
      rw [ret e]; dsimp only
      split
      · next s ho =>
        split_ifs with u
        exacts [.reclaim ho u.1 u.2, .refused _]
      · exact .refused _
    | close j n => rw [ret e]; exact .close
    | spend j y =>
      rw [ret e]; dsimp only
      split
      · next n u => exact .spendIn u
      · next m a u => exact .spend (by simp [u]) fun n z => a n (Option.some.inj (u.symm.trans z))
      · exact .refused _
    | restart j => rw [ret e]; exact .restart
theorem goes_stepped {B : Book p} (hk : ∀ k ∈ B.key, k = key.pub) (x : Call p) (V : Vault p) {o}
    (e : o ∈ (stepped C Q g key F x B V).support) : Goes g key (half key) C F Q B V x o.1.1 o.1.2 o.2 :=
  goes (fair_half key) hk x V (stepped_eq g key C F Q x B V ▸ e)

end MoulinTables.Two.Wire.Ends
