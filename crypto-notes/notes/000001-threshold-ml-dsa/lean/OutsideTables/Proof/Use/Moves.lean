import OutsideTables.Statement.Claims

/-! # What one call does to the book -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile}

/-! ## Positions -/
namespace Listing
variable {l : Listing p} {i i' : ℕ} {y : Item}
/-- The item stands at position `i`. -/
def At (l : Listing p) (i : ℕ) (y : Item) : Prop := i < l.positions.length ∧ (y = .attempt (l.at i).attempt ∨ y = .kit (l.at i).kit)
/-- The tests of List on the list alone. -/
def Valid (l : Listing p) : Prop := l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup
theorem at_eq (h : i < l.positions.length) : l.at i = l.positions[i] := by simp [Listing.at, h]
theorem get_at (h : i < l.positions.length) : l.positions[i]? = some (l.at i) := by simp [at_eq h]
theorem at_of {x} (h : l.positions[i]? = some x) : i < l.positions.length ∧ l.at i = x := by
  have a := (List.getElem?_eq_some_iff.1 h).1; exact ⟨a, Option.some.inj ((get_at a).symm.trans h)⟩
theorem mem_items : y ∈ l.items ↔ ∃ i, l.At i y := by
  simp only [items, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, At]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨i, hi, e⟩ => ⟨l.at i, at_eq hi ▸ List.getElem_mem hi, e⟩⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
  exact ⟨i, (at_of hi).1, (at_of hi).2 ▸ e⟩
theorem At.mem (a : l.At i y) : y ∈ l.items := mem_items.2 ⟨i, a⟩
theorem at_attempt (h : i < l.positions.length) : l.At i (.attempt (l.at i).attempt) := ⟨h, .inl rfl⟩
theorem at_kit (h : i < l.positions.length) : l.At i (.kit (l.at i).kit) := ⟨h, .inr rfl⟩
theorem not_coin {n} : Item.coin n ∉ l.items := fun h => by obtain ⟨i, -, e | e⟩ := mem_items.1 h <;> cases e
theorem At.unique (h : l.items.Nodup) (a : l.At i y) (b : l.At i' y) : i = i' := by
  have pw := (List.nodup_flatMap.1 h).2
  have m {k} (c : l.At k y) : y ∈ [Item.attempt (l.positions[k]'c.1).attempt, .kit (l.positions[k]'c.1).kit] := by simpa [← at_eq c.1] using c.2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  exacts [List.pairwise_iff_getElem.1 pw i i' a.1 b.1 lt (m a) (m b), List.pairwise_iff_getElem.1 pw i' i b.1 a.1 lt (m b) (m a)]
theorem mem_drop : (∃ x ∈ l.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) ↔ ∃ k, i < k ∧ l.At k y := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨k, lt, hk, e⟩ => ⟨l.at k, List.mem_iff_getElem?.2 ⟨k - (i + 1), ?_⟩, e⟩⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_drop] at hk
    exact ⟨_, by omega, (at_of hk).1, (at_of hk).2 ▸ e⟩
  · rw [List.getElem?_drop, show i + 1 + (k - (i + 1)) = k by omega, get_at hk]
end Listing

namespace Book
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (B : Book p)
/-! ## The book after a call that goes on -/
def drawn (j : p.Holder) : Book p := { B with salts := update B.salts j (B.salts j + 1), newest := update B.newest j (some (B.salts j + 1)) }
def joined (j : p.Holder) (b : Name) : Book p := { B with newest := update B.newest j none, live := update B.live j (insert b (B.live j)) }
def dropped (j : p.Holder) (b : Name) : Book p := { B with live := update B.live j (B.live j \ {b}) }
def taken (j : p.Holder) (b : Name) (w : ℕ → Moulin.Digits) (s : Sealed p) : Book p :=
  { (B.dropped j b).setMarks j fun y => if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y with
    took := update B.took j fun a => if a.unpair.1 = b then w a.unpair.2 else B.took j a, kept := update B.kept j (update (B.kept j) b s) }
def listed (j : p.Holder) (l : Listing p) : Book p :=
  ((B.setMarks j fun y => if y = .coin l.coin then .spent else if y ∈ l.items then .listed l.coin else B.mark j y).put j l.coin { list := l }).calls j (.list l)
def completed (j : p.Holder) (l : Listing p) (e : Seeds p) (named : Prop) : Book p :=
  { (B.listed j l).note l.coin { list := l, seeds := e, named := named } with signed := l.msg :: B.signed }
def masked (j : p.Holder) (n : Name) (o : Open p) (π : Pick) : Book p :=
  ((B.setMarks j (update (B.mark j) (.kit (o.list.at o.picks.length).kit) (.masked n))).put j n { o with picks := o.picks ++ [π] }).calls j
    (.mask o.list o.picks.length π)
def answered (j : p.Holder) (n : Name) (o : Open p) (i : ℕ) (π : Pick) (v : Fp) : Book p :=
  ((B.setMarks j fun y => if y = .attempt (o.list.at i).attempt ∨ y = .kit (o.list.at i).kit then .spent else B.mark j y).put j n
    { o with answered := insert i o.answered }).calls j (.answer o.list i π v)
def freed (j : p.Holder) (n : Name) (o : Open p) (i : ℕ) : Book p :=
  B.leave j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ o.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
def restarted (j : p.Holder) : Book p := { B.setMarks j fun _ => .spent with
  newest := update B.newest j none, live := update B.live j ∅, lists := update B.lists j fun _ => none }
/-- The tests of List, on the list that the signer forms. -/
structure Lists (j : p.Holder) (l : Listing p) : Prop where
  (valid : l.Valid) (coin : B.mark j (.coin l.coin) = .free) (items : ∀ y ∈ l.items, B.mark j y = .free ∧ B.setOf y = B.setOf (.coin l.coin))
  (signers : l.signers = (B.setOf (.coin l.coin)).getD ∅) (sealed : l.sealed = (B.kept j (batch (.coin l.coin))).2 l.coin.unpair.2)

/-- The moves of the signers' memory that call no ideal step. A move with a test needs `G` of its call. -/
inductive Quiet (G : Call p → Prop) (B : Book p) : Book p → Prop
  | same : Quiet G B B
  | order {b x} : B.orders b = none → Quiet G B { B with orders := update B.orders b (some x) }
  | draw {j} : j ∉ Cs → Quiet G B (B.drawn j)
  | join {j b x} : B.orders b = some x → x.Fits → j ∈ x.signers → B.newest j = some (x.salt j) → Quiet G B (B.joined j b)
  | drop {j b} : Quiet G B (B.dropped j b)
  | take {j b w s} : b ∈ B.live j → G (.take j b w s) → Quiet G B (B.taken j b w s)
  | list {j l} : B.Lists j l → ¬ (B.listed j l).Agreed Cs l (.list l) → Quiet G B (B.listed j l)
  | seeds {j n o e} : B.lists j n = some o → o.seeds = none → G (.seeds j n e) → Quiet G B (B.put j n { o with seeds := some e })
  | close {j n} : Quiet G B (B.close j n)
  | told {j n o i v} : B.lists j n = some o → i < o.picks.length → o.told i = none → Quiet G B (B.put j n { o with told := update o.told i (some v) })
  | answer {j n o i π v} : B.lists j n = some o → o.picks[i]? = some π → o.told i = some v → i ∉ o.answered → (i = 0 ∨ i - 1 ∈ o.refused) →
      Quiet G B (B.answered j n o i π v)
  | refuse {j n o i} : B.lists j n = some o → i ∈ o.answered → i ∉ o.refused → G (.show j n i false) →
      Quiet G B (B.put j n { o with refused := insert i o.refused })
  | free {j n o i} : B.lists j n = some o → i ∈ o.answered → i ∉ o.refused → G (.show j n i true) → Quiet G B (B.freed j n o i)
  | spend {j y} : (∀ n, ¬ B.In j n y) → Quiet G B (B.setMarks j (update (B.mark j) y .spent))
  | restart {j} : Quiet G B (B.restarted j)
/-- All moves. -/
inductive Next (G : Call p → Prop) (B : Book p) : Book p → Prop
  | quiet {B'} : Quiet Cs G B B' → Next G B B'
  | key {k} : B.key = none → Next G B { B with key := k, keyed := True }
  | made {y} : y ∉ B.made → Next G B { B with made := insert y B.made }
  | commit {a} : .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q → Next G B { B with committed := insert a B.committed, tries := B.tries + 1 }
  | complete {j l e named} : B.Lists j l → (B.listed j l).Agreed Cs l (.list l) → Next G B (B.completed j l e named)
  | mask {j n o π} : B.lists j n = some o → o.seeds ≠ none → o.picks.length < o.list.positions.length →
      (B.records n = none ∨ ¬ (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π)) → Next G B (B.masked j n o π)
  | masks {j n o π r d} : B.lists j n = some o → o.seeds ≠ none → o.picks.length < o.list.positions.length → B.records n = some r →
      (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π) →
      Next G B ((B.masked j n o π).note n { r with masks := update r.masks o.picks.length (some (π, d)) })
  | ask {n i r y b} : B.records n = some r → r.masks i = some y → r.verdicts i = none → B.Agreed Cs r.list (.answer r.list i y.1 y.2) →
      Next G B (B.note n { r with verdicts := update r.verdicts i (some b) })

variable {B}
theorem lists_listing {j n msg pairs} (h : pairs ≠ [] ∧ pairs.length ≤ 16 ∧ (B.listing j n msg pairs).items.Nodup ∧ B.mark j (.coin n) = .free ∧
    ∀ y ∈ (B.listing j n msg pairs).items, B.mark j y = .free ∧ B.setOf y = B.setOf (.coin n)) : B.Lists j (B.listing j n msg pairs) :=
  ⟨⟨by simpa [listing] using h.1, by simpa [listing] using h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2, rfl, rfl⟩
theorem onList_quiet {G j n f} (h : ∀ o B', B.lists j n = some o → f o = some B' → Quiet Cs G B B') : Quiet Cs G B (B.onList j n f).2 := by
  unfold onList
  rcases e : B.lists j n with _ | o
  · exact .same
  · rcases e' : f o with _ | B'
    · simp only [Option.elim, e']; exact .close
    · simp only [Option.elim, e']; exact h o B' e e'
/-- The calls that end in a quiet move, whatever the book holds. -/
def Still : Call p → Prop | .nonce .. | .kit .. | .commit .. | .plus .. | .list .. | .mask .. | .ask .. => False | _ => True
theorem act_quiet (gate : Prop) (k : Public) {x : Call p} (hx : Still x) : ∃ o, B.act C Cs Q gate k x = pure o ∧ Quiet Cs (fun y => y = x ∧ gate) B o.2 := by
  cases x with
  | nonce | kit | commit | plus | list | mask | ask => exact hx.elim
  | key => exact ⟨_, rfl, .same⟩
  | order b x => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.order e, .same]
  | draw j => refine ⟨_, rfl, ?_⟩; split_ifs with e; exacts [.same, .draw e]
  | join j b =>
    refine ⟨_, rfl, ?_⟩; split_ifs with e
    · obtain ⟨x, a, b, c, d⟩ := e; exact .join a b c d
    · exact .same
  | take j b w s =>
    refine ⟨_, rfl, ?_⟩; by_cases e : b ∈ B.live j
    · rw [if_pos e]; dsimp only; split_ifs with g; exacts [.take e ⟨rfl, g⟩, .drop]
    · rw [if_neg e]; exact .same
  | drop j b => exact ⟨_, rfl, .drop⟩
  | seeds j n e =>
    refine ⟨_, rfl, onList_quiet Cs fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .seeds ho a.1 ⟨rfl, a.2⟩
  | «open» j n i v =>
    refine ⟨_, rfl, onList_quiet Cs fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .told ho a.1 a.2
  | answer j n i =>
    refine ⟨_, rfl, onList_quiet Cs fun o B' ho h => ?_⟩
    split at h
    · next π v a b => split_ifs at h with c; cases h; exact .answer ho a b c.1 c.2
    · cases h
  | respond j n i =>
    refine ⟨_, rfl, onList_quiet Cs fun o B' ho h => ?_⟩
    split_ifs at h with a; cases h; exact .same
  | «show» j n i b =>
    refine ⟨_, rfl, onList_quiet Cs fun o B' ho h => ?_⟩
    cases b
    · simp only [Bool.false_eq_true, if_false] at h; split_ifs at h with a; cases h; exact .refuse ho a.1 a.2.1 ⟨rfl, a.2.2⟩
    · simp only [if_true] at h; split_ifs at h with a; cases h; exact .free ho a.1 a.2.1 ⟨rfl, a.2.2⟩
  | close j n => exact ⟨_, rfl, .close⟩
  | spend j y =>
    refine ⟨_, rfl, ?_⟩
    dsimp only; split
    exacts [.close, .close, .spend fun n e => e.elim (‹∀ n, B.mark j y = .listed n → False› n) (‹∀ n, B.mark j y = .masked n → False› n)]
  | restart j => exact ⟨_, rfl, .restart⟩
end Book

/-! ## Code beside a host that is given by what it lets follow -/
section Runs
variable {Z σ α β : Type} {V : Z → Type}
/-- The host `w` says of a call in a state which claims on its reply and next state hold. -/
abbrev After (V : Z → Type) (σ : Type) := (x : Z) → σ → (V x → σ → Prop) → Prop
def Runs (w : After V σ) (Φ : α → σ → Prop) : Prog Z V α → σ → Prop
  | .ret a, s => Φ a s
  | .draw _ k, s => ∀ b, Runs w Φ (k b) s
  | .ask x k, s => w x s fun r s' => Runs w Φ (k r) s'
def After.Mono (w : After V σ) : Prop := ∀ x s (Φ Φ' : V x → σ → Prop), (∀ r s', Φ r s' → Φ' r s') → w x s Φ → w x s Φ'
namespace Runs
variable {w : After V σ} (m : w.Mono)
include m
theorem mono {Φ Φ' : α → σ → Prop} (hΦ : ∀ a s, Φ a s → Φ' a s) {c : Prog Z V α} {s} (h : Runs w Φ c s) : Runs w Φ' c s := by
  induction c generalizing s with
  | ret a => exact hΦ _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact m _ _ _ _ (fun r s' => ih r) h
theorem bind {Φ : β → σ → Prop} {c : Prog Z V α} {f : α → Prog Z V β} {s} (h : Runs w (fun a s => Runs w Φ (f a) s) c s) : Runs w Φ (c >>= f) s := by
  induction c generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact m _ _ _ _ (fun r s' => ih r) h
theorem map {Φ : β → σ → Prop} {c : Prog Z V α} {f : α → β} {s} (h : Runs w (fun a s => Φ (f a) s) c s) : Runs w Φ (f <$> c) s := bind m h
theorem serve {X τ : Type} {A : X → Type} (I : τ → σ → Prop) (h : (x : X) → τ → Prog Z V (A x × τ))
    (step : ∀ x t s, I t s → Runs w (fun o s => I o.2 s) (h x t) s) (c : Prog X A α) (t : τ) (s) (i : I t s) :
    Runs w (fun o s => I o.2 s) (c.serve h t) s := by
  induction c generalizing t s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b t s i
  | ask x k ih => exact bind m ((step x t s i).mono m fun o s i => ih o.1 o.2 s i)
theorem each {n : ℕ} (f : Fin n → Prog Z V β) (P : Fin n → β → Prop) {s} (h : ∀ i, Runs w (fun b s' => s' = s ∧ P i b) (f i) s) :
    Runs w (fun v s' => s' = s ∧ ∀ i, P i (v i)) (Common.each n f) s := by
  induction n with
  | zero => exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    refine bind m ((h 0).mono m fun b s' ⟨e, hb⟩ => bind m ?_)
    rw [e]
    exact (ih (fun i => f i.succ) (fun i => P i.succ) fun i => h i.succ).mono m fun v s' ⟨e, hv⟩ => ⟨e, Fin.cases hb hv⟩
end Runs
/-- Any reply. -/
def anyReply (V : Z → Type) : After V Unit := fun _ _ Φ => ∀ r, Φ r ()
theorem anyReply_mono : (anyReply V).Mono := fun _ _ _ _ h a r => h _ _ (a r)
theorem Runs.leaves {Φ : α → Prop} {c : Prog Z V α} (h : Runs (anyReply V) (fun a _ => Φ a) c ()) : Leaves Φ c := by
  induction c with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem runs_any (c : Prog Z V α) : Runs (anyReply V) (fun _ _ => True) c () := by
  induction c with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
end Runs

namespace Book
variable {C : Finset p.Helper} {Cs : Finset p.Holder} {Q : ℕ} {B : Book p} {σ : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ}
/-- What one call asks of the host, for the claim `Φ` on the book and the host's state after it. -/
structure Asks (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (G : Call p → Prop) (w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ)
    (Φ : Book p → σ → Prop) (B : Book p) (s : σ) : Prop where
  quiet : ∀ B', Quiet Cs G B B' → Φ B' s
  key : B.key = none → ¬ B.keyed → w (.inr .key) s fun k s => Φ { B with key := k, keyed := True } s
  nonce : ∀ a known, B.key ≠ none → .attempt a ∉ B.made → w (.inr (.nonce a known)) s fun _ s => Φ { B with made := insert (.attempt a) B.made } s
  kit : ∀ κ known, B.key ≠ none → .kit κ ∉ B.made → w (.inr (.kit κ known)) s fun _ s => Φ { B with made := insert (.kit κ) B.made } s
  commit : ∀ a split, B.key ≠ none → .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q → split.Sums C a →
    w (.inr (.commit a C split)) s fun _ s => Φ { B with committed := insert a B.committed, tries := B.tries + 1 } s
  plus : ∀ e l i, w (.inr (.plus e l i)) s fun _ s => Φ B s
  complete : ∀ j l named, B.key ≠ none → B.Lists j l → (B.listed j l).Agreed Cs l (.list l) →
    w (.inr (.complete l C named)) s fun e s => Φ (B.completed j l e named.isSome) s
  mask : ∀ k j n o e, B.key = some k → B.lists j n = some o → o.seeds = some e → o.picks.length < o.list.positions.length →
    Runs w (fun c s => c.elim (Φ (B.close j n) s) fun π => let B' := B.masked j n o π; let x := o.list.at o.picks.length
      (B.records n = none ∨ ¬ B'.Agreed Cs o.list (.mask o.list o.picks.length π) → Φ B' s) ∧
      ∀ r, B.records n = some r → B'.Agreed Cs o.list (.mask o.list o.picks.length π) → w (.inr (.mask x.attempt x.kit π.chal)) s fun d s =>
        Φ (B'.note n { r with masks := update r.masks o.picks.length (some (π, d)) }) s) (pick k o.list e o.picks.length) s
  ask : ∀ n i r y, B.records n = some r → r.masks i = some y → r.verdicts i = none → B.Agreed Cs r.list (.answer r.list i y.1 y.2) →
    w (.inr (.verdict (r.list.at i).attempt (r.list.at i).kit y.1.chal y.2)) s fun z s => Φ (B.note n { r with verdicts := update r.verdicts i (some z.isSome) }) s

theorem Asks.step (m : w.Mono) {gate x Φ s} (h : Asks C Cs Q (fun y => y = x ∧ gate) w Φ B s) : Runs w (fun o s => Φ o.2 s) (B.step C Cs Q gate x) s := by
  have same := h.quiet _ .same
  unfold Book.step
  split
  case h_2 e =>
    split
    · split_ifs with a
      exacts [same, h.key e a]
    · exact same
  case h_1 k e =>
  have hk : B.key ≠ none := by simp [e]
  by_cases hx : Still x
  · obtain ⟨o, a, b⟩ := act_quiet C Cs Q (B := B) gate k hx
    rw [a]; exact h.quiet _ b
  cases x with
  | nonce a known => simp only [act]; split_ifs with c; exacts [same, h.nonce a known hk c]
  | kit κ known => simp only [act]; split_ifs with c; exacts [same, h.kit κ known hk c]
  | commit a split => simp only [act]; split_ifs with c; exacts [h.commit a split hk c.1 c.2.1 c.2.2.1 c.2.2.2, same]
  | plus e l i => exact h.plus e l i
  | list j n msg pairs named =>
    simp only [act]
    split_ifs with c a
    exacts [h.complete j _ named hk (lists_listing c) a, h.quiet _ (.list (lists_listing c) a), same]
  | mask j n i =>
    simp only [act]
    rcases ho : B.lists j n with _ | o
    · exact same
    simp only [Option.elim]
    split
    case h_2 => exact h.quiet _ .close
    case h_1 c hc =>
    split_ifs with a
    swap; · exact h.quiet _ .close
    obtain ⟨rfl, lt⟩ := a
    refine Runs.bind m ((h.mask k j n o c e ho hc lt).mono m fun π s a => ?_)
    rcases π with _ | π
    · exact a
    show Runs w _ (Option.elim (B.records n) _ _) s
    rcases hr : B.records n with _ | r
    · exact a.1 (.inl hr)
    · simp only [Option.elim]
      split_ifs with g
      exacts [a.2 r hr g, a.1 (.inr g)]
  | ask n i =>
    simp only [act]
    rcases hr : B.records n with _ | r
    · exact same
    rcases hy : r.masks i with _ | y
    · simp only [Option.elim, hy]; exact same
    simp only [Option.elim, hy]
    split_ifs with a
    exacts [h.ask n i r y hr hy a.1 a.2, same]
  | _ => exact (hx trivial).elim
/-- **Each call ends in one of the moves,** on all replies. -/
theorem step_next (gate : Prop) (x : Call p) (B : Book p) : Leaves (fun o => Next Cs Q (fun y => y = x ∧ gate) B o.2) (B.step C Cs Q gate x) :=
  Runs.leaves <| Asks.step (Φ := fun B' _ => Next Cs Q _ B B') anyReply_mono
    ⟨fun _ => .quiet, fun a _ _ => .key a, fun _ _ _ a _ => .made a, fun _ _ _ a _ => .made a, fun _ _ _ a b c _ _ => .commit a b c,
      fun _ _ _ _ => .quiet .same, fun _ _ _ _ a b _ => .complete a b,
      fun _ _ _ _ _ _ a b c => (runs_any _).mono anyReply_mono fun π _ _ => match π with
        | none => .quiet .close
        | some _ => ⟨.mask a (by simp [b]) c, fun _ d e _ => .masks a (by simp [b]) c d e⟩,
      fun _ _ _ _ a b c d _ => .ask a b c d⟩
end Book

end OutsideTables
