import OutsideTables.Proof.Wire.Ends.Base
import OutsideTables.Proof.Use.Moves

/-! # The outcomes of one step of the book, under a fixed function in place of the hash -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp Plus KeyTest firstRank)
variable {p : Profile} (H : Bytes → Out) (key : Key)

abbrev Answers (p : Profile) := (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
/-- The function `H` beside the answers. -/
def beside (ans : Answers p) : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (H z, V)
  | .inr z, V => ans z V
/-- The answers on messages. -/
def half : Answers p := fun z V => if Stays z then Vault.answer key z V else .pure (blank z, V)
/-- The steps that stay are the true ones, and the others change nothing but the noise. -/
structure Fair (ans : Answers p) : Prop where
  stays : ∀ z V, Stays z → ans z V = Vault.answer key z V
  still : ∀ z V, ¬ Stays z → ∀ r ∈ (ans z V).support, r.2.items = V.items ∧ r.2.shifts = V.shifts ∧ ((∀ a C s, z ≠ .commit a C s) → r.2 = V)
theorem fair_half : Fair key (half (p := p) key) :=
  ⟨fun _ _ h => if_pos h, fun z V h r e => by rw [half, if_neg h] at e; rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨rfl, rfl, fun _ => rfl⟩⟩
theorem fair_true : Fair key (Vault.answer (p := p) key) := ⟨fun _ _ _ => rfl, fun z V h r e => by
  cases z with
  | commit =>
    obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨rfl, rfl, fun h => (h _ _ _ rfl).elim⟩
  | complete => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e; exact ⟨rfl, rfl, fun _ => rfl⟩
  | mask | verdict => rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨rfl, rfl, fun _ => rfl⟩
  | _ => exact (h rfl).elim⟩
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
/-- A step of the book on the answers `ans`. -/
def stepBy (ans : Answers p) (gate : Prop) (x : Call p) (B : Book p) (V : Vault p) : PMF ((x.Reply × Book p) × Vault p) :=
  lawWith (beside H ans) (Book.step C Cs cap gate x B) V
/-- A step of the book on messages. -/
abbrev stepped := stepBy H C Cs cap (half key)

/-- Only the table of shifts has grown. -/
def Grown (V V' : Vault p) : Prop := V' = { V with shifts := V'.shifts } ∧ ∀ z y, V.shifts z = some y → V'.shifts z = some y
theorem Grown.refl (V : Vault p) : Grown V V := ⟨rfl, fun _ _ e => e⟩
theorem plus_grown {e l i} {V : Vault p} {r} (h : r ∈ (Vault.answer key (.plus e l i) V).support) : Grown V r.2 ∧ r.2.shifts (e, l, i) = some r.1 := by
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  unfold MoulinTables.lookUp at hs
  cases z : V.shifts (e, l, i) with
  | some y => rw [z] at hs; rw [(PMF.mem_support_pure_iff ..).1 hs]; exact ⟨.refl _, z⟩
  | none =>
    rw [z] at hs
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    refine ⟨⟨rfl, fun w y' u => ?_⟩, by simp⟩
    have : w ≠ (e, l, i) := fun a => by simp [a, z] at u
    exact (dif_neg this).trans u
theorem plus_again {e l i y} {V : Vault p} (h : V.shifts (e, l, i) = some y) : Vault.answer key (.plus e l i) V = .pure (y, V) := by
  simp only [Vault.answer, MoulinTables.lookUp, h]; exact PMF.pure_map ..
/-- What Pick gives on the shift `y`. -/
def pickOn (l : Listing p) (i : ℕ) (y : Plus) : Option Pick :=
  let w := (l.at i).commit; let c (t : Fin 16) := take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) ++ w1Encode (p.helpers.candidate key.1.2 w y t)))
  (firstRank fun t => sampleInBall (H (c t))).map fun t => ⟨c t, p.helpers.chosen key.1.2 w y t, sampleInBall (H (c t))⟩
variable {H key} {ans : Answers p}
theorem law_each {β : Type} {n : ℕ} {f : Fin n → Code p β} {v : Fin n → β} {V : Vault p} (h : ∀ i, lawWith (beside H ans) (f i) V = .pure (v i, V)) :
    lawWith (beside H ans) (each n f) V = .pure (v, V) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, V)) (Fin.cons_self_tail v)
theorem law_vault (z : Ask p) (V) : lawWith (beside H ans) (vault z) V = ans z V := lawWith_call ..
/-- The law of Pick: a shift, and then the pick. -/
theorem law_pick (l : Listing p) (e i) (V : Vault p) :
    lawWith (beside H ans) (pick key.pub l e i) V = (ans (.plus e l i) V).map fun r => (pickOn H key l i r.1, r.2) := by
  simp only [pick]
  rw [lawWith_seq, law_vault, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  have hs (z : Bytes) (W : Vault p) : lawWith (beside H ans) (OutsideTables.hash z) W = .pure (H z, W) := lawWith_call ..
  simp only [digest, lawWith_seq, hs, PMF.pure_bind, lawWith_pure]
  rw [law_each (v := fun t => let c := take 48 (H (take 64 (H (take 64 (H key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.helpers.candidate key.1.2 (l.at i).commit r.1 t))); (c, sampleInBall (H c))) fun t => by
      simp only [challengeOf, lawWith_seq, hs, PMF.pure_bind, lawWith_pure]; rfl, PMF.pure_bind]
  simp only [comp_apply, pickOn, show key.pub.1.2 = key.1.2 from rfl]

variable (H key ans)
/-- The outcomes of a call: reply, book and vault. -/
inductive Goes (gate : Prop) (B : Book p) (V : Vault p) : (x : Call p) → x.Reply → Book p → Vault p → Prop
  /-- A refusal that changes nothing. -/
  | refused (x) : Goes gate B V x x.refuse B V
  | known : B.key = some key.pub → Goes gate B V .key (some key.pub) B V
  | key : B.key = none → ¬ B.keyed → Goes gate B V .key (if KeyTest key.2 then some key.pub else none)
      { B with key := if KeyTest key.2 then some key.pub else none, keyed := True } V
  | nonce {a known e n} : B.key ≠ none → .attempt a ∉ B.made → Goes gate B V (.nonce a known) (some e) { B with made := insert (.attempt a) B.made }
      { V with items := { V.items with nonces := update V.items.nonces a n } }
  | kit {κ known e n} : B.key ≠ none → .kit κ ∉ B.made → Goes gate B V (.kit κ known) (some e) { B with made := insert (.kit κ) B.made }
      { V with items := { V.items with kits := update V.items.kits κ n } }
  | commit {a split e V'} : B.key ≠ none → .attempt a ∈ B.made → a ∉ B.committed → B.tries < cap → split.Sums C a →
      (e, V') ∈ (ans (.commit a C split) V).support →
      Goes gate B V (.commit a split) (some e) { B with committed := insert a B.committed, tries := B.tries + 1 } V'
  | plus {e l i y V'} : B.key ≠ none → Grown V V' → V'.shifts (e, l, i) = some y → Goes gate B V (.plus e l i) y B V'
  | order {b x} : B.orders b = none → Goes gate B V (.order b x) True { B with orders := update B.orders b (some x) } V
  | draw {j} : j ∉ Cs → Goes gate B V (.draw j) (some (B.salts j + 1)) (B.drawn j) V
  | join {j b x} : B.orders b = some x → x.Fits → j ∈ x.signers → B.newest j = some (x.salt j) → Goes gate B V (.join j b) True (B.joined j b) V
  | take {j b w s} : b ∈ B.live j → gate → Goes gate B V (.take j b w s) True (B.taken j b w s) V
  | untaken {j b w s} : b ∈ B.live j → ¬ gate → Goes gate B V (.take j b w s) False (B.dropped j b) V
  | drop {j b} : Goes gate B V (.drop j b) True (B.dropped j b) V
  | list {j n msg pairs named l} : l = B.listing j n msg pairs → B.Lists j l → ¬ (B.listed j l).Agreed Cs l (.list l) →
      Goes gate B V (.list j n msg pairs named) (some none) (B.listed j l) V
  | complete {j n msg pairs named l e} : l = B.listing j n msg pairs → B.Lists j l → (B.listed j l).Agreed Cs l (.list l) →
      (e, V) ∈ (ans (.complete l C named) V).support → Goes gate B V (.list j n msg pairs named) (some (some e)) (B.completed j l e named.isSome) V
  | seeds {j n o e} : B.lists j n = some o → o.seeds = none → gate → Goes gate B V (.seeds j n e) True (B.put j n { o with seeds := some e }) V
  /-- A request on an open list fails, and the list is closed. -/
  | failed {x j n o V'} : B.lists j n = some o → Grown V V' → ((∃ e, x = .seeds j n e) ∨ (∃ i, x = .mask j n i) ∨ (∃ i v, x = .«open» j n i v) ∨
      (∃ i, x = .answer j n i) ∨ (∃ i, x = .respond j n i) ∨ ∃ i b, x = .«show» j n i b) → Goes gate B V x x.refuse (B.close j n) V'
  | mask {j n o e π y V'} : B.lists j n = some o → o.seeds = some e → o.picks.length < o.list.positions.length → Grown V V' →
      V'.shifts (e, o.list, o.picks.length) = some y → pickOn H key o.list o.picks.length y = some π →
      (B.records n = none ∨ ¬ (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π)) →
      Goes gate B V (.mask j n o.picks.length) (some none) (B.masked j n o π) V'
  | masks {j n o e π y V' r d} : B.lists j n = some o → o.seeds = some e → o.picks.length < o.list.positions.length → Grown V V' →
      V'.shifts (e, o.list, o.picks.length) = some y → pickOn H key o.list o.picks.length y = some π → B.records n = some r →
      (B.masked j n o π).Agreed Cs o.list (.mask o.list o.picks.length π) →
      (d, V') ∈ (ans (.mask (o.list.at o.picks.length).attempt (o.list.at o.picks.length).kit π.chal) V').support →
      Goes gate B V (.mask j n o.picks.length) (some (some d)) ((B.masked j n o π).note n { r with masks := update r.masks o.picks.length (some (π, d)) }) V'
  | told {j n o i v} : B.lists j n = some o → i < o.picks.length → o.told i = none →
      Goes gate B V (.open j n i v) True (B.put j n { o with told := update o.told i (some v) }) V
  | answer {j n o i π v} : B.lists j n = some o → o.picks[i]? = some π → o.told i = some v → i ∉ o.answered → (i = 0 ∨ i - 1 ∈ o.refused) →
      Goes gate B V (.answer j n i) True (B.answered j n o i π v) V
  | respond {j n o i} : B.lists j n = some o → i ∈ o.answered → Goes gate B V (.respond j n i) True B V
  | refuse {j n o i} : B.lists j n = some o → i ∈ o.answered → i ∉ o.refused → gate →
      Goes gate B V (.show j n i false) True (B.put j n { o with refused := insert i o.refused }) V
  | free {j n o i} : B.lists j n = some o → i ∈ o.answered → i ∉ o.refused → gate → Goes gate B V (.show j n i true) True (B.freed j n o i) V
  | ask {n i r y z} : B.records n = some r → r.masks i = some y → r.verdicts i = none → B.Agreed Cs r.list (.answer r.list i y.1 y.2) →
      (z, V) ∈ (ans (.verdict (r.list.at i).attempt (r.list.at i).kit y.1.chal y.2) V).support →
      Goes gate B V (.ask n i) (some z) (B.note n { r with verdicts := update r.verdicts i (some z.isSome) }) V
  | close {j n} : Goes gate B V (.close j n) True (B.close j n) V
  | spendIn {j y n} : B.In j n y → Goes gate B V (.spend j y) True (B.close j n) V
  | spend {j y} : (∀ n, ¬ B.In j n y) → Goes gate B V (.spend j y) True (B.setMarks j (update (B.mark j) y .spent)) V
  | restart {j} : Goes gate B V (.restart j) True (B.restarted j) V

variable {H key ans C Cs cap}
/-- **Each outcome of a step is one of these.** -/
theorem goes (fair : Fair key ans) {gate} {B : Book p} (hk : ∀ k ∈ B.key, k = key.pub) (x : Call p) (V : Vault p) {o}
    (e : o ∈ (stepBy H C Cs cap ans gate x B V).support) : Goes H key C Cs cap ans gate B V x o.1.1 o.1.2 o.2 := by
  have ret {α : Type} {a : α} {o : α × Vault p} {V} (e : o ∈ (lawWith (beside H ans) (pure a) V).support) : o = (a, V) :=
    (PMF.mem_support_pure_iff ..).1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} {V} (e : o ∈ (lawWith (beside H ans) (f <$> vault z) V).support) :
      ∃ r ∈ (ans z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, law_vault] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have late {z : Ask p} {V} (h : Stays z = false) (c : ∀ a C s, z ≠ .commit a C s) {r} (e : r ∈ (ans z V).support) : ∃ y, r = (y, V) :=
    ⟨r.1, Prod.ext rfl ((fair.still _ _ (by simp [h]) r e).2.2 c)⟩
  have upon {x : Call p} {j n f} (c : (Prop × Book p) → x.Reply × Book p) (h₀ : ∀ B', c (False, B') = (x.refuse, B'))
      (hx : (∃ e, x = .seeds j n e) ∨ (∃ i, x = .mask j n i) ∨ (∃ i v, x = .«open» j n i v) ∨ (∃ i, x = .answer j n i) ∨ (∃ i, x = .respond j n i) ∨
        ∃ i b, x = .«show» j n i b)
      (h : ∀ s B', B.lists j n = some s → f s = some B' → Goes H key C Cs cap ans gate B V x (c (True, B')).1 (c (True, B')).2 V) :
      Goes H key C Cs cap ans gate B V x (c (B.onList j n f)).1 (c (B.onList j n f)).2 V := by
    unfold onList
    rcases a : B.lists j n with _ | s
    · simp only [Option.elim, h₀]; exact .refused _
    · rcases b : f s with _ | B'
      · simp only [Option.elim, b, h₀]; exact .failed a (.refl _) hx
      · simp only [Option.elim, b]; exact h s B' a b
  unfold stepBy Book.step at e
  cases hB : B.key with
  | none =>
    rw [hB] at e
    cases x with
    | key =>
      dsimp only at e
      split_ifs at e with u
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        rw [(PMF.mem_support_pure_iff ..).1 a]; exact .key hB u
    | _ => rw [ret e]; exact .refused _
  | some k =>
    obtain rfl := hk k hB
    have ne : B.key ≠ none := by simp [hB]
    rw [hB] at e
    cases x with
    | key => rw [ret e]; exact .known hB
    | nonce a known =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
        simp only [MoulinTables.Vault.answer,  bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
        obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
        exact .nonce ne u
    | kit κ known =>
      simp only [Book.act] at e
      split_ifs at e with u
      · rw [ret e]; exact .refused _
      · obtain ⟨r, a, rfl⟩ := ask e
        rw [fair.stays _ _ rfl] at a
        obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
        simp only [MoulinTables.Vault.answer,  bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
        obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hs
        exact .kit ne u
    | commit a split =>
      simp only [Book.act] at e
      split_ifs at e with u
      · obtain ⟨r, a, rfl⟩ := ask e; exact .commit ne u.1 u.2.1 u.2.2.1 u.2.2.2 a
      · rw [ret e]; exact .refused _
    | plus κ l i =>
      obtain ⟨r, a, rfl⟩ := ask e
      rw [fair.stays _ _ rfl] at a
      exact .plus ne (plus_grown key a).1 (plus_grown key a).2
    | order b x => rw [ret e]; dsimp only; split_ifs with u; exacts [.order u, .refused _]
    | draw j => rw [ret e]; dsimp only; split_ifs with u; exacts [.refused _, .draw u]
    | join j b =>
      rw [ret e]; dsimp only; split_ifs with u
      · obtain ⟨x, a, b, c, d⟩ := u; exact .join a b c d
      · exact .refused _
    | take j b w s =>
      rw [ret e]; dsimp only
      by_cases u : b ∈ B.live j
      · rw [if_pos u]; split_ifs with g; exacts [.take u g, .untaken u g]
      · rw [if_neg u]; exact .refused _
    | drop j b => rw [ret e]; exact .drop
    | list j n msg pairs named =>
      simp only [Book.act] at e
      split_ifs at e with u w
      · obtain ⟨r, a, rfl⟩ := ask e
        obtain ⟨y, rfl⟩ := late rfl (fun _ _ _ e => by cases e) a
        exact .complete rfl (lists_listing u) w a
      · rw [ret e]; exact .list rfl (lists_listing u) w
      · rw [ret e]; exact .refused _
    | seeds j n c =>
      rw [ret e]; refine upon id (fun _ => rfl) (.inl ⟨_, rfl⟩) fun s B' a b => ?_
      split_ifs at b with u; cases b; exact .seeds a u.1 u.2
    | mask j n i =>
      simp only [Book.act] at e
      rcases ho : B.lists j n with _ | s
      · rw [ho] at e; rw [ret e]; exact .refused _
      rw [ho, Option.elim] at e
      have shut {V'} (g : Grown V V') : Goes H key C Cs cap ans gate B V (.mask j n i) none (B.close j n) V' := .failed ho g (.inr (.inl ⟨_, rfl⟩))
      split at e
      case h_2 => rw [ret e]; exact shut (.refl _)
      case h_1 c hc =>
      split_ifs at e with u
      swap; · rw [ret e]; exact shut (.refl _)
      obtain ⟨rfl, lt⟩ := u
      obtain ⟨t, ht, e⟩ := mem_lawWith_seq.1 e
      rw [law_pick, fair.stays _ _ rfl] at ht
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
      obtain ⟨g₁, g₂⟩ := plus_grown key hy
      dsimp only at e
      rcases hπ : pickOn H key s.list s.picks.length y.1 with _ | π
      · rw [hπ] at e; rw [ret e]; exact shut g₁
      rw [hπ] at e
      change o ∈ (lawWith _ (Option.elim (B.records n) _ _) _).support at e
      rcases hr : B.records n with _ | r
      · rw [hr] at e; rw [ret e]; exact .mask ho hc lt g₁ g₂ hπ (.inl hr)
      · rw [hr, Option.elim] at e
        split_ifs at e with w
        · obtain ⟨d, a, rfl⟩ := ask e
          obtain ⟨d, rfl⟩ := late rfl (fun _ _ _ e => by cases e) a
          exact .masks ho hc lt g₁ g₂ hπ hr w a
        · rw [ret e]; exact .mask ho hc lt g₁ g₂ hπ (.inr w)
    | «open» j n i v =>
      rw [ret e]; refine upon id (fun _ => rfl) (.inr (.inr (.inl ⟨_, _, rfl⟩))) fun s B' a b => ?_
      split_ifs at b with u; cases b; exact .told a u.1 u.2
    | answer j n i =>
      rw [ret e]; refine upon id (fun _ => rfl) (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) fun s B' a b => ?_
      split at b
      · next π v c d => split_ifs at b with u; cases b; exact .answer a c d u.1 u.2
      · cases b
    | respond j n i =>
      rw [ret e]; refine upon id (fun _ => rfl) (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))) fun s B' a b => ?_
      split_ifs at b with u; cases b; exact .respond a u
    | «show» j n i c =>
      rw [ret e]; refine upon id (fun _ => rfl) (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))) fun s B' a b => ?_
      cases c
      · simp only [Bool.false_eq_true, if_false] at b; split_ifs at b with u; cases b; exact .refuse a u.1 u.2.1 u.2.2
      · simp only [if_true] at b; split_ifs at b with u; cases b; exact .free a u.1 u.2.1 u.2.2
    | ask n i =>
      simp only [Book.act] at e
      rcases hr : B.records n with _ | r
      · rw [hr] at e; rw [ret e]; exact .refused _
      rcases hy : r.masks i with _ | y
      · simp only [hr, Option.elim, hy] at e; rw [ret e]; exact .refused _
      simp only [hr, Option.elim, hy] at e
      split_ifs at e with u
      · obtain ⟨z, a, rfl⟩ := ask e
        obtain ⟨z, rfl⟩ := late rfl (fun _ _ _ e => by cases e) a
        exact .ask hr hy u.1 u.2 a
      · rw [ret e]; exact .refused _
    | close j n => rw [ret e]; exact .close
    | spend j y =>
      rw [ret e]; dsimp only
      split
      · next n u => exact .spendIn (.inl u)
      · next n u => exact .spendIn (.inr u)
      · next a b => exact .spend fun n z => z.elim (a n) (b n)
    | restart j => rw [ret e]; exact .restart
/-- An outcome is a move of the book. -/
theorem Goes.next {gate B V x r B' V'} (h : Goes H key C Cs cap ans gate B V x r B' V') : Next Cs cap (fun y => y = x ∧ gate) B B' := by
  cases h with
  | refused | known | plus | respond => exact .quiet .same
  | key a => exact .key a
  | nonce _ a | kit _ a => exact .made a
  | commit _ a b c => exact .commit a b c
  | order a => exact .quiet (.order a)
  | draw a => exact .quiet (.draw a)
  | join a b c d => exact .quiet (.join a b c d)
  | take a b => exact .quiet (.take a ⟨rfl, b⟩)
  | untaken | drop => exact .quiet .drop
  | list _ a b => exact .quiet (.list a b)
  | complete _ a b => exact .complete a b
  | seeds a b c => exact .quiet (.seeds a b ⟨rfl, c⟩)
  | failed | close | spendIn => exact .quiet .close
  | mask a b c _ _ _ d => exact .mask a (by simp [b]) c d
  | masks a b c _ _ _ d e => exact .masks a (by simp [b]) c d e
  | told a b c => exact .quiet (.told a b c)
  | answer a b c d e => exact .quiet (.answer a b c d e)
  | refuse a b c d => exact .quiet (.refuse a b c ⟨rfl, d⟩)
  | free a b c d => exact .quiet (.free a b c ⟨rfl, d⟩)
  | ask a b c d => exact .ask a b c d
  | spend a => exact .quiet (.spend a)
  | restart => exact .quiet .restart

end OutsideTables.Wire.Ends
