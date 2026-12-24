import OutsideTables.Proof.Wire.Ends.Relay.Known

/-! # The relation between the last board with its caller and the translator on the ideal steps, and a message on both sides -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp index)
open MoulinCores (coupled_binds coupled_left coupled_maps coupled_seq)
variable {p : Profile} {R : Rings p} (g : (z : U R) → UV R z) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

/-- What the moves may take for granted. -/
structure Given : Prop where
  (fine : ∃ ε ε', Fine C C' Cs R ε ε') (keeps : Keeps (R := R) C Cs cap key (hashOf g))
  (fake : FakePair) (hand : HandPair) (read : ReadPair) (values : Values)
def flat (V : Vault p) : Vault p := { V with noise := 0 }
structure Tied (s : State R) (Bd : Board R) (M : Notes R) (B : Book p) (V : Vault p) : Prop where
  inv : Inv C Cs cap key s Bd
  book : ∃ ρ, s.desk.book = swap B ρ ∧ Same ρ B.records
  vault : s.vault = flat V
  noise : ∀ n ∈ B.committed, V.noise n = modq (∑ a, s.noise n a).1 ∧ M.image n = image key.1.2 (∑ a, s.noise n a)
  notes : Bd.toNotes = { M with image := Bd.image }
  images : ∀ b J, Bd.jobs b = some J → ∀ i < J.order.attempts, Bd.image (nameOf b i) = image key.1.2 (∑ a, s.noise (nameOf b i) a)
  known : Known Cs key B V.items Bd.settled Bd.released
def Rel (l : State R × Board R) (r : (Desk R × Notes R) × Book p × Vault p) : Prop :=
  r.1.1 = { l.1.desk with book := r.2.1 } ∧ Tied C Cs cap key l.1 l.2 r.1.2 r.2.1 r.2.2
/-- The host of the caller. -/
abbrev last := under' g (board (R := R) C Cs cap (lockForm C Cs True))
/-- Code on both sides, with equal values and related states. -/
abbrev Pair {β : Type} (c : Outer R (β × State R)) (Bd : Board R) (c' : Relay R (β × Desk R × Notes R)) (B : Book p) (V : Vault p) : Prop :=
  Coupled (fun a b => a.1.1 = b.1.1 ∧ Rel C Cs cap key (a.1.2, a.2) (b.1.2, b.2)) 1 0 (lawWith (last g C Cs cap) c Bd) (lawWith (upper g C Cs cap key) c' (B, V))

variable {g C C' Cs cap key} {s : State R} {Bd : Board R} {M : Notes R} {B : Book p} {V : Vault p} {H : Bytes → Out} {gate : Prop}
theorem mem_map {α β : Type} {ν : PMF α} {f : α → β} {μ : PMF β} (e : μ = ν.map f) {a} (h : a ∈ ν.support) : f a ∈ μ.support :=
  e ▸ (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
theorem Tied.pub (t : Tied C Cs cap key s Bd M B V) : ∀ k ∈ B.key, k = key.pub := by obtain ⟨ρ, e, -⟩ := t.book; have := t.inv.1.pub; rwa [e] at this
theorem Tied.loc (t : Tied C Cs cap key s Bd M B V) : B.Local Cs := by obtain ⟨ρ, e, -⟩ := t.book; exact local_swap (e ▸ t.inv.1.loc)
theorem Given.honest (G : Given g C C' Cs cap key) : ∃ a, a ∉ C := by
  obtain ⟨ε, ε', f⟩ := G.fine
  have := f.ok.base.overlap
  simp only [card_univ, Fintype.card_fin] at this
  by_contra u
  have : (univ : Finset p.Helper) ⊆ C := fun a _ => by_contra fun w => u ⟨a, w⟩
  have := (card_le_card this).trans ((card_le_card f.sub).trans_eq f.card)
  simp only [card_univ, Fintype.card_fin] at this
  omega
/-- A batch whose commitments were sent by an honest helper is made and committed. -/
theorem Kept.ready (k : Kept C Cs cap key s) {a b c} (h : s.given b a = some c) {x} (e : s.desk.book.orders b = some x) :
    (∀ n, x.Has b (.attempt n) → n ∈ s.desk.book.committed) ∧ ∀ n, x.Has b (.kit n) → .kit n ∈ s.desk.book.made := by
  obtain ⟨-, -, y, u, -, w⟩ := k.handed a b ((k.given a b).1 (by simp [h]))
  rwa [Option.some.inj (e.symm.trans u)]
theorem Tied.made (G : Given g C C' Cs cap key) (t : Tied C Cs cap key s Bd M B V) : ∀ j l, .list l ∈ B.called j → ∀ y ∈ l.items, y ∈ B.made := by
  obtain ⟨ρ, e, -⟩ := t.book
  obtain ⟨a, ha⟩ := G.honest
  have k := t.inv.1
  intro j l hl y hy
  replace hl : .list l ∈ s.desk.book.called j := by rwa [e]
  obtain ⟨x, u, w⟩ := ((k.loc.listed j l hl).items y hy).1.2.2
  have r := k.ready (k.took j y (.inr ⟨l, hl, .inr hy⟩) x u a ha) u
  rw [show B.made = s.desk.book.made by rw [e]; rfl]
  obtain ⟨i, -, rfl | rfl⟩ := Listing.mem_items.1 hy
  exacts [(k.committed _ (r.1 _ w)).1, r.2 _ w]

/-! ## A step that reads no record -/
theorem answer_flat {y : Ask p} (h : Stays y) (V : Vault p) : half key y (flat V) = (Vault.answer key y V).map fun o => (o.1, flat o.2) := by
  rw [half, if_pos h]
  cases y with
  | commit | complete | mask | verdict => cases h
  | key => simp only [Vault.answer, pure, PMF.pure_map]
  | _ => simp only [Vault.answer, PMF.monad_map_eq_map, PMF.map_comp]; rfl
theorem joint_blind {x : Call p} (hx : Blind x) (hc : ∀ a u, x ≠ .commit a u) (e : gate ↔ B.Lets x) (ρ V) :
    stepped H key C Cs cap gate x (swap B ρ) (flat V) =
      (stepBy H C Cs cap (Vault.answer key) (B.Lets x) x B V).map fun o => ((o.1.1, swap o.1.2 ρ), flat o.2) := by
  have v {α : Type} (y : Ask p) (hy : Stays y) (f : y.Reply → α) : lawWith (beside H (half key)) (f <$> vault y) (flat V) =
      (lawWith (beside H (Vault.answer key)) (f <$> vault y) V).map fun o => (o.1, flat o.2) := by
    rw [lawWith_map, lawWith_map, law_vault, law_vault, answer_flat hy, PMF.map_comp, PMF.map_comp]; rfl
  have u {α : Type} (a : α) : lawWith (beside H (half key)) (pure a) (flat V) =
      (lawWith (beside H (Vault.answer key)) (pure a) V).map fun o => (o.1, flat o.2) := (PMF.pure_map (fun o : α × Vault p => (o.1, flat o.2)) (a, V)).symm
  have : lawWith (beside H (half key)) (Book.step C Cs cap gate x B) (flat V) =
      (lawWith (beside H (Vault.answer key)) (Book.step C Cs cap gate x B) V).map fun o => (o.1, flat o.2) := by
    unfold Book.step
    cases B.key with
    | none => cases x <;> first | exact u _ | (dsimp only; split_ifs; exacts [u _, v _ rfl _])
    | some k =>
      cases x with
      | list | mask | ask => exact hx.elim
      | commit => exact (hc _ _ rfl).elim
      | plus => exact v _ rfl _
      | nonce | kit => simp only [act]; split_ifs; exacts [u _, v _ rfl _]
      | _ => exact u _
  rw [← propext e, stepped, stepBy, step_swap hx, lawWith_map, this, PMF.map_comp]; rfl
theorem Goes.still {x r B' V'} (h : Goes H key C Cs cap (Vault.answer key) gate B V x r B' V') (hc : ∀ a u, x ≠ .commit a u) :
    B'.committed = B.committed ∧ V'.noise = V.noise := by
  cases h with
  | commit => exact (hc _ _ rfl).elim
  | plus _ a | failed _ a | mask _ _ _ a | masks _ _ _ a => exact ⟨rfl, by rw [a.1]⟩
  | _ => exact ⟨rfl, rfl⟩
/-- The relation after a step of the book that is no Commit. -/
theorem Tied.after (t : Tied C Cs cap key s Bd M B V) {B' V' ρ Bd' M'} (i : Inv C Cs cap key (s.after (swap B' ρ) (flat V')) Bd') (a : Same ρ B'.records)
    (b : B'.committed = B.committed ∧ V'.noise = V.noise) (c : Bd'.toNotes = { M' with image := Bd.image }) (d : M'.image = M.image) (e : Bd'.jobs = Bd.jobs)
    (k : Known Cs key B' V'.items Bd'.settled Bd'.released) : Tied C Cs cap key (s.after (swap B' ρ) (flat V')) Bd' M' B' V' := by
  have : Bd'.image = Bd.image := (congrArg Notes.image c :)
  exact ⟨i, ⟨ρ, rfl, a⟩, rfl, by rw [b.1, b.2, d]; exact t.noise, this ▸ c, by rw [e, this]; exact t.images, k⟩

/-! ## A message -/
/-- The number, the position and the release under a label. -/
def lockAt (C : Finset p.Helper) (B : Board R) : Label R → Fp × ℕ × Option (Vec 5 Fq)
  | .mask l i π => (B.number l i π, i, none)
  | .answer l i π v _ => (B.number l i π, i, if B.Passes (l.at i).kit v then some (B.response (l.at i).attempt π.chal) else none)
  | _ => (0, 0, none)
/-- What is settled after a message, on the seeds `e`. -/
def settledBy (C : Finset p.Helper) (Cs : Finset p.Holder) (B : Board R) (j : p.Holder) (l : Label R) (e : Seeds p) : Listing p → Option (Seeds p) :=
  if l = .list l.listing ∧ (l.listing.signers \ Cs).erase j ⊆ B.who l ∧ (B.found C l.listing).isSome then update B.settled l.listing (some e) else B.settled
/-- The message of the last board on the seeds `e`. -/
def lockSent (g : (z : U R) → UV R z) (C : Finset p.Helper) (Cs : Finset p.Holder) (B : Board R) (j : p.Holder) (l : Label R) (e : Seeds p) :
    PMF (l.Msg × Board R) := let y := lockAt C B l
  (lawWith (lower g) (fake C Cs B.desk B.toNotes j l e y.1 (fun s => pure (y.2.2, insert (l.listing, y.2.1, y.2.2.isSome) s)) B.released) ()).map
    fun r => (r.1.1, { B with toNotes := r.1.2.1, released := r.1.2.2, settled := settledBy C Cs B j l e })
theorem last_send {j l} (al : Bd.Allows C Cs cap (.send j l)) : lawWith (last g C Cs cap) (post (.inr (.send j l))) Bd =
    (unif (Seeds p)).bind fun u => lockSent g C Cs Bd j l (l.listing.mix C (Bd.found C l.listing) u) := by
  rw [under_post, fixed_cells, board, if_pos al]
  simp only [lockForm, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  cases l <;> simp only [lockSent, lockAt, settledBy, bind_pure_comp, lawWith_map, PMF.map_comp] <;> rfl
/-- The position that the translator reads off a label. -/
def placeOf : Label R → ℕ | .mask _ i _ | .answer _ i .. => i | _ => 0
/-- The list of a label that may be sent was called, and its position lies in it. -/
theorem called_of {j l} (al : Bd.Allows C Cs cap (.send j l)) (i : Inv C Cs cap key s (joins Bd j l)) : .list l.listing ∈ s.desk.book.called j ∧
    ((∃ l', l = .list l') ∨ ∃ i < l.listing.positions.length, l.position = l.listing.at i) := by
  have up {l'} (h : j ∈ Bd.who l') : j ∈ (joins Bd j l).who l' := by
    simp only [joins, update_apply]; split_ifs with e
    exacts [mem_insert_self .., h]
  have m {l' k π} (h : .mask l' k π ∈ s.desk.book.called j) := i.1.loc.masked j l' k π h
  cases l with
  | list l => exact ⟨(i.2.lists j l).1 (by simp [joins]), .inl ⟨_, rfl⟩⟩
  | mask l k π => exact ⟨(i.2.lists j l).1 (up al.2.1), .inr ⟨k, al.2.2.1, rfl⟩⟩
  | «open» l k π v => have := m ((i.2.masks ..).1 (up al.2.1)); exact ⟨this.1, .inr ⟨k, this.2.1, rfl⟩⟩
  | answer l k π v e => have := m (i.2.opens.1 _ _ _ _ _ (up al.2.1)).1; exact ⟨this.1, .inr ⟨k, this.2.1, rfl⟩⟩
  | respond l k π v =>
    obtain ⟨e, h⟩ := al.2
    have := m (i.1.loc.answered _ _ _ _ _ ((i.2.answers ..).1 ⟨e, up h⟩)).1; exact ⟨this.1, .inr ⟨k, this.2.1, rfl⟩⟩
/-- **A message on both sides,** after the step of the book. -/
theorem sent (G : Given g C C' Cs cap key) {j l e ρ} (al : Bd.Allows C Cs cap (.send j l)) (i : Inv C Cs cap key s (joins Bd j l))
    (bk : s.desk.book = swap B ρ) (sm : Same ρ B.records) (vt : s.vault = flat V)
    (ns : ∀ n ∈ B.committed, V.noise n = modq (∑ a, s.noise n a).1 ∧ M.image n = image key.1.2 (∑ a, s.noise n a))
    (nt : Bd.toNotes = { M with image := Bd.image })
    (im : ∀ b J, Bd.jobs b = some J → ∀ i < J.order.attempts, Bd.image (nameOf b i) = image key.1.2 (∑ a, s.noise (nameOf b i) a))
    (k : Known Cs key B V.items (settledBy C Cs Bd j l e) Bd.released)
    (he : Last Cs M j l → (∃ l', l = .list l') → e = ((B.records l.listing.coin).map (·.seeds)).getD 0)
    (hv : ∀ l' n π v y, l = .answer l' n π v y → ∀ r, B.records l'.coin = some r → r.verdicts n = none) :
    let W : Desk R := { s.desk with book := B }; let n := l.listing.coin
    Coupled (fun a b => a.1 = b.1.1 ∧ Rel C Cs cap key (s, a.2) ((b.1.2.2, b.1.2.1), b.2)) 1 0 (lockSent g C Cs Bd j l e)
      (lawWith (upper g C Cs cap key) (fake C Cs W M j l (((B.records n).map (·.seeds)).getD 0) ((((B.records n).bind (·.masks (placeOf l))).map (·.2)).getD 0)
        (fun W => (fun r => (Option.join r.1, r.2)) <$> both C Cs cap (.ask n (placeOf l)) W) W) (B, V)) := by
  intro W n
  obtain ⟨ε, ε', f⟩ := G.fine
  obtain ⟨cl, ps⟩ := called_of al i
  obtain ⟨v₁, v₂⟩ := (G.values p R C C' Cs cap ε ε' key s _ f i).1 j _ cl
  have who : Bd.who = M.who := (congrArg Notes.who nt :)
  have cd : s.desk.book.called = B.called := by rw [bk]; rfl
  have pub : ∀ k ∈ B.key, k = key.pub := by have := i.1.pub; rwa [bk] at this
  have all (h : Last Cs M j l) (x) (hx : x ∈ l.listing.signers \ Cs) : x ∈ (joins Bd j l).who l := by
    simp only [joins, update_self, who, mem_insert]
    exact or_iff_not_imp_left.2 fun u => h.2 (mem_erase.2 ⟨u, hx⟩)
  have like : Like Bd.desk W l := by
    have a : Like Bd.desk s.desk l := by
      rcases ps with ⟨l', rfl⟩ | ⟨x, lt, a⟩
      exacts [v₁, (v₂ x lt).2.1 l rfl a]
    exact ⟨a.1, fun n b c => by have := a.2.1 n b c; rw [bk] at this; exact this, a.2.2⟩
  -- the record and the number at a complete Mask
  have num {l' x π} (a : B.Agreed Cs l' (.mask l' x π)) (b : l.listing = l') :
      ∃ r, B.records l'.coin = some r ∧ r.list = l' ∧ r.masks x = some (π, Bd.number l' x π) ∧ x < l'.positions.length := by
    subst b
    have c := a j al.1
    obtain ⟨r, u, w⟩ := k.masked j _ x π c
    obtain ⟨d, z⟩ := (k.masks _ r x u).2 π (w.symm ▸ a)
    have lt := (i.1.loc.masked j _ x π (cd ▸ c)).2.1
    refine ⟨r, u, w, ?_, lt⟩
    rw [z, show d = _ from ((k.masks _ r x u).1 _ z).1, w]
    exact congrArg (fun d => some (π, d)) (((v₂ x lt).2.2.1 π).trans (by rw [vt]; rfl)).symm
  have ans {l' x π v y} (h : Last Cs M j l) (a : l = .answer l' x π v y) : B.Agreed Cs l' (.answer l' x π v) ∧ B.Agreed Cs l' (.mask l' x π) := by
    subst a
    have : B.Agreed Cs l' (.answer l' x π v) := fun z hz => cd ▸ (i.2.answers ..).1 ⟨y, all h z hz⟩
    exact ⟨this, fun z hz => cd ▸ (i.1.loc.answered _ _ _ _ _ (cd ▸ this z hz)).1⟩
  let Φ (a : Set (Listing p × ℕ × Bool) × Unit) (b : Desk R × Book p × Vault p) : Prop := b.1 = { s.desk with book := b.2.1 } ∧ b.2.2 = V ∧
    b.2.1.committed = B.committed ∧ (∃ ρ, s.desk.book = swap b.2.1 ρ ∧ Same ρ b.2.1.records) ∧ Known Cs key b.2.1 V.items (settledBy C Cs Bd j l e) a.1
  have c := G.fake p R C Cs _ _ _ _ _ _ _ _ (ownOf g) (lower g) (upper g C Cs cap key) Bd.desk W M Bd.image j l e _ (lockAt C Bd l).1
    ((((B.records n).bind (·.masks (placeOf l))).map (·.2)).getD 0)
    (fun s => pure ((lockAt C Bd l).2.2, insert (l.listing, (lockAt C Bd l).2.1, (lockAt C Bd l).2.2.isSome) s))
    (fun W => (fun r => (Option.join r.1, r.2)) <$> both C Cs cap (.ask n (placeOf l)) W) Bd.released W () (B, V) Φ
    (owns_lower g) (owns_upper g C Cs cap key) like he ?_ ⟨rfl, rfl, rfl, ⟨ρ, bk, sm⟩, k⟩ ?_
  · rw [← nt] at c
    rw [lockSent, ← PMF.map_id (lawWith (upper g C Cs cap key) _ _)]
    refine Coupled.map (c.mono (fun a b ⟨d₁, d₂, ⟨d₃, d₄, d₅, d₆, d₇⟩, d₈⟩ => ⟨d₁, d₃, ?_⟩) le_rfl le_rfl)
    dsimp only [id] at d₃ d₄ d₅ d₆ d₇ ⊢
    have gv : Bd.given = M.given := (congrArg Notes.given nt :)
    refine ⟨G.keeps.core s _ _ i ?_, d₆, by rw [d₄, vt], by rw [d₄, d₅, d₈]; exact ns, by rw [d₂], by rw [d₂]; exact im, by rw [d₄]; exact d₇⟩
    simp only [core, joins, d₂, who, gv]; rw [d₈]
  · rintro h (⟨l', x, π, rfl⟩ | ⟨l', x, π, v, y, rfl⟩)
    · obtain ⟨r, a, -, b, -⟩ := num (l' := l') (x := x) (π := π) (fun z hz => cd ▸ (i.2.masks ..).1 (all h z hz)) rfl
      simp only [lockAt, n, Label.listing, placeOf, a, Option.bind_some, b, Option.map_some, Option.getD_some]
    · obtain ⟨r, a, -, b, -⟩ := num (ans h rfl).2 rfl
      simp only [lockAt, n, Label.listing, placeOf, a, Option.bind_some, b, Option.map_some, Option.getD_some]
  · rintro h ⟨l', x, π, y, hl⟩
    generalize hw : (((B.records n).bind (·.masks (placeOf l))).map (·.2)).getD 0 = w at hl
    subst hl
    obtain ⟨a₁, a₂⟩ := ans h rfl
    obtain ⟨r, a, rfl, b, lt⟩ := num a₂ rfl
    obtain rfl : Bd.number r.list x π = w := by
      simpa only [n, Label.listing, placeOf, a, Option.bind_some, b, Option.map_some, Option.getD_some] using hw
    obtain ⟨u₁, -, -, u₂, u₃⟩ := v₂ x lt
    obtain ⟨k₀, hk⟩ : ∃ k₀, B.key = some k₀ := by
      obtain ⟨ν, z⟩ := Option.ne_none_iff_exists'.1 (i.1.committed _ u₁).2.1
      have := (i.1.named _ ν z).1; rw [bk] at this; exact Option.ne_none_iff_exists'.1 this
    have z : Vault.answer key (.verdict (r.list.at x).attempt (r.list.at x).kit π.chal (Bd.number r.list x π)) V =
        .pure ((lockAt C Bd (.answer r.list x π (Bd.number r.list x π) y)).2.2, V) := by
      have e₁ : Bd.Passes (r.list.at x).kit (Bd.number r.list x π) ↔ _ := u₂ _
      have e₂ : Bd.response (r.list.at x).attempt π.chal = _ := u₃ _
      have e₃ : V.noise (r.list.at x).attempt = _ := (ns _ (by rw [bk] at u₁; exact u₁)).1
      simp only [Vault.answer, lockAt, e₁, e₂, vt, e₃]; rfl
    rw [lawWith_pure, lawWith_map]
    erw [law_both g (.ask r.list.coin x) W V pub]
    simp only [ideal', stepBy, Book.step, W, hk, act, a, Option.elim, b, hv _ _ _ _ _ rfl r a, a₁, and_self, if_true, lawWith_map]
    erw [law_vault, z]
    simp only [PMF.pure_map]
    refine .pure ⟨rfl, rfl, rfl, rfl, ⟨ρ, bk, fun m => (sm m).trans ?_⟩, k.asking _ a b (hv _ _ _ _ _ rfl r a) a₁⟩
    rw [note_records]; split_ifs with q
    · simp [q, a]
    · rfl

end OutsideTables.Wire.Ends
