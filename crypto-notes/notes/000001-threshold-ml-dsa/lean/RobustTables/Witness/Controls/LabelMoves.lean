import RobustTables.Witness.Controls.Late

/-! # Controls: List, later requests, signatures and the opening of a pair, among several signers -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady)
open MoulinTables.Wire.Witness.Controls (oracles drawn picks_early keeps_mapM values_same)
variable {p : Profile} {X : Firm p} {β : Type}

/-- Party `j` has sent on the list `n`, which now stands at `o`. -/
structure Mailed (W W' : X.Held) (j : p.Party) (n : Name) (o : Open p) : Prop where
  named : W'.desk.named = W.desk.named
  key : W'.desk.book.key = W.desk.book.key
  took : W'.desk.book.took = W.desk.book.took
  lists : W'.desk.book.lists = update W.desk.book.lists j (update (W.desk.book.lists j) n (some o))
  marks : ∀ i, i ≠ j → W'.desk.book.mark i = W.desk.book.mark i
  seen : W'.seen = update W.seen j (update (W.seen j) n (some o))
  holds : W'.holds = insert (j, n) W.holds
  rest : W'.answered = W.answered ∧ W'.signed = W.signed ∧ W'.opened = W.opened

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W W' : X.Held} {V : Vault p}
  {j i : p.Party} {n : Name} {o : Open p} {l : Listing p} {c : Chal}
theorem Mailed.setting (h : Mailed W W' j n o) : W'.desk.setting = W.desk.setting := by
  funext ch; simp only [Desk.setting, Desk.at', h.named, h.key]
theorem on_list {f} (hk : W.desk.book.key = some key.pub) (crew : X.Allows (.list j l))
    (h : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      W.desk.book.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, W.desk.book.mark j y = some .free) ∧
      ∀ x ∈ l.positions, W.desk.book.took j x.attempt = x.commit)
    (nx : ∀ a W', Mailed W W' j l.coin { view := { list := l } } →
      ∀ u ∈ (fixed G.rear (Firm.send C C' (W.desk.setting []) (values key V) j (.list l))).support,
        Ends r C C' Q G key P (f (a, some (⟨.list l, u.1⟩, u.2))) (F, W', V)) : Ends r C C' Q G key P (plain (.list j l) >>= f) (F, W, V) := by
  refine ends_sends (j := j) (n := l.coin) rfl crew fun y hy => ?_
  obtain ⟨a, B, e, b₁, b₂, b₃, b₄⟩ : ∃ a B, y = ((some a, B), V) ∧ B.key = W.desk.book.key ∧ B.took = W.desk.book.took ∧
      B.lists = update W.desk.book.lists j (update (W.desk.book.lists j) l.coin (some { view := { list := l } })) ∧
      ∀ i, i ≠ j → B.mark i = W.desk.book.mark i := by
    simp only [Book.step, hk, Book.act, if_pos h] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [vault, lawWith_call] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨_, _, rfl, by simp +contextual [Book.note, Book.send, Book.setMarks, hk]⟩
    · exact ⟨_, _, mem_lawWith_pure.1 hy, by simp +contextual [Book.send, Book.setMarks, hk]⟩
  subst e
  refine ⟨.list l, [], rfl, fun u hu => nx _ _ ?_ u ?_⟩
  · exact ⟨rfl, b₁, b₂, b₃, b₄, by simp [b₃], rfl, rfl, rfl, rfl⟩
  simpa only [Desk.setting, Desk.at', b₁] using hu
theorem on_step {toss D more f} (hk : W.desk.book.key = some key.pub) (ho : W.desk.book.lists j l.coin = some o) (hl : o.view.list = l)
    (hc : Steady G.H key l.msg c) (h : D.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ l.positions.length ∧ 0 < D.length + more)
    {v : View p} (hv : v = ⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(D, more)]⟩)
    (nx : ∀ a W' V', Same V V' → Mailed W W' j l.coin ⟨v, o.chals ++ List.replicate more c, o.chals.length⟩ →
      ∀ u ∈ (fixed G.rear (Firm.send C C' (W.desk.setting (o.chals ++ List.replicate more c)) (values key V) j (.step v))).support,
        Ends r C C' Q G key P (f (a, some (⟨.step v, u.1⟩, u.2))) (F, W', V')) : Ends r C C' Q G key P (plain (.step j l.coin toss D more) >>= f) (F, W, V) := by
  refine ends_sends (j := j) (n := l.coin) rfl trivial fun y hy => ?_
  obtain ⟨a, B, V', e, same, b₁, b₂, b₃, b₄⟩ : ∃ a B V', y = ((some a, B), V') ∧ Same V V' ∧ B.key = W.desk.book.key ∧ B.took = W.desk.book.took ∧
      B.lists = update W.desk.book.lists j (update (W.desk.book.lists j) l.coin (some ⟨v, o.chals ++ List.replicate more c, o.chals.length⟩)) ∧
      ∀ i, i ≠ j → B.mark i = W.desk.book.mark i := by
    simp only [Book.step, hk, Book.act, ho, Option.elim_some, hl, if_pos h] at hy
    generalize (if o.view.steps = [] then toss else o.view.toss) = t at hy hv
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨e, same⟩ := picks_early hc _ h.2.1 z hz
    rw [e, if_neg (by simp)] at hy
    simp only [List.filterMap_replicate, id] at hy
    generalize Book.records _ l.coin = rec at hy
    cases rec with
    | none => exact ⟨_, _, _, mem_lawWith_pure.1 hy, same, by simp +contextual [Book.send, Book.setMarks, hk, hv]⟩
    | some rec =>
      rw [Option.elim_some] at hy
      split at hy
      · obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
        refine ⟨_, _, _, mem_lawWith_pure.1 hy, ?_, by simp +contextual [Book.note, Book.send, Book.setMarks, hk, hv]⟩
        rw [keeps_mapM (fun x r hr => by rw [vault, lawWith_call] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]) _ w hw]
        exact same
      · exact ⟨_, _, _, mem_lawWith_pure.1 hy, same, by simp +contextual [Book.send, Book.setMarks, hk, hv]⟩
  subst e
  refine ⟨.step v, o.chals ++ List.replicate more c, by simp [Desk.note, b₃], fun u hu => nx _ _ _ same ?_ u ?_⟩
  · exact ⟨rfl, b₁, b₂, b₃, b₄, by simp [b₃], rfl, rfl, rfl, rfl⟩
  simpa only [Desk.setting, Desk.at', b₁, values_same same] using hu

theorem on_sign {d ψ f} (ha : W.answered j n = some (d, ψ)) (h : (j, n) ∈ W.holds ∧ i ∈ d.view.list.signers.erase j)
    (nx : Ends r C C' Q G key P (f True) (F, { W with signed := insert (j, i, d, ψ i) W.signed }, V)) :
    Ends r C C' Q G key P (late (.sign j n i) >>= f) (F, W, V) :=
  late_gives trivial (by simp only [stepBy, step, ha, Option.elim_some, if_pos h]; rfl) nx
theorem on_pair {d ψ ψ' f} (h : j ≠ i ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, i, d, ψ) ∈ W.signed) ∧ (i ∈ C ∨ (i, j, d, ψ') ∈ W.signed))
    (nx : Ends r C C' Q G key P (f (some ((G.late (.inr d) : Sym2 p.Party → X.Both) s(j, i)))) (F, { W with opened := insert s(j, i) W.opened }, V)) :
    Ends r C C' Q G key P (late (.pair j i d ψ ψ') >>= f) (F, W, V) := late_gives trivial (by simp only [stepBy, step, if_pos h]; rfl) nx
theorem on_no_pair {d ψ ψ' f} (h : ¬ (j ≠ i ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, i, d, ψ) ∈ W.signed) ∧ (i ∈ C ∨ (i, j, d, ψ') ∈ W.signed)))
    (nx : Ends r C C' Q G key P (f none) (F, W, V)) : Ends r C C' Q G key P (late (.pair j i d ψ ψ') >>= f) (F, W, V) :=
  late_gives trivial (by simp only [stepBy, step, if_neg h]; rfl) nx
theorem on_pads {L : Label p} {e f} (nx : Ends r C C' Q G key P (f (if e ∈ W.opened then some (padsOf G C L e) else none)) (F, W, V)) :
    Ends r C C' Q G key P (late (.pads L e) >>= f) (F, W, V) := late_gives trivial (by simp only [stepBy, step]; split_ifs <;> rfl) nx

/-- Two parties answer a dispute at the heights `h` and `h'`, where the second is shown `ch`, and each signs its sketch toward the other. It gives the two
sketches. -/
def quarrel (a b : p.Party) (n h h' : ℕ) (dl : p.Party → X.Opens) (ch : Chain X.R) : X.Player (X.Both × X.Both) := do
  let x ← late (.dispute a n h dl (0, [], [])); let y ← late (.dispute b n h' dl ch)
  let _ ← late (.sign a n b); let _ ← late (.sign b n a)
  pure ((x.getD 0).2 b, (y.getD 0).2 a)
/-- The request to open the pair on two signed values, and a look at its pad under the label `L`. -/
def unlock (a b : p.Party) (d : X.Dispute) (ψ : X.Both × X.Both) (L : Label p) : X.Player (Option (L.Msg X.R)) := do
  let _ ← late (.pair a b d ψ.1 ψ.2)
  let y ← late (.pads L s(a, b)); pure y
theorem quarrel_ends {a b : p.Party} {o' : Open p} {h' dl ch} (ab : a ≠ b) (keep : ∀ d, (r.label d).view.list = d.view.list)
    (ha : W.seen a n = some o ∧ (a, n) ∈ W.holds ∧ W.answered a n = none ∧ b ∈ o.view.list.signers)
    (hb : W.seen b n = some o' ∧ (b, n) ∈ W.holds ∧ W.answered b n = none ∧ a ∈ o'.view.list.signers ∧ h' ≤ o'.sent)
    (hc : h' = 0 ∨ ch = (W.desk.setting o'.chals).chain C' (bodyView o'.view (h' - 1)) (drawn G.table o'.view) (.ofNat 16 (h' - 1)) b) :
    let d : X.Dispute := ⟨o.view, o.chals, 0, dl⟩; let d' : X.Dispute := ⟨o'.view, o'.chals, h', dl⟩
    Ends r C C' Q G key (fun ψ s => ψ = (sketchesOf r G C d a b, sketchesOf r G C d' b a) ∧ s.2.1.opened = W.opened ∧
      s.2.1.signed = insert (b, a, r.label d', ψ.2) (insert (a, b, r.label d, ψ.1) W.signed)) (quarrel a b n 0 h' dl ch) (F, W, V) := by
  intro d d'
  refine late_gives trivial (dispute_gives ha.1 ⟨ha.2.1, ha.2.2.1, Nat.zero_le _⟩ fun _ => .inl rfl) ?_
  refine late_gives trivial (dispute_gives (o := o') hb.1 ⟨hb.2.1, by simp [ab.symm, hb.2.2.1], hb.2.2.2.2⟩ fun _ => hc) ?_
  refine on_sign (d := r.label d) (ψ := sketchesOf r G C d a) (by simp [ab, d]) ⟨ha.2.1, by simp [keep, d, ab.symm, ha.2.2.2]⟩ ?_
  refine on_sign (d := r.label d') (ψ := sketchesOf r G C d' b) (by simp [d']) ⟨hb.2.1, by simp [keep, d', ab, hb.2.2.2.1]⟩ ?_
  exact ends_pure ⟨rfl, rfl, rfl⟩
/-- Two signatures on one label with different values open the pair. -/
theorem unlock_opens {a b : p.Party} {d ψ} (L : Label p) (ab : a ≠ b) (ne : ψ.1 ≠ ψ.2) (h : (a, b, d, ψ.1) ∈ W.signed ∧ (b, a, d, ψ.2) ∈ W.signed) :
    Ends r C C' Q G key (fun y s => y = some (padsOf G C L s(a, b)) ∧ s(a, b) ∈ s.2.1.opened) (unlock a b d ψ L) (F, W, V) :=
  on_pair ⟨ab, ne, .inr h.1, .inr h.2⟩ (on_pads (ends_pure ⟨if_pos (Set.mem_insert ..), Set.mem_insert ..⟩))
/-- Signatures of two honest ends on different labels open nothing. -/
theorem unlock_shut {a b : p.Party} {d₁ d₂ ψ₁ ψ₂} (d ψ) (L : Label p) (hC : a ∉ C ∧ b ∉ C) (ne : d₁ ≠ d₂) (none : W.opened = ∅)
    (h : W.signed = {(b, a, d₂, ψ₂), (a, b, d₁, ψ₁)}) :
    Ends r C C' Q G key (fun y s => y = .none ∧ s.2.1.opened = ∅) (unlock a b d ψ L) (F, W, V) := by
  refine on_no_pair (fun ⟨ab, _, x, y⟩ => ne ?_) (on_pads (ends_pure ⟨if_neg (by simp [none]), none⟩))
  simp only [h, hC, false_or, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, ab, ab.symm, false_and, or_false, true_and] at x y
  exact x.1.symm.trans y.1

end RobustTables.Witness.Controls
