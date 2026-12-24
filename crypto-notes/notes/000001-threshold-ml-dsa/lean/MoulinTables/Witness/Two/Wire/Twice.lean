import MoulinTables.Witness.Two.Wire.Controls
import MoulinTables.Witness.Two.Wire.Run.Hosts
import MoulinTables.Witness.Two.Wire.Rings
import MoulinTables.Witness.Two.Steps
import MoulinTables.Witness.Two.Rows
import MoulinTables.Witness.Steady

/-! # Played with no honest garbler: one attempt is answered twice -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness.Controls
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (Steady)
open Two.Witness (Same made fresh few ends_pick one_ok large)
open MoulinTables.Honest (only_bind only_map only_call only_each)
variable {p : Profile} {R : Rings p} {α β : Type} (Q : ℕ) (g : (z : Table R) → z.Val) (H : Bytes → Out) (key : Key)

/-- Each end of the program, in the game with no corrupt party, meets `P`. -/
def Ends (P : α → Desk R × Vault p → Prop) (c : Player R α) (s : Desk R × Vault p) : Prop :=
  ∀ r ∈ (lawWith (wire H g key ∅ ∅ Q) c s).support, P r.1 r.2
variable {Q g H key} {P : β → Desk R × Vault p → Prop} {W : Desk R} {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal}
theorem ends_pure {a : β} {s} (h : P a s) : Ends Q g H key P (pure a) s := fun r hr => by rw [mem_lawWith_pure.1 hr]; exact h
theorem ends_seq {x : Player R α} {f : α → Player R β} {s} (h : Ends Q g H key (fun a s => Ends Q g H key P (f a) s) x s) :
    Ends Q g H key P (x >>= f) s := fun r hr => let ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr; h y hy r hr
theorem ends_then {T : α → Desk R × Vault p → Prop} {x : Player R α} {f : α → Player R β} {s} (h : Ends Q g H key T x s)
    (nx : ∀ a W V, T a (W, V) → Ends Q g H key P (f a) (W, V)) : Ends Q g H key P (x >>= f) s := ends_seq fun r hr => nx _ _ _ (h r hr)
theorem ends_peek {z : Hash R} {f : z.Val → Player R β} {s} (h : Ends Q g H key P (f (g (.hash z))) s) : Ends Q g H key P (peek z >>= f) s :=
  ends_seq fun r hr => by rw [wire_hash] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
theorem ends_quiet {x : Call p} {f} (ha : W.Admits x) (q : ∀ B r, (W.note (fun _ => {}) B x r).2 = none)
    (h : ∀ y ∈ (lawWith (faint H key) (Book.step ∅ ∅ Q x W.book) V).support,
      Ends Q g H key P (f (y.1.1, none)) ((W.note (fun _ => {}) y.1.2 x y.1.1).1, y.2)) : Ends Q g H key P (relay' x >>= f) (W, V) :=
  ends_seq fun r hr => by rw [wire_quiet _ _ _ _ _ _ _ _ _ ha q] at hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h y hy
theorem acts {B : Book p} {F} (h : B.key = some key.pub) (x : Call p) : Book.step ∅ F Q x B = B.act ∅ F Q key.pub x := by simp only [Book.step, h]
theorem on_key {f} (hk : KeyTest key.2) (nx : ∀ r, Ends Q g H key P (f r) ({ book := { key := some key.pub, keyed := True } }, V)) :
    Ends Q g H key P (relay' .key >>= f) ({}, V) := ends_quiet trivial (fun _ _ => rfl) fun y hy => by
  simp only [Book.step, if_neg id, mem_lawWith_map, vault, lawWith_call, faint, Stays, if_true, Vault.answer, if_pos hk, pure, PMF.mem_support_pure_iff] at hy
  obtain ⟨_, rfl, rfl⟩ := hy
  exact nx _
theorem on_made {x : Call p} {y f} (hx : (∃ a k, x = .attempt a k ∧ y = .attempt a) ∨ ∃ n, x = .coin n ∧ y = .coin n)
    (h : W.book.key = some key.pub ∧ y ∉ W.book.made) (nx : ∀ r V', Ends Q g H key P (f r) ({ W with book := made y W.book }, V')) :
    Ends Q g H key P (relay' x >>= f) (W, V) := by
  rcases hx with ⟨a, k, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  all_goals
    refine ends_quiet trivial (fun _ _ => rfl) fun y hy => ?_
    simp only [acts h.1, Book.act, if_neg h.2] at hy
    obtain ⟨r, -, rfl⟩ := mem_lawWith_map.1 hy
    exact nx _ _
theorem on_hold {y f} (h : W.book.key = some key.pub ∧ j ∈ p.preparers ∧ y ∈ W.book.made ∧ W.book.mark j y = none) (nx : ∀ r N, Ends Q g H key P (f r)
      ({ W with book := W.book.setMarks j (update (W.book.mark j) y (some (fresh y))), named := N }, V)) :
    Ends Q g H key P (relay' (.hold j y) >>= f) (W, V) := ends_quiet trivial (fun _ _ => rfl) fun r hr => by
  simp only [acts h.1, Book.act, sdiff_empty, if_pos h.2] at hr
  rw [mem_lawWith_pure.1 hr]
  cases y <;> exact nx _ _
theorem on_take {a f} (h : W.book.key = some key.pub ∧ (j, a) ∈ W.committed ∧ W.book.mark j (.attempt a) = some .waits ∧ a ∈ W.book.committed)
    (nx : ∀ r, Ends Q g H key P (f r) ({ W with book := { W.book.setMarks j (update (W.book.mark j) (.attempt a) (some .free)) with
      took := update W.book.took j (update (W.book.took j) a 0) } }, V)) :
    Ends Q g H key P (relay' (.take j a 0) >>= f) (W, V) := ends_quiet h.2.1 (fun _ _ => rfl) fun r hr => by
  simp only [acts h.1, Book.act, if_pos h.2.2] at hr
  rw [mem_lawWith_pure.1 hr]; exact nx _
theorem on_commit {a f} (h : W.book.key = some key.pub ∧ W.Waits j a ∧ .attempt a ∈ W.book.made ∧ a ∉ W.book.committed ∧ W.book.tries < Q ∧
      ((W.at' (some (.attempt a))).split ∅ a).Sums ∅ a) (nx : ∀ r, Ends Q g H key P (f r)
      ({ W with book := { W.book with committed := insert a W.book.committed, tries := W.book.tries + 1 }, committed := insert (j, a) W.committed }, V)) :
    Ends Q g H key P (play (.inr (.commit j a)) >>= f) (W, V) := ends_seq fun r hr => by
  rw [play, lawWith_call] at hr
  simp only [wire, move, if_pos h.2.1, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨_, hy, hr⟩ := hr
  rw [fixed_beside, acts h.1] at hy
  simp only [Book.act, if_pos h.2.2] at hy
  obtain ⟨y, hz, rfl⟩ := mem_lawWith_map.1 hy
  simp only [Set.mem_insert_iff, true_or, if_true, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨_, -, _, -, hr⟩ := hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact nx _
theorem no_keys (none : ∀ a, R.garblers a = ∅) (m : Named R) (s a j b) : m.bunch ∅ ∅ s a j b = 0 := funext fun _ => if_neg (by simp [none])
theorem on_show (none : ∀ a, R.garblers a = ∅) {n i f} {o : Open p} (h : W.book.key = some key.pub ∧ W.book.lists j n = some o ∧ i < o.sent)
    (nx : ∀ r, Ends Q g H key P (f r) ({ W with book := (W.book.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt) }, V)) :
    Ends Q g H key P (play (.inr (.show j n i 0)) >>= f) (W, V) := ends_seq fun r hr => by
  rw [wire_show, show W.sentAt j n i = some (attemptAt o.view i) by simp [Desk.sentAt, h.2.1, h.2.2], Option.elim_some, if_pos (no_keys none ..).symm,
    acts h.1] at hr
  simp only [Book.act, h.2.1, h.2.2, mem_univ, true_or, and_self, if_true, lawWith_pure, PMF.pure_map] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nx _

theorem faint_pick (hc : Steady H key l.msg c) (toss : Toss) {i : ℕ} (hi : i < l.positions.length) (V : Vault p) :
    ∀ r ∈ (lawWith (faint H key) (pick key.pub l toss i) V).support, r.1 = some c ∧ Same V r.2 := by
  have e {α : Type} (x : Code p α) (h : Only (fun | .inl _ => True | .inr x => Stays x) x) (V : Vault p) :
      lawWith (faint H key) x V = lawWith (Two.Witness.beside H key) x V := by
    induction x generalizing V with
    | ret a => rfl
    | draw l k ih => exact bind_congr_support _ fun b hb => ih b (h b hb) V
    | ask x k ih =>
      have e : faint H key x V = Two.Witness.beside H key x V := by cases x; exacts [rfl, if_pos h.1]
      change (faint H key x V).bind _ = (Two.Witness.beside H key x V).bind _
      rw [e]; exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
  rw [e]
  · exact ends_pick hc toss hi
  · unfold pick
    split
    · trivial
    · exact only_bind (only_call rfl) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_map _ (only_call trivial)) fun _ =>
        only_map _ (only_each fun _ => only_map _ (only_bind (only_map _ (only_call trivial)) fun _ => only_bind (only_map _ (only_call trivial)) fun _ => trivial))
theorem faint_picks (hc : Steady H key l.msg c) (toss : Toss) (f : Option Chal → α) (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) (V : Vault p) :
    ∀ r ∈ (lawWith (faint H key) (is.mapM fun i => f <$> pick key.pub l toss i) V).support, r.1 = is.map (fun _ => f (some c)) ∧ Same V r.2 := by
  induction is generalizing V with
  | nil => intro r hr; rw [List.mapM_nil] at hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, .refl _⟩
  | cons i is ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨_, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, b⟩ := faint_pick hc toss (hi i (by simp)) V y hy
    obtain ⟨d, e⟩ := ih (fun i h => hi i (by simp [h])) _ z hz
    rw [mem_lawWith_pure.1 hr]; exact ⟨by simp [a, d], b.trans e⟩

abbrev Mail (R : Rings p) := ((p.Party → R.K) × (Fin 16 → Body R)) × Bare R
def coinOf : Option (Message R) → R.K × R.K | some ⟨.list _, m, _⟩ => m | _ => 0
def mailOf : Option (Message R) → Mail R | some ⟨.step _, m⟩ => m | _ => 0
def answerOn (j : p.Party) (l : Listing p) (toss : Toss) : Player R (View p × Mail R) := do
  pure (⟨l, toss, [l.positions.length]⟩, mailOf (← relay' (.step j l.coin toss l.positions.length)).2)
/-- List, and Answer on all positions under the coin that shows. It gives the view and the message. -/
def serveOn (j : p.Party) (l : Listing p) : Player R (View p × Mail R) := do answerOn j l (invFun R.enc (coinOf (← relay' (.list j l)).2))
/-- Opens the body of position `i` and its lock, with the key `ξ` that the message names and zero as each other key. -/
def openAt (j : p.Party) (r : View p × Mail R) (i : Fin 16) : Player R (Vec 5 Fq) := do
  let b : Body R × Vec 5 Fq ← peek (.body r.1 i j (r.2.1.1 j, (List.range i).map fun _ => 0))
  let lock : Vec 5 Fq ← peek (.lock r.1 i j 0)
  pure (r.2.2.1 i - b.2 - lock)
/-- What the two calls leave. -/
structure Served (g : (z : Table R) → z.Val) (key : Key) (j : p.Party) (l : Listing p) (c : Chal) (W : Desk R) (V : Vault p) (r : View p × Mail R)
    (s : Desk R × Vault p) : Prop where
  same : Same V s.2
  desk : s.1.book.key = W.book.key ∧ s.1.book.took = W.book.took
  view : r.1 = ⟨l, V.coins l.coin, [l.positions.length]⟩
  message : ∃ W', r.2 = sentAt g ∅ ∅ (jobAt key W' V (List.replicate l.positions.length c) 0) j (.step r.1)
  list : s.1.book.lists j l.coin = some ⟨r.1, l.positions.length⟩
  marks : ∀ y, s.1.book.mark j y = if y = .coin l.coin then some .spent else if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin)
    else W.book.mark j y
/-- The tests of List. -/
def Listable (B : Book p) (j : p.Party) (l : Listing p) : Prop :=
  l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions.map (·.attempt) ≠ [] ∧ (l.positions.map (·.attempt)).length ≤ 16 ∧
    (l.positions.map (·.attempt)).Nodup ∧ B.mark j (.coin l.coin) = some .free ∧
    ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit
theorem on_list {f} (hk : W.book.key = some key.pub) (h : Listable W.book j l) (nx : ∀ r B, B.key = W.book.key → B.took = W.book.took →
      B.lists = update W.book.lists j (update (W.book.lists j) l.coin (some { view := { list := l } })) → B.mark = update W.book.mark j (fun y =>
        if y = .coin l.coin then some .spent else if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin) else W.book.mark j y) →
      Ends Q g H key P (f (r, some ⟨.list l, sentAt g ∅ ∅ (jobAt key { W with book := B } V [] 0) j (.list l)⟩)) ({ W with book := B }, V)) :
    Ends Q g H key P (relay' (.list j l) >>= f) (W, V) := by
  refine ends_seq fun u hu => ?_
  rw [wire_call _ _ _ _ _ _ (.list j l) _ _ trivial] at hu
  obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨r, B, e, b⟩ : ∃ r B, y = ((some r, B), V) ∧ B.key = W.book.key ∧ B.took = W.book.took ∧
      B.lists = update W.book.lists j (update (W.book.lists j) l.coin (some { view := { list := l } })) ∧ B.mark = update W.book.mark j fun y =>
        if y = .coin l.coin then some .spent else if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin) else W.book.mark j y := by
    unfold Listable at h
    simp only [acts hk, Book.act, if_pos h] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [vault, lawWith_call] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      clear hu hy hz
      refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
      simp only [Book.note, Book.send, Book.setMarks]; congr!
    · clear hu
      refine ⟨_, _, mem_lawWith_pure.1 hy, rfl, rfl, rfl, ?_⟩
      simp only [Book.send, Book.setMarks]; congr!
  subst e
  simp only [Desk.note, Option.elim_some, Desk.picks, lawWith_pure, PMF.pure_map] at hu
  rw [(PMF.mem_support_pure_iff _ _).1 hu]
  exact nx _ B b.1 b.2.1 b.2.2.1 b.2.2.2
theorem on_step {f : Option Unit × Option (Message R) → Player R β} (hc : Steady H key l.msg c) (hk : W.book.key = some key.pub) (ho : W.book.lists j l.coin = some { view := { list := l } })
    (pos : 0 < l.positions.length) (toss : Toss) (nx : let v : View p := ⟨l, toss, [l.positions.length]⟩; ∀ B V', Same V V' → B.key = W.book.key →
      B.took = W.book.took → B.lists = update W.book.lists j (update (W.book.lists j) l.coin (some ⟨v, l.positions.length⟩)) → B.mark = W.book.mark →
      Ends Q g H key P (f (some (), some ⟨.step v, sentAt g ∅ ∅ (jobAt key { W with book := B } V (List.replicate l.positions.length c) 0) j (.step v)⟩))
        ({ W with book := B }, V')) : Ends Q g H key P (relay' (.step j l.coin toss l.positions.length) >>= f) (W, V) := by
  refine ends_seq fun u hu => ?_
  rw [wire_call _ _ _ _ _ _ (.step j l.coin _ _) _ _ trivial] at hu
  obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  let v : View p := ⟨l, toss, [l.positions.length]⟩
  obtain ⟨B', V', e, s₁, d₁, d₂, d₃, d₄⟩ : ∃ B' V', y = ((some (), B'), V') ∧ Same V V' ∧ B'.key = W.book.key ∧ B'.took = W.book.took ∧
      B'.lists = update W.book.lists j (update (W.book.lists j) l.coin (some ⟨v, l.positions.length⟩)) ∧ B'.mark = W.book.mark := by
    simp only [acts hk, Book.act, ho, Option.elim_some, zero_add, le_refl, pos, and_self, if_true, List.nil_append] at hy
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨a, b⟩ := faint_picks hc _ id (List.range' 0 l.positions.length) (fun i hi => by simpa using hi) V z (by simpa only [id_map] using hz)
    rw [a, if_neg (by simp)] at hy
    refine ⟨_, _, mem_lawWith_pure.1 hy, b, ?_⟩
    cases Book.records _ l.coin
    · simp [Book.send, v]
    · simp only [Option.elim_some]; split_ifs <;> simp [Book.send, Book.note, v]
  subst e
  simp only [Desk.note, d₃, update_self, Option.map_some, Option.elim_some, Desk.picks, d₁, hk] at hu
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨a, b⟩ := faint_picks hc _ (·.getD 0) _ (fun i hi => by simpa [v] using hi) _ z hz
  have s := s₁.trans b
  convert nx B' z.2 s d₁ d₂ d₃ d₄ using 6
  simp only [a, jobAt, values, s.1, s.2, v, List.sum_singleton, Option.getD_some, List.map_const', List.length_range]
theorem on_serve (enc : Injective R.enc) (hc : Steady H key l.msg c) (hk : W.book.key = some key.pub) (hS : l.signers = {j}) (h : Listable W.book j l) :
    Ends Q g H key (Served g key j l c W V) (serveOn j l) (W, V) := by
  refine on_list hk h fun r B b₁ b₂ b₃ b₄ => ?_
  have : invFun R.enc (coinOf (some ⟨.list l, sentAt g ∅ ∅ (jobAt key { W with book := B } V [] 0) j (.list l)⟩)) = V.coins l.coin := by
    refine (congrArg _ ?_).trans (leftInverse_invFun enc _)
    simp [coinOf, sentAt, padded, streamsAt, Label.gather, term, hS, Points.weight, Points.fill, Points.phi, values, jobAt]
  show Ends Q g H key _ (answerOn j l _) _
  rw [this]
  refine on_step hc (b₁.trans hk) (by simp [b₃]) (List.length_pos_iff.2 fun e => h.2.2.2.1 (by rw [e]; rfl)) _ fun B' V' s d₁ d₂ d₃ d₄ => ?_
  exact ends_pure ⟨s, ⟨d₁.trans b₁, d₂.trans b₂⟩, rfl, ⟨_, rfl⟩, by simp [d₃], fun y => by simp only [d₄, b₄, update_self]⟩
theorem on_open (none : ∀ a, R.garblers a = ∅) (hf : p.f = 0) (hT : p.T = 1) (hS : l.signers = {j}) {r s s'} {i : Fin 16} (h : Served g key j l c W V r s)
    (hi : i.val < l.positions.length) {f} (nx : Ends Q g H key P (f ((V.attempts (attemptAt r.1 i)).mask + scale c (modq key.2.1))) s') :
    Ends Q g H key P (openAt j r i >>= f) s' := by
  obtain ⟨v, m⟩ := r
  obtain rfl : v = _ := h.view
  obtain ⟨W', e⟩ := h.message
  dsimp only at e
  subst e
  simp only [openAt, bind_assoc, pure_bind]
  refine ends_peek (ends_peek ?_)
  convert nx using 2
  have rel : Released (⟨l, V.coins l.coin, [l.positions.length]⟩ : View p) i := by simp [Released, sent, hi]
  have gate : (sentAt g ∅ ∅ (jobAt key W' V (List.replicate l.positions.length c) 0) j (.step ⟨l, V.coins l.coin, [l.positions.length]⟩)).1.1 j =
      (g (.coinKeys l.coin) j).1 := by
    simp [sentAt, padded, streamsAt, Label.gather, term, hS, Points.weight, Points.fill, Points.phi, values, jobAt, Named.gateKey, secretsAt]
  rw [gate]
  simp only [sentAt, bareAt, streamsAt, streamAt, if_pos rel, Prod.snd_add, Prod.fst_add, Pi.add_apply, Setting.chain, Setting.bunch, no_keys none]
  refine (congrArg (· - _) (add_sub_cancel_right _ _)).trans ((add_sub_cancel_right _ _).trans (funext fun t => ?_))
  have one : p.T - p.f = 1 := by omega
  have u : (univ : Finset (Fin (p.T - p.f))) = {⟨0, by omega⟩} := eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun s _ => Fin.ext (by have := s.2; omega)⟩
  simp only [Setting.response, response, u, sum_singleton, Points.weight, erase_singleton, prod_empty, one_mul, Points.fill, Points.phi, mul_one, sum_empty,
    add_zero, jobAt, Desk.setting, List.getD_replicate _ hi, values]
  rw [sum_eq_single_of_mem t (by simp [one, Nat.mod_one]) fun k hk ne => absurd (Fin.ext (by simpa [one] using (mem_filter.1 hk).2.1)) ne]
  rfl

/-! ## The play -/
variable {R : Rings (few 0)}
def firstList (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 0, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩
def secondList (msg : Bytes) : Listing (few 0) := ⟨{0}, msg, 1, [⟨1, 0, 1⟩]⟩
/-- The key, two coins and two attempts with their Commits. Then two lists on attempt 1, with a showing of zero at position 0 between them. It gives the
difference of what opens for this attempt. -/
def twice (msg msg' : Bytes) : Player R (Vec 5 Fq) := do
  let _ ← relay' .key; let _ ← relay' (.coin 0); let _ ← relay' (.coin 1); let _ ← relay' (.attempt 0 0); let _ ← relay' (.attempt 1 0)
  let _ ← relay' (.hold 0 (.coin 0)); let _ ← relay' (.hold 0 (.coin 1)); let _ ← relay' (.hold 0 (.attempt 0)); let _ ← relay' (.hold 0 (.attempt 1))
  let _ ← play (.inr (.commit 0 0)); let _ ← play (.inr (.commit 0 1)); let _ ← relay' (.take 0 0 0); let _ ← relay' (.take 0 1 0)
  let r ← serveOn 0 (firstList msg); let b ← openAt 0 r 1
  let _ ← play (.inr (.show 0 0 0 0))
  let r' ← serveOn 0 (secondList msg'); let b' ← openAt 0 r' 0
  pure (b - b')
/-- All premises on rings and roles hold but the one on the number of garblers. -/
def OkButGarblers (R : Rings p) (ε : ℝ) : Prop := ∃ G, Rings.Ok { R with garblers := G } ε
/-- **Played with `f` garblers, at `f = 0`.** One holder signs alone, nobody garbles, and two messages have the challenges `c` and `c'`. In the game on messages each run
gives `c s₁ - c' s₁`, whatever the verdicts are. -/
theorem garblers_played {ε : ℝ} {g : (z : Table R) → z.Val} {msg msg' : Bytes} {c' : Chal} (hR : OkButGarblers R ε) (none : ∀ a, R.garblers a = ∅)
    (hk : KeyTest key.2) (hc : Steady H key msg c) (hc' : Steady H key msg' c') : (few 0).Ok ∧
    ∀ r ∈ (fixed (oracles H g) (played ∅ ∅ 2 key (twice msg msg'))).support, r.1 = modq (scale c key.2.1) - modq (scale c' key.2.1) := by
  obtain ⟨G, hR⟩ := hR
  have sums (m : Named R) (a : Name) : (m.split ∅ a).Sums ∅ a := by
    have u : (univ : Finset (few 0).Party) = {0} := by decide
    have a₁ : R.pr₁ 1 = 1 := hR.linear.2.1
    have a₂ : R.pr₂ 1 = 1 := hR.linear.2.2.2
    exact ⟨fun i => by simp [Named.split, u, Points.weight, Points.phi, a₁], fun i => by simp [Named.split, u, Points.weight, Points.phi, a₂]⟩
  refine ⟨one_ok, ?_⟩
  rw [fixed_played]
  show Ends 2 g H key (fun z _ => z = _) _ _
  unfold twice
  refine on_key hk fun _ => ?_
  iterate 2 refine on_made (.inr ⟨_, rfl, rfl⟩) (by simp [made]) fun _ _ => ?_
  iterate 2 refine on_made (.inl ⟨_, _, rfl, rfl⟩) (by simp [made]) fun _ _ => ?_
  iterate 4 refine on_hold (by simp [made, Book.setMarks]) fun _ _ => ?_
  iterate 2 refine on_commit (by simp [made, Book.setMarks, Desk.Waits, fresh, sums]) fun _ => ?_
  iterate 2 refine on_take (by simp [made, Book.setMarks, fresh]) fun _ => ?_
  refine ends_then (on_serve (l := firstList msg) hR.enc hc rfl rfl (by simp [Listable, firstList, made, Book.setMarks, fresh])) fun r W₁ V₁ s => ?_
  refine on_open none rfl rfl rfl s (by simp [firstList]) ?_
  refine on_show none ⟨s.desk.1, s.list, two_pos⟩ fun _ => ?_
  have m := s.marks; have t := s.desk.2; have hv := s.view
  dsimp only at m t
  refine ends_then (on_serve (l := secondList msg') hR.enc hc' s.desk.1 rfl (by
    simp [Listable, secondList, firstList, Book.leave, Book.setMarks, m, t, hv, made, fresh])) fun r' W₂ V₂ s' => ?_
  refine on_open none rfl rfl rfl s' (by simp [secondList]) (ends_pure ?_)
  have same := s.same.1
  dsimp only at same
  simp only [hv, s'.view, same, attemptAt, firstList, secondList, modq_scale]
  exact add_sub_add_left_eq_sub ..
/-- The premises of `garblers_played` hold with a stock key, and the value that shows is not zero. -/
theorem played_met : ∃ (R : Rings (few 0)) (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), OkButGarblers R (MoulinCores.bits 256) ∧
    (∀ a, R.garblers a = ∅) ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧
    modq (scale c key.2.1) - modq (scale c' key.2.1) ≠ 0 :=
  let ⟨R, hR, _⟩ := rings_exist (few 0) 8 256 0 (by norm_num) le_rfl le_rfl (by norm_num) (by simp) (by norm_num) (by norm_num) (by norm_num)
  let ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  ⟨{ R with garblers := fun _ => ∅ }, H, key, m, m', c, -c, ⟨R.garblers, hR⟩, fun _ => rfl, a, b, d, e, f⟩

/-- **On the row 17 of 25 beside 8, the premises of the controls on chains and rows hold:** a job with zero points that fits a list of two positions whose first
passes, a signer outside `C⁺`, a sender of rows outside `C⁺` that garbles nothing, and an owner in `C⁺`. -/
theorem controls_met : ∃ (R : Rings large) (C : Finset (Fin 25)) (J : Job R) (v : View large), large.Ok ∧ R.Ok (MoulinCores.bits 256) ∧ #C = large.f ∧
    Zero J.setting ∧ Sums.Ready J (.step v) ∧ Released v 0 ∧ Released v 1 ∧ J.Passes v 0 ∧ (∃ j ∈ v.list.signers, j ∉ C) ∧
    (∃ j ∈ R.panel 0 \ R.garblers 0, j ∉ C) ∧ (R.garblers 0 ∩ C).Nonempty := by
  obtain ⟨R, hR, -⟩ := rings_exist large 8 256 8 (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by norm_num [large, Two.Witness.row])
    (by decide)
  let up (n : ℕ) : Finset (Fin 25) := {j | j.val < n}
  have a : 9 ≤ #(up 9) ∧ up 9 ⊆ up 17 ∧ 17 ≤ #(up 17) := by decide
  have b : #(up 8) = 8 ∧ #(up 17) = 17 := by decide
  have c : (∃ j ∈ up 17, j ∉ up 8) ∧ (∃ j ∈ up 17 \ up 9, j ∉ up 8) ∧ (up 9 ∩ up 8).Nonempty := by decide
  refine ⟨{ R with garblers := fun _ => up 9, panel := fun _ => up 17 }, up 8, ⟨⟨0, {}, fun _ => {}, []⟩, { toss := fun _ => R.enc 0, bit := 1 }, 0, 0⟩,
    ⟨⟨up 17, [], 0, [⟨0, 0, 0⟩, ⟨1, 0, 1⟩]⟩, 0, [2]⟩, Two.Witness.rows_ok.1,
    ⟨hR.majority, fun _ => a, hR.zero, hR.slots, hR.lanes, hR.linear, hR.enc, hR.prime, hR.large⟩, b.1, ⟨rfl, fun _ => rfl⟩,
    ⟨b.2, rfl⟩, by simp [Released, sent], by simp [Released, sent], rfl, c⟩

end MoulinTables.Two.Wire.Witness.Controls
