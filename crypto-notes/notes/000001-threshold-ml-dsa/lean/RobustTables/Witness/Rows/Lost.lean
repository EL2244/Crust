import RobustTables.Witness.Rows.Wins
import RobustTables.Statement.Claims
import MoulinTables.Witness.Wire.Signs

/-! # The game is lost on a message that a complete list holds

A script makes one batch, and has the honest members of one signer set lock, pass, send Commit and list the empty message. The forger of `Wins` then signs this message.
Its signature is valid, and it has lost. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Valid)
open MoulinTables.Witness (shownKey)

namespace Plays
variable {p : Profile} {X : Firm p} {α β : Type}

/-! ## The script -/
/-- Draws an item, with zeros for the known pieces. -/
def draws : Item → X.Player Unit
  | .attempt a => (fun _ => ()) <$> asks (.nonce a 0)
  | .kit κ => (fun _ => ()) <$> asks (.kit κ 0)
  | .coin n => (fun _ => ()) <$> asks (.coin n)
/-- Draws an item and names zeros for its points. -/
def make (y : Item) : X.Player Unit := do draws y; does (.name (some y) {} 0)
/-- The list of the empty message on one position. -/
def single (S : Finset p.Party) (a κ n : Name) : Listing p := ⟨S, [], n, [⟨a, 0, κ⟩]⟩
/-- The steps of one honest signer, from its lock to List. No attempt is audited. -/
def joins (S : Finset p.Party) (b a κ n : Name) (j : p.Party) : X.Player Unit := do
  let _ ← does (.lock j b); does (.ready j b); does (.pass j b ∅)
  does (.hold j (.attempt a)); does (.hold j (.kit κ)); does (.hold j (.coin n))
  let _ ← does (.commit j a); let _ ← asks (.take j a 0)
  (fun _ => ()) <$> asks (.list j (single S a κ n))
/-- The steps after the key. -/
def steps (C S : Finset p.Party) (b a κ n : Name) : X.Player Unit := do
  (X.items b).forM make
  does (.name none {} 0)
  (S \ C).toList.forM (joins S b a κ n)
/-- The whole script. It stops if no key shows, and gives the key that was shown. -/
def script (C S : Finset p.Party) (b a κ n : Name) : X.Player (Option Public) := do
  let k ← asks .key
  if k.1 = none then pure none else (fun _ => k.1) <$> steps C S b a κ n

/-! ## Single moves -/
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
/-- Each end of the moves meets `P`. -/
def Leads (P : X.State → Prop) (A : X.Player α) (s : X.State) : Prop := Sure (fun r => P r.2) (A.serve (host C C' Q key) s)
variable {C C' Q key} {P P' : X.State → Prop} {s : X.State} {F : X.Front} {W : X.Held} {V : Vault p} {k : Public}
theorem Leads.seq {A : X.Player α} {f : α → X.Player β} (h : Leads C C' Q key P A s) (h' : ∀ a s, P s → Leads C C' Q key P' (f a) s) :
    Leads C C' Q key P' (A >>= f) s := by
  rw [Leads, serve_seq]; exact h.bind fun r hr => h' r.1 r.2 hr
theorem Leads.map {A : X.Player α} {f : α → β} (h : Leads C C' Q key P A s) (h' : ∀ s, P s → P' s) : Leads C C' Q key P' (f <$> A) s := by
  rw [Leads, serve_map]; exact Sure.map h fun r hr => h' r.2 hr
theorem leads_does {x : X.Move} (h : Sure (fun r => P r.2) (Firm.move C C' Q key x s)) : Leads C C' Q key P (does x) s := by
  rw [Leads, does, serve_call]; exact h
theorem leads_forM {ι : Type} {f : ι → X.Player Unit} (I : List ι → X.State → Prop)
    (h : ∀ i l s, I (i :: l) s → Leads C C' Q key (I l) (f i) s) (l : List ι) (s : X.State) (h₀ : I l s) : Leads C C' Q key (I []) (l.forM f) s := by
  induction l generalizing s with
  | nil => exact h₀
  | cons i l ih => exact (h i l s h₀).seq fun _ s hs => ih s hs
theorem sure_booked {D : Desk X.R} {x : Call p} {G : x.Reply → Book p → Prop} (hk : D.book.key = some k)
    (h : Sure (fun r => G r.1 r.2) (D.book.act C C' Q k x)) : Sure (fun r => G r.1.1 r.1.2) (booked C Q key C' x (D, V)) := by
  unfold booked Book.step; simp only [hk]; exact h.serve _ _
/-- A call of the preparers changes the book alone. -/
theorem leads_asks {x : Call p} {G : Book p → Prop} (hx : ∀ j y, x ≠ .hold j y) (hF : F.note ∅ (.late (.call x fun _ => {})) = F)
    (a : W.desk.Admits x) (b : X.Allows x) (hk : W.desk.book.key = some k) (h : Sure (fun r => G r.2) (W.desk.book.act C C' Q k x)) :
    Leads C C' Q key (fun s => s.1 = F ∧ G s.2.1.desk.book ∧ s.2.1.desk.committed = W.desk.committed) (asks x) (F, W, V) := by
  refine leads_does ?_
  rw [move_late hx]
  exact ((sure_step (P := fun _ => G) a b (sure_booked (G := fun _ => G) hk h)).via _).map fun r h => ⟨hF, h⟩

/-! ## The batch is made -/
/-- Nothing but items and names has been made so far. -/
structure Bare (k : Public) (s : X.State) : Prop where
  front : s.1.stage = (fun _ _ => .fresh) ∧ s.1.spoiled = ∅ ∧ s.1.chosen = fun _ => none
  key : s.2.1.desk.book.key = some k
  book : s.2.1.desk.book.mark = (fun _ _ => none) ∧ s.2.1.desk.book.took = 0 ∧ s.2.1.desk.book.tries = 0 ∧ s.2.1.desk.committed = ∅
/-- The item is made and named. -/
def Has (s : X.State) (y : Item) : Prop := y ∈ s.2.1.desk.book.made ∧ s.1.names (some y) ≠ none
theorem leads_name {y : Option Item} (h : Bare k s) (hy : ∀ z ∈ y, z ∈ s.2.1.desk.book.made) :
    Leads C C' Q key (fun t => Bare k t ∧ t.2 = s.2 ∧ t.1.names y ≠ none ∧ ∀ z, s.1.names z ≠ none → t.1.names z ≠ none) (does (.name y {} 0)) s := by
  refine leads_does (Sure.pure ?_)
  simp only [Front.note]
  split_ifs with c
  · refine ⟨⟨h.front, h.key, h.book⟩, trivial, by simp, fun z hz => ?_⟩
    by_cases e : z = y
    · simp [e]
    · simpa [update_of_ne e] using hz
  · exact ⟨h, trivial, fun e => c ⟨e, hy⟩, fun _ => id⟩
theorem leads_make {y : Item} (h : Bare k s) : Leads C C' Q key (fun t => Bare k t ∧ Has t y ∧ ∀ z, Has s z → Has t z) (make y) s := by
  obtain ⟨F, W, V⟩ := s
  let G (B : Book p) : Prop := B = { W.desk.book with made := insert y W.desk.book.made }
  have same (c : y ∈ W.desk.book.made) : G W.desk.book := by simp only [G, Set.insert_eq_of_mem c]
  refine Leads.seq (P := fun s => s.1 = F ∧ G s.2.1.desk.book ∧ s.2.1.desk.committed = W.desk.committed) ?_ fun _ t ⟨a, b, c⟩ => ?_
  · cases y <;> refine Leads.map (leads_asks (G := G) (by nofun) (by rfl) (by trivial) (by trivial) h.key ?_) (fun _ => id) <;> simp only [Book.act] <;> split_ifs with c <;>
      first | exact same c | exact (Sure.any _).map fun _ _ => rfl
  · have made : t.2.1.desk.book.made = insert y W.desk.book.made := by rw [b]
    refine Sure.mono (leads_name (k := k) ⟨a ▸ h.front, by rw [b]; exact h.key, by rw [b, c]; exact h.book⟩ (by simp [made])) fun r ⟨u, v, w, z⟩ => ?_
    exact ⟨u, ⟨by simp [v, made], w⟩, fun x hx => ⟨by rw [v, made]; exact .inr hx.1, z _ (a ▸ hx.2)⟩⟩

/-! ## One signer after another -/
variable {S : Finset p.Party} {b a κ n : Name} {rest : List p.Party} {j : p.Party}
/-- The record of the batch while `j` acts and the parties of `rest` wait. -/
structure Staged (b : Name) (rest : List p.Party) (F : X.Front) : Prop where
  named : F.names none ≠ none ∧ ∀ y ∈ X.items b, F.names (some y) ≠ none
  whole : b ∉ F.spoiled
  chosen : ∀ K ∈ F.chosen b, K = ∅
  waiting : ∀ i ∈ rest, F.stage i b = .fresh
theorem Staged.move (h : Staged b rest F) (hj : j ∉ rest) (st : Firm.Stage) : ∀ i ∈ rest, (F.move j b st).stage i b = .fresh := fun i hi => by
  simp only [Front.move, update_of_ne (show i ≠ j from fun e => hj (e ▸ hi)), h.waiting i hi]
theorem leads_lock (h : Staged b rest F) (hj : j ∉ rest) (c : j ∈ X.crew b \ C) (e : F.stage j b = .fresh) :
    Leads C C' Q key (fun s => (Staged b rest s.1 ∧ s.1.stage j b = .locked) ∧ s.2 = (W, V)) (does (.lock j b)) (F, W, V) := by
  refine leads_does ?_
  rw [Firm.move, if_pos ⟨c, e, h.named⟩]
  exact Sure.seq fun _ => Sure.seq fun _ => ⟨⟨⟨h.named, h.whole, h.chosen, h.move hj _⟩, by simp [Front.move]⟩, rfl⟩
theorem leads_ready (h : Staged b rest F) (hj : j ∉ rest) (e : F.stage j b = .locked) :
    Leads C C' Q key (fun s => (Staged b rest s.1 ∧ s.1.stage j b = .ready) ∧ s.2 = (W, V)) (does (.ready j b)) (F, W, V) := by
  refine leads_does (Sure.pure ?_)
  simp only [Front.note, if_pos (And.intro e h.whole)]
  exact ⟨⟨⟨h.named, h.whole, h.chosen, h.move hj _⟩, by simp [Front.move]⟩, trivial⟩
theorem leads_pass (h : Staged b rest F) (hj : j ∉ rest) (e : F.stage j b = .ready) :
    Leads C C' Q key (fun s => (Staged b rest s.1 ∧ s.1.stage j b = .passed) ∧ s.2 = (W, V)) (does (.pass j b ∅)) (F, W, V) := by
  refine leads_does (Sure.pure ?_)
  simp only [Front.note, if_pos (And.intro e (And.intro (empty_subset (X.attempts b).toFinset) h.chosen))]
  exact ⟨⟨⟨h.named, h.whole, by simp, h.move hj _⟩, by simp [Front.move]⟩, trivial⟩
theorem Staged.mayHold (h : Staged b rest F) (e : F.stage j b = .passed) {y : Item} (hy : X.batch y = b) : F.MayHold j y := by
  cases y <;> simp only [Front.MayHold, Front.Audits, hy, e, or_true, true_and]
  exact fun ⟨K, hK, ha⟩ => by simp [h.chosen K hK] at ha

variable (X C S) in
/-- The book and the record `M` of Commits while the parties of `rest` wait. All other honest signers but those of `T` have listed. -/
structure Marked (k : Public) (b a κ n : Name) (rest : List p.Party) (T : Set p.Party) (B : Book p) (M : Set (p.Party × Name)) : Prop where
  key : B.key = some k
  made : ∀ y ∈ X.items b, y ∈ B.made
  room : a ∈ B.committed ∨ B.tries = 0
  took : ∀ i, B.took i a = 0
  waiting : ∀ i ∈ rest, B.mark i = (fun _ => none) ∧ (i, a) ∉ M
  listed : ∀ i ∈ S \ C, i ∈ rest ∨ i ∈ T ∨ { list := single S a κ n } ∈ B.called i
variable {T : Set p.Party} {B : Book p} {M : Set (p.Party × Name)} {f : Item → Option Mark}
theorem Marked.waits (h : Marked X C S k b a κ n rest T B M) (hj : j ∉ rest) (g) : ∀ i ∈ rest, update B.mark j g i = (fun _ => none) ∧ (i, a) ∉ M :=
  fun i hi => by rw [update_of_ne (show i ≠ j from fun e => hj (e ▸ hi))]; exact h.waiting i hi
/-- The mark of an item that was just taken. -/
def first : Item → Mark | .attempt _ => .waits | _ => .free
theorem leads_hold {y : Item} (hF : F.MayHold j y) (h : Marked X C S k b a κ n rest T W.desk.book W.desk.committed) (hj : j ∉ rest)
    (c : j ∈ p.preparers \ C) (hy : y ∈ X.items b) (e : W.desk.book.mark j = f) (free : f y = none) :
    Leads C C' Q key (fun s => s.1 = F ∧ (Marked X C S k b a κ n rest T s.2.1.desk.book W.desk.committed ∧
      s.2.1.desk.book.mark j = update f y (some (first y))) ∧ s.2.1.desk.committed = W.desk.committed)
      (does (.hold j y)) (F, W, V) := by
  refine leads_does ?_
  rw [Firm.move, if_pos hF]
  refine ((sure_step (x := .hold j y) (P := fun _ B => Marked X C S k b a κ n rest T B W.desk.committed ∧ B.mark j = _) trivial trivial
    (sure_booked (G := fun _ B => Marked X C S k b a κ n rest T B W.desk.committed ∧ B.mark j = _) h.key (Sure.pure ?_))).via _).map fun r h => ⟨rfl, h⟩
  rw [if_pos ⟨c, h.made y hy, e ▸ free⟩]
  exact ⟨⟨h.key, h.made, h.room, h.took, h.waits hj _, h.listed⟩, by simp only [Book.setMarks, update_self, e]; cases y <;> rfl⟩
theorem leads_commit {ε : ℝ} (fine : X.Fine C C' ε) (hQ : 1 ≤ Q) (hF : F.MayHold j (.attempt a))
    (h : Marked X C S k b a κ n rest T W.desk.book W.desk.committed) (hj : j ∉ rest) (ha : .attempt a ∈ X.items b)
    (e : W.desk.book.mark j = f) (waits : f (.attempt a) = some .waits) (new : (j, a) ∉ W.desk.committed) :
    Leads C C' Q key (fun s => s.1 = F ∧ Marked X C S k b a κ n rest T s.2.1.desk.book s.2.1.desk.committed ∧ s.2.1.desk.book.mark j = f ∧
      a ∈ s.2.1.desk.book.committed ∧ (j, a) ∈ s.2.1.desk.committed) (does (.commit j a)) (F, W, V) := by
  refine leads_does ?_
  rw [Firm.move, if_pos ⟨hF, e ▸ waits, new⟩]
  refine (((sure_booked (G := fun _ B => Marked X C S k b a κ n rest T B W.desk.committed ∧ B.mark j = f ∧ a ∈ B.committed) h.key ?_).via _).via _).bind
    fun ⟨⟨_, B⟩, _⟩ ⟨u, v, w⟩ => Sure.pure ?_
  · simp only [Book.act]
    split_ifs with c
    · exact (Sure.any _).map fun _ _ => ⟨⟨h.key, h.made, .inl (.inl rfl), h.took, h.waiting, h.listed⟩, e, .inl rfl⟩
    · refine ⟨h, e, by_contra fun x => c ⟨h.made _ ha, x, ?_, Wire.Witness.split_sums fine.ok.profile fine.ok.rings fine.sub fine.card _ a⟩⟩
      rw [h.room.resolve_left x]; exact hQ
  · rw [if_pos w]
    exact ⟨rfl, ⟨u.key, u.made, u.room, u.took, fun i hi => ⟨(u.waiting i hi).1, fun x => x.elim
      (fun x => hj ((Prod.mk.inj x).1 ▸ hi)) (u.waiting i hi).2⟩, u.listed⟩, v, w, .inl rfl⟩
theorem leads_take (h : Marked X C S k b a κ n rest T W.desk.book W.desk.committed) (hj : j ∉ rest) (e : W.desk.book.mark j = f)
    (waits : f (.attempt a) = some .waits) (c : a ∈ W.desk.book.committed) (sent : (j, a) ∈ W.desk.committed) :
    Leads C C' Q key (fun s => s.1 = F ∧ (Marked X C S k b a κ n rest T s.2.1.desk.book W.desk.committed ∧
      s.2.1.desk.book.mark j = update f (.attempt a) (some .free)) ∧ s.2.1.desk.committed = W.desk.committed) (asks (.take j a 0)) (F, W, V) := by
  refine leads_asks (G := fun B => Marked X C S k b a κ n rest T B W.desk.committed ∧ B.mark j = _) (by nofun) rfl sent trivial h.key (Sure.pure ?_)
  rw [if_pos ⟨e ▸ waits, c⟩]
  refine ⟨⟨h.key, h.made, h.room, fun i => ?_, h.waits hj _, h.listed⟩, by simp only [Book.setMarks, update_self, e]⟩
  by_cases x : i = j
  · simp [x]
  · simpa only [update_of_ne x] using h.took i
theorem leads_list (h : Marked X C S k b a κ n rest {j} W.desk.book W.desk.committed) (hj : j ∉ rest) (allows : X.Allows (.list j (single S a κ n)))
    (hS : S ⊆ p.preparers ∧ #S = p.T ∧ j ∈ S) (free : ∀ y ∈ [Item.coin n, .attempt a, .kit κ], W.desk.book.mark j y = some .free) :
    Leads C C' Q key (fun s => s.1 = F ∧ (Marked X C S k b a κ n rest ∅ s.2.1.desk.book W.desk.committed ∧
      (s.2.1.desk.book.Agreed C { list := single S a κ n } → [] ∈ s.2.1.desk.book.signed)) ∧ s.2.1.desk.committed = W.desk.committed)
      (asks (.list j (single S a κ n))) (F, W, V) := by
  refine leads_asks (G := fun B => Marked X C S k b a κ n rest ∅ B W.desk.committed ∧ (B.Agreed C { list := single S a κ n } → [] ∈ B.signed))
    (by nofun) rfl trivial allows h.key ?_
  have listed : ∀ i ∈ S \ C, i ∈ rest ∨ i ∈ (∅ : Set p.Party) ∨ ({ list := single S a κ n } : View p) ∈
      update W.desk.book.called j (insert { list := single S a κ n } (W.desk.book.called j)) i := fun i hi => by
    by_cases x : i = j
    · simp [x]
    · rw [update_of_ne x]; exact (h.listed i hi).imp_right fun y => .inr (y.resolve_left x)
  rw [Book.act, if_pos ⟨hS.1, hS.2.1, hS.2.2, by simp [single], by simp [single], by simp [single, Listing.items], free _ (by simp [single]),
    fun y hy => free y (List.mem_cons_of_mem _ (by simpa [single, Listing.items] using hy)), by simp [single, h.took]⟩]
  dsimp only
  split_ifs with c
  · exact (Sure.any _).map fun _ _ => ⟨⟨h.key, h.made, h.room, h.took, h.waits hj _, listed⟩, fun _ => List.mem_cons_self⟩
  · exact ⟨⟨h.key, h.made, h.room, h.took, h.waits hj _, listed⟩, fun x => (c x).elim⟩

/-- The premises on the batch and the signer set. -/
structure Fit (X : Firm p) (S : Finset p.Party) (b a κ n : Name) : Prop where
  items : .attempt a ∈ X.items b ∧ .kit κ ∈ X.items b ∧ .coin n ∈ X.items b
  signers : S ⊆ X.crew b ∧ #S = p.T
theorem leads_joins {ε : ℝ} (fine : X.Fine C C' ε) (hQ : 1 ≤ Q) (fit : Fit X S b a κ n) (hj : j ∉ rest) (c : j ∈ S \ C) (h : Staged b (j :: rest) F)
    (h' : Marked X C S k b a κ n (j :: rest) ∅ W.desk.book W.desk.committed) :
    Leads C C' Q key (fun s => Staged b rest s.1 ∧ Marked X C S k b a κ n rest ∅ s.2.1.desk.book s.2.1.desk.committed ∧
      (s.2.1.desk.book.Agreed C { list := single S a κ n } → [] ∈ s.2.1.desk.book.signed)) (joins S b a κ n j) (F, W, V) := by
  have batch {y} (hy : y ∈ X.items b) : X.batch y = b := ((fine.ok.items b).2 y).1 hy
  have prep : j ∈ p.preparers \ C := by simpa [fine.ok.holders.2.2] using (mem_sdiff.1 c).2
  have m : Marked X C S k b a κ n rest {j} W.desk.book W.desk.committed := ⟨h'.key, h'.made, h'.room, h'.took, fun i hi => h'.waiting i (.tail _ hi),
    fun i hi => by have := h'.listed i hi; simp only [List.mem_cons, Set.mem_empty_iff_false, false_or, Set.mem_singleton_iff] at this ⊢; tauto⟩
  obtain ⟨none₀, new⟩ := h'.waiting j (.head _)
  refine (leads_lock ⟨h.named, h.whole, h.chosen, fun i hi => h.waiting i (.tail _ hi)⟩ hj (sdiff_subset_sdiff fit.signers.1 subset_rfl c)
    (h.waiting j (.head _))).seq ?_
  rintro - ⟨F, _, _⟩ ⟨⟨h, e⟩, ⟨⟩⟩
  refine (leads_ready h hj e).seq ?_
  rintro - ⟨F, _, _⟩ ⟨⟨h, e⟩, ⟨⟩⟩
  refine (leads_pass h hj e).seq ?_
  rintro - ⟨F, _, _⟩ ⟨⟨h, e⟩, ⟨⟩⟩
  refine (leads_hold (h.mayHold e (batch fit.items.1)) m hj prep fit.items.1 none₀ rfl).seq ?_
  rintro - ⟨_, W, V⟩ ⟨⟨⟩, ⟨m, u⟩, v⟩
  rw [← v] at m new
  refine (leads_hold (h.mayHold e (batch fit.items.2.1)) m hj prep fit.items.2.1 u (by simp)).seq ?_
  rintro - ⟨_, W, V⟩ ⟨⟨⟩, ⟨m, u⟩, v⟩
  rw [← v] at m new
  refine (leads_hold (h.mayHold e (batch fit.items.2.2)) m hj prep fit.items.2.2 u (by simp)).seq ?_
  rintro - ⟨_, W, V⟩ ⟨⟨⟩, ⟨m, u⟩, v⟩
  rw [← v] at m new
  refine (leads_commit fine hQ (h.mayHold e (batch fit.items.1)) m hj fit.items.1 u (by simp [first]) new).seq ?_
  rintro - ⟨_, W, V⟩ ⟨⟨⟩, m, u, x, y⟩
  refine (leads_take m hj u (by simp [first]) x y).seq ?_
  rintro - ⟨_, W, V⟩ ⟨⟨⟩, ⟨m, u⟩, v⟩
  rw [← v] at m
  refine (leads_list m hj (fun y hy => ?_) ⟨by simp [fine.ok.holders.2.2], fit.signers.2, (mem_sdiff.1 c).1⟩ (by simp [show W.desk.book.mark j = _ from u, first])).map
    fun s ⟨x, y, z⟩ => ⟨x ▸ h, z ▸ y.1, y.2⟩
  have : X.batch y = b := by
    simp only [single, Listing.items, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    exacts [batch fit.items.2.2, batch fit.items.1, batch fit.items.2.1]
  rw [makers, this]; exact fit.signers.1
/-- Under a key that passes its test the script ends with this key in the book and with the empty message signed. -/
theorem sure_script {ε : ℝ} (fine : X.Fine C C' ε) (hQ : 1 ≤ Q) (fit : Fit X S b a κ n) (hk : KeyTest key.2) :
    Sure (fun r => r.1 = some key.pub ∧ r.2.2.1.desk.book.key = some key.pub ∧ [] ∈ r.2.2.1.desk.book.signed)
      (played C C' Q key (script (X := X) C S b a κ n)) := by
  have shown : shownKey key = some key.pub := if_pos hk
  have some : (S \ C).toList ≠ [] := fun e => by
    have := card_le_card (sdiff_eq_empty_iff_subset.1 (toList_eq_nil.1 e))
    have := card_le_card fine.sub; have := fine.card; have := fit.signers.2; have := fine.ok.holders.2.1; omega
  rw [played_eq, script, serve_seq]
  refine sure_key.bind fun r ⟨e, u, v, w⟩ => ?_
  rw [if_neg (by simp [e, shown]), serve_map, steps, serve_seq, _root_.map_bind]
  refine Sure.bind (leads_forM (fun l s => Bare key.pub s ∧ ∀ y ∈ X.items b, y ∈ l ∨ Has s y) (fun y l s h => (leads_make h.1).mono fun t ⟨x, y', z⟩ =>
    ⟨x, fun i hi => ((h.2 i hi).elim (fun o => (List.mem_cons.1 o).elim (fun o => .inr (o ▸ y')) .inl) fun o => .inr (z i o))⟩) _ _
    ⟨⟨by rw [u]; exact ⟨rfl, rfl, rfl⟩, by rw [v, shown], by rw [v, w]; exact ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ => .inl⟩) fun t ⟨h, has⟩ => ?_
  rw [serve_seq, _root_.map_bind]
  refine Sure.bind (leads_name h nofun) fun t' ⟨h', same, named, keep⟩ => ?_
  have has' (y) (hy : y ∈ X.items b) := (has y hy).resolve_left List.not_mem_nil
  refine Sure.map (leads_forM (fun l s => l.Nodup ∧ (∀ i ∈ l, i ∈ S \ C) ∧ Staged b l s.1 ∧
      Marked X C S key.pub b a κ n l ∅ s.2.1.desk.book s.2.1.desk.committed ∧
      (l = (S \ C).toList ∨ (s.2.1.desk.book.Agreed C { list := single S a κ n } → [] ∈ s.2.1.desk.book.signed)))
    (fun j l ⟨F, W, V⟩ ⟨x, y, z, m, _⟩ => (leads_joins fine hQ fit (List.nodup_cons.1 x).1 (y j (.head _)) z m).mono fun t ⟨z, m, o⟩ =>
      ⟨(List.nodup_cons.1 x).2, fun i hi => y i (.tail _ hi), z, m, .inr o⟩) _ _
    ⟨nodup_toList _, fun _ => mem_toList.1, ⟨⟨named, fun y hy => keep _ (has' y hy).2⟩, by simp [h'.front.2.1], by simp [h'.front.2.2],
      fun i _ => by rw [h'.front.1]⟩, ⟨h'.key, fun y hy => same ▸ (has' y hy).1, .inr h'.book.2.2.1, fun i => by rw [h'.book.2.1]; rfl,
      fun i _ => ⟨by rw [h'.book.1], by simp [h'.book.2.2.2]⟩, fun i hi => .inl (mem_toList.2 hi)⟩, .inl rfl⟩) fun t ⟨_, _, _, m, o⟩ => ?_
  exact ⟨e.trans shown, m.key, o.resolve_left some.symm fun i hi => by simpa using m.listed i hi⟩
/-- Under a key that fails its test the book holds no key. -/
theorem sure_none (hk : ¬ KeyTest key.2) : Sure (fun r => r.2.2.1.desk.book.key = none) (played C C' Q key (script (X := X) C S b a κ n)) := by
  have shown : shownKey key = none := if_neg hk
  rw [played_eq, script, serve_seq]
  refine sure_key.bind fun r ⟨e, _, v, _⟩ => ?_
  rw [if_pos (e.trans shown)]
  exact Sure.pure (by rw [v, shown])
end Plays
open Plays

/-- **The game is lost on a message that a complete list holds.** Let the premises of the claims hold, let the cap allow one attempt, and let a batch hold an attempt, a kit and a
coin and have `T` preparers `S`. A script has the honest members of `S` list the empty message, and the forger with no bound on its work then signs it. Under each short key
that passes its test and each function in place of the hash, each end has a valid signature, a key in the book and a signed message. The forger never wins. -/
theorem lost {p : Profile} (X : Firm p) (C C' S : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (b a κ n : Name) (fine : X.Fine C C' ε)
    (hQ : 1 ≤ Q) (fit : Fit X S b a κ n) : let A := thief (script (X := X) C S b a κ n)
    (∀ key : Key, size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → ∀ H : Bytes → Out, ∀ r ∈ (fixed H (closed ν (played C C' Q key A))).support,
      Valid H key.pub.pk r.1.1 r.1.2 ∧ r.2.2.1.desk.book.key = some key.pub ∧ r.1.1 ∈ r.2.2.1.desk.book.signed) ∧
    Pr (Firm.game C C' Q ν fun _ => A) = 0 := by
  intro A
  have one : ∀ key : Key, size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → ∀ H : Bytes → Out,
      ∀ r ∈ (fixed H (closed ν (played C C' Q key A))).support,
      Valid H key.pub.pk r.1.1 r.1.2 ∧ r.2.2.1.desk.book.key = some key.pub ∧ r.1.1 ∈ r.2.2.1.desk.book.signed := fun key h1 h2 hk H r hr => by
    obtain ⟨k, ⟨rfl, u, v⟩, hy⟩ := mem_thief C C' Q H (sure_script fine hQ fit hk) r hr
    obtain ⟨e, val⟩ := rob_valid H h1 h2 _ hy
    exact ⟨val, u, e ▸ v⟩
  refine ⟨one, (pr_game C C' Q ν A (fun _ => False) fun key h1 h2 H r hr x hx => iff_of_false (fun y => ?_) id).trans (by simp)⟩
  have f := (forged_iff H x hx).1 y
  by_cases hk : KeyTest key.2
  · exact f.2 (one key h1 h2 hk H r hr).2.2
  · obtain ⟨_, u, -⟩ := mem_thief C C' Q H (sure_none hk) r hr
    exact f.1 u

end RobustTables.Witness
