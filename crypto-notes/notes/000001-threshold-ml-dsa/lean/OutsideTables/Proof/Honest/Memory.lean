import OutsideTables.Proof.Honest.Rounds
import MoulinTables.Proof.Honest.Serve

/-! # The steps of honest signers on the book, one by one and round by round -/
noncomputable section
namespace OutsideTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment)
open MoulinTables (Name Item Position Plus Fp firstRank chalAt hashAt lookUp)
open MoulinTables.Honest (law_each law_digest law_challenge)
open Moulin (Digits)
variable {p : Profile} {H : Bytes → Out} {key : Key} {I : MoulinTables.Vault p.helpers} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q₀ : ℕ}
  {l : Listing p} {e : Seeds p} {B₀ B : Book p} {j : p.Holder} {gate : Prop} {picks : List Pick} {π : Pick} {opened a r i : ℕ}

/-! ## Hosts of the vault -/
/-- A host for the calls of the book: it answers the hash by `H` and `H₊` from its table, and List and Mask leave the vault alone. -/
structure Keeper (H : Bytes → Out) (key : Key) (w : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)) : Prop where
  hash : ∀ x V, w (.inl x) V = pure (H x, V)
  plus : ∀ e l i V, w (.inr (.plus e l i)) V = Vault.answer key (.plus e l i) V
  complete : ∀ l C n V, ∀ r ∈ (w (.inr (.complete l C n)) V).support, r.2 = V
  mask : ∀ a κ c V, ∀ r ∈ (w (.inr (.mask a κ c)) V).support, r.2 = V
variable {w : (x : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply x × Vault p)} {V : Vault p}
theorem law_vault (x : Ask p) (V : Vault p) : lawWith w (vault x) V = w (.inr x) V := lawWith_call ..
theorem lookUp_eq {X : Type} [DecidableEq X] (T : X → Option Plus) (x : X) : lookUp T x = match T x with
    | some y => pure (y, T) | none => (fun y => (y, update T x (some y))) <$> unif Plus := by
  unfold lookUp; cases T x <;> simp only [Option.elim] <;> convert rfl
theorem plus_mem {e : Seeds p} {l : Listing p} {i : ℕ} {z} : z ∈ (Vault.answer key (.plus e l i) V).support ↔
    (∀ y, V.shifts (e, l, i) = some y → z.1 = y) ∧ z.2 = { V with shifts := update V.shifts (e, l, i) (some z.1) } := by
  show z ∈ (PMF.map _ (lookUp V.shifts (e, l, i))).support ↔ _
  rw [PMF.mem_support_map_iff, lookUp_eq]
  cases x : V.shifts (e, l, i) with
  | none =>
    refine ⟨?_, fun h => ⟨(z.1, _), (PMF.mem_support_map_iff _ _ _).2 ⟨z.1, PMF.mem_support_uniformOfFintype _, rfl⟩, Prod.ext rfl h.2.symm⟩⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨nofun, rfl⟩
  | some y =>
    have u : update V.shifts (e, l, i) (some y) = V.shifts := by rw [← x, update_eq_self]
    refine ⟨?_, fun h => ⟨(y, V.shifts), (PMF.mem_support_pure_iff _ _).2 rfl, Prod.ext (h.1 y rfl).symm (by rw [h.2, h.1 y rfl, u])⟩⟩
    rintro ⟨z, hz, rfl⟩
    rw [(PMF.mem_support_pure_iff _ _).1 hz]
    exact ⟨fun _ h => Option.some.inj h, by simp only [u]⟩
theorem law_pick (k : Keeper H key w) {y : Plus} (h : V.shifts (e, l, i) = some y) : lawWith w (pick key.pub l e i) V = PMF.pure (pickAt H key l i y, V) := by
  have hash (x s) : lawWith w (OutsideTables.hash x) s = PMF.pure (H x, s) := (lawWith_call ..).trans (k.hash x s)
  have a : w (.inr (.plus e l i)) V = PMF.pure (y, V) := by
    rw [k.plus]; show PMF.map _ (lookUp V.shifts (e, l, i)) = _
    rw [lookUp, h]; exact PMF.pure_map _ _
  simp only [pick, pickAt]
  rw [lawWith_seq, law_vault, a, PMF.pure_bind, lawWith_seq, law_digest hash, PMF.pure_bind, lawWith_seq,
    law_each (a := fun t => (hashAt H key ⟨∅, l.msg, 0, []⟩ (l.at i) y t (p := p.helpers), chalAt H key ⟨∅, l.msg, 0, []⟩ (l.at i) y t (p := p.helpers))) fun t => by
      rw [law_challenge hash]; simp only [chalAt, hashAt, commitment, Key.pub], PMF.pure_bind, lawWith_pure]
  simp only [Key.pub]
theorem step_key {k : Public} (h : B.key = some k) (x : Call p) : Book.step C Cs Q₀ gate x B = B.act C Cs Q₀ gate k x := by simp only [Book.step, h]

/-! ## The book after each step -/
/-- The same book, but for the records of the functionality and more signed messages. -/
def Up (B B' : Book p) : Prop := B' = { B with records := B'.records, signed := B'.signed } ∧ B.signed ⊆ B'.signed
theorem Up.refl (B : Book p) : Up B B := ⟨rfl, List.Subset.refl _⟩
theorem Up.note (B : Book p) (n r) : Up B (B.note n r) := ⟨rfl, List.Subset.refl _⟩
variable (key I l e) in
section
def joined (B : Book p) (j : p.Holder) : Book p :=
  { B with salts := update B.salts j 1, newest := update (update B.newest j (some 1)) j none, live := update B.live j (insert 0 (B.live j)) }
def taken (c : ℕ → Digits) (s : Sealed p) (B : Book p) (j : p.Holder) : Book p :=
  { B with
    live := update B.live j (B.live j \ {0}), mark := update B.mark j fun y => if ∃ x ∈ B.orders 0, x.Has 0 y then .free else B.mark j y
    took := update B.took j fun a => if a.unpair.1 = 0 then c a.unpair.2 else B.took j a, kept := update B.kept j (update (B.kept j) 0 s) }
def listed (B : Book p) (j : p.Holder) : Book p := ((B.setMarks j (marksAt l 0 0 (B.mark j))).put j l.coin { list := l }).calls j (.list l)
def seeded (B : Book p) (j : p.Holder) : Book p := B.put j l.coin (openAt key I l e [] 0 0 0)
def withMask (picks : List Pick) (π : Pick) (opened a r : ℕ) (B : Book p) (j : p.Holder) : Book p :=
  ((B.setMarks j (update (B.mark j) (.kit (l.at picks.length).kit) (.masked l.coin))).put j l.coin (openAt key I l e (picks ++ [π]) opened a r)).calls j
    (.mask l picks.length π)
def told (picks : List Pick) (opened a r : ℕ) (B : Book p) (j : p.Holder) : Book p := B.put j l.coin (openAt key I l e picks (opened + 1) a r)
def answered (picks : List Pick) (π : Pick) (opened i : ℕ) (B : Book p) (j : p.Holder) : Book p :=
  ((B.setMarks j fun y => if y = .attempt (l.at i).attempt ∨ y = .kit (l.at i).kit then .spent else B.mark j y).put j l.coin
    (openAt key I l e picks opened (i + 1) i)).calls j (.answer l i π (number key I l i π))
def refused (picks : List Pick) (opened i : ℕ) (B : Book p) (j : p.Holder) : Book p := B.put j l.coin (openAt key I l e picks opened (i + 1) (i + 1))
def freed (i : ℕ) (B : Book p) (j : p.Holder) : Book p :=
  B.leave j l.coin fun y => B.mark j y = .listed l.coin ∧ ∃ x ∈ l.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
end
variable {k : Public}
theorem act_draw (hj : j ∉ Cs) (h : B.salts j = 0) : B.act C Cs Q₀ gate k (.draw j) =
    pure (some 1, { B with salts := update B.salts j 1, newest := update B.newest j (some 1) }) := by simp only [Book.act, if_neg hj, h]
theorem act_join {x : Order p} (o : B.orders 0 = some x) (f : x.Fits) (hj : j ∈ x.signers) (s : B.newest j = some (x.salt j)) :
    B.act C Cs Q₀ gate k (.join j 0) = pure (True, { B with newest := update B.newest j none, live := update B.live j (insert 0 (B.live j)) }) := by
  simp only [Book.act]; rw [if_pos ⟨x, o, f, hj, s⟩]
theorem act_take {c : ℕ → Digits} {s : Sealed p} (h : 0 ∈ B.live j) (g : gate) : B.act C Cs Q₀ gate k (.take j 0 c s) = pure (True, taken c s B j) := by
  simp only [Book.act, if_pos h, if_pos g]; rfl
/-- The tests of List hold at `j`. -/
structure Listable (l : Listing p) (B : Book p) (j : p.Holder) : Prop where
  form : l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup
  sets : ∀ y ∈ l.items, B.setOf y = B.setOf (.coin l.coin)
  free : B.mark j (.coin l.coin) = .free ∧ (∀ y ∈ l.items, B.mark j y = .free) ∧ B.listing j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) = l
theorem marksAt_zero (m : Item → Mark) : marksAt l 0 0 m = fun y => if y = .coin l.coin then .spent else if y ∈ l.items then .listed l.coin else m y :=
  funext fun y => by simp [marksAt]
theorem act_list (h : Listable l B j) (named : Option (Seeds p)) :
    B.act C Cs Q₀ gate k (.list j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) named) =
      if (listed l B j).Agreed Cs l (.list l) then (fun e => (some (some e), { (listed l B j).note l.coin { list := l, seeds := e, named := named.isSome } with
        signed := l.msg :: B.signed })) <$> vault (.complete l C named) else pure (some none, listed l B j) := by
  have c : l.positions.map (fun x => (x.attempt, x.kit)) ≠ [] ∧ (l.positions.map fun x => (x.attempt, x.kit)).length ≤ 16 :=
    ⟨by simpa using h.form.1, by simpa using h.form.2.1⟩
  obtain ⟨⟨-, -, d⟩, s, f₁, f₂, f₃⟩ := h
  generalize l.positions.map (fun x => (x.attempt, x.kit)) = pairs at c f₃
  generalize hn : l.coin = n at f₃
  generalize hm : l.msg = msg at f₃
  subst f₃
  rw [Book.act, if_pos ⟨c.1, c.2, d, f₁, fun y hy => ⟨f₂ y hy, s y hy⟩⟩, listed, marksAt_zero]
  rfl
theorem act_seeds (h : B.lists j l.coin = some { list := l }) (g : gate) : B.act C Cs Q₀ gate k (.seeds j l.coin e) = pure (True, seeded key I l e B j) := by
  simp only [Book.act, Book.onList, h, Option.elim_some, g, and_self, if_true, seeded]
  congr 3
  simp [openAt]
theorem mask_mem (kp : Keeper H key w) {y : Plus} (h : B.lists j l.coin = some (openAt key I l e picks opened a r)) (ho : opened ≤ picks.length)
    (lt : picks.length < l.positions.length) (hy : V.shifts (e, l, picks.length) = some y) (hπ : pickAt H key l picks.length y = some π) :
    ∀ z ∈ (lawWith w (B.act C Cs Q₀ gate key.pub (.mask j l.coin picks.length)) V).support, let B' := withMask key I l e picks π opened a r B j
      z.2 = V ∧ (z.1 = (some none, B') ∧ (B.records l.coin = none ∨ ¬ B'.Agreed Cs l (.mask l picks.length π)) ∨
        ∃ c ∈ B.records l.coin, ∃ d, (d, V) ∈ (w (.inr (.mask (l.at picks.length).attempt (l.at picks.length).kit π.chal)) V).support ∧
          z.1 = (some (some d), B'.note l.coin { c with masks := update c.masks picks.length (some (π, d)) })) := by
  intro z hz B'
  have o : (⟨l, some e, picks ++ [π], (openAt key I l e picks opened a r).told, (openAt key I l e picks opened a r).answered,
      (openAt key I l e picks opened a r).refused⟩ : Open p) = openAt key I l e (picks ++ [π]) opened a r := by
    simp only [openAt, Open.mk.injEq, true_and, and_true]
    funext n; split_ifs with c
    · rw [List.getElem?_append_left (by omega)]
    · rfl
  simp only [Book.act, h, Option.elim_some] at hz
  rw [show (openAt key I l e picks opened a r).seeds = some e from rfl] at hz
  dsimp only at hz
  rw [if_pos ⟨rfl, lt⟩, show (openAt key I l e picks opened a r).list = l from rfl, lawWith_seq, law_pick kp hy, PMF.pure_bind, hπ] at hz
  dsimp only at hz
  rw [show (openAt key I l e picks opened a r).picks = picks from rfl, o] at hz
  change z ∈ (lawWith w ((B.records l.coin).elim (pure (some none, B')) fun c => if B'.Agreed Cs l (.mask l picks.length π) then
    (fun d => (some (some d), B'.note l.coin { c with masks := update c.masks picks.length (some (π, d)) })) <$>
      vault (.mask (l.at picks.length).attempt (l.at picks.length).kit π.chal) else pure (some none, B')) V).support at hz
  cases x : B.records l.coin with
  | none => rw [x] at hz; rw [mem_lawWith_pure.1 hz]; exact ⟨rfl, .inl ⟨rfl, .inl rfl⟩⟩
  | some c =>
    rw [x, Option.elim_some] at hz
    split_ifs at hz with ag
    · obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hz
      rw [law_vault] at hd
      have := kp.mask _ _ _ _ d hd
      exact ⟨this, .inr ⟨c, rfl, d.1, this ▸ hd, rfl⟩⟩
    · rw [mem_lawWith_pure.1 hz]; exact ⟨rfl, .inl ⟨rfl, .inr ag⟩⟩
theorem act_open (h : B.lists j l.coin = some (openAt key I l e picks opened a r)) (hπ : picks[opened]? = some π) :
    B.act C Cs Q₀ gate k (.open j l.coin opened (number key I l opened π)) = pure (True, told key I l e picks opened a r B j) := by
  have lt : opened < picks.length := (List.getElem?_eq_some_iff.1 hπ).1
  simp only [Book.act, Book.onList, h, Option.elim_some]
  rw [if_pos ⟨lt, by simp [openAt]⟩]
  simp only [Option.elim_some, told]
  congr 3
  simp only [openAt, Open.mk.injEq, true_and, and_true]
  funext n
  by_cases c : n = opened
  · subst c; simp [hπ]
  · rw [update_of_ne c]; congr 1; exact propext (by omega)
theorem act_answer (h : B.lists j l.coin = some (openAt key I l e picks opened i i)) (hπ : picks[i]? = some π) (lt : i < opened) :
    B.act C Cs Q₀ gate k (.answer j l.coin i) = pure (True, answered key I l e picks π opened i B j) := by
  have t : (openAt key I l e picks opened i i).told i = some (number key I l i π) := by simp [openAt, lt, hπ]
  simp only [Book.act, Book.onList, h, Option.elim_some, t, show (openAt key I l e picks opened i i).picks[i]? = some π from hπ]
  rw [if_pos ⟨by simp [openAt], by simp only [openAt, Set.mem_setOf_eq]; omega⟩]
  simp only [Option.elim_some, answered]
  congr 4
  simp only [openAt, Open.mk.injEq, true_and, and_true]
  ext n; simp; omega
theorem act_respond (h : B.lists j l.coin = some (openAt key I l e picks opened (i + 1) r)) : B.act C Cs Q₀ gate k (.respond j l.coin i) = pure (True, B) := by
  simp only [Book.act, Book.onList, h, Option.elim_some]
  rw [if_pos (by simp [openAt])]; rfl
theorem act_show (h : B.lists j l.coin = some (openAt key I l e picks opened (i + 1) i)) (g : gate) (b : Bool) :
    B.act C Cs Q₀ gate k (.show j l.coin i b) = pure (True, if b then freed l i B j else refused key I l e picks opened i B j) := by
  simp only [Book.act, Book.onList, h, Option.elim_some]
  rw [if_pos ⟨by simp [openAt], by simp [openAt], g⟩]
  cases b
  · simp only [Option.elim_some, refused, Bool.false_eq_true, if_false]
    congr 3
    simp only [openAt, Open.mk.injEq, true_and]
    ext n; simp; omega
  · rfl

/-! ## Marks -/
theorem at_index {n : ℕ} (h : n < l.positions.length) : l.at n = l.positions[n] := List.getD_eq_getElem _ _ h
theorem items_iff {y : Item} : y ∈ l.items ↔ ∃ x ∈ l.positions, y = .attempt x.attempt ∨ y = .kit x.kit := by simp [Listing.items]
theorem mem_take {n : ℕ} {P : Position → Prop} : (∃ x ∈ l.positions.take n, P x) ↔ ∃ m, ∃ h : m < l.positions.length, m < n ∧ P l.positions[m] := by
  simp only [List.mem_take_iff_getElem]
  exact ⟨fun ⟨_, ⟨m, h, e⟩, x⟩ => ⟨m, by omega, by omega, e ▸ x⟩, fun ⟨m, h, a, x⟩ => ⟨_, ⟨m, by omega, rfl⟩, x⟩⟩
theorem apart (h : l.items.Nodup) {m n : ℕ} (hm : m < l.positions.length) (hn : n < l.positions.length)
    (e : l.positions[m].attempt = l.positions[n].attempt ∨ l.positions[m].kit = l.positions[n].kit) : m = n := by
  have pw := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt <;> rcases e with e | e
  · exact pw m n hm hn lt (a := .attempt l.positions[m].attempt) (by simp) (by simp [e])
  · exact pw m n hm hn lt (a := .kit l.positions[m].kit) (by simp) (by simp [e])
  · exact pw n m hn hm lt (a := .attempt l.positions[m].attempt) (by simp [e]) (by simp)
  · exact pw n m hn hm lt (a := .kit l.positions[m].kit) (by simp [e]) (by simp)
theorem marks_mask (h : l.items.Nodup) {done : ℕ} (hi : i ≤ done) (lt : done < l.positions.length) (m : Item → Mark) :
    update (marksAt l i done m) (.kit (l.at done).kit) (.masked l.coin) = marksAt l i (done + 1) m := by
  funext y
  rw [at_index lt]
  by_cases c : y = .kit l.positions[done].kit
  · subst c
    rw [update_self, marksAt, if_neg, if_pos ((mem_take (P := fun x => Item.kit l.positions[done].kit = .kit x.kit)).2 ⟨done, lt, by omega, rfl⟩)]
    rintro (x | x)
    · cases x
    · obtain ⟨n, hn, a, x | x⟩ := mem_take.1 x
      · cases x
      · have := apart h lt hn (.inr (Item.kit.inj x)); omega
  · rw [update_of_ne c, marksAt, marksAt]
    congr 2
    refine propext (mem_take.trans (Iff.trans ?_ mem_take.symm))
    exact ⟨fun ⟨n, a, b, x⟩ => ⟨n, a, by omega, x⟩, fun ⟨n, a, b, x⟩ => ⟨n, a, lt_of_le_of_ne (by omega) (by rintro rfl; exact c x), x⟩⟩
theorem marks_answer {done : ℕ} (lt : i < l.positions.length) (m : Item → Mark) :
    (fun y => if y = .attempt (l.at i).attempt ∨ y = .kit (l.at i).kit then .spent else marksAt l i done m y) = marksAt l (i + 1) done m := by
  funext y
  rw [at_index lt]
  split_ifs with c
  · rw [marksAt, if_pos (.inr (mem_take.2 ⟨i, lt, by omega, c⟩))]
  · rw [marksAt, marksAt]
    congr 2
    refine propext (mem_take.trans (Iff.trans ?_ mem_take.symm))
    exact ⟨fun ⟨n, a, b, x⟩ => ⟨n, a, by omega, x⟩, fun ⟨n, a, b, x⟩ => ⟨n, a, lt_of_le_of_ne (by omega) (by rintro rfl; exact c x), x⟩⟩
theorem marks_freed (h : l.items.Nodup) {done : ℕ} {m : Item → Mark} (hm : B.mark j = marksAt l (i + 1) done m) :
    (∀ y, y ∉ l.items → y ≠ .coin l.coin → m y = .free → (freed l i B j).mark j y = .free) ∧
    ∀ n x, l.positions[n]? = some x → i < n → (freed l i B j).mark j (.attempt x.attempt) = .free ∧ (done ≤ n → (freed l i B j).mark j (.kit x.kit) = .free) := by
  have out {y} (hy : y ∉ l.items) {n} : ¬ ∃ x ∈ l.positions.take n, y = .attempt x.attempt ∨ y = .kit x.kit := fun ⟨x, a, b⟩ =>
    hy (items_iff.2 ⟨x, List.mem_of_mem_take a, b⟩)
  simp only [freed, Book.leave, Book.setMarks, Book.In, update_self, hm]
  refine ⟨fun y hy c g => ?_, fun n x hx lt => ?_⟩
  · have : marksAt l (i + 1) done m y = m y := by
      rw [marksAt, if_neg (not_or.2 ⟨c, out hy⟩), if_neg fun ⟨x, a, b⟩ => out hy ⟨x, a, .inr b⟩, if_neg hy]
    rw [this, g, if_neg (by simp)]
  · obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have dr : l.positions[n] ∈ l.positions.drop (i + 1) := List.mem_drop_iff_getElem.2 ⟨n - (i + 1), by omega, by congr 1; omega⟩
    have li {y} (hy : y = .attempt l.positions[n].attempt ∨ done ≤ n ∧ y = .kit l.positions[n].kit) : marksAt l (i + 1) done m y = .listed l.coin := by
      rw [marksAt, if_neg, if_neg, if_pos (items_iff.2 ⟨_, List.getElem_mem hn, hy.imp_right (·.2)⟩)]
      · intro x
        obtain ⟨k, hk, a, x⟩ := mem_take.1 x
        rcases hy with rfl | ⟨b, rfl⟩
        · cases x
        · have := apart h hn hk (.inr (Item.kit.inj x)); omega
      · rintro (x | x)
        · rcases hy with rfl | ⟨-, rfl⟩ <;> cases x
        · obtain ⟨k, hk, a, x⟩ := mem_take.1 x
          rcases hy with rfl | ⟨-, rfl⟩ <;> rcases x with x | x
          · have := apart h hn hk (.inl (Item.attempt.inj x)); omega
          · cases x
          · cases x
          · have := apart h hn hk (.inr (Item.kit.inj x)); omega
    refine ⟨?_, fun d => ?_⟩
    · rw [li (.inl rfl), if_pos (.inl rfl), if_pos ⟨rfl, _, dr, .inl rfl⟩]
    · rw [li (.inr ⟨d, rfl⟩), if_pos (.inl rfl), if_pos ⟨rfl, _, dr, .inr rfl⟩]

/-! ## Rounds -/
section Rounds
variable {Q σ α : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {s : σ}
theorem split_list {ι : Type} {S : Finset ι} {d rest : List ι} {j : ι} (e : S.toList = d ++ j :: rest) : j ∈ S ∧ j ∉ d ∧ (rest = [] ↔ ∀ i ∈ S, i ∈ d ++ [j]) := by
  have n := e ▸ S.nodup_toList
  have m (i) : i ∈ S ↔ i ∈ d ++ j :: rest := by rw [← e, mem_toList]
  refine ⟨(m j).2 (by simp), fun x => (List.nodup_append.1 n).2.2 j x j (by simp) rfl, fun x i hi => by simpa [x] using (m i).1 hi, fun x => ?_⟩
  cases rest with
  | nil => rfl
  | cons k rest =>
    have : (d ++ [j] ++ k :: rest).Nodup := by simpa using n
    exact absurd rfl ((List.nodup_append.1 this).2.2 k (x k ((m k).2 (by simp))) k (by simp))
/-- Each member of `S` in turn moves its own memory from `Pre` to `Post`. -/
theorem All.round {ι M : Type} {mem : σ → ι → M} {S : Finset ι} {f : ι → Prog Q A α} {Pre Post : ι → M → Prop} {G : List ι → List α → σ → Prop}
    (step : ∀ d j rest o t, S.toList = d ++ j :: rest → G d o t → Pre j (mem t j) →
      All h (f j) t fun x u => G (d ++ [j]) (o ++ [x]) u ∧ (∀ i ≠ j, mem u i = mem t i) ∧ Post j (mem u j))
    (g : G [] [] s) (pre : ∀ j ∈ S, Pre j (mem s j)) : All h (S.toList.mapM f) s fun o t => G S.toList o t ∧ ∀ j ∈ S, Post j (mem t j) := by
  refine (All.mapM (Inv := fun d o t => G d o t ∧ ∀ j ∈ S, if j ∈ d then Post j (mem t j) else Pre j (mem t j)) S.toList [] []
    (fun d j rest o t e i => ?_) ⟨g, by simpa using pre⟩).mono fun o t i => ⟨by simpa using i.1, fun j hj => by simpa [hj] using i.2 j hj⟩
  obtain ⟨hj, hd, -⟩ := split_list e
  refine (step d j rest o t e i.1 (by simpa [hd] using i.2 j hj)).mono fun x u k => ⟨k.1, fun j' hj' => ?_⟩
  by_cases c : j' = j
  · subst c; simpa using k.2.2
  · simpa [c, k.2.1 j' c] using i.2 j' hj'
theorem Up.frame {B' : Book p} (u : Up B B') : Frame B B' := ⟨by rw [u.1], by rw [u.1], by rw [u.1], by rw [u.1], u.2⟩
theorem Up.mark {B' : Book p} (u : Up B B') : B'.mark = B.mark := by rw [u.1]
theorem Up.lists {B' : Book p} (u : Up B B') : B'.lists = B.lists := by rw [u.1]
theorem Up.called {B' : Book p} (u : Up B B') : B'.called = B.called := by rw [u.1]
variable {book : σ → Book p} {f : p.Holder → Prog Q A α} {G : List p.Holder → List α → σ → Prop}
variable (h book f G Cs l B₀) in
/-- The claim on one step of a round: where `j` holds the record `o`, the book moves to `next`. -/
def Steps (o : Option (Open p)) (next : Book p → p.Holder → Book p) : Prop := ∀ d j rest out t, (l.signers \ Cs).toList = d ++ j :: rest → G d out t →
  Frame B₀ (book t) → (book t).lists j l.coin = o → All h (f j) t fun x u => G (d ++ [j]) (out ++ [x]) u ∧ Up (next (book t) j) (book u)
variable (key I Cs l e) in
/-- A state inside a list. `Phase` is the case `picks.length, i, i, i, picks.length`. -/
def Inside (picks : List Pick) (opened a r i done : ℕ) (B₀ B : Book p) : Prop := Frame B₀ B ∧ ∀ j ∈ l.signers \ Cs,
  B.lists j l.coin = some (openAt key I l e picks opened a r) ∧ B.mark j = marksAt l i done (B₀.mark j)
theorem round_of {o : Option (Open p)} {next : Book p → p.Holder → Book p} (step : Steps Cs l B₀ h book f G o next) (o' : Option (Open p))
    (m m' : p.Holder → (Item → Mark) → Prop) (hn : ∀ B j, Frame B (next B j) ∧ (∀ i ≠ j, (next B j).mark i = B.mark i ∧ (next B j).lists i = B.lists i) ∧
      (j ∈ l.signers \ Cs → B.lists j l.coin = o → m j (B.mark j) → (next B j).lists j l.coin = o' ∧ m' j ((next B j).mark j)))
    (g : G [] [] s) (fr : Frame B₀ (book s)) (pre : ∀ j ∈ l.signers \ Cs, (book s).lists j l.coin = o ∧ m j ((book s).mark j)) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Frame B₀ (book t) ∧
      ∀ j ∈ l.signers \ Cs, (book t).lists j l.coin = o' ∧ m' j ((book t).mark j) :=
  (All.round (mem := fun t j => ((book t).lists j, (book t).mark j)) (Pre := fun j x => x.1 l.coin = o ∧ m j x.2) (Post := fun j x => x.1 l.coin = o' ∧ m' j x.2)
    (G := fun d out t => G d out t ∧ Frame B₀ (book t)) (fun d j rest out t e i x => (step d j rest out t e i.1 i.2 x.1).mono fun _ u k => by
      obtain ⟨a, b, c⟩ := hn (book t) j
      refine ⟨⟨k.1, i.2.trans (a.trans k.2.frame)⟩, fun i hi => by rw [k.2.mark, k.2.lists, (b i hi).1, (b i hi).2], ?_⟩
      rw [k.2.mark, k.2.lists]; exact c (split_list e).1 x.1 x.2) ⟨g, fr⟩ pre).mono fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩
/-- List, where a step may also use that the tests of List hold. -/
theorem round_list (rd : Ready key Cs l (book s)) (step : ∀ d j rest out t, (l.signers \ Cs).toList = d ++ j :: rest → G d out t → Frame (book s) (book t) →
      Listable l (book t) j → All h (f j) t fun x u => G (d ++ [j]) (out ++ [x]) u ∧ Up (listed l (book t) j) (book u)) (g : G [] [] s) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Frame (book s) (book t) ∧
      ∀ j ∈ l.signers \ Cs, (book t).lists j l.coin = some { list := l } ∧ (book t).mark j = marksAt l 0 0 ((book s).mark j) :=
  (All.round (mem := fun t j => ((book t).lists j, (book t).mark j)) (Pre := fun j x => x.2 = (book s).mark j)
    (Post := fun j x => x.1 l.coin = some { list := l } ∧ x.2 = marksAt l 0 0 ((book s).mark j))
    (G := fun d out t => G d out t ∧ Frame (book s) (book t)) (fun d j rest out t e i x => by
      obtain ⟨a, b, c⟩ := rd.free j (split_list e).1
      replace x : (book t).mark j = (book s).mark j := x
      refine (step d j rest out t e i.1 i.2 ⟨rd.form, by simpa only [Book.setOf, i.2.orders] using rd.sets, x ▸ a, x ▸ b,
        by simpa only [Book.listing, Book.setOf, i.2.orders, i.2.took, i.2.kept] using c⟩).mono fun _ u k => ?_
      refine ⟨⟨k.1, i.2.trans (Frame.trans (B' := listed l (book t) j) ⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩ k.2.frame)⟩, fun i hi => ?_, ?_⟩ <;>
        rw [k.2.mark, k.2.lists] <;> simp_all [listed, Book.calls, Book.put, Book.setMarks]) ⟨g, .refl _⟩ fun _ _ => rfl).mono fun _ _ x => ⟨x.1.1, x.1.2, x.2⟩
theorem round_seeds (step : Steps Cs l B₀ h book f G (some { list := l }) (seeded key I l e)) (g : G [] [] s) (fr : Frame B₀ (book s))
    (pre : ∀ j ∈ l.signers \ Cs, (book s).lists j l.coin = some { list := l } ∧ (book s).mark j = marksAt l 0 0 (B₀.mark j)) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Phase key I Cs l e [] 0 B₀ (book t) :=
  round_of step _ (fun j x => x = marksAt l 0 0 (B₀.mark j)) (fun j x => x = marksAt l 0 0 (B₀.mark j)) (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩,
    fun i hi => by simp [seeded, Book.put, hi], fun _ _ x => ⟨by simp [seeded, Book.put], x⟩⟩) g fr pre
theorem round_mask (n : l.items.Nodup) (hi : i ≤ picks.length) (lt : picks.length < l.positions.length)
    (step : Steps Cs l B₀ h book f G (some (openAt key I l e picks picks.length i i)) (withMask key I l e picks π picks.length i i)) (g : G [] [] s)
    (pre : Phase key I Cs l e picks i B₀ (book s)) : All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧
      Inside key I Cs l e (picks ++ [π]) picks.length i i i (picks.length + 1) B₀ (book t) :=
  round_of step _ (fun j x => x = marksAt l i picks.length (B₀.mark j)) (fun j x => x = marksAt l i (picks.length + 1) (B₀.mark j))
    (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩, fun i hi => by simp [withMask, Book.calls, Book.put, Book.setMarks, hi],
      fun _ _ x => ⟨by simp [withMask, Book.calls, Book.put], by simp [withMask, Book.calls, Book.put, Book.setMarks, x, marks_mask n hi lt]⟩⟩) g pre.1 pre.2
theorem round_open (step : Steps Cs l B₀ h book f G (some (openAt key I l e (picks ++ [π]) picks.length i i)) (told key I l e (picks ++ [π]) picks.length i i))
    (g : G [] [] s) (pre : Inside key I Cs l e (picks ++ [π]) picks.length i i i (picks.length + 1) B₀ (book s)) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Phase key I Cs l e (picks ++ [π]) i B₀ (book t) := by
  unfold Phase; rw [List.length_append, List.length_singleton]
  exact round_of step _ (fun j x => x = marksAt l i (picks.length + 1) (B₀.mark j)) (fun j x => x = marksAt l i (picks.length + 1) (B₀.mark j))
    (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩, fun i hi => by simp [told, Book.put, hi], fun _ _ x => ⟨by simp [told, Book.put], x⟩⟩) g pre.1 pre.2
theorem round_answer (lt : i < l.positions.length)
    (step : Steps Cs l B₀ h book f G (some (openAt key I l e picks picks.length i i)) (answered key I l e picks π picks.length i)) (g : G [] [] s)
    (pre : Phase key I Cs l e picks i B₀ (book s)) : All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧
      Inside key I Cs l e picks picks.length (i + 1) i (i + 1) picks.length B₀ (book t) :=
  round_of step _ (fun j x => x = marksAt l i picks.length (B₀.mark j)) (fun j x => x = marksAt l (i + 1) picks.length (B₀.mark j))
    (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩, fun i hi => by simp [answered, Book.calls, Book.put, Book.setMarks, hi],
      fun _ _ x => ⟨by simp [answered, Book.calls, Book.put], by simp only [answered, Book.calls, Book.put, Book.setMarks, update_self, x, marks_answer lt]⟩⟩)
    g pre.1 pre.2
theorem round_respond {done : ℕ} (step : Steps Cs l B₀ h book f G (some (openAt key I l e picks opened a r)) fun B _ => B) (g : G [] [] s)
    (pre : Inside key I Cs l e picks opened a r i done B₀ (book s)) : All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧
      Inside key I Cs l e picks opened a r i done B₀ (book t) :=
  round_of step _ (fun j x => x = marksAt l i done (B₀.mark j)) (fun j x => x = marksAt l i done (B₀.mark j))
    (fun B _ => ⟨.refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ a b => ⟨a, b⟩⟩) g pre.1 pre.2
theorem round_refuse (step : Steps Cs l B₀ h book f G (some (openAt key I l e picks picks.length (i + 1) i)) (refused key I l e picks picks.length i))
    (g : G [] [] s) (pre : Inside key I Cs l e picks picks.length (i + 1) i (i + 1) picks.length B₀ (book s)) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Phase key I Cs l e picks (i + 1) B₀ (book t) :=
  round_of step _ (fun j x => x = marksAt l (i + 1) picks.length (B₀.mark j)) (fun j x => x = marksAt l (i + 1) picks.length (B₀.mark j))
    (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩, fun i hi => by simp [refused, Book.put, hi], fun _ _ x => ⟨by simp [refused, Book.put], x⟩⟩)
    g pre.1 pre.2
theorem round_free {done : ℕ} (n : l.items.Nodup) (step : Steps Cs l B₀ h book f G (some (openAt key I l e picks opened (i + 1) i)) (freed l i))
    (g : G [] [] s) (pre : Inside key I Cs l e picks opened (i + 1) i (i + 1) done B₀ (book s)) :
    All h ((l.signers \ Cs).toList.mapM f) s fun out t => G (l.signers \ Cs).toList out t ∧ Ended Cs l i done B₀ (book t) :=
  (round_of step none (fun j x => x = marksAt l (i + 1) done (B₀.mark j)) (fun j x => (∀ y, y ∉ l.items → y ≠ .coin l.coin → B₀.mark j y = .free → x y = .free) ∧
      ∀ n y, l.positions[n]? = some y → i < n → x (.attempt y.attempt) = .free ∧ (done ≤ n → x (.kit y.kit) = .free))
    (fun B j => ⟨⟨rfl, rfl, rfl, rfl, List.Subset.refl _⟩, fun i hi => by simp [freed, Book.leave, Book.setMarks, hi],
      fun _ _ x => ⟨by simp [freed, Book.leave], marks_freed n x⟩⟩) g pre.1 pre.2).mono fun _ _ x => ⟨x.1, x.2.1, fun j hj => (x.2.2 j hj).2⟩
/-- Each signer draws its first salt and joins. -/
theorem round_join {S : Finset p.Holder} (step : ∀ d j rest out t, S.toList = d ++ j :: rest → G d out t → (book t).salts j = 0 →
      All h (f j) t fun x u => G (d ++ [j]) (out ++ [x]) u ∧ book u = joined (book t) j) (g : G [] [] s) (pre : ∀ j ∈ S, (book s).salts j = 0) :
    All h (S.toList.mapM f) s fun out t => G S.toList out t ∧ ∀ j ∈ S, 0 ∈ (book t).live j :=
  All.round (mem := fun t j => ((book t).salts j, (book t).live j)) (Pre := fun _ x => x.1 = 0) (Post := fun _ x => 0 ∈ x.2)
    (fun d j rest out t e i x => (step d j rest out t e i x).mono fun _ u k => ⟨k.1, fun i hi => by simp [k.2, joined, hi], by simp [k.2, joined]⟩) g pre
/-- Each signer takes the batch. -/
theorem round_take {v : Choices p} {c : ℕ → Digits} {s₀ : Sealed p} (step : ∀ d j rest out t, (v.signers \ Cs).toList = d ++ j :: rest → G d out t →
      (book t).key = some key.pub → 0 ∈ (book t).live j → All h (f j) t fun x u => G (d ++ [j]) (out ++ [x]) u ∧ book u = taken c s₀ (book t) j)
    (g : G [] [] s) (k : (book s).key = some key.pub) (o : (book s).orders 0 = some v.order) (pre : ∀ j ∈ v.signers \ Cs, 0 ∈ (book s).live j) :
    All h ((v.signers \ Cs).toList.mapM f) s fun out t => G (v.signers \ Cs).toList out t ∧ Stocked key Cs v c s₀ (book t) :=
  (All.round (mem := fun t j => ((book t).live j, (book t).mark j, (book t).took j, (book t).kept j)) (Pre := fun _ x => 0 ∈ x.1)
    (Post := fun _ x => (∀ y, v.order.Has 0 y → x.2.1 y = .free) ∧ (∀ i, x.2.2.1 (nameOf 0 i) = c i) ∧ x.2.2.2 0 = s₀)
    (G := fun d out t => G d out t ∧ (book t).key = some key.pub ∧ (book t).orders 0 = some v.order)
    (fun d j rest out t e i x => (step d j rest out t e i.1 i.2.1 x).mono fun _ u k => ⟨⟨k.1, by rw [k.2]; exact i.2⟩, fun i hi => by simp [k.2, taken, hi],
      fun y hy => by simp [k.2, taken, i.2.2, hy], fun n => by simp [k.2, taken], by simp [k.2, taken]⟩) ⟨g, k, o⟩ pre).mono
    fun _ _ x => ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
end Rounds

end OutsideTables.Honest
