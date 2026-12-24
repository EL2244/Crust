import MoulinTables.Witness.Script

/-! # The steps of a script, for lists with one signer -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile}

/-- The rest of a script, from the memory `m` and the book `B` on. -/
def after (forget : Bool) (C' : Finset p.Party) (Q : ℕ) (l : List (Memory → Call p)) (m : Memory) (B : Book p) : Code p (Memory × Book p) :=
  (script l m).serve (changed forget C' Q) B
variable {forget : Bool} {C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key} {P : Memory × Book p → Vault p → Prop} {V : Vault p}
  {l : List (Memory → Call p)} {m : Memory} {B : Book p} {j : p.Party}
theorem after_nil : after forget C' Q [] m B = pure (m, B) := rfl
theorem after_cons (x : Memory → Call p) : after forget C' Q (x :: l) m B =
    Book.step ∅ C' Q (x m) B >>= fun r => after forget C' Q l (m.note (x m) r.1) (soften forget r.2) := by
  simp [after, script, changed, ask]
theorem step_act (h : B.key = some key.pub) (x : Call p) : Book.step ∅ C' Q x B = B.act ∅ C' Q key.pub x := by simp only [Book.step, h]

theorem key_gives (hk : KeyTest key.2) : Gives H key (Book.step ∅ C' Q .key ({} : Book p)) V (some key.pub, { key := some key.pub, keyed := True }) := by
  simp only [Book.step, if_neg id, map_eq_pure_bind]
  exact Gives.bind (a := some key.pub) ((law_vault ..).trans (by simp only [Vault.answer, if_pos hk])) (gives_pure _)
theorem on_key (hk : KeyTest key.2) (nx : Ends H key P (after forget C' Q l m { key := some key.pub, keyed := True }) V) :
    Ends H key P (after forget C' Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact ends_bind ((key_gives hk).ends nx)
theorem at_key (hk : KeyTest key.2) (nx : Reaches H key P (after forget C' Q l m { key := some key.pub, keyed := True }) V) :
    Reaches H key P (after forget C' Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact reaches_bind ((key_gives hk).ends nx).reaches
/-- The book with one more item. -/
def made (y : Item) (B : Book p) : Book p := { B with made := insert y B.made }
theorem on_nonce {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made)
    (nx : ∀ V', Ends H key P (after forget C' Q l m (soften forget (made (.attempt a) B))) V') :
    Ends H key P (after forget C' Q ((fun _ => .nonce a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_nonce {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made) {r} (hr : r ∈ (Vault.answer key (.nonce a known) V).support)
    (nx : Reaches H key P (after forget C' Q l m (soften forget (made (.attempt a) B))) r.2) :
    Reaches H key P (after forget C' Q ((fun _ => .nonce a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact reaches_bind (reaches_map ⟨r, by rwa [law_vault], nx⟩)
theorem on_kit {κ known} (h : B.key = some key.pub ∧ .kit κ ∉ B.made)
    (nx : ∀ V', Ends H key P (after forget C' Q l m (soften forget (made (.kit κ) B))) V') :
    Ends H key P (after forget C' Q ((fun _ => .kit κ known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_kit {κ known} (h : B.key = some key.pub ∧ .kit κ ∉ B.made) {r} (hr : r ∈ (Vault.answer key (.kit κ known) V).support)
    (nx : Reaches H key P (after forget C' Q l m (soften forget (made (.kit κ) B))) r.2) :
    Reaches H key P (after forget C' Q ((fun _ => .kit κ known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact reaches_bind (reaches_map ⟨r, by rwa [law_vault], nx⟩)
/-- The two vaults hold the same nonces and kits. -/
def Alike (V V' : Vault p) : Prop := V'.nonces = V.nonces ∧ V'.kits = V.kits
theorem on_coin {n} (h : B.key = some key.pub ∧ .coin n ∉ B.made)
    (nx : ∀ V', Alike V V' → Ends H key P (after forget C' Q l m (soften forget (made (.coin n) B))) V') :
    Ends H key P (after forget C' Q ((fun _ => .coin n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  refine ends_bind (ends_map fun r hr => nx _ ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
theorem on_commit {a split} (h : B.key = some key.pub ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums ∅ a)
    (nx : Ends H key P (after forget C' Q l m (soften forget { B with committed := insert a B.committed, tries := B.tries + 1 })) V) :
    Ends H key P (after forget C' Q ((fun _ => .commit a split) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos h.2]
  refine ends_bind (ends_map fun r hr => ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nx
/-- The mark that a pass gives. -/
def fresh : Item → Mark | .attempt _ => .waits | _ => .free
theorem on_hold {y} (h : B.key = some key.pub ∧ j ∈ p.preparers ∧ y ∈ B.made ∧ B.mark j y = none) (nx : Ends H key P (after forget C' Q l m
      (soften forget (B.setMarks j (update (B.mark j) y (some (fresh y)))))) V) :
    Ends H key P (after forget C' Q ((fun _ => .hold j y) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, sdiff_empty, if_pos h.2]
  exact ends_bind (ends_pure (by cases y <;> exact nx))
theorem on_take {a} (h : B.key = some key.pub ∧ B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed) (nx : Ends H key P (after forget C' Q l m
      (soften forget { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a 0) })) V) :
    Ends H key P (after forget C' Q ((fun _ => .take j a 0) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_ask {n} (r : Record p) (x : Position) (c : Chal) (h : B.key = some key.pub ∧ B.records n = some r ∧ r.list.positions[r.asked]? = some x ∧
      r.masks[r.asked]? = some (c, number key V c x) ∧ r.asked < r.ready ∧ r.passed = none)
    (nx : Ends H key P (after forget C' Q l { m with outs := m.outs ++ [shown key V c x] }
      (soften forget (B.note n { r with asked := r.asked + 1, passed := (shown key V c x).map fun _ => r.asked }))) V) :
    Ends H key P (after forget C' Q ((fun _ => .ask n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, Option.elim_some, h.2.2.1, h.2.2.2.1, if_pos h.2.2.2.2]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact nx
theorem on_ask_late {n} (r : Record p) (h : B.key = some key.pub ∧ B.records n = some r ∧ r.passed ≠ none)
    (nx : Ends H key P (after forget C' Q l m (soften forget B)) V) : Ends H key P (after forget C' Q ((fun _ => .ask n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, Option.elim_some]
  split
  · rw [if_neg fun e => h.2.2 e.2]; exact ends_bind (ends_pure nx)
  · exact ends_bind (ends_pure nx)
theorem on_reclaim_not {n i} (o : Open p) (h : B.key = some key.pub ∧ B.lists j n = some o ∧
      ¬ (j ∈ C' ∨ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i)) (nx : Ends H key P (after forget C' Q l m (soften forget B)) V) :
    Ends H key P (after forget C' Q ((fun _ => .reclaim j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, if_neg fun e : _ ∧ _ => h.2.2 e.2]
  exact ends_bind (ends_pure nx)
theorem on_reclaim {n i} (o : Open p) (h : B.key = some key.pub ∧ B.lists j n = some o ∧ i < o.sent ∧
      (j ∈ C' ∨ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i)) (nx : Ends H key P (after forget C' Q l m (soften forget (B.leave j n
        fun y => B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit))) V) :
    Ends H key P (after forget C' Q ((fun _ => .reclaim j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, if_pos h.2.2]
  exact ends_bind (ends_pure nx)

/-- The list of `j` alone, with `w* = 0` at each position. -/
def alone (j : p.Party) (msg : Bytes) (n : Name) (xs : List (Name × Name)) : Listing p := ⟨{j}, msg, n, xs.map fun x => ⟨x.1, 0, x.2⟩⟩
/-- List, Mask on all positions, and Release. -/
def serve (j : p.Party) (msg : Bytes) (n : Name) (xs : List (Name × Name)) : List (Memory → Call p) :=
  [fun _ => .list j (alone j msg n xs), fun m => .step j n m.toss m.last xs.length, fun m => .step j n m.toss m.last 0]
/-- What the three calls leave. -/
structure Served (forget : Bool) (j : p.Party) (l : Listing p) (masks : List (Chal × Fp)) (B B' : Book p) : Prop where
  key : B'.key = B.key
  took : B'.took = B.took
  record : ∃ r, B'.records = update B.records l.coin (some r) ∧ r.list = l ∧ r.masks = masks ∧ r.ready = l.positions.length ∧ r.asked = 0 ∧ r.passed = none
  list : ∃ o, B'.lists j l.coin = some o ∧ o.view.list = l ∧ o.sent = l.positions.length
  lists : ∀ n, n ≠ l.coin → B'.lists j n = B.lists j n
  others : ∀ i y, i ≠ j → B'.mark i y = (B.mark i y).map (soft forget)
  attempts : ∀ x ∈ l.positions, B'.mark j (.attempt x.attempt) = some (.listed l.coin)
  kits : ∀ x ∈ l.positions, B'.mark j (.kit x.kit) = some (soft forget (.masked l.coin))
  rest : ∀ y, y ≠ .coin l.coin → y ∉ l.items → B'.mark j y = (B.mark j y).map (soft forget)
theorem soft_soft (x : Mark) : soft forget (soft forget x) = soft forget x := by cases forget <;> cases x <;> rfl
theorem mem_items {l : Listing p} {y : Item} : y ∈ l.items ↔ ∃ x ∈ l.positions, y = .attempt x.attempt ∨ y = .kit x.kit := by
  simp [Listing.items]

theorem on_serve {msg n xs} {c : Chal} (hc : Steady H key msg c) (h : B.key = some key.pub ∧ j ∈ p.preparers ∧ p.T = 1 ∧ xs ≠ [] ∧ xs.length ≤ 16 ∧
      (alone j msg n xs).items.Nodup ∧ B.mark j (.coin n) = some .free ∧ (∀ y ∈ (alone j msg n xs).items, B.mark j y = some .free) ∧
      ∀ x ∈ xs, B.took j x.1 = 0)
    (nx : ∀ V' B' m', Same V V' → Served forget j (alone j msg n xs) ((alone j msg n xs).positions.map fun x => (c, number key V c x)) B B' →
      m'.outs = m.outs → m'.all = m.all ++ (alone j msg n xs).positions.map (number key V c) → Ends H key P (after forget C' Q l m' B') V') :
    Ends H key P (after forget C' Q (serve j msg n xs ++ l) m B) V := by
  obtain ⟨hk, hj, hT, ne, len, nodup, coin, free, took⟩ := h
  have ln : (alone j msg n xs).positions.length = xs.length := by simp [alone]
  have e₁ : (alone j msg n xs).signers = {j} := rfl
  have e₂ : (alone j msg n xs).coin = n := rfl
  have e₃ : (alone j msg n xs).msg = msg := rfl
  have tk : ∀ x ∈ (alone j msg n xs).positions, B.took j x.attempt = x.commit := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact took y hy
  have pos : 0 < xs.length := List.length_pos_iff.2 ne
  simp only [serve, List.cons_append, List.nil_append]
  generalize alone j msg n xs = L at *
  subst e₂ e₃
  have agreed (B : Book p) (o : Open p) (e : o.view.list = L) : (B.send j L.coin o).Agreed ∅ o.view := fun i hi => by
    obtain rfl : i = j := by simpa [e, e₁] using hi
    simp [Book.send]
  -- List
  rw [after_cons, step_act hk]; simp only [Book.act]
  rw [if_pos ⟨by simp [e₁, hj], by simp [e₁, hT], by simp [e₁], by simp [← List.length_pos_iff, ln, pos], ln ▸ len, nodup, coin, free, tk⟩,
    if_pos (agreed _ _ rfl)]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  -- Mask
  rw [after_cons, step_act (by simpa [soften, Book.note, Book.send, Book.setMarks] using hk)]
  simp only [Book.act, Memory.note, soften, Book.note, Book.send, Book.setMarks, update_self, Option.elim_some, List.length_nil, if_true,
    List.nil_append, List.drop_zero]
  rw [if_pos ⟨trivial, by omega, by omega⟩]
  refine ends_bind (ends_bind ((ends_picks hc _ _ fun i hi => by simp at hi; omega).mono fun a V₁ ⟨e, s₁⟩ => ?_))
  have fm : (a.filterMap id) = L.positions.map fun _ => c := by
    rw [e, List.filterMap_map, List.map_const', ln]; simp [List.filterMap_eq_map']
  have tl : L.positions.take xs.length = L.positions := List.take_of_length_le ln.le
  rw [if_neg (by simp [e]), fm, tl, if_pos (by intro i hi; obtain rfl : i = j := by simpa [e₁] using hi
                                               simp)]
  have zp : ((L.positions.zip (L.positions.map fun _ => c)).map fun x => number key V₁ x.2 x.1) = L.positions.map (number key V c) := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => s₁.number c x
  have zq : (L.positions.map fun _ => c).zip (L.positions.map (number key V c)) = L.positions.map fun x => (c, number key V c x) := List.zip_map'
  have gm := (gives_masks (H := H) (key := key) (V := V₁) (L.positions.zip (L.positions.map fun _ => c))).trans
    (congrArg (fun a => pure (a, V₁)) zp)
  refine ends_bind (α := List Fp) (Gives.ends gm (ends_pure ?_))
  simp only [zq]
  -- Release
  rw [after_cons, step_act (by simpa using hk)]
  simp only [Book.act, Book.note, Book.send, Book.setMarks, update_self, Option.elim_some, List.length_map, List.range'_zero, List.mapM_nil,
    pure_bind, List.not_mem_nil, if_false, List.filterMap_nil, List.take_zero, List.zip_nil_left, List.append_nil, List.drop_zero, List.map_map,
    List.nil_append, false_and, exists_false]
  rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos (by
    intro i hi; obtain rfl : i = j := by simpa [e₁] using hi
    simp)]
  refine ends_bind (ends_pure (nx _ _ _ s₁ ⟨rfl, rfl, ⟨_, by simp only [soften, update_idem]; rfl, rfl, rfl, ?_, rfl, rfl⟩,
    ⟨_, by simp only [soften, update_self]; rfl, rfl, rfl⟩,
    fun n hn => by simp [soften, update_of_ne hn], fun i y hi => ?_, fun x hx => ?_, fun x hx => ?_, fun y h₁ h₂ => ?_⟩ rfl (by simp [Memory.note])))
  · simp [Function.comp_def]
  · simp [soften, update_of_ne hi, Function.comp_def, soft_soft]
  · have : Item.attempt x.attempt ∈ L.items := mem_items.2 ⟨x, hx, .inl rfl⟩
    simp [soften, this, soft]
  · simp only [soften, update_self]
    rw [if_pos ⟨x, hx, rfl⟩]; simp [soft_soft]
  · simp only [soften, update_self]
    rw [if_neg fun ⟨x, hx, e⟩ => h₂ (mem_items.2 ⟨x, hx, .inr e⟩), if_neg h₁, if_neg h₂]
    simp [Function.comp_def, soft_soft]
/-- If an item of the list is not free, the three calls and an ask are refused. -/
theorem on_refused {msg n xs} (y : Item) (h : B.key = some key.pub ∧ y ∈ (alone j msg n xs).items ∧ B.mark j y ≠ some .free ∧ B.lists j n = none ∧
      B.records n = none) (nx : Ends H key P (after false C' Q l m B) V) :
    Ends H key P (after false C' Q (serve j msg n xs ++ l) m B) V ∧ Ends H key P (after false C' Q ((fun _ => .ask n) :: l) m B) V := by
  have step {toss reply more l'} (nx : Ends H key P (after false C' Q l' m B) V) :
      Ends H key P (Book.step ∅ C' Q (.step j n toss reply more) B >>= fun r =>
        after false C' Q l' (m.note (.step j n toss reply more) r.1) (soften false r.2)) V := by
    rw [step_act h.1]; simp only [Book.act, h.2.2.2.1, Option.elim_none, soften_false]
    exact ends_bind (ends_pure nx)
  constructor
  · simp only [serve, List.cons_append, List.nil_append]
    rw [after_cons, step_act h.1]; simp only [Book.act, soften_false]
    rw [if_neg fun e => h.2.2.1 (e.2.2.2.2.2.2.2.1 y h.2.1)]
    refine ends_bind (ends_pure ?_)
    rw [after_cons]; refine step ?_
    rw [after_cons]; exact step nx
  · rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.2.2, Option.elim_none, soften_false]
    exact ends_bind (ends_pure nx)

end MoulinTables.Witness
