import RobustTables.Proof.Sound.Values

/-! # Progress: what one step of the book changes -/
noncomputable section
namespace RobustTables.Sound.Keep
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C F : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {B B' : Book p} {V V' V'' : Vault p} {α : Type}

/-- The vault has drawn shifts alone. -/
structure Ext (V V' : Vault p) : Prop where
  nonces : V'.nonces = V.nonces
  kits : V'.kits = V.kits
  coins : V'.coins = V.coins
  shifts : ∀ x y, V.shifts x = some y → V'.shifts x = some y
theorem Ext.refl (V : Vault p) : Ext V V := ⟨rfl, rfl, rfl, fun _ _ h => h⟩
theorem Ext.trans (h : Ext V V') (h' : Ext V' V'') : Ext V V'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, fun _ _ e => h'.4 _ _ (h.4 _ _ e)⟩

theorem path_hash {z r} (h : Path (Vaults key g) (MoulinTables.hash (p := p) z) V r V') : V' = V := (path_call.1 h).2
theorem path_vault {z : Ask p} {r} (h : Path (Vaults key g) (vault z) V r V') :
    if Stays z then (r, V') ∈ (Vault.answer key z V).support else r = blank z ∧ V' = V := path_call.1 h
theorem path_blank {z : Ask p} {r} (hz : Stays z = false) (h : Path (Vaults key g) (vault z) V r V') : V' = V := by
  have := path_vault h; rw [if_neg (by simp [hz])] at this; exact this.2
theorem path_plus {κ l i r} (h : Path (Vaults key g) (vault (.plus κ l i)) V r V') : Ext V V' := by
  have := path_vault h
  rw [if_pos (show Stays (.plus κ l i) = true from rfl)] at this
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  cases e
  refine ⟨rfl, rfl, rfl, fun x z hx => ?_⟩
  unfold lookUp at hy
  cases e : V.shifts (κ, l, i) with
  | some w => rw [e] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact hx
  | none =>
    rw [e] at hy
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by rintro rfl; simp [e] at hx) _ _).trans hx
theorem path_via_hash {A : P α} {a} (h : Path (Vaults key g) (A.via (MoulinTables.hash (p := p))) V a V') : V' = V :=
  (Path.keeps (I := fun t => t = V) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h e => ⟨(path_hash h).trans e, trivial⟩) (path_via.1 h) rfl).1
theorem path_pick {k l toss i r} (h : Path (Vaults key g) (pick k l toss i) V r V') : Ext V V' := by
  unfold pick at h
  split at h
  · rw [h.2]; exact .refl _
  · simp only [path_bind, path_map] at h
    obtain ⟨y, u, h1, mu, u', h2, w, h3, -⟩ := h
    rw [← via_digest] at h2
    have e := path_via_hash h2
    have e' := (path_each_still (P := fun _ _ => True) (fun i a t h => by
      obtain ⟨b, hb, -⟩ := path_map.1 h
      have (w : Vec 6 (ZMod 16)) : challengeOf (MoulinTables.hash (p := p)) mu w = (challengeOf (call : Bytes → P Out) mu w).via MoulinTables.hash := by
        rw [via_challengeOf']; simp only [via_call]
      rw [this] at hb
      exact ⟨path_via_hash hb, trivial⟩) h3).1
    rw [e', e]; exact path_plus h1

variable (key) in
/-- The key, the items that are made and their values stay. -/
structure Base (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) : Prop where
  stays : ∀ k, B.key = some k → B'.key = some k
  keyed : (∀ k ∈ B.key, k = key.pub) → ∀ k ∈ B'.key, k = key.pub
  made : B.made ⊆ B'.made
  nonces : ∀ a, .attempt a ∈ B.made → V'.nonces a = V.nonces a
  kits : ∀ κ, .kit κ ∈ B.made → V'.kits κ = V.kits κ
  coins : ∀ n, .coin n ∈ B.made → V'.coins n = V.coins n
  shifts : ∀ x y, V.shifts x = some y → V'.shifts x = some y
theorem Base.of_ext (k : B'.key = B.key) (m : B'.made = B.made) (e : Ext V V') : Base key B V B' V' :=
  ⟨fun _ h => k ▸ h, fun h => k ▸ h, m ▸ subset_rfl, fun _ _ => by rw [e.1], fun _ _ => by rw [e.2], fun _ _ => by rw [e.3], e.4⟩
theorem Base.same (h : Base key B V B' V') : Base key B V B' V :=
  ⟨h.1, h.2, h.3, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
/-- No mark is new, spent coins stay spent, no list is new and nobody sends. -/
structure Shrinks (B B' : Book p) : Prop where
  mark : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none
  spent : ∀ j n, B.mark j (.coin n) = some .spent → B'.mark j (.coin n) = some .spent
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o
  called : B'.called = B.called
theorem Shrinks.of_eq (m : B'.mark = B.mark) (l : B'.lists = B.lists) (c : B'.called = B.called) : Shrinks B B' :=
  ⟨fun _ _ h => m ▸ h, fun _ _ h => m ▸ h, fun _ _ _ h => l ▸ h, c⟩
theorem Shrinks.refl (B : Book p) : Shrinks B B := .of_eq rfl rfl rfl
theorem shrinks_leave (B : Book p) (j n keep) : Shrinks B (B.leave j n keep) := by
  refine ⟨fun l y h => ?_, fun l m h => ?_, fun l m o h => ?_, rfl⟩
  · by_cases e : l = j
    · subst e
      simp only [Book.leave, Book.setMarks, update_self] at h
      split at h
      · rename_i i; rcases i with i | i <;> simp [i]
      · exact h
    · simpa only [Book.leave, Book.setMarks, update_of_ne e] using h
  · by_cases e : l = j
    · subst e
      simp only [Book.leave, Book.setMarks, update_self]
      rw [if_neg (by simp [Book.In, h])]; exact h
    · simpa only [Book.leave, Book.setMarks, update_of_ne e] using h
  · by_cases e : l = j
    · subst e
      simp only [Book.leave, update_self] at h
      by_cases e' : m = n
      · subst e'; simp at h
      · rwa [update_of_ne e'] at h
    · simpa only [Book.leave, update_of_ne e] using h
/-- New marks of one party, over marks that were there. -/
theorem shrinks_set (B : Book p) (j : p.Party) (f : Item → Option Mark) (h : ∀ y, f y ≠ none → B.mark j y ≠ none)
    (h' : ∀ n, B.mark j (.coin n) = some .spent → f (.coin n) = some .spent) : Shrinks B (B.setMarks j f) := by
  refine ⟨fun l y hy => ?_, fun l n hn => ?_, fun _ _ _ h => h, rfl⟩ <;> by_cases e : l = j
  · subst e; exact h y (by simpa only [Book.setMarks, update_self] using hy)
  · simpa only [Book.setMarks, update_of_ne e] using hy
  · subst e; simpa only [Book.setMarks, update_self] using h' n hn
  · simpa only [Book.setMarks, update_of_ne e] using hn
/-- Party `j` sends in the state `o` of the list `n`, and its new marks lie on items of this list. -/
structure Sends (B B' : Book p) (j : p.Party) (n : Name) (o : Open p) : Prop where
  lists : B'.lists = update B.lists j (update (B.lists j) n (some o))
  called : B'.called = update B.called j (insert o.view (B.called j))
  mark : ∀ l y, B'.mark l y ≠ none → B.mark l y ≠ none ∨ l = j ∧ y ∈ o.view.list.items
  spent : ∀ l m, B.mark l (.coin m) = some .spent → B'.mark l (.coin m) = some .spent
variable (C) in
/-- What a call does to marks, lists and views. -/
def Effect (B B' : Book p) : (x : Call p) → x.Reply → Prop
  | .hold j y, _ => B'.lists = B.lists ∧ B'.called = B.called ∧ (∀ l z, B'.mark l z ≠ none → B.mark l z ≠ none ∨ l = j ∧ z = y ∧ j ∉ C) ∧
      ∀ l m, B.mark l (.coin m) = some .spent → B'.mark l (.coin m) = some .spent
  | .list j l, some _ => (∀ y ∈ .coin l.coin :: l.items, B.mark j y = some .free) ∧ l.positions.length ≤ 16 ∧ Sends B B' j l.coin { view := { list := l } } ∧
      B'.mark j (.coin l.coin) = some .spent
  | .step j n _ reply more, some _ => ∃ o toss chals, B.lists j n = some o ∧ chals.length = more ∧ o.chals.length + more ≤ o.view.list.positions.length ∧
      Sends B B' j n ⟨⟨o.view.list, toss, o.view.steps ++ [(reply, more)]⟩, o.chals ++ chals, o.chals.length⟩
  | _, _ => Shrinks B B'
theorem length_filterMap_id {β : Type} {l : List (Option β)} (h : none ∉ l) : (l.filterMap id).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some a => simp only [List.filterMap_cons, id, List.length_cons]; rw [← ih fun e => h (List.mem_cons_of_mem _ e)]; rfl
theorem not_coin_mem_items (l : Listing p) (n : Name) : Item.coin n ∉ l.items := by simp [Listing.items]

end RobustTables.Sound.Keep
