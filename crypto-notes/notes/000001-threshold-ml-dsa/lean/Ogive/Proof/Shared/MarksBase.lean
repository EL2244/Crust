import Ogive.Statement.Keeper
/-! # Marks: the acts on a keeper, and what each act changes -/
noncomputable section
namespace Ogive
open Classical Function Common
variable {f : Form} {Γ : Setting} {X Y : Type}
def Attempt.key (y : Attempt) : Hash × ℕ := (y.pid, y.j)
def Block.size : Block f Γ → ℕ | committed K => K | opened K .. => K
/-- The second pool is the first, with a counter that is not smaller. -/
structure Pool.Later (P P' : Pool f Γ X) : Prop where
  (S : P'.S = P.S) (p : P'.p = P.p) (toss : P'.toss = P.toss) (J : P'.J = P.J) (next : P.next ≤ P'.next)
theorem Pool.Later.refl (P : Pool f Γ X) : P.Later P := ⟨rfl, rfl, rfl, rfl, le_rfl⟩
/-- The second list is the first, but for what the form adds. -/
structure Listed.Alike (l l' : Listed Y) : Prop where (pid : l'.pid = l.pid) (mu : l'.mu = l.mu) (places : l'.places = l.places)

namespace Keeper
/-- The acts that the steps make. -/
inductive Act (f : Form) (Γ : Setting) (X Y : Type)
  | keep (pid : Hash) (P : Pool f Γ X) | advance (pid : Hash) (P : Pool f Γ X) (n : ℕ) | commit (pid : Hash) (P : Pool f Γ X) (a K : ℕ)
  | drop (pid : Hash) | clear (x : Hash × ℕ) | «open» (x : Hash × ℕ) (K : ℕ) (cm : Fin f.places → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (ct : Hash)
  | take (x : Hash × ℕ) (l : List Attempt) | list (d : Hash) (places : List (Hash × ℕ)) (l : Listed Y) | shut (d : Hash)
  | onList (d : Hash) (l : Listed Y) (y : Y) | onPool (pid : Hash) (P : Pool f Γ X) (x : X) | close (d : Hash) (l : Listed Y) (m : ℕ)
variable (k : Keeper f Γ X Y)
/-- What an act asks of the keeper. -/
def Act.Ok : Act f Γ X Y → Prop
  | keep _ P => P.next = 0
  | advance pid P n => k.pools pid = some P ∧ P.next ≤ n
  | commit pid P a K => k.pools pid = some P ∧ 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ a
  | drop _ | clear _ | shut _ => True
  | «open» x K .. => k.blocks x = some (.committed K)
  | take x l => ∃ K cm sum ct P, k.blocks x = some (.opened K cm sum ct) ∧ k.pools x.1 = some P ∧
      ∀ y ∈ l, y.pid = x.1 ∧ x.2 ≤ y.j ∧ y.j < x.2 + K ∧ y.toss = P.toss ∧ y.ct = ct
  | list d places l => k.lists d = none ∧ places.mapM k.free = some l.places ∧ places.Nodup ∧ 1 ≤ places.length ∧ places.length ≤ 64 ∧
      (k.pools l.pid).isSome
  | onList d l _ | close d l _ => k.lists d = some l
  | onPool pid P _ => k.pools pid = some P
def act : Act f Γ X Y → Keeper f Γ X Y
  | .keep pid P => k.keep pid P
  | .advance pid P n => k.setPool pid { P with next := n }
  | .commit pid P a K => (k.setPool pid { P with next := a + K }).setBlock (pid, a) (some (.committed K))
  | .drop pid => k.drop pid
  | .clear x => k.setBlock x none
  | .open x K cm sum ct => k.setBlock x (some (.opened K cm sum ct))
  | .take x l => (k.setBlock x none).release l
  | .list d places l => { k.setList d (some l) with free := fun x => if x ∈ places then none else k.free x }
  | .shut d => k.setList d none
  | .onList d l y => k.setList d (some { l with more := y })
  | .onPool pid P x => k.setPool pid { P with more := x }
  | .close d l m => (k.setList d none).release (l.places.drop m)
/-- One act or none. -/
def Op (k' : Keeper f Γ X Y) : Prop := k' = k ∨ ∃ m : Act f Γ X Y, m.Ok k ∧ k' = k.act m
/-- A run of acts, each of which meets A. -/
inductive Acts (A : Keeper f Γ X Y → Act f Γ X Y → Prop) (k : Keeper f Γ X Y) : Keeper f Γ X Y → Prop
  | refl : Acts A k k
  | step {k' : Keeper f Γ X Y} (m : Act f Γ X Y) : Acts A k k' → m.Ok k' → A k' m → Acts A k (k'.act m)
abbrev Ops (k k' : Keeper f Γ X Y) : Prop := Acts (fun _ _ => True) k k'
variable {k} {k' k'' : Keeper f Γ X Y} {m : Act f Γ X Y} {A A' : Keeper f Γ X Y → Act f Γ X Y → Prop}
theorem Acts.one (h : m.Ok k) (a : A k m) : Acts A k (k.act m) := .step m .refl h a
theorem Acts.trans (h : Acts A k k') (h' : Acts A k' k'') : Acts A k k'' := by
  induction h' with
  | refl => exact h
  | step m _ o a ih => exact .step m ih o a
theorem Acts.mono (h : Acts A k k') (i : ∀ k m, A k m → A' k m) : Acts A' k k' := by
  induction h with
  | refl => exact .refl
  | step m _ o a ih => exact .step m ih o (i _ _ a)
theorem Acts.ops (h : Acts A k k') : Ops k k' := h.mono fun _ _ _ => trivial
theorem Op.ops (h : k.Op k') : Ops k k' := by
  rcases h with rfl | ⟨m, o, rfl⟩
  exacts [.refl, .one o trivial]
/-- A property that each act keeps holds after a run. -/
theorem Acts.keeps {I : Keeper f Γ X Y → Prop} (h : Acts A k k') (step : ∀ k m, I k → m.Ok k → A k m → I (k.act m)) (i : I k) : I k' := by
  induction h with
  | refl => exact i
  | step m _ o a ih => exact step _ m ih o a

/-! ## What an act changes -/
theorem release_free {l : List Attempt} {x : Hash × ℕ} {y : Attempt} (h : (k.release l).free x = some y) :
    y ∈ l ∧ y.key = x ∨ k.free x = some y := by
  simp only [release] at h
  cases e : l.find? fun a => (a.pid, a.j) = x with
  | none => rw [e] at h; exact .inr h
  | some z =>
    rw [e] at h; cases h
    exact .inl ⟨List.mem_of_find?_eq_some e, by simpa [Attempt.key] using List.find?_some e⟩
theorem release_free_mem {l : List Attempt} {y : Attempt} (h : y ∈ l) : ∃ z ∈ l, z.key = y.key ∧ (k.release l).free y.key = some z := by
  simp only [release]
  cases e : l.find? fun a => (a.pid, a.j) = y.key with
  | none => simpa [Attempt.key] using List.find?_eq_none.1 e y h
  | some z => exact ⟨z, List.mem_of_find?_eq_some e, by simpa [Attempt.key] using List.find?_some e, rfl⟩
theorem forall₂_of_mapM {α β : Type} {g : α → Option β} {l : List α} {l' : List β} (h : l.mapM g = some l') :
    List.Forall₂ (fun x y => g x = some y) l l' := by
  induction l generalizing l' with
  | nil => cases h; exact .nil
  | cons x l ih =>
    rw [List.mapM_cons] at h
    cases e : g x with
    | none => rw [e] at h; cases h
    | some y =>
      cases e' : l.mapM g with
      | none => rw [e, e'] at h; cases h
      | some t => rw [e, e'] at h; cases h; exact .cons e (ih e')
theorem seen_act {pid : Hash} (h : pid ∈ k.seen) : pid ∈ (k.act m).seen := by
  cases m with
  | keep p P => simp only [act, keep]; split_ifs; exacts [h, List.mem_cons_of_mem _ h]
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop]; exact h
/-- A pool after an act was there before, or is kept by this act. -/
theorem pools_act (o : m.Ok k) {pid : Hash} {P' : Pool f Γ X} (h : (k.act m).pools pid = some P') :
    (∃ P, k.pools pid = some P ∧ P.Later P') ∨ m = .keep pid P' ∧ pid ∉ k.seen := by
  have key {p : Hash} {P Q : Pool f Γ X} (h : (if pid = p then some Q else k.pools pid) = some P') (e : k.pools p = some P) (l : P.Later Q) :
      ∃ P, k.pools pid = some P ∧ P.Later P' := by
    split_ifs at h with c
    · cases h; exact ⟨P, c ▸ e, l⟩
    · exact ⟨P', h, .refl _⟩
  cases m with
  | keep p P =>
    simp only [act, keep] at h; split_ifs at h with c
    · exact .inl ⟨P', h, .refl _⟩
    · simp only [update_apply] at h; split_ifs at h with e
      · cases h; cases e; exact .inr ⟨rfl, c⟩
      · exact .inl ⟨P', h, .refl _⟩
  | advance p P n => simp only [act, setPool, update_apply] at h; exact .inl (key h o.1 ⟨rfl, rfl, rfl, rfl, o.2⟩)
  | commit p P a K =>
    simp only [act, setPool, setBlock, update_apply] at h; exact .inl (key h o.1 ⟨rfl, rfl, rfl, rfl, o.2.2.2.trans (Nat.le_add_right ..)⟩)
  | onPool p P x => simp only [act, setPool, update_apply] at h; exact .inl (key h o ⟨rfl, rfl, rfl, rfl, le_rfl⟩)
  | drop p =>
    simp only [act, drop, update_apply] at h; split_ifs at h
    exact .inl ⟨P', h, .refl _⟩
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl ⟨P', h, .refl _⟩
/-- A pool stays, unless it is dropped. -/
theorem act_pools (o : m.Ok k) {pid : Hash} {P : Pool f Γ X} (s : pid ∈ k.seen) (h : k.pools pid = some P) :
    (∃ P', (k.act m).pools pid = some P' ∧ P.Later P') ∨ m = .drop pid := by
  have key {p : Hash} {Q : Pool f Γ X} (Q' : Pool f Γ X) (e : k.pools p = some Q) (l : Q.Later Q') :
      ∃ P', (if pid = p then some Q' else k.pools pid) = some P' ∧ P.Later P' := by
    split_ifs with c
    · subst c; rw [e] at h; cases h; exact ⟨Q', rfl, l⟩
    · exact ⟨P, h, .refl _⟩
  cases m with
  | keep p Q =>
    refine .inl ⟨P, ?_, .refl _⟩
    simp only [act, keep]; split_ifs with c
    · exact h
    · simp only [update_apply, if_neg fun e : pid = p => c (e ▸ s), h]
  | advance p P n => simp only [act, setPool, update_apply]; exact .inl (key _ o.1 ⟨rfl, rfl, rfl, rfl, o.2⟩)
  | commit p P a K =>
    simp only [act, setPool, setBlock, update_apply]; exact .inl (key _ o.1 ⟨rfl, rfl, rfl, rfl, o.2.2.2.trans (Nat.le_add_right ..)⟩)
  | onPool p P x => simp only [act, setPool, update_apply]; exact .inl (key _ o ⟨rfl, rfl, rfl, rfl, le_rfl⟩)
  | drop p =>
    by_cases c : pid = p
    · exact .inr (c ▸ rfl)
    · exact .inl ⟨P, by simp only [act, drop, update_apply, if_neg c, h], .refl _⟩
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop]; exact .inl ⟨P, h, .refl _⟩
/-- A block after an act stood before, was opened by this act, or was committed by it. -/
theorem blocks_act (o : m.Ok k) {x : Hash × ℕ} {b : Block f Γ} (h : (k.act m).blocks x = some b) :
    k.blocks x = some b ∨ (∃ K cm sum ct, m = .open x K cm sum ct ∧ k.blocks x = some (.committed K) ∧ b = .opened K cm sum ct) ∨
      ∃ P K, m = .commit x.1 P x.2 K ∧ b = .committed K := by
  cases m with
  | keep p P => simp only [act, keep] at h; split_ifs at h <;> exact .inl h
  | commit p P a K =>
    simp only [act, setBlock, setPool, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inr (.inr ⟨P, K, rfl, rfl⟩)
    · exact .inl h
  | «open» y K cm sum ct =>
    simp only [act, setBlock, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inr (.inl ⟨K, cm, sum, ct, rfl, o, rfl⟩)
    · exact .inl h
  | drop p => simp only [act, drop] at h; split_ifs at h; exact .inl h
  | clear y => simp only [act, setBlock, update_apply] at h; split_ifs at h; exact .inl h
  | take y l => simp only [act, setBlock, release, update_apply] at h; split_ifs at h; exact .inl h
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl h
/-- A free record after an act was free before, or comes from a take or a close. -/
theorem free_act {x : Hash × ℕ} {y : Attempt} (h : (k.act m).free x = some y) :
    k.free x = some y ∨ (∃ b l, m = .take b l ∧ y ∈ l ∧ y.key = x) ∨ ∃ d l c, m = .close d l c ∧ y ∈ l.places.drop c ∧ y.key = x := by
  cases m with
  | keep p P => simp only [act, keep] at h; split_ifs at h <;> exact .inl h
  | drop p => simp only [act, drop] at h; split_ifs at h; exact .inl h
  | list d places l => simp only [act] at h; split_ifs at h; exact .inl h
  | take b l => exact (release_free h).elim (fun e => .inr (.inl ⟨b, l, rfl, e⟩)) .inl
  | close d l c => exact (release_free h).elim (fun e => .inr (.inr ⟨d, l, c, rfl, e⟩)) .inl
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl h
/-- A list after an act stood before, or is made by this act. -/
theorem lists_act (o : m.Ok k) {d : Hash} {l' : Listed Y} (h : (k.act m).lists d = some l') :
    (∃ l, k.lists d = some l ∧ l.Alike l') ∨ ∃ places, m = .list d places l' := by
  have r (e : k.lists d = some l') : ∃ l, k.lists d = some l ∧ l.Alike l' := ⟨l', e, rfl, rfl, rfl⟩
  cases m with
  | keep p P => simp only [act, keep] at h; split_ifs at h <;> exact .inl (r h)
  | drop p => exact .inl (r (Option.filter_eq_some_iff.1 h).1)
  | list e places l =>
    simp only [act, setList, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inr ⟨places, rfl⟩
    · exact .inl (r h)
  | onList e l y =>
    simp only [act, setList, update_apply] at h; split_ifs at h with c
    · cases h; cases c; exact .inl ⟨l, o, rfl, rfl, rfl⟩
    · exact .inl (r h)
  | shut e => simp only [act, setList, update_apply] at h; split_ifs at h; exact .inl (r h)
  | close e l c => simp only [act, setList, release, update_apply] at h; split_ifs at h; exact .inl (r h)
  | _ => dsimp only [act, setPool, setBlock, setList, release, drop] at h; exact .inl (r h)
/-- A list stays, unless it is shut or closed, or a pool is dropped. -/
theorem act_lists (o : m.Ok k) {d : Hash} {l : Listed Y} (h : k.lists d = some l) :
    (∃ l', (k.act m).lists d = some l' ∧ l.Alike l') ∨
      (k.act m).lists d = none ∧ (m = .shut d ∨ (∃ c, m = .close d l c) ∨ ∃ pid, m = .drop pid) := by
  have r (e : (k.act m).lists d = k.lists d) : ∃ l', (k.act m).lists d = some l' ∧ l.Alike l' := ⟨l, e.trans h, rfl, rfl, rfl⟩
  cases m with
  | keep p P => exact .inl (r (by simp only [act, keep]; split_ifs <;> rfl))
  | drop p =>
    cases e : (k.act (.drop p)).lists d with
    | none => exact .inr ⟨rfl, .inr (.inr ⟨p, rfl⟩)⟩
    | some l' => have := (Option.filter_eq_some_iff.1 e).1; rw [h] at this; cases this; exact .inl ⟨l, rfl, rfl, rfl, rfl⟩
  | list e places l' =>
    have c : d ≠ e := fun c => by subst c; rw [o.1] at h; cases h
    exact .inl (r (by simp only [act, setList, update_apply, if_neg c]))
  | onList e l' y =>
    by_cases c : d = e
    · subst c; have : k.lists d = some l' := o
      rw [h] at this; cases this; exact .inl ⟨{ l with more := y }, by simp only [act, setList, update_self], rfl, rfl, rfl⟩
    · exact .inl (r (by simp only [act, setList, update_apply, if_neg c]))
  | shut e =>
    by_cases c : d = e
    · subst c; exact .inr ⟨by simp only [act, setList, update_self], .inl rfl⟩
    · exact .inl (r (by simp only [act, setList, update_apply, if_neg c]))
  | close e l' c =>
    by_cases c : d = e
    · subst c; have : k.lists d = some l' := o
      rw [h] at this; cases this; exact .inr ⟨by simp only [act, setList, release, update_self], .inr (.inl ⟨_, rfl⟩)⟩
    · exact .inl (r (by simp only [act, setList, release, update_apply, if_neg c]))
  | _ => exact .inl (r (by dsimp only [act, setPool, setBlock, setList, release, drop]))
end Keeper
end Ogive
