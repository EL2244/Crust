import Refine.Serac.Proof.Book.Thin
/-! # Runs of the book, and the calls that close attempts -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {φ : Type} {ρ : φ → Flying} {m m' : Memory φ} {w : Option (ℕ × order.Order)}

theorem Always.mono {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) {c : Code π α} : Always P c → Always Q c := by
  induction c with
  | ret a => exact h a
  | draw _ _ ih => exact fun x b => ih b (x b)
  | ask y _ ih => cases y with
    | inl => exact ih _
    | inr => exact fun x r => ih r (x r)
theorem always_bind {α β : Type} {P : β → Prop} {f : α → Code π β} {c : Code π α} :
    Always P (c >>= f) ↔ Always (fun a => Always P (f a)) c := by
  induction c with
  | ret a => exact Iff.rfl
  | draw _ _ ih => exact forall_congr' ih
  | ask y _ ih => cases y with
    | inl => exact ih _
    | inr => exact forall_congr' ih
@[simp] theorem always_pure {α : Type} {P : α → Prop} {a : α} : Always P (pure a : Code π α) ↔ P a := Iff.rfl
@[simp] theorem always_map {α β : Type} {P : β → Prop} {f : α → β} {c : Code π α} : Always P (f <$> c) ↔ Always (fun a => P (f a)) c :=
  always_bind (f := fun a => pure (f a))
@[simp] theorem always_vault {x : MoulinCores.Ask π} {P : x.Reply → Prop} : Always P (MoulinCores.vault x) ↔ ∀ r, P r := Iff.rfl
@[simp] theorem always_hash {x : Common.Bytes} {P : Common.Out → Prop} :
    Always P (MoulinCores.hash (p := π) x) ↔ P (Fips204.real.out x) := Iff.rfl
theorem Takes.mono {P Q : Book π → Prop} (h : ∀ B, P B → Q B) : ∀ {l : List (Call π)} {B}, Takes C N l B P → Takes C N l B Q
  | [], _, x => h _ x
  | _ :: _, _, x => Always.mono (fun _ y => ⟨y.1, Takes.mono h y.2⟩) x
theorem takes_append {P : Book π → Prop} {l' : List (Call π)} : ∀ {l : List (Call π)} {B},
    Takes C N l B (fun B' => Takes C N l' B' P) → Takes C N (l ++ l') B P
  | [], _, x => x
  | _ :: _, _, x => Always.mono (fun _ y => ⟨y.1, takes_append y.2⟩) x

theorem InBook.tied (r : InBook η sh j ρ m w B) : Tied m := ⟨r.apart, fun h hh x e => (r.bound h hh x e).1⟩
/-- The book after it has closed some attempts at j. -/
def shut (η : Naming π) (j : π.Party) (B : Book π) (l : List Ident) : Book π := l.foldl (fun B x => B.close j (nameOf η x)) B
theorem step_close (hk : B.key.isSome) {n i : ℕ} (hr : (B.requests[n]?).isSome) :
    Book.step C N (.act n (.close i j)) B = pure (some (), B.close j (n, i)) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨r, e'⟩ := Option.isSome_iff_exists.1 hr
  simp only [Book.step, e, e', Book.act]
theorem takes_shut {P : Book π → Prop} : ∀ {l : List Ident} {B : Book π}, B.key.isSome → (∀ x ∈ l, (B.requests[η.batch x.1]?).isSome) →
    P (shut η j B l) → Takes C N (l.map fun x => .act (η.batch x.1) (.close x.2 j)) B P
  | [], _, _, _, h => h
  | x :: l, B, hk, hr, h => by
    simp only [List.map_cons, Takes]
    rw [step_close hk (hr x (by simp))]
    exact ⟨rfl, takes_shut (B := B.close j (nameOf η x)) hk (fun y hy => hr y (by simp [hy])) h⟩
theorem close_held (a : Name) (y : Item π) : (B.close j a).held j y = if B.held j y = some (.bound a) then some .free else B.held j y := by
  simp [Book.close, Book.mark, Book.setPhase]
theorem close_phase (a b : Name) : (B.close j a).phase j b = if b = a then none else B.phase j b := by
  simp [Book.close, Book.mark, Book.setPhase, Function.update_apply]
theorem shut_held (l : List Ident) (y : Item π) : (shut η j B l).held j y =
    if ∃ x ∈ l, B.held j y = some (.bound (nameOf η x)) then some .free else B.held j y := by
  induction l generalizing B with
  | nil => simp [shut]
  | cons x l ih =>
    rw [shut, List.foldl_cons, ← shut, ih, close_held]
    by_cases h : B.held j y = some (.bound (nameOf η x))
    · rw [if_pos h, if_neg (by simp), if_pos ⟨x, by simp, h⟩]
    · simp [h]
theorem shut_phase (l : List Ident) (a : Name) : (shut η j B l).phase j a = if ∃ x ∈ l, a = nameOf η x then none else B.phase j a := by
  induction l generalizing B with
  | nil => simp [shut]
  | cons x l ih =>
    rw [shut, List.foldl_cons, ← shut, ih, close_phase]
    by_cases h : a = nameOf η x <;> simp [h]
theorem shut_rest (l : List Ident) : (shut η j B l).key = B.key ∧ (shut η j B l).keyed = B.keyed ∧ (shut η j B l).requests = B.requests ∧
    (shut η j B l).status = B.status ∧ (shut η j B l).releases = B.releases := by
  induction l generalizing B with
  | nil => simp [shut]
  | cons x l ih => rw [shut, List.foldl_cons, ← shut]; exact ih
theorem nameOf_inj (f : Function.Injective η.batch) {x y : Ident} (e : nameOf η x = nameOf η y) : x = y :=
  Prod.ext (f (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

/-- B' has the key, the passes and the requests of B at j. -/
structure Grows (j : π.Party) (B B' : Book π) : Prop where
  key : B.keyed → B'.keyed ∧ B'.key = B.key
  status : ∀ n, B.status j n = .passed → B'.status j n = .passed
  requests : ∀ (n : ℕ) r, B.requests[n]? = some r → B'.requests[n]? = some r
theorem Grows.born (g : Grows j B B') {x a S} (h : Born η j B x a S) : Born η j B' x a S :=
  ⟨g.status _ h.1, let ⟨r, e, p⟩ := h.2; ⟨r, g.requests _ _ e, p⟩⟩
theorem Grows.named (g : Grows j B B') {x part S} (h : Named η sh j B x part S) : Named η sh j B' x part S := by
  unfold Named at *
  split_ifs at * with c
  · exact g.born h
  · exact ⟨g.born h.1, h.2⟩
theorem Grows.keyed (g : Grows j B B') {b} (h : B.keyed ∧ ∃ k ∈ B.key, k.pk.encode = b) : B'.keyed ∧ ∃ k ∈ B'.key, k.pk.encode = b :=
  ⟨(g.key h.1).1, (g.key h.1).2 ▸ h.2⟩
/-- An open attempt stays open where its phase and its release stay. -/
theorem Grows.open (g : Grows j B B') {a : Opened φ} (h : Open η sh j ρ B a) (p : B'.phase j (nameOf η a.key) = B.phase j (nameOf η a.key))
    (q : B'.releases (nameOf η a.key) j = B.releases (nameOf η a.key) j) : Open η sh j ρ B' a where
  born := g.born h.born
  names := ⟨h.names.1, fun part x e => g.named (h.names.2 part x e)⟩
  request := fun r e => by
    obtain ⟨r', e', -⟩ := h.born.2
    have := (g.requests _ _ e').symm.trans e
    exact h.request r (by cases this; exact e')
  phase := by
    have := h.phase
    cases e : a.flight <;> simp only [e, Flies] at this ⊢
    · rw [p]; exact this
    · rw [p, q]; exact this
theorem shut_grows (l : List Ident) : Grows j B (shut η j B l) := by
  obtain ⟨a, b, c, d, -⟩ := shut_rest (η := η) (j := j) (B := B) l
  exact ⟨fun h => ⟨b ▸ h, a⟩, fun n h => d ▸ h, fun n r h => c ▸ h⟩
theorem hold_bound (x : Ident) : hold η sh ρ m w (.bound x) = .free ∨ hold η sh ρ m w (.bound x) = .bound (nameOf η x) := by
  simp only [hold]; split_ifs <;> simp
theorem mem_keys {x : Ident} : x ∈ m.keys ↔ ∃ a ∈ m.attempts, a.key = x := List.mem_map
theorem same_key (t : m.Apart) {a b : Opened φ} (ha : a ∈ m.attempts) (hb : b ∈ m.attempts) (e : a.key = b.key) : a = b :=
  List.inj_on_of_nodup_map t.2.2.2.1 ha hb e
theorem same_id (t : m.Apart) {a b : Kept} (ha : a ∈ m.items) (hb : b ∈ m.items) (e : a.id = b.id) : a = b :=
  List.inj_on_of_nodup_map t.1 ha hb e

/-- A step that only closes and erases is matched by the calls that close. -/
theorem InBook.thin (f : Fits η sh j C) (r : InBook η sh j ρ m w B) (t : Thins m m') :
    InBook η sh j ρ m' w (shut η j B (m.keys.filter (· ∉ m'.keys))) := by
  set l := m.keys.filter (· ∉ m'.keys) with hl
  have g := shut_grows (η := η) (j := j) (B := B) l
  have sub : ∀ x ∈ m'.keys, x ∈ m.keys := fun x hx => let ⟨a, ha, e⟩ := mem_keys.1 hx; mem_keys.2 ⟨a, t.attempts ha, e⟩
  have inl : ∀ x, x ∈ l ↔ x ∈ m.keys ∧ x ∉ m'.keys := by simp [hl]
  refine ⟨g.keyed r.key, t.tied.1, fun h' hh x e => ⟨t.tied.2 h' hh x e, ?_⟩, fun h' hh e => ?_, fun h' hh b => ?_, fun x hx => ?_,
    fun x hx b => g.born (r.pools x (t.pools hx) b), fun a ha => g.open (r.attempts a (t.attempts ha)) ?_ ?_, fun x hx => ?_⟩
  · obtain ⟨h, hm, rfl⟩ := t.items h' hh
    cases s : h.state with
    | bound y => exact (r.bound h hm y s).2
    | _ => simp [s, settle] at e
  · obtain ⟨h, hm, rfl⟩ := t.items h' hh
    refine r.locked h hm ?_
    cases s : h.state <;> simp [s, settle] at e ⊢
    split_ifs at e
  · obtain ⟨h, hm, rfl⟩ := t.items h' hh
    obtain ⟨a, c, d⟩ := r.items h hm b
    refine ⟨g.named a, fun y hy => ?_, d⟩
    rw [shut_held, c y hy]
    cases s : h.state with
    | bound x =>
      have hx := (r.bound h hm x s).1
      by_cases k : x ∈ m'.keys
      · have past : (∃ a ∈ m'.attempts, a.key = x ∧ ∃ f ∈ a.flight, stages sh.group.profile < (ρ f).sent) ↔
            ∃ a ∈ m.attempts, a.key = x ∧ ∃ f ∈ a.flight, stages sh.group.profile < (ρ f).sent := by
          refine ⟨fun ⟨a, ha, e⟩ => ⟨a, t.attempts ha, e⟩, fun ⟨a, ha, e, p⟩ => ?_⟩
          obtain ⟨a', ha', e'⟩ := mem_keys.1 k
          cases same_key r.apart ha (t.attempts ha') (e.trans e'.symm)
          exact ⟨_, ha', e, p⟩
        have same : hold η sh ρ m' w (settle m'.keys (.bound x)) = hold η sh ρ m w (.bound x) := by
          simp only [settle, if_pos k, hold, past]
        rw [if_neg, same]
        rintro ⟨z, hz, e⟩
        rcases hold_bound (η := η) (sh := sh) (ρ := ρ) (m := m) (w := w) x with p | p <;> rw [p] at e
        · cases e
        · cases nameOf_inj f.batch (Hold.bound.inj (Option.some.inj e))
          exact ((inl _).1 hz).2 k
      · have free : hold η sh ρ m' w (settle m'.keys (.bound x)) = .free := by simp only [settle, if_neg k, hold]
        rw [free]
        refine ite_eq_left_iff.2 fun q => ?_
        rcases hold_bound (η := η) (sh := sh) (ρ := ρ) (m := m) (w := w) x with p | p
        · rw [p]
        · exact absurd ⟨x, (inl x).2 ⟨hx, k⟩, by rw [p]⟩ q
    | _ => simp [settle, hold]
  · obtain ⟨a, c⟩ := r.kits x (t.kits hx)
    exact ⟨g.born a, by rw [shut_held, c]; simp⟩
  · rw [shut_phase, if_neg]
    rintro ⟨z, hz, e⟩
    cases nameOf_inj f.batch e
    exact ((inl _).1 hz).2 (mem_keys.2 ⟨a, ha, rfl⟩)
  · rw [(shut_rest l).2.2.2.2]
  · obtain ⟨a, b, c⟩ := r.work x hx
    refine ⟨a, b, fun s => ?_⟩
    obtain ⟨p, q, u, v⟩ := c s
    refine ⟨by rw [(shut_rest l).2.2.1, (shut_rest l).2.2.2.1]; exact p, fun y hy => by rw [shut_held, q y hy]; simp,
      fun z hz => ⟨g.named (u z hz).1, fun h' hh e => ?_⟩, v⟩
    obtain ⟨h, hm, rfl⟩ := t.items h' hh
    simp [(u z hz).2 h hm e, settle]
theorem InBook.keySome (r : InBook η sh j ρ m w B) : B.key.isSome := let ⟨_, e, _⟩ := r.key.2; Option.isSome_iff_exists.2 ⟨_, e⟩
theorem InBook.asked (r : InBook η sh j ρ m w B) {x : Ident} (h : x ∈ m.keys) : (B.requests[η.batch x.1]?).isSome := by
  obtain ⟨a, ha, rfl⟩ := mem_keys.1 h
  obtain ⟨q, e, -⟩ := (r.attempts a ha).born.2
  exact Option.isSome_iff_exists.2 ⟨q, e⟩
theorem takes_closes (f : Fits η sh j C) (r : InBook η sh j ρ m w B) (t : Thins m m') :
    Takes C N (closes η j m m') B (InBook η sh j ρ m' w) :=
  takes_shut r.keySome (fun _ hx => r.asked (List.mem_filter.1 hx).1) (r.thin f t)

end Refine.Serac.Model
