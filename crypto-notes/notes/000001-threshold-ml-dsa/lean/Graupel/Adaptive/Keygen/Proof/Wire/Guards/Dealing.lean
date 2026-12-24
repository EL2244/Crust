import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Deal
/-! # From the game over three parts to the game over the tables: the calls of round 24 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Guard.Deal
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View follows honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Echoed Lines Coins Peer Hosting Exact Message among prim less)
open Plays (mem_honest)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {P : Stand} {a b : Coins}
  {k : Desk Λ} {B : Option (Finset Party)} {g : Config (scheme F T N)} {i j : Party} {C B' : Finset Party}

/-! ## An uploader other than h deals -/
/-- The calls of round 24, on the history d, with the draw f and the rest u. -/
def dealing {α : Type} (T N : ℕ) (i : Party) (d : Λ.Hist) (f : Keygen.Links.ErrorTape → Point)
    (u : Keygen.Links.ErrorTape → (Party → Point) → (Party → Point) → α) : Steps Λ α := do
  let t ← prim (.errors i d)
  let s ← among (· ∈ follows T N i) fun j => prim (.point i j true d)
  let c ← among (fun j => Peer N i j ∧ j ∉ follows T N i) fun j => prim (.encrypt i j d (Keygen.Whole.through T N i (f t) s j))
  pure (u t s c)
theorem deals_other {α : Type} {V : Vault Λ} {x y d f} {u : _ → _ → _ → α} (ne : i ≠ h) (o : y.1 = x.1)
    (s : ∀ z, Free N h k B z → x.2.2.1 z = y.2 (.inr z)) :
    Exact (fun r r' => Still (Free N h k B) V x y r r' ∧ ∃ t s c, r.1 = u t s c)
      (lawWith (storeL T N h e P a b C B') (dealing T N i d f u) (V.store, x)) (lawWith (storeR N h e P C) (dealing T N i d f u) (V, y)) := by
  refine seq_exact (plain_on (S := Free N h k B) (z := .errors i d) (by rw [laying, if_neg ne]; rfl) (if_neg ne)
    ⟨⟨ne, nofun⟩, fun _ => trivial⟩ (leaves_keep _) rfl o s) ?_
  rintro ⟨t, w₁, x₁⟩ ⟨_, V₁, y₁⟩ ⟨rfl, l₁, l₂, q₁⟩
  dsimp only at l₁ l₂ q₁ ⊢
  subst w₁ V₁
  have s₁ z m := q₁.gains.same (s z m)
  refine seq_exact (among_on (S := Free N h k B) q₁.gains.answers.1 s₁ fun j _ _ m o s => plain_on (z := .point i j true d)
    (if_neg fun c => ne c.1) ?_ (Inside.map (inside_stream _ _ _ _ (free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inl ne)))) (leaves_keep _) rfl o s) ?_
  · rw [guarded, if_neg (by simp), if_neg fun c => ne c.1]
    exact (congrArg (· <$> _) (funext fun _ => by rw [if_neg fun c => ne c.1]; rfl)).trans (id_map _)
  rintro ⟨z, w₂, x₂⟩ ⟨_, V₂, y₂⟩ ⟨rfl, l₁, l₂, q₂⟩
  dsimp only at l₁ l₂ q₂ ⊢
  subst w₂ V₂
  refine seq_exact (among_on (S := Free N h k B) q₂.gains.answers.1 (fun z m => q₂.gains.same (s₁ z m)) fun j _ _ m o s =>
    plain_on (z := .encrypt i j d _) (if_neg fun c => ne c.1) (if_pos ne)
      (Inside.map (inside_stream _ _ _ _ (free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inl ne)))) (leaves_keep _) rfl o s) ?_
  rintro ⟨c, w₃, x₃⟩ ⟨_, V₃, y₃⟩ ⟨rfl, l₁, l₂, q₃⟩
  exact .pure ⟨⟨rfl, l₁, l₂, (q₁.trans q₂).trans q₃⟩, _, _, _, rfl⟩

/-! ## Party h deals -/
/-- The table of the parts gains the value u at the cell z, and the class n is used. -/
structure Put (z : Secret Λ) (u : Tools.Secret.Ans Λ z) (n : Class) (x x' : Lower Λ) : Prop where
  rest : x'.1 = x.1 ∧ x'.2.1 = x.2.1
  self : x'.2.2.1 z = some u
  other : ∀ z', z' ≠ z → x'.2.2.1 z' = x.2.2.1 z'
  used : ∀ m, m ≠ n → x'.2.2.2 m = x.2.2.2 m
theorem read_new {x : Lower Λ} {z : Secret Λ} {n : Class} (q : n.Value ≃ Tools.Secret.Ans Λ z) (c : x.2.2.1 z = none) (c' : ¬ x.2.2.2 n) :
    ∃ x', pieces T N h e P a b (.inr (.inr ⟨z, some ⟨n, q⟩⟩)) x = .pure (q (values T N h e P a b n), x') ∧
      Put z (q (values T N h e P a b n)) n x x' := by
  rw [pieces_read]
  unfold Keygen.Links.Plant.planted
  simp only [c, if_neg c', PMF.pure_map]
  refine ⟨_, rfl, ⟨rfl, rfl⟩, ?_, fun _ l => ?_, fun _ l => ?_⟩ <;> dsimp only
  exacts [put_self .., put_ne l, put_ne l]
variable (T N h e k) in
def cellAt (d : Λ.Hist) (j : Party) : Λ.Paired Λ.Name Λ.Hist :=
  ((names k h j, min h j, max h j), h, j, if j ∈ follows T N h then .point d.1 d else .encrypt d.1 d)
variable (T N h e) in
def valueAt (V : Vault Λ) (j : Party) : Lines :=
  ((e.dealt j).1, if j ∈ follows T N h then V.given j else e.sealed j - V.given j, (e.dealt j).2.2)
variable (T N h e k) in
/-- Party h has dealt to the honest parties of D, on the history d. -/
def Dealt (d : Λ.Hist) (D : Party → Prop) (x : Lower Λ) (V : Vault Λ) : Prop := ∀ j ∉ k.fallen, (¬ D j → ¬ x.2.2.2 (.dealt j)) ∧
  ∀ z, Dealing h j z → x.2.2.1 (.inl z) = if D j ∧ z = cellAt T N h k d j then some (valueAt T N h e V j) else none
variable (T N h e k) in
/-- The relation while h deals, from the answers o on. -/
structure Loose (o : Answers) (d : Λ.Hist) (n : ℕ) (D : Party → Prop) (x : Lower Λ) (V : Vault Λ) (y : Tables Λ) : Prop where
  vault : V.store = k.vault.store ∧ V.pad = k.vault.pad
  answers : y.1 = x.1
  grows : ∀ z u, o z = some u → x.1 z = some u
  hashes : ∀ z, y.2 (.inl z) = x.2.1.1 z
  size : {z | x.2.1.1 z ≠ none}.encard ≤ n
  tags : TagsBut k (Tested k h) x.2.2.1
  prints : Prints N h k none x.2.1.1 x.2.1.2
  same : ∀ z, ¬ Apart N h k none z → x.2.2.1 z = y.2 (.inr z)
  blind : ∀ z, Apart N h k none z → ¬ Shown k.fallen z → y.2 (.inr z) = none
  coins : ∀ i ∉ k.fallen, ¬ x.2.2.2 (.coin i) ∧ ∀ d z, x.2.2.1 (.inr (.coinKey i d z)) = none
  blank : ∀ z, Sealed k z → x.2.2.1 (.inl z) = none
  fresh : ∀ p, ¬ x.2.2.2 (.hidden p) ∧ ¬ x.2.2.2 (.named p)
  deals : Dealt T N h e k d D x V
section
variable {o : Answers} {d : Λ.Hist} {n : ℕ} {D D' : Party → Prop} {x x' : Lower Λ} {V V' : Vault Λ} {y y' : Tables Λ}
theorem Loose.congr (c : Loose T N h e k o d n D x V y) (l : ∀ j ∉ k.fallen, D' j ↔ D j) :
    Loose T N h e k o d n D' x V y := { c with deals := fun j m => by rw [l j m]; exact c.deals j m }
theorem Loose.quiet (c : Loose T N h e k o d n D x V y) (q : Quiet (Free N h k none) x x' y y') (m : j ∈ k.fallen) (u) :
    Loose T N h e k o d n D x' { V with given := update V.given j u } y' := by
  have off {z} (m : Apart N h k none z) := q.gains.off fun u => u.1 m
  refine ⟨c.vault, q.gains.answers.1, fun z u l => q.gains.answers.2 z u (c.grows z u l),
    fun z => (q.right z).trans ((c.hashes z).trans (congrFun q.left z).symm), q.left ▸ c.size,
    c.tags.gain q.gains fun _ _ _ _ _ l => (l.2 _ _ _ _ _ rfl).elim, q.left ▸ q.gains.vowed ▸ c.prints, fun z l => q.gains.same (c.same z l),
    fun z l l' => (off l).2.trans (c.blind z l l'), fun i l => ⟨q.gains.used ▸ (c.coins i l).1, fun d z =>
      (off (z := .inr (.coinKey i d z)) l).1.trans ((c.coins i l).2 d z)⟩, fun z l => (off (z := .inl z) (.inr (.inl l))).1.trans (c.blank z l),
    q.gains.used ▸ c.fresh, fun i l => ⟨q.gains.used ▸ (c.deals i l).1, fun z l' => ?_⟩⟩
  rw [(off (z := .inl z) (.inl ⟨i, l, l'⟩)).1, (c.deals i l).2 z l', valueAt, valueAt]
  dsimp only
  rw [update_of_ne (by rintro rfl; exact l m)]
theorem Loose.put {z u m} (c : Loose T N h e k o d n D x V y) (q : Put z u m x x')
    (cell : (∃ s d, z = .inr (.errors s h d)) ∨ ∃ j ∉ k.fallen, ∃ z', z = .inl z' ∧ Dealing h j z')
    (kind : m = .errors ∨ ∃ j, m = .dealt j) (vault : V'.store = V.store ∧ V'.pad = V.pad) (deals : Dealt T N h e k d D' x' V') :
    Loose T N h e k o d n D' x' V' y := by
  have apart : Apart N h k none z := by
    rcases cell with ⟨_, _, rfl⟩ | ⟨j, l, _, rfl, l'⟩
    exacts [rfl, .inl ⟨j, l, l'⟩]
  have used (m') (l : m' ≠ .errors) (l' : ∀ j, m' ≠ .dealt j) : x'.2.2.2 m' = x.2.2.2 m' :=
    q.used m' (by rcases kind with rfl | ⟨j, rfl⟩; exacts [l, l' j])
  refine ⟨⟨vault.1.trans c.vault.1, vault.2.trans c.vault.2⟩, q.rest.1 ▸ c.answers, q.rest.1 ▸ c.grows, q.rest.2 ▸ c.hashes, q.rest.2 ▸ c.size,
    fun n i j z' d u v l => c.tags n i j z' d u v (q.other _ ?_ ▸ l), q.rest.2 ▸ c.prints,
    fun z' l => (q.other z' (by rintro rfl; exact l apart)).trans (c.same z' l), c.blind,
    fun i l => ⟨used (.coin i) nofun nofun ▸ (c.coins i l).1, fun d z' => (q.other _ ?_).trans ((c.coins i l).2 d z')⟩,
    fun z' l => (q.other _ ?_).trans (c.blank z' l), fun p => ⟨used (.hidden p) nofun nofun ▸ (c.fresh p).1,
      used (.named p) nofun nofun ▸ (c.fresh p).2⟩, deals⟩
  · rintro rfl; exact tag_free apart
  · rintro rfl; rcases cell with ⟨_, _, ⟨⟩⟩ | ⟨_, -, _, ⟨⟩, -⟩
  · rintro rfl
    rcases cell with ⟨_, _, ⟨⟩⟩ | ⟨_, -, _, ⟨⟩, l'⟩
    obtain ⟨_, _, _, _ | _ | _ | _ | _⟩ := z' <;> first | exact l | exact l'
theorem dealing_cell : Dealing h j (cellAt T N h k d j) := by unfold cellAt; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem dealing_one {j' z} (l : Dealing (Λ := Λ) h j z) (l' : Dealing h j' z) : j = j' := by
  obtain ⟨_, _, _, _ | _ | _ | _ | _⟩ := z <;> first | exact l.elim | exact l.2.1.symm.trans l'.2.1
/-- The point for the honest party j is dealt, and the store of the layer notes u. -/
theorem Loose.deal {u} (c : Loose T N h e k o d n D x V y) (m : j ∉ k.fallen)
    (q : Put (.inl (cellAt T N h k d j)) (valueAt T N h e { V with given := update V.given j u } j) (.dealt j) x x')
    (l : ∀ i, D' i ↔ D i ∨ i = j) : Loose T N h e k o d n D' x' { V with given := update V.given j u } y := by
  refine c.put q (.inr ⟨j, m, _, rfl, dealing_cell⟩) (.inr ⟨j, rfl⟩) ⟨rfl, rfl⟩ fun i mi => ?_
  by_cases s : i = j
  · subst s
    refine ⟨fun l' => (l' ((l i).2 (.inr rfl))).elim, fun z l' => ?_⟩
    by_cases s : z = cellAt T N h k d i
    · rw [if_pos ⟨(l i).2 (.inr rfl), s⟩, s]; exact q.self
    · rw [if_neg fun u => s u.2, q.other _ fun u => s (Sum.inl.inj u), (c.deals i mi).2 z l', if_neg fun u => s u.2]
  · refine ⟨fun l' => q.used _ (fun u => s (Class.dealt.inj u)) ▸ (c.deals i mi).1 fun u => l' ((l i).2 (.inl u)), fun z l' => ?_⟩
    rw [q.other (.inl z) fun u => s (dealing_one l' (by rw [Sum.inl.inj u]; exact dealing_cell)), (c.deals i mi).2 z l', l i, or_iff_left s, valueAt, valueAt]
    dsimp only
    rw [update_of_ne s]
theorem Loose.unread (c : Loose T N h e k o d n D x V y) (m : j ∉ k.fallen) (l : ¬ D j) :
    x.2.2.1 (.inl (cellAt T N h k d j)) = none ∧ ¬ x.2.2.2 (.dealt j) :=
  ⟨((c.deals j m).2 _ dealing_cell).trans (if_neg fun u => l u.1), (c.deals j m).1 l⟩
end
theorem deals_own {α : Type} {o d n x V y f} {u : _ → _ → _ → α} (keep : P.keep) (out : k.vault.store.2 h ⊆ k.fallen)
    (c : Loose T N h e k o d n (fun _ => False) x V y) (new : ¬ x.2.2.2 .errors ∧ x.2.2.1 (.inr (.errors d.1 h d)) = none) :
    Exact (fun r r' => r.1 = r'.1 ∧ (∃ t s c, r.1 = u t s c) ∧ r.2.1 = k.vault.store ∧
        Loose T N h e k o d n (Peer N h) r.2.2 r'.2.1 r'.2.2)
      (lawWith (storeL T N h e P a b k.fallen B') (dealing T N h d f u) (k.vault.store, x))
      (lawWith (storeR N h e P k.fallen) (dealing T N h d f u) (V, y)) := by
  let Inv (D : ℕ → Party → Prop) (m : ℕ) (s : Store Λ × Lower Λ) (t : Vault Λ × Tables Λ) : Prop :=
    s.1 = k.vault.store ∧ Loose T N h e k o d n (D m) s.2 t.1 t.2
  refine seq_exact (Rel := fun r r' => r.1 = r'.1 ∧ Inv (fun m j => j ∈ follows T N h ∧ j.val < m) 0 r.2 r'.2) ?_ ?_
  · refine call_on (z := .inr (.errors h d)) ?_
    obtain ⟨x', read, q⟩ := read_new (T := T) (N := N) (h := h) (e := e) (P := P) (a := a) (b := b) (n := .errors) (.refl _) new.2 new.1
    rw [laying, if_pos rfl, guarded, if_pos rfl, lawWith_map]
    erw [lawWith_call, read, PMF.pure_map]
    refine Coupled.pure ⟨rfl, rfl, (c.put q (.inl ⟨_, _, rfl⟩) (.inl rfl) ⟨rfl, rfl⟩ fun j m => ?_).congr (D := fun _ => False) (by simp)⟩
    exact ⟨q.used (.dealt j) nofun ▸ (c.deals j m).1, fun z l => (q.other (.inl z) nofun).trans ((c.deals j m).2 z l)⟩
  rintro ⟨t, s₁⟩ ⟨_, t₁⟩ ⟨rfl, first⟩
  refine seq_exact (among_count (Inv := Inv fun m j => j ∈ follows T N h ∧ j.val < m) (fun j s t m l => ⟨l.1, l.2.congr fun i _ =>
    and_congr_right fun mi => ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => m (Fin.ext u ▸ mi), Nat.lt_succ_of_lt⟩⟩) ?_ first) ?_
  · rintro j ⟨w, x⟩ ⟨V, y⟩ m ⟨l, c⟩
    dsimp only at l c
    subst w
    have ne := (peer_of_follows m).2
    by_cases fell : j ∈ k.fallen
    · rw [← c.vault.1]
      refine (noted_on (j := j) (z := .point h j true d) (f := id) (if_neg fun u => u.2.2.1 fell) ?_ (Inside.map (inside_stream _ _ _ _
        (free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inr fell)))) (leaves_keep _) rfl c.answers fun z m => c.same z m.1).imp ?_
      · rw [guarded, if_neg (by simp), if_neg fun u => u.2.2 fell]
        exact congrArg (· <$> _) (funext fun _ => by rw [if_pos ⟨rfl, rfl⟩]; rfl)
      · rintro _ - ⟨_, _, _⟩ - ⟨l₁, l₂, ⟨u, rfl⟩, q⟩
        exact ⟨l₁, l₂.trans c.vault.1, (c.quiet q fell u).congr fun i mi => and_congr_right fun _ =>
          ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => mi (Fin.ext u ▸ fell), Nat.lt_succ_of_lt⟩⟩
    · refine call_on (z := .inr (.point h j true d)) ?_
      have new := c.unread fell fun u => lt_irrefl _ u.2
      obtain ⟨x', read, q⟩ := read_new (T := T) (N := N) (h := h) (e := e) (P := P) (a := a) (b := b) (n := .dealt j) (.refl _) new.1 new.2
      rw [laying, if_pos ⟨rfl, rfl, fell, fun u => fell (out u)⟩, guarded, if_neg (by simp), if_pos ⟨rfl, rfl, fell⟩, lawWith_map]
      have cell : cell k.vault.store h j (h, j, .point d.1 d) = cellAt T N h k d j := by rw [cellAt, if_pos m]; rfl
      erw [lawWith_call, cell, read, PMF.pure_map]
      refine Coupled.pure ⟨if_pos m, rfl, ?_⟩
      dsimp only
      rw [if_pos ⟨rfl, rfl⟩]
      refine c.deal fell (by convert q using 1; simp only [valueAt, values, if_pos m, update_self]; rfl) fun i => ?_
      exact ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u.2).imp (⟨u.1, ·⟩) Fin.ext,
        fun u => u.elim (·.imp_right Nat.lt_succ_of_lt) fun u => by rw [u]; exact ⟨m, j.val.lt_succ_self⟩⟩
  rintro ⟨z, s₂⟩ ⟨_, t₂⟩ ⟨rfl, l, c⟩
  refine seq_exact (among_count (Inv := Inv fun m j => j ∈ follows T N h ∨ Peer N h j ∧ j.val < m) (fun j s t m l => ⟨l.1, l.2.congr fun i _ => ?_⟩)
    ?_ ⟨l, c.congr fun j _ => by simp⟩) fun _ _ ⟨l₁, l₂, c⟩ => .pure ⟨by rw [l₁], ⟨_, _, _, rfl⟩, l₂,
      c.congr fun j _ => ⟨fun u => .inr ⟨u, j.2⟩, fun u => u.elim peer_of_follows (·.1)⟩⟩
  · by_cases mi : i ∈ follows T N h
    · simp only [mi, true_or]
    simp only [mi, false_or]
    exact and_congr_right fun pi => ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => m (Fin.ext u ▸ ⟨pi, mi⟩), Nat.lt_succ_of_lt⟩
  rintro j ⟨w, x⟩ ⟨V, y⟩ ⟨peer, m⟩ ⟨l, c⟩
  dsimp only at l c ⊢
  subst w
  generalize Keygen.Whole.through T N h (f t) z j = v
  by_cases fell : j ∈ k.fallen
  · rw [← c.vault.1]
    refine (noted_on (j := j) (z := .encrypt h j d v) (f := fun _ => v) (if_neg fun u => u.2.1 fell) ?_ (Inside.map (inside_stream _ _ _ _
      (free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inr fell)))) (leaves_keep _) rfl c.answers fun z m => c.same z m.1).imp ?_
    · rw [guarded, if_neg (not_not.2 rfl), if_pos fell, if_pos keep]
    · rintro _ - ⟨_, _, _⟩ - ⟨l₁, l₂, ⟨u, rfl⟩, q⟩
      exact ⟨l₁, l₂.trans c.vault.1, (c.quiet q fell u).congr fun i mi => or_congr_right (and_congr_right fun _ =>
        ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => mi (Fin.ext u ▸ fell), Nat.lt_succ_of_lt⟩)⟩
  · refine call_on (z := .inr (.encrypt h j d v)) ?_
    have new := c.unread fell fun u => u.elim m fun u => lt_irrefl _ u.2
    obtain ⟨x', read, q⟩ := read_new (T := T) (N := N) (h := h) (e := e) (P := P) (a := a) (b := b) (n := .dealt j) (less v) new.1 new.2
    rw [laying, if_pos ⟨rfl, fell, fun u => fell (out u)⟩, guarded, if_neg (not_not.2 rfl), if_neg fell, lawWith_map]
    have cell : cell k.vault.store h j (h, j, .encrypt d.1 d) = cellAt T N h k d j := by rw [cellAt, if_neg m]; rfl
    erw [lawWith_call, cell, read, PMF.pure_map]
    have value : less v (values T N h e P a b (.dealt j)) = valueAt T N h e { V with given := update V.given j v } j := by
      simp only [valueAt, values, if_neg m, update_self]; rfl
    refine Coupled.pure ⟨?_, rfl, c.deal fell (value ▸ q) fun i => ?_⟩
    · show v + (less v _).2.1 = e.sealed j
      rw [value, valueAt, if_neg m]; dsimp only; rw [update_self, add_sub_cancel]
    · refine ⟨fun u => u.elim (.inl ∘ .inl) fun u => (Nat.lt_succ_iff_lt_or_eq.1 u.2).imp (.inr ⟨u.1, ·⟩) Fin.ext, fun u => ?_⟩
      exact u.elim (·.imp_right (·.imp_right Nat.lt_succ_of_lt)) fun u => by rw [u]; exact .inr ⟨peer, j.val.lt_succ_self⟩
end Graupel.Adaptive.Keygen.Wire.Guard.Deal
