import Freshet.Dealing.Proof.LazyViews.Steps
/-! # A bad state of the lazy game stays bad, and vouches keep their source

An order on lazy states (`Grow`): echoed deals, keys, what a party took from a corrupt dealer, drawn lots, the commitment values
at the labels of corrupt dealers' lots and of drawn lots, and the flag of late hits all stay. Every program of the lazy
game moves up in this order, whatever the oracles answer, and a bad state is bad above it. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

/-! ## Results on every path -/
section Leaves
variable {Z α β : Type} {V : Z → Type}
theorem leaves_mono {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (hP : ∀ x, P x → P' x) : Leaves P' p := by
  induction p with
  | ret x => exact hP x h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_bind {P : α → Prop} {Q : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P p)
    (hf : ∀ x, P x → Leaves Q (f x)) : Leaves Q (p >>= f) := by
  induction p with
  | ret x => exact hf x h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_any {Q : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hf : ∀ x, Leaves Q (f x)) :
    Leaves Q (p >>= f) := leaves_bind (leaves_true p) fun x _ => hf x
theorem leaves_map {P : α → Prop} {Q : β → Prop} {p : Prog Z V α} {f : α → β} (h : Leaves P p)
    (hf : ∀ x, P x → Q (f x)) : Leaves Q (f <$> p) := leaves_bind (f := fun x => pure (f x)) h hf
theorem leaves_ite {Q : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : Leaves Q p) (h' : Leaves Q p') :
    Leaves Q (if c then p else p') := by by_cases hc : c; exacts [(if_pos hc).symm ▸ h, (if_neg hc).symm ▸ h']
theorem leaves_pure {Q : α → Prop} {x : α} (h : Q x) : Leaves Q (pure x : Prog Z V α) := h
end Leaves

variable {G : Setting} {α β : Type} {a : Rho × Mat}
/-! ## The order -/
/-- Echoed deals and keys stay, so does what a party took from a corrupt dealer, and a new vouch comes from a key. -/
structure GrowS (a : Rho × Mat) (s s' : State G) : Prop where
  deal : ∀ κ l d, (s.proc κ l).deal = some d → (s'.proc κ l).deal = some d
  got : ∀ κ l b, b ∈ G.C → (s.proc κ l).got b ≠ none → (s'.proc κ l).got b = (s.proc κ l).got b
  keys : ∀ κ l k t, (s.proc κ l).keys k = some t → (s'.proc κ l).keys k = some t
  vouched : ∀ l m, (l, m) ∈ s'.vouched → (l, m) ∈ s.vouched ∨ ∃ κ, VouchedIn a s' κ l m
/-- The order on lazy states. -/
structure Grow (a : Rho × Mat) (L L' : LState G) : Prop where
  s : GrowS a L.s L'.s
  lots : ∀ κ i b, L.lots κ i b ≠ none → L'.lots κ i b ≠ none
  own : ∀ κ i b op v, (i ∈ G.C ∨ L.lots κ i b ≠ none) → L.own (.commit (κ, i, b) op) = some v →
    L'.own (.commit (κ, i, b) op) = some v
  late : L.lateHit = true → L'.lateHit = true
theorem GrowS.refl (s : State G) : GrowS a s s := ⟨fun _ _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ h => .inl h⟩
theorem VouchedIn.grow {s s' : State G} {κ : Fin G.U} {l : Party G} {m : Bytes} (h : VouchedIn a s κ l m)
    (g : GrowS a s s') : VouchedIn a s' κ l m :=
  let ⟨k, t, tab, h1, h2⟩ := h; ⟨k, t, tab, g.keys κ l k t h1, h2⟩
theorem GrowS.trans {s s' s'' : State G} (h : GrowS a s s') (h' : GrowS a s' s'') : GrowS a s s'' :=
  ⟨fun κ l d e => h'.deal κ l d (h.deal κ l d e), fun κ l b hb e => by
    have e1 := h.got κ l b hb e
    rw [h'.got κ l b hb (e1 ▸ e), e1], fun κ l k t e => h'.keys κ l k t (h.keys κ l k t e),
    fun l m e => (h'.vouched l m e).elim (fun e' => (h.vouched l m e').imp id fun ⟨κ, v⟩ => ⟨κ, v.grow h'⟩) .inr⟩
theorem GrowS.of_proc {s s' : State G} (h : s'.proc = s.proc) (hv : s'.vouched = s.vouched) : GrowS a s s' :=
  ⟨fun _ _ _ e => h ▸ e, fun _ _ _ _ _ => by rw [h], fun _ _ _ _ e => h ▸ e, fun _ _ e => .inl (hv ▸ e)⟩
theorem GrowS.put (s : State G) (κ : Fin G.U) (l : Party G) {p : Process G}
    (deal : ∀ d, (s.proc κ l).deal = some d → p.deal = some d)
    (got : ∀ b, b ∈ G.C → (s.proc κ l).got b ≠ none → p.got b = (s.proc κ l).got b)
    (keys : ∀ k t, (s.proc κ l).keys k = some t → p.keys k = some t) : GrowS a s (s.put κ l p) := by
  have key : ∀ κ' l', (s.put κ l p).proc κ' l' = s.proc κ' l' ∨ (κ' = κ ∧ l' = l ∧ (s.put κ l p).proc κ' l' = p) := by
    intro κ' l'
    by_cases hκ : κ' = κ
    · subst hκ
      by_cases hl : l' = l
      · subst hl; exact .inr ⟨rfl, rfl, by simp [State.put]⟩
      · exact .inl (by simp [State.put, update_of_ne hl])
    · exact .inl (by simp [State.put, update_of_ne hκ])
  refine ⟨fun κ' l' d e => ?_, fun κ' l' b hb e => ?_, fun κ' l' k t e => ?_, fun _ _ e => .inl e⟩
  · rcases key κ' l' with h | ⟨rfl, rfl, h⟩
    · rwa [h]
    · rw [h]; exact deal d e
  · rcases key κ' l' with h | ⟨rfl, rfl, h⟩
    · rw [h]
    · rw [h]; exact got b hb e
  · rcases key κ' l' with h | ⟨rfl, rfl, h⟩
    · rwa [h]
    · rw [h]; exact keys k t e
/-- A new record of a dealer that the party had not taken from. -/
theorem GrowS.put_got (s : State G) (κ : Fin G.U) (l i : Party G) (h : (s.proc κ l).got i = none)
    (t : Option ((Dig × Scores G) × (Lot G → Dig) × Holding G × Bool)) :
    GrowS a s (s.put κ l { s.proc κ l with got := update (s.proc κ l).got i t }) :=
  GrowS.put s κ l (fun _ e => e) (fun b _ e => update_of_ne (fun hb : b = i => e (by rw [hb]; exact h)) _ _) fun _ _ e => e
theorem Grow.refl (L : LState G) : Grow a L L := ⟨.refl _, fun _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun h => h⟩
theorem Grow.trans {L L' L'' : LState G} (h : Grow a L L') (h' : Grow a L' L'') : Grow a L L'' :=
  ⟨h.s.trans h'.s, fun κ i b e => h'.lots κ i b (h.lots κ i b e),
    fun κ i b op v c e => h'.own κ i b op v (c.imp id (h.lots κ i b)) (h.own κ i b op v c e), fun e => h'.late (h.late e)⟩
/-- A change that keeps the lots, the own table and the flag. -/
theorem Grow.of_s {L L' : LState G} (s : GrowS a L.s L'.s) (lots : L'.lots = L.lots) (own : L'.own = L.own)
    (late : L'.lateHit = L.lateHit) : Grow a L L' :=
  ⟨s, fun _ _ _ e => lots ▸ e, fun _ _ _ _ _ _ e => own ▸ e, fun e => late ▸ e⟩
/-- **A bad state is bad above it.** -/
theorem Bad.grow {L L' : LState G} (h : Bad L) (g : Grow a L L') : Bad L' := by
  rcases h with ⟨κ, l, d, hd, b, hb, hC, v, k, S, hS, hp⟩ | ⟨κ, i, b, op, op', d, ne, c, e1, e2⟩ | h
  · refine .inl ⟨κ, l, d, holdsDeal_mono (g.s.deal κ) hd, b, hb, hC, v, k, S, fun j hj => ?_, fun ⟨p, e⟩ => hp ⟨p, fun j hj => ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hS j hj
      exact ⟨h1, g.s.deal κ j d h2, by rw [g.s.got κ j b hC h3]; exact h3⟩
    · rw [← e j hj]; unfold Process.pt; rw [g.s.got κ j b hC (hS j hj).2.2]
  · obtain ⟨u, hu, hd⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨u', hu', hd'⟩ := Option.map_eq_some_iff.1 e2
    exact .inr (.inl ⟨κ, i, b, op, op', d, ne, c.imp id (g.lots κ i b), by rw [g.own κ i b op u c hu]; exact congrArg some hd,
      by rw [g.own κ i b op' u' c hu']; exact congrArg some hd'⟩)
  · exact .inr (.inr (g.late h))

/-! ## The preparation's steps -/
theorem act_grow (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) :
    Leaves (fun r => GrowS a s r.2) (act s κ l a x) := by
  have p0 : ∀ (j : Party G) (p : Process G), p.deal = (s.proc κ j).deal → p.got = (s.proc κ j).got → p.keys = (s.proc κ j).keys →
      GrowS a s (s.put κ j p) := fun j p e1 e2 e3 =>
    GrowS.put s κ j (fun _ e => e1 ▸ e) (fun _ _ _ => by rw [e2]) fun _ _ e => e3 ▸ e
  cases x with
  | take i =>
    simp only [act]
    split_ifs with h
    · repeat refine leaves_any fun _ => ?_
      exact GrowS.put_got s κ l i h.2.2 _
    · exact GrowS.refl s
  | give i =>
    simp only [act]
    split
    · split_ifs with h
      · repeat refine leaves_any fun _ => ?_
        exact GrowS.put_got s κ l i h.2 _
      · exact GrowS.refl s
    · exact GrowS.refl s
  | echoDeal d =>
    simp only [act]
    refine leaves_pure ?_
    split_ifs with h
    · exact GrowS.put s κ l (fun d' e => by rw [h.1] at e; cases e) (fun _ _ _ => rfl) fun _ _ e => e
    · exact GrowS.refl s
  | echoPlan π =>
    simp only [act]
    refine leaves_pure ?_
    split_ifs
    · exact p0 _ _ rfl rfl rfl
    · exact GrowS.refl s
  | key k ops =>
    simp only [act]
    split
    · split_ifs with h
      · refine leaves_any fun _ => leaves_ite ?_ (GrowS.refl s)
        refine GrowS.put s κ l (fun _ e => e) (fun _ _ _ => rfl) fun k' t e => ?_
        show update (s.proc κ l).keys k _ k' = some t
        rw [update_of_ne fun hk : k' = k => by rw [hk, h.2] at e; cases e]; exact e
      · exact GrowS.refl s
    · exact GrowS.refl s
  | vouch k =>
    simp only [act]
    split
    · rename_i t tab _ h1 _
      refine ⟨fun _ _ _ e => e, fun _ _ _ _ _ => rfl, fun _ _ _ _ e => e, fun l' m e => ?_⟩
      rcases List.mem_cons.1 e with e | e
      · cases e; exact .inr ⟨κ, k, t, tab, h1, rfl⟩
      · exact .inl e
    · exact GrowS.refl s
  | _ =>
    simp only [act]
    repeat' first
      | exact GrowS.refl s
      | exact GrowS.of_proc rfl rfl
      | exact p0 _ _ rfl rfl rfl
      | refine leaves_any fun _ => ?_
      | refine leaves_ite ?_ ?_
      | split

/-! ## Programs of the lazy game -/
/-- From the state `L` the program ends above `L`. -/
def UpAt (a : Rho × Mat) (L : LState G) (p : LM G α) : Prop := Leaves (fun r => Grow a L r.2) (p.run L)
/-- The program ends above its first state. -/
def Up (a : Rho × Mat) (p : LM G α) : Prop := ∀ L, UpAt a L p
theorem UpAt.bind {L : LState G} {p : LM G α} {f : α → LM G β} (h : UpAt a L p) (hf : ∀ x, Up a (f x)) : UpAt a L (p >>= f) :=
  leaves_bind h fun r g => leaves_mono (hf r.1 r.2) fun _ g' => g.trans g'
theorem Up.bind {p : LM G α} {f : α → LM G β} (h : Up a p) (hf : ∀ x, Up a (f x)) : Up a (p >>= f) := fun L => (h L).bind hf
theorem upAt_pure (L : LState G) (x : α) : UpAt a L (pure x : LM G α) := Grow.refl L
theorem up_pure (x : α) : Up a (pure x : LM G α) := fun L => Grow.refl L
theorem up_get {f : LState G → LM G α} (h : ∀ L, UpAt a L (f L)) : Up a (get >>= f) := h
theorem up_get' {f : LState G → LM G α} (h : ∀ L, Up a (f L)) : Up a (get >>= f) := fun L => h L L
theorem up_modify {f : LState G → LState G} (h : ∀ L, Grow a L (f L)) : Up a (modify f : LM G PUnit) := h
theorem up_lift (p : O G α) : Up a (StateT.lift p : LM G α) := fun L => leaves_any fun _ => Grow.refl L
theorem up_forM {ι : Type} {f : ι → LM G Unit} (h : ∀ i, Up a (f i)) (l : List ι) : Up a (l.forM f) := by
  induction l with
  | nil => exact up_pure ()
  | cons i l ih => exact Up.bind (f := fun _ => l.forM f) (h i) fun _ => ih
theorem up_foldlM {ι : Type} {f : α → ι → LM G α} (h : ∀ x i, Up a (f x i)) (l : List ι) (x : α) : Up a (l.foldlM f x) := by
  induction l generalizing x with
  | nil => exact up_pure x
  | cons i l ih => rw [List.foldlM_cons]; exact (h x i).bind ih
/-- A read moves up and keeps the processes. -/
theorem lRead_grow (z : Point G) (L : LState G) : Leaves (fun r => Grow a L r.2 ∧ r.2.s = L.s) ((lRead z).run L) := by
  show Leaves _ (lRead z L)
  unfold lRead
  split_ifs
  · split
    · exact ⟨Grow.refl L, rfl⟩
    · rename_i h
      refine leaves_any fun v => ⟨⟨.refl _, fun _ _ _ e => e, fun κ i b op u _ e => ?_, fun e => by simp [e]⟩, rfl⟩
      have : Point.commit (κ, i, b) op ≠ z := fun e' => by subst e'; rw [h] at e; cases e
      show update L.own z (some v) _ = _
      rw [update_of_ne this]; exact e
  · exact leaves_map (leaves_true _) fun _ _ => ⟨Grow.refl L, rfl⟩
theorem up_lRead (z : Point G) : Up a (lRead z) := fun L => leaves_mono (lRead_grow z L) fun _ h => h.1
theorem hid_keeps (i : HidIdx G) (L : LState G) : Leaves (fun r => r.2 = L) ((hid i).run L) := by
  show Leaves _ (hid i L)
  unfold hid
  split
  · rfl
  · exact leaves_map (leaves_true _) fun _ _ => rfl
theorem up_hid (i : HidIdx G) : Up a (hid i) := fun L => leaves_mono (hid_keeps i L) fun r h => by
  rw [show r.2 = L from h]; exact Grow.refl L
/-- A write away from the commitment oracle. -/
theorem up_lWrite {z : Point G} (hz : ∀ e op, Point.commit e op ≠ z) (v : z.Ans) : Up a (lWrite z v) := fun L =>
  ⟨.refl _, fun _ _ _ e => e, fun _ _ _ _ _ _ e => by
    show update L.own z (some v) _ = _
    rw [update_of_ne (hz _ _)]; exact e, fun e => e⟩
/-- A program of the preparation's game moves up, keeps the processes, and returns what it can return. -/
theorem lRun_grow {P : α → Prop} {p : O G α} (hp : Leaves P p) (L : LState G) :
    Leaves (fun r => P r.1 ∧ Grow a L r.2 ∧ r.2.s = L.s) ((lRun p).run L) := by
  show Leaves _ (lRun p L)
  unfold lRun
  induction p generalizing L with
  | ret x => exact ⟨hp, Grow.refl L, rfl⟩
  | draw μ k ih => exact fun b => ih b (hp b) L
  | ask z k ih =>
    refine leaves_bind (P := fun r => Grow a L r.2 ∧ r.2.s = L.s) ?_ fun r h =>
      leaves_mono (ih r.1 (hp r.1) r.2) fun _ h' => ⟨h'.1, h.1.trans h'.2.1, h'.2.2.trans h.2⟩
    cases z <;> first | exact lRead_grow _ L | exact ⟨Grow.refl L, rfl⟩
theorem up_sync (κ : Fin G.U) : Up a (sync κ : LM G Unit) := fun L => by
  refine Grow.of_s ⟨fun κ' l d e => ?_, fun κ' l b hb _ => ?_, fun κ' l k t e => ?_, fun _ _ e => .inl e⟩ rfl rfl rfl
  · by_cases h : κ' = κ
    · subst h; simpa using e
    · simpa [update_of_ne h] using e
  · by_cases h : κ' = κ
    · subst h; simp [hb]
    · simp [update_of_ne h]
  · by_cases h : κ' = κ
    · subst h; simpa using e
    · simpa [update_of_ne h] using e
theorem up_lAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) : Up a (lAct κ a l x) :=
  (up_sync κ).bind fun _ => up_get fun L => leaves_bind (lRun_grow (act_grow L.s κ l a x) L) fun r h =>
    h.2.1.trans (Grow.of_s (h.2.2 ▸ h.1) rfl rfl rfl)
theorem up_ensureRows (κ : Fin G.U) (i : Party G) : Up a (ensureRows κ i) := up_get' fun L => by
  split
  · exact (up_hid _).bind fun _ => up_modify fun _ => Grow.of_s (.refl _) rfl rfl rfl
  · exact up_pure ()
theorem up_ensureLot (κ : Fin G.U) (A : Mat) {i : Party G} (hi : i ∉ G.C) (b : Lot G) : Up a (ensureLot κ A i b) :=
  up_get fun L => by
  split
  · rename_i snt _ hl
    refine leaves_bind (hid_keeps _ L) fun r e => ?_
    obtain ⟨y, L'⟩ := r
    obtain rfl : L' = L := e
    refine ⟨.refl _, fun κ' i' b' e => ?_, fun κ' i' b' op v c e => ?_, fun e => e⟩
    · show update L'.lots κ _ κ' i' b' ≠ none
      by_cases h1 : κ' = κ
      · subst h1
        by_cases h2 : i' = i
        · subst h2
          by_cases h3 : b' = b
          · subst h3; simp
          · simpa [update_of_ne h3] using e
        · simpa [update_of_ne h2] using e
      · simpa [update_of_ne h1] using e
    · have : Point.commit (κ', i', b') op ≠ Point.commit (κ, i, b) y.2 := fun e' => by
        obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ : (κ' = κ ∧ i' = i ∧ b' = b) ∧ op = y.2 := by simpa using e'
        exact c.elim hi fun h => h hl
      show update L'.own _ _ _ = _
      rw [update_of_ne this]; exact e
  · exact upAt_pure L ()
theorem up_ensureMaster (κ : Fin G.U) (A : Mat) {i : Party G} (hi : i ∉ G.C) : Up a (ensureMaster κ A i) := up_get' fun L => by
  split
  · refine (up_hid _).bind fun m => Up.bind (fun _ => Grow.of_s (.refl _) rfl rfl rfl) fun _ => up_forM (fun b => ?_) _
    split_ifs
    · exact up_pure ()
    · refine (up_ensureLot κ A hi b).bind fun _ => up_get' fun L => ?_
      split
      · exact up_lWrite (fun _ _ e => by cases e) _
      · exact up_pure ()
  · exact up_pure ()
theorem up_ensureSession (κ : Fin G.U) : Up a (ensureSession κ : LM G Unit) := up_get' fun L => by
  split_ifs
  · refine up_forM (fun i => ?_) _
    split_ifs
    · exact up_pure ()
    · exact up_ensureRows κ i
  · exact up_pure ()
theorem up_ensurePlaces (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Up a (ensurePlaces κ a π w) := by
  refine up_forM (fun i => ?_) _
  dsimp only
  split_ifs with h
  · exact up_pure ()
  · exact up_ensureLot κ a.2 h _
theorem up_first (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) :
    Up a (match firstHonest π w with
      | some i0 => let e := π.place w i0; ensureLot κ a.2 e.1 e.2
      | none => pure ()) := by
  split
  · rename_i i0 h; exact up_ensureLot κ a.2 (firstHonest_honest h) _
  · exact up_pure ()
theorem up_ensureWhole (κ : Fin G.U) (a : Rho × Mat) (π : Plan G) (w : Fin G.K ⊕ Fin G.V) : Up a (ensureWhole κ a π w) := by
  unfold ensureWhole
  split
  · rename_i i0 h; exact (up_ensureLot κ a.2 (firstHonest_honest h) _).bind fun _ => up_ensurePlaces κ a π w
  · exact Up.bind (up_pure ()) fun _ => up_ensurePlaces κ a π w
theorem up_ensureKeysAll (κ : Fin G.U) (a : Rho × Mat) : Up a (ensureKeysAll κ a) := up_get' fun L => by
  split
  · exact up_forM (fun k => up_ensureWhole κ a _ _) _
  · exact up_pure ()
theorem up_ensureNoncesAll (κ : Fin G.U) (a : Rho × Mat) : Up a (ensureNoncesAll κ a) := up_get' fun L => by
  split
  · refine (up_forM (fun v => ?_) _).bind fun _ => up_forM (fun v => ?_) _
    · split_ifs
      · exact up_first κ a _ _
      · exact up_pure ()
    · split_ifs
      · exact up_ensurePlaces κ a _ _
      · exact up_pure ()
  · exact up_pure ()
theorem up_showSpare (κ : Fin G.U) (a : Rho × Mat) {i : Party G} (hi : i ∉ G.C) (b : Lot G)
    (acc : Party G → Lot G → Option (Pair × Op × Op)) : Up a (showSpare κ a i b acc) := by
  refine (up_ensureLot κ a.2 hi b).bind fun _ => up_get' fun L => ?_
  split
  · dsimp only
    split
    · exact Up.bind (up_pure _) fun _ => up_pure _
    · refine (up_hid _).bind fun _ => Up.bind (fun _ => Grow.of_s (.refl _) rfl rfl rfl) fun _ =>
        Up.bind (up_lWrite (fun _ _ e => ?_) _) fun _ => Up.bind (up_pure _) fun _ => up_pure _
      cases e
  · exact up_pure _
theorem up_drawHolding : Up a (drawHolding : LM G (Holding G)) := (up_lift _).bind fun _ => up_pure _
theorem up_drawSent (κ : Fin G.U) (l : Party G) : Up a (drawSent κ l) := by
  refine (up_lift _).bind fun _ => (up_lift _).bind fun _ => (up_lift _).bind fun _ => (up_foldlM (fun _ j => ?_) _ _).bind
    fun _ => (up_lift _).bind fun _ => (up_lift _).bind fun _ => (up_foldlM (fun _ j => ?_) _ _).bind fun _ =>
    (up_lRead _).bind fun _ => (up_lRead _).bind fun _ => (up_lift _).bind fun _ => up_pure _
  · split_ifs
    · exact up_drawHolding.bind fun _ => up_pure _
    · exact up_pure _
  · split_ifs
    · exact (up_lRead _).bind fun _ => (up_lRead _).bind fun _ => up_pure _
    · exact up_pure _
theorem up_lazyAct (κ : Fin G.U) (a : Rho × Mat) (l : Party G) (x : Ask G) : Up a (lazyAct κ a l x) := by
  have hs := up_ensureSession (G := G) (a := a) κ
  have hk := up_ensureKeysAll κ a
  have hn := up_ensureNoncesAll κ a
  cases x with
  | deal =>
    refine up_get' fun L => ?_
    split_ifs
    · exact up_pure _
    · exact (up_drawSent κ l).bind fun _ => Up.bind (fun _ => Grow.of_s (.of_proc rfl rfl) rfl rfl rfl) fun _ => up_pure _
  | take i =>
    refine up_get fun L => ?_
    dsimp only
    split_ifs with _ h
    · exact up_lAct κ a l _ L
    · split
      · exact UpAt.bind (Grow.of_s (GrowS.put_got L.s κ l i h.2 _) rfl rfl rfl) fun _ => up_pure _
      · exact upAt_pure L _
    · split <;> exact upAt_pure L _
  | spares =>
    refine hs.bind fun _ => up_get' fun L => ?_
    split
    · split_ifs
      · refine (up_foldlM (fun _ i => up_foldlM (fun acc b => ?_) _ _) _ _).bind fun _ => up_pure _
        split_ifs with h
        · exact up_showSpare κ a h.1 b acc
        · exact up_pure _
      · exact up_pure _
    · exact up_pure _
  | openKeys => exact hs.bind fun _ => hk.bind fun _ => up_lAct κ a l _
  | key k ops => exact hs.bind fun _ => hk.bind fun _ => up_lAct κ a l _
  | openMasters =>
    refine hs.bind fun _ => hk.bind fun _ => hn.bind fun _ => up_get' fun L => ?_
    have ha := up_lAct κ a l (Ask.openMasters (G := G))
    dsimp only
    split
    · split_ifs
      · refine (up_forM (fun i => ?_) _).bind fun _ => ha
        split_ifs with h
        · exact up_ensureMaster κ a.2 h.2
        · exact up_pure ()
      · exact ha
    · exact ha
  | table entries => exact hs.bind fun _ => hk.bind fun _ => hn.bind fun _ => up_lAct κ a l _
  | columns j => exact hs.bind fun _ => up_lAct κ a l _
  | decode senders vals => exact hs.bind fun _ => up_lAct κ a l _
  | notarize v M => exact hs.bind fun _ => up_lAct κ a l _
  | finalize v M φ listed chks => exact hs.bind fun _ => hk.bind fun _ => hn.bind fun _ => up_lAct κ a l _
  | _ => exact up_lAct κ a l _
/-- **Every move ends above its first state.** -/
theorem lHost_grow (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Move G) (L : LState G) :
    Leaves (fun r => Grow a L r.2) (lHost a sk x L) := by
  cases x with
  | call z =>
    cases z with
    | coins κ i => exact Grow.refl L
    | salt κ i l =>
      simp only [lHost]
      split_ifs
      · exact leaves_map (up_lRead _ L) fun _ h => h
      · exact Grow.refl L
    | _ => exact leaves_map (up_lRead _ L) fun _ h => h
  | submit κ i sub =>
    simp only [lHost]
    refine leaves_pure ?_
    split_ifs
    · exact Grow.of_s (.of_proc rfl rfl) rfl rfl rfl
    · exact Grow.refl L
  | ask κ l x =>
    simp only [lHost]
    split_ifs
    · exact Grow.refl L
    · exact up_lazyAct κ a l x L
  | sign i m =>
    simp only [lHost]
    split_ifs
    · exact leaves_map (leaves_true _) fun _ _ => Grow.refl L
    · exact Grow.refl L
/-- **A bad state stays bad.** -/
theorem stays : Stays G := fun a sk x L h => leaves_mono (lHost_grow a sk x L) fun _ g => h.grow g
/-- **Vouches keep their source.** -/
theorem sources : Sources G := fun a sk x L h => leaves_mono (lHost_grow a sk x L) fun _ g l m e =>
  (g.s.vouched l m e).elim (fun e' => let ⟨κ, v⟩ := h l m e'; ⟨κ, v.grow g.s⟩) id
end Freshet.Dealing.LazyViews
