import MoulinCores.Proof.Engine.Basic

/-! # A signer takes a pass: the roundings and the pass in the game on ideal batches -/
noncomputable section
namespace MoulinCores.Run.Over.Collect
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {key : Key} {T : Tab (ZV F C C')}

/-- Steps that follow one another with no draw. -/
theorem law_each (w : ℕ → Wire.State (R := F.rings)) : ∀ (n : ℕ) (f : Fin n → F.Relay C C' Unit) (k : ℕ),
    (∀ i : Fin n, law (serveWire N key (f i) (w (k + i))) T = .pure (((), w (k + i + 1)), T)) →
    law (serveWire N key (each n f) (w k)) T = .pure ((fun _ => (), w (k + n)), T)
  | 0, _, _, _ => congrArg PMF.pure (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl)
  | n + 1, f, k, h => by
    have ih := law_each w n (fun i => f i.succ) (k + 1) fun i => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using h i.succ
    have h0 : law (serveWire N key (f 0) (w k)) T = .pure (((), w (k + 1)), T) := h 0
    rw [each, serveWire_bind, law_bind, h0, PMF.pure_bind, serveWire_bind, law_bind, ih, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Prod.ext (Subsingleton.elim _ _) (congrArg w (by omega))) rfl)

variable (W : Desk F.rings) (V : Vault p) (n size : ℕ) (J : F.Index → Vec 6 ℕ) (υ : F.Index → High) (nm : ℕ → p.Named)
/-- A family on indices, with zeros outside. -/
def wide {β : Type} [Zero β] (g : F.Index → β) (a : ℕ) : β := if h : a < F.most then g ⟨a, h⟩ else 0
theorem wide_val {β : Type} [Zero β] (g : F.Index → β) (a : F.Index) : wide g a = g a := dif_pos a.2
/-- The attempt is among the first `k` of the batch, and was not rounded before. -/
def Fresh (k : ℕ) (a : Name) : Prop := (a.1 = n ∧ a.2 < k ∧ a.2 < size) ∧ a ∉ W.book.rounded
def deskAt (k : ℕ) : Desk F.rings := { W with
  book := { W.book with rounded := W.book.rounded ∪ {a | a.1 = n ∧ a.2 < k ∧ a.2 < size} }
  lead := fun a => if Fresh W n size k a then fun l => (wide J a.2 l / 2 ^ (p.r - 4) : ℕ) else W.lead a }
def roundTry (a : Name) (J : Vec 6 ℕ) (υ : High) (v : p.Named) : Try p :=
  let t := V.tries a; let core i := V.cores (t.plan.block i)
  { t with
    point := fun i => (core i).residue i + 16 * p.moved J i
    arc := fun i => t.dither i + υ i - p.lift (core i).named v J (core i).residue (core i).coins i }
def vaultAt (k : ℕ) : Vault p := { V with
  tries := fun a => if Fresh W n size k a then roundTry V a (wide J a.2) (wide υ a.2) (nm a.2) else V.tries a }
theorem deskAt_zero : deskAt W n size J 0 = W := by simp [deskAt, Fresh]
theorem vaultAt_zero : vaultAt W V n size J υ nm 0 = V := by simp [vaultAt, Fresh]
variable {W V n size J υ nm}
theorem deskAt_same {k : ℕ} (h : k < size → (n, k) ∈ W.book.rounded) : deskAt W n size J (k + 1) = deskAt W n size J k ∧
    vaultAt W V n size J υ nm (k + 1) = vaultAt W V n size J υ nm k := by
  have e : Fresh W n size (k + 1) = Fresh W n size k := funext fun a => propext ⟨fun ⟨⟨a₁, a₂, a₃⟩, a₄⟩ => ⟨⟨a₁, by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 a₂) fun z => a₄ ?_
    obtain ⟨_, _⟩ := a
    obtain rfl : _ = n := a₁
    obtain rfl : _ = k := z
    exact h a₃, a₃⟩, a₄⟩, fun ⟨⟨a₁, a₂, a₃⟩, a₄⟩ => ⟨⟨a₁, by omega, a₃⟩, a₄⟩⟩
  have e' : W.book.rounded ∪ {a | a.1 = n ∧ a.2 < k + 1 ∧ a.2 < size} = W.book.rounded ∪ {a | a.1 = n ∧ a.2 < k ∧ a.2 < size} := by
    ext a
    have := congrFun e a
    simp only [Fresh, eq_iff_iff] at this
    simp only [Set.mem_union, Set.mem_setOf_eq]
    tauto
  simp only [deskAt, vaultAt, e, e', and_self]

variable {r : MoulinCores.Request p} {pk : Public} {y : Name → p.Party → Vec 5 Fq}
theorem law_round (hk : W.book.key = some pk) (hr : W.book.requests[n]? = some r) (a : F.Index)
    (h : a.val < size → (n, a.val) ∉ W.book.rounded →
      (n, a.val) ∈ W.book.started ∧ W.book.entered (n, a) = p.signers r.crew \ C ∧ p.OnGrid (J a)) :
    law (serveWire N key (if a.val < size then (fun _ => ()) <$> ideal' (.act n (.round a (J a) (υ a) (nm a))) else pure 0 : F.Relay C C' Unit)
      (deskAt W n size J a, vaultAt W V n size J υ nm a, y)) T = .pure (((), deskAt W n size J (a + 1), vaultAt W V n size J υ nm (a + 1), y), T) := by
  have step : Book.step C N (.act n (.round a (J a) (υ a) (nm a))) (deskAt W n size J a).book =
      (deskAt W n size J a).book.act C N pk.pk n r (.round a (J a) (υ a) (nm a)) := by
    simp only [Book.step, show (deskAt W n size J a).book.key = some pk from hk,
      show (deskAt W n size J a).book.requests[n]? = some r from hr]
  split_ifs with u
  · by_cases z : (n, a.val) ∈ W.book.rounded
    · obtain ⟨e, e'⟩ := deskAt_same (V := V) (J := J) (υ := υ) (nm := nm) (size := size) (k := a) fun _ => z
      rw [e, e', serveWire_map, ideal_pure (x := .act n (.round a (J a) (υ a) (nm a))) (r := none) (B := (deskAt W n size J a).book) trivial _ rfl]
      · rfl
      · rw [step, Book.act]; exact if_neg fun c => c.2.2.1 (.inl z)
    · obtain ⟨c₁, c₂, c₃⟩ := h u z
      have new : (n, a.val) ∉ (deskAt W n size J a).book.rounded := fun c => c.elim z fun c => lt_irrefl _ c.2.1
      have fr (b : Name) : Fresh W n size (a + 1) b ↔ b = (n, a.val) ∨ Fresh W n size a b := by
        obtain ⟨b₁, b₂⟩ := b
        simp only [Fresh, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl, x₂, x₃⟩, x₄⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 x₂ with x | x
          exacts [.inr ⟨⟨rfl, x, x₃⟩, x₄⟩, .inl ⟨rfl, x⟩]
        · rintro (⟨rfl, rfl⟩ | ⟨⟨x₁, x₂, x₃⟩, x₄⟩)
          exacts [⟨⟨rfl, Nat.lt_succ_self _, u⟩, z⟩, ⟨⟨x₁, by omega, x₃⟩, x₄⟩]
      have old : ¬ Fresh W n size a (n, a.val) := fun c => lt_irrefl _ c.1.2.1
      rw [serveWire_map, ideal_vault (x := .act n (.round a (J a) (υ a) (nm a))) (z := .round (n, a) (J a) (υ a) (nm a))
        (g := fun x => (some x, { (deskAt W n size J a).book with rounded := insert (n, a.val) (deskAt W n size J a).book.rounded }))
        trivial _ rfl fun _ => rfl]
      · rw [Vault.answer, law_map, law_map, law_sample]
        simp only [pure, PMF.pure_map]
        refine congrArg PMF.pure (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) rfl)
        · simp only [Desk.note, deskAt]
          congr 1
          · congr 1
            ext b
            have := fr b
            simp only [Fresh] at this
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq]
            by_cases x : b ∈ W.book.rounded <;> simp_all
          · funext b
            rw [update_apply]
            by_cases x : b = (n, a.val)
            · subst x; rw [if_pos rfl, if_pos ((fr _).2 (.inl rfl)), wide_val]
            · rw [if_neg x]; exact if_congr (by rw [fr]; simp [x]) rfl rfl
        · simp only [vaultAt]
          congr 1
          funext b
          rw [update_apply]
          by_cases x : b = (n, a.val)
          · subst x; rw [if_pos rfl, if_pos ((fr _).2 (.inl rfl)), wide_val, wide_val, if_neg old]; rfl
          · rw [if_neg x]; exact if_congr (by rw [fr]; simp [x]) rfl rfl
      · rw [step, Book.act]
        exact (if_pos ⟨c₁, c₂, new, c₃⟩).trans (Functor.map_map ..)
  · obtain ⟨e, e'⟩ := deskAt_same (W := W) (n := n) (V := V) (J := J) (υ := υ) (nm := nm) (size := size) (k := a) fun c => absurd c u
    rw [e, e']; rfl

/-- All roundings of a batch. -/
theorem law_rounds (o : F.Order) (hk : W.book.key = some pk) (hr : W.book.requests[n]? = some r)
    (h : ∀ a : F.Index, a.val < o.size → (n, a.val) ∉ W.book.rounded →
      (n, a.val) ∈ W.book.started ∧ W.book.entered (n, a) = p.signers r.crew \ C ∧ p.OnGrid (J a)) :
    law (serveWire N key (forEach (β := Unit) o fun a => (fun _ => ()) <$> ideal' (C := C) (C' := C') (.act n (.round a (J a) (υ a) (nm a)))) (W, V, y)) T =
      .pure ((fun _ => (), deskAt W n o.size J F.most, vaultAt W V n o.size J υ nm F.most, y), T) := by
  have := law_each (N := N) (key := key) (T := T) (fun k => (deskAt W n o.size J k, vaultAt W V n o.size J υ nm k, y)) F.most _ 0
    fun a => by simpa only [zero_add] using law_round (V := V) (υ := υ) (nm := nm) (y := y) hk hr a (h a)
  rwa [deskAt_zero, vaultAt_zero, zero_add] at this

/-- The desk after a pass. -/
def passed (W : Desk F.rings) (n : ℕ) (r : MoulinCores.Request p) (j : p.Party) (points : ℕ → Split p) (named : ℕ → F.rings.Holds) :
    Desk F.rings := { W with
  book := { W.book.pass n r j with splits := update W.book.splits n (some ((W.book.splits n).getD points)) }
  named := fun k => if k = none ∨ k = some n then some ((W.named k).getD named) else W.named k }
theorem serve_pass {j points named} (hk : W.book.key = some pk) (hr : W.book.requests[n]? = some r)
    (h : W.book.status j n = .joined ∧ (∀ l ∈ p.signers r.crew \ C, W.book.status l n ≠ .idle) ∧ n ∉ W.book.spoiled ∧
      (∀ y, r.New n y → y ∈ W.book.made) ∧ (r.program = .attempts → ∀ i < r.size, (n, i) ∈ W.book.rounded) ∧
      (r.program = .nonces → ∀ i < r.size, ∑ l ∈ p.signers r.crew \ C, (Split.unit (points i)) l = 1)) :
    serveWire (C := C) (C' := C') N key (ideal' (.act n (.pass j points)) named) (W, V, y) = pure (some (), passed W n r j points named, V, y) := by
  rw [ideal_pure (x := .act n (.pass j points)) (r := some ()) (B := (passed W n r j points named).book) trivial _ rfl]
  · rfl
  · simp only [Book.step, hk, hr, Book.act]
    exact if_pos h

end MoulinCores.Run.Over.Collect
