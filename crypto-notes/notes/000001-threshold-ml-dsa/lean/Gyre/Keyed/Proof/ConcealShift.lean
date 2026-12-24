import Gyre.Keyed.Proof.InvHost
import Common.Tools.Coupled
/-! # Shifting hidden keys: the tables and single reads -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- Offsets for uniform link keys, for dealers' keys, for halves of pad keys and for tag keys. -/
structure Shift (p : Setup) (π : Primitives) where
  (du : Party p → Party p → Key) (dk : ℕ → Party p → Key) (dh dt : Batch p π → Party p → Party p → Key)
variable (δ : Shift p π) (z : Seeds p.N π) (keys : ℕ → Party p → Key)
def Shift.seeds : Seeds p.N π := { z with uniform := z.uniform + δ.du }
def Shift.drawn : ℕ → Party p → Key := keys + δ.dk
def owner (l : Party p) (ct : π.kem.CT) : Option (Party p) := (List.finRange p.N).find? fun i => i ∉ p.C ∧ True ∧ (z.link i l).1 = ct
def Shift.U (b : Bool) (l : Party p) (ct : π.kem.CT) : Key := if b = false ∧ l ∉ p.C then (owner z l ct).elim 0 (δ.du · l) else 0
def Shift.D (sid : Batch p π) (i l : Party p) : Key := if i ∈ p.C then 0 else δ.dk ((sid.2 i).getD 0) l
theorem uniformKey_shift {l : Party p} (hl : l ∉ p.C) (ct) :
    uniformKey p.C True (δ.seeds z) l ct = (uniformKey p.C True z l ct).map (· + δ.U z false l ct) := by
  have a : uniformKey p.C True (δ.seeds z) l ct = (owner z l ct).map fun i => z.uniform i l + δ.du i l := by
    simp only [uniformKey, owner, Shift.seeds, Pi.add_apply]
    congr 2; funext i; exact decide_eq_decide.2 Iff.rfl
  have b : uniformKey p.C True z l ct = (owner z l ct).map (z.uniform · l) := by simp only [uniformKey, owner]; congr!
  rw [a, b, Shift.U, if_pos ⟨rfl, hl⟩]
  cases owner z l ct <;> rfl
theorem drawn_shift (sid : Batch p π) (i l) : drawn (δ.drawn keys) sid i l = (drawn keys sid i l).map (· + δ.D sid i l) := by
  simp only [drawn, Shift.D, Shift.drawn]
  split
  · rfl
  · cases sid.2 i with
    | none => rfl
    | some n => simp only [Option.filter]; split <;> simp
/-- The table of the run with the keys as they are, read off the table of the run with shifted keys. -/
def back (T : Tab₂ p π) : Tab₂ p π
  | .inl x => T (.inl x)
  | .inr (.mask b K ct sid i l κ) => (T (.inr (.mask b (K + δ.U z b l ct) ct sid i l κ))).map fun (m : Key) => m + δ.D sid i l
  | .inr (.kappa k sid i l) => T (.inr (.kappa (k + δ.D sid i l) sid i l))
  | .inr (.stream k sid i l) => T (.inr (.stream (k + δ.D sid i l) sid i l))
  | .inr (.half k sid i l) => (T (.inr (.half (k + δ.D sid i l) sid i l))).map fun (m : Key) => m - δ.dh sid i l
  | .inr (.tagKey k sid i l) => (T (.inr (.tagKey (k + δ.D sid i l) sid i l))).map fun (m : Key) => m - δ.dt sid i l
  | .inr (.pad k sid V G v i l) => T (.inr (.pad (k + δ.dh sid i l + δ.dh sid l i) sid V G v i l))
  | .inr x => T (.inr x)
/-- The place of a point in the shifted table. -/
def moved : In p π ⊕ In p π → In p π ⊕ In p π
  | .inr (.mask b K ct sid i l κ) => .inr (.mask b (K + δ.U z b l ct) ct sid i l κ)
  | .inr (.kappa k sid i l) => .inr (.kappa (k + δ.D sid i l) sid i l)
  | .inr (.stream k sid i l) => .inr (.stream (k + δ.D sid i l) sid i l)
  | .inr (.half k sid i l) => .inr (.half (k + δ.D sid i l) sid i l)
  | .inr (.tagKey k sid i l) => .inr (.tagKey (k + δ.D sid i l) sid i l)
  | .inr (.pad k sid V G v i l) => .inr (.pad (k + δ.dh sid i l + δ.dh sid l i) sid V G v i l)
  | y => y
theorem moved_inj : Injective (moved δ z) := by
  rintro (a | a) (b | b) h
  · exact h
  · cases b <;> simp [moved] at h
  · cases a <;> simp [moved] at h
  · cases a <;> cases b <;> simp only [moved, Sum.inr.injEq, reduceCtorEq, In.mask.injEq, In.kappa.injEq, In.stream.injEq,
      In.half.injEq, In.tagKey.injEq, In.tag.injEq, In.pad.injEq, In.deal.injEq, In.coin.injEq] at h ⊢ <;> try exact h
    · obtain ⟨rfl, h, rfl, rfl, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simpa using h
theorem back_congr {T T' : Tab₂ p π} {w} (h : T' (moved δ z w) = T (moved δ z w)) : back δ z T' w = back δ z T w := by
  rcases w with w | w
  · exact h
  · cases w <;> simp only [back] <;> first | exact h | exact congrArg _ h
/-- One read at a point and at its moved place. -/
theorem read_moved (y : In p π ⊕ In p π) (f : Two In.Out In.Out (moved δ z y) → Two In.Out In.Out y)
    (hf : ∀ T : Tab₂ p π, back δ z T y = (T (moved δ z y)).map f) (law : (law₂ (moved δ z y)).map f = law₂ y) (T : Tab₂ p π) :
    (ro law₂ (moved δ z y) T).map (fun r => (f r.1, back δ z r.2)) = ro law₂ y (back δ z T) := by
  cases h0 : T (moved δ z y) with
  | some v => rw [ro_some _ h0, ro_some _ (by rw [hf, h0]; rfl), PMF.pure_map]
  | none =>
    rw [ro_none _ h0, ro_none _ (by rw [hf, h0]; rfl), ← law, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun w => ?_))
    have a := Adds.update h0 v
    dsimp only [comp]
    by_cases hw : w = y
    · subst hw; rw [hf, a.here]; simp
    · rw [back_congr δ z (a.off _ fun e => hw (moved_inj δ z e))]; simp [hw]

/-- The inputs whose public entries honest code leaves alone. -/
def Zone : In p π → Prop
  | .mask b _ ct _ _ l _ => b = false ∧ l ∉ p.C ∧ (uniformKey p.C True z l ct).isSome
  | .kappa _ _ i _ | .stream _ _ i _ | .half _ _ i _ | .tagKey _ _ i _ | .tag _ _ i _ _ => i ∉ p.C
  | .pad _ _ _ _ _ i l => i ∉ p.C ∧ l ∉ p.C
  | _ => False
abbrev Pocket (p : Setup) (π : Primitives) := Book p.N π × Tab₂ p π
variable (T₀ : Tab₂ p π) (m m' : Mem p π)
def Close₂ (t t' : Pocket p π) : Prop := t.1 = t'.1 ∧ t.2 = back δ z t'.2 ∧ ∀ x, Zone z x → t.2 (.inl x) = T₀ (.inl x)
/-- From related states with `P` on the left, the two programs end with related results and states. -/
def Sim₂ (P : Pocket p π → Prop) (c : Code p π α) (c' : Code p π β) (Q : α → β → Prop) : Prop := ∀ t t', Close₂ δ z T₀ t t' → P t →
  Coupled (fun r r' => Q r.1 r'.1 ∧ Close₂ δ z T₀ r.2 r'.2) 1 0 (lawWith (readerAt z keys 1 m).g c t)
    (lawWith (readerAt (δ.seeds z) (δ.drawn keys) 1 m').g c' t')
theorem coupled_on {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ x ∈ a.support) 1 0 a b := fun F F' h1 h => by
  rw [mean_congr a (g' := fun x => if x ∈ a.support then F x else 0) fun x hx => (if_pos hx).symm]
  exact c _ F' (fun x => by split; exacts [h1 x, zero_le_one]) fun x y r => by split; exacts [h x y ⟨r, ‹_›⟩, zero_le]
theorem coupled_of_map {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (f : β → α) (e : b.map f = a)
    (h : ∀ y ∈ b.support, Rel (f y) y) : Coupled Rel 1 0 a b := fun F F' _ hF => by
  rw [← e, mean_map, one_mul, add_zero]
  exact mean_mono _ fun y hy => hF _ _ (h y hy)
variable {δ z keys T₀ m m'}
namespace Sim₂
variable {P P' : Pocket p π → Prop} {α' β' : Type}
theorem pure {a : α} {b : β} {Q} (h : Q a b) : Sim₂ δ z keys T₀ m m' P (pure a) (pure b) Q := fun _ _ n _ => Coupled.pure ⟨h, n⟩
theorem mono {c : Code p π α} {c' : Code p π β} {Q Q'} (h : Sim₂ δ z keys T₀ m m' P c c' Q) (hP : ∀ t, P' t → P t)
    (hQ : ∀ a b, Q a b → Q' a b) : Sim₂ δ z keys T₀ m m' P' c c' Q' :=
  fun t t' n a => (h t t' n (hP t a)).mono (fun _ _ r => ⟨hQ _ _ r.1, r.2⟩) le_rfl le_rfl
theorem bind {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'} {P' : α → Pocket p π → Prop}
    (h : Sim₂ δ z keys T₀ m m' P c c' Q) (hP : ∀ t a u, P t → (readerAt z keys 1 m).Runs c t a u → P' a u)
    (hf : ∀ a b, Q a b → Sim₂ δ z keys T₀ m m' (P' a) (f a) (f' b) Q') : Sim₂ δ z keys T₀ m m' P (c >>= f) (c' >>= f') Q' := by
  intro t t' n a
  rw [lawWith_seq, lawWith_seq]
  simpa using (coupled_on (h t t' n a)).bind fun r r' e => hf _ _ e.1.1 _ _ e.1.2 (hP t _ _ a e.2)
/-- `P` survives code that signs nothing. -/
def Lasts (z : Seeds p.N π) (keys : ℕ → Party p → Key) (m : Mem p π) (P : Pocket p π → Prop) : Prop :=
  ∀ (α : Type) (c : Code p π α) t a u, Quiet c → P t → (readerAt z keys 1 m).Runs c t a u → P u
theorem seq {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'} (l : Lasts z keys m P) (q : Quiet c)
    (h : Sim₂ δ z keys T₀ m m' P c c' Q) (hf : ∀ a b, Q a b → Sim₂ δ z keys T₀ m m' P (f a) (f' b) Q') :
    Sim₂ δ z keys T₀ m m' P (c >>= f) (c' >>= f') Q' := h.bind (P' := fun _ => P) (fun t a u hp r => l _ c t a u q hp r) hf
theorem any {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'}
    (h : Sim₂ δ z keys T₀ m m' P c c' Q) (hf : ∀ a b, Q a b → Sim₂ δ z keys T₀ m m' (fun _ => True) (f a) (f' b) Q') :
    Sim₂ δ z keys T₀ m m' P (c >>= f) (c' >>= f') Q' := h.bind (P' := fun _ _ => True) (fun _ _ _ _ _ => trivial) hf
theorem map {c : Code p π α} {c' : Code p π β} {Q} {f : α → α'} {f' : β → β'} {Q'} (h : Sim₂ δ z keys T₀ m m' P c c' Q)
    (hf : ∀ a b, Q a b → Q' (f a) (f' b)) : Sim₂ δ z keys T₀ m m' P (f <$> c) (f' <$> c') Q' := h.any fun a b q => pure (hf a b q)
theorem each {n : ℕ} {f : Fin n → Code p π α} {f' : Fin n → Code p π β} {Q : Fin n → α → β → Prop}
    (l : ∀ i t a u, P t → (readerAt z keys 1 m).Runs (f i) t a u → P u) (h : ∀ i, Sim₂ δ z keys T₀ m m' P (f i) (f' i) (Q i)) :
    Sim₂ δ z keys T₀ m m' P (each n f) (each n f') fun v v' => ∀ i, Q i (v i) (v' i) := by
  induction n with
  | zero => exact pure fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind (P' := fun _ => P) (l 0) fun a b q => (ih (fun i => l i.succ) fun i => h i.succ).any fun v v' q' =>
      pure fun i => i.cases q q'
theorem eachEq {n : ℕ} {f f' : Fin n → Code p π α} (l : Lasts z keys m P) (q : ∀ i, Quiet (f i))
    (h : ∀ i, Sim₂ δ z keys T₀ m m' P (f i) (f' i) Eq) : Sim₂ δ z keys T₀ m m' P (Common.each n f) (Common.each n f') Eq :=
  (each (fun i t a u hp r => l _ _ t a u (q i) hp r) h).mono (fun _ => id) fun _ _ => funext
theorem sample (l : PMF α) : Sim₂ δ z keys T₀ m m' P (sample l) (sample l) Eq := fun t t' n _ => by
  rw [lawWith_sample, lawWith_sample]
  exact Coupled.map ((Coupled.refl l).mono (fun _ _ e => ⟨e, n⟩) le_rfl le_rfl)
theorem closed (c : Prog Empty Nil α) : Sim₂ δ z keys T₀ m m' P (closed c) (closed c) Eq := fun t t' n _ => by
  rw [lawWith_closed, lawWith_closed]
  exact Coupled.map ((Coupled.refl _).mono (fun _ _ e => ⟨e, n⟩) le_rfl le_rfl)
theorem ite {c : Prop} [Decidable c] {a a' : Code p π α} {b b' : Code p π β} {Q} (ha : c → Sim₂ δ z keys T₀ m m' P a b Q)
    (hb : ¬ c → Sim₂ δ z keys T₀ m m' P a' b' Q) : Sim₂ δ z keys T₀ m m' P (if c then a else a') (if c then b else b') Q := by
  split; exacts [ha ‹_›, hb ‹_›]
/-- A call of the service. -/
theorem use {x : Service p.N π} {Q : x.Reply → x.Reply → Prop} (f : x.Reply → x.Reply)
    (e : ∀ b, (fun r => (f r.1, r.2)) <$> service (Q := Empty) (R := Nil) p.C True True (δ.seeds z) x b = service p.C True True z x b)
    (hQ : ∀ a, Q (f a) a) : Sim₂ δ z keys T₀ m m' P (use x) (use x) Q := fun t t' n _ => by
  simp only [Keyed.use, lawWith_call, readerAt, under]
  rw [service_shut, service_shut (z := δ.seeds z), lawWith_closed, lawWith_closed, ← e, Env.law_map, n.1]
  exact Coupled.map (Coupled.map (coupled_of_map _ rfl fun y _ => ⟨hQ _, rfl, n.2⟩))
/-- A read that both runs answer by one point, at its place and at its moved place. -/
theorem ask {x x' : In p π} {y : In p π ⊕ In p π} (f : Two In.Out In.Out (moved δ z y) → Two In.Out In.Out y)
    (hf : ∀ T : Tab₂ p π, back δ z T y = (T (moved δ z y)).map f) (law : (law₂ (moved δ z y)).map f = law₂ y)
    (j : Two In.Out In.Out y → x.Out) (j' : Two In.Out In.Out (moved δ z y) → x'.Out)
    (hx : look 1 z keys True m x = j <$> call y) (hx' : look 1 (δ.seeds z) (δ.drawn keys) True m' x' = j' <$> call (moved δ z y))
    (zone : ∀ w, Zone z w → y ≠ .inl w) {Q} (hQ : ∀ v, Q (j (f v)) (j' v)) : Sim₂ δ z keys T₀ m m' P (ask x) (ask x') Q := by
  intro t t' n _
  simp only [Keyed.ask, lawWith_call, readerAt, under, hx, hx', lawWith_map, PMF.map_comp]
  refine Coupled.map ((coupled_on (coupled_of_map (Rel := fun r r' => r = (f r'.1, back δ z r'.2)) _
    (n.2.1 ▸ read_moved δ z y f hf law t'.2) fun _ _ => rfl)).mono ?_ le_rfl le_rfl)
  rintro _ r' ⟨rfl, hs⟩
  refine ⟨hQ _, n.1, rfl, fun w hw => ?_⟩
  have := (mem_ro _ hs).1
  dsimp only [comp] at this ⊢
  rw [this]
  simpa [(zone w hw).symm] using n.2.2 w hw
end Sim₂
end Gyre.Keyed
