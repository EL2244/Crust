import Gyre.Records.Proof.ConcealDefs
import Gyre.Keyed.Proof.ConcealRun
/-! # Shifting hidden keys: the tables and single reads -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay coupled_on coupled_of_map coupled_all)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- Offsets for uniform link keys, for dealers' keys, for halves of pad keys and for tag keys. -/
structure Shift (p : Setup) (π : Primitives) where
  (du : Tag π.seats → Slot π → Key) (dk : ℕ → Party p → Key) (dh dt : Batch p π → Party p → Party p → Key)
variable (δ : Shift p π) (z : Seeds p.N π) (keys : ℕ → Party p → Key)
def Shift.seeds : Seeds p.N π := { z with uniform := z.uniform + δ.du }
def Shift.drawn : ℕ → Party p → Key := keys + δ.dk
/-- The link whose ciphertext to the key `ek` is `ct`. -/
def spot (ek : π.kem.EK) (ct : π.kem.CT) : Option (Tag π.seats × Slot π) :=
  ((List.finRange π.slots).find? fun b => (z.kem b).1 = ek).bind fun b =>
    ((List.finRange (π.seats * 2)).find? fun t => (z.link t b).1 = ct).map (·, b)
def Shift.U (ek : π.kem.EK) (ct : π.kem.CT) : Key := (spot z ek ct).elim 0 fun i => δ.du i.1 i.2
def Shift.D (sid : Batch p π) (i l : Party p) : Key := if i ∈ p.C then 0 else δ.dk ((sid.2 i).getD 0) l
theorem secret_spot (u ek ct) : secret { z with uniform := u } ek ct = (spot z ek ct).map fun i => u i.1 i.2 := by
  simp only [secret, spot, uniformKey, Option.map_bind, Option.map_map, true_and, comp_def]
theorem secret_shift (ek ct) : secret (δ.seeds z) ek ct = (secret z ek ct).map (· + δ.U z ek ct) := by
  rw [Shift.seeds, secret_spot, show secret z ek ct = _ from secret_spot z z.uniform ek ct, Shift.U]
  cases spot z ek ct <;> rfl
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
  | .inr (.mask b K ct sid i l κ) => (T (.inr (.mask b (K + δ.U z (sid.1.record.keys l) ct) ct sid i l κ))).map fun (m : Key) => m + δ.D sid i l
  | .inr (.give K ct sid V i j) => T (.inr (.give (K + δ.U z (sid.1.taker j) ct) ct sid V i j))
  | .inr (.kappa k sid i l) => T (.inr (.kappa (k + δ.D sid i l) sid i l))
  | .inr (.stream k sid i l) => T (.inr (.stream (k + δ.D sid i l) sid i l))
  | .inr (.half k sid i l) => (T (.inr (.half (k + δ.D sid i l) sid i l))).map fun (m : Key) => m - δ.dh sid i l
  | .inr (.tagKey k sid i l) => (T (.inr (.tagKey (k + δ.D sid i l) sid i l))).map fun (m : Key) => m - δ.dt sid i l
  | .inr (.pad k sid V G v i l) => T (.inr (.pad (k + δ.dh sid i l + δ.dh sid l i) sid V G v i l))
  | .inr x => T (.inr x)
/-- The place of a point in the shifted table. -/
def moved : In p π ⊕ In p π → In p π ⊕ In p π
  | .inr (.mask b K ct sid i l κ) => .inr (.mask b (K + δ.U z (sid.1.record.keys l) ct) ct sid i l κ)
  | .inr (.give K ct sid V i j) => .inr (.give (K + δ.U z (sid.1.taker j) ct) ct sid V i j)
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
      In.half.injEq, In.tagKey.injEq, In.tag.injEq, In.pad.injEq, In.deal.injEq, In.coin.injEq, In.give.injEq] at h ⊢ <;> try exact h
    · obtain ⟨rfl, h, rfl, rfl, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simpa using h
    · obtain ⟨h, rfl, rfl, rfl, rfl, rfl⟩ := h; simpa using h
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

/-- The encapsulation that the holder of slot `a` has made to the key `ek` outside the links. -/
def Book.made (b : Book p.N π) (a : Slot π) (ek : π.kem.EK) : Option (π.kem.CT × Key) := (b.wraps.find? (·.1 = (a, ek))).map (·.2)
/-- Such an encapsulation has the ciphertext of a shifted link, and its key is the uniform key of that link in `z'`. -/
def Shift.Met (z' : Seeds p.N π) (b : Book p.N π) : Prop :=
  ∃ a ek, ∃ y ∈ b.made a ek, δ.U z ek y.1 ≠ 0 ∧ secret z' ek y.1 = some y.2
theorem service_made {a ek y} (x : Service p.N π) (b : Book p.N π) (h : b.made a ek = some y) :
    Leaves (fun r => r.2.made a ek = some y) (service (Q := Empty) (R := Nil) p.C True True z x b) := by
  unfold service
  cases x <;> simp only [serveWith]
  · refine lv_pure ?_; dsimp only; split <;> exact h
  · exact lv_ite (fun _ => h) fun _ => lv_map _ fun _ => h
  · exact h
  · exact h
  · exact h
  · refine lv_ite (fun _ => h) fun _ => ?_
    split
    · exact h
    · next a' ek' _ _ e =>
      refine lv_map _ fun w => ?_
      have : ¬ (a', ek') = (a, ek) := fun k => by cases k; simp [Book.made, e] at h
      simpa [Book.made, this] using h
  · exact lv_map _ fun _ => h
theorem service_met {z' z''} (x : Service p.N π) (b : Book p.N π) (h : δ.Met z z' b) :
    Leaves (fun r => δ.Met z z' r.2) (service (Q := Empty) (R := Nil) p.C True True z'' x b) :=
  let ⟨a, ek, y, c, d⟩ := h; lv_mono (service_made z'' x b c) fun _ e => ⟨a, ek, y, e, d⟩
theorem met_stays {τ : Type} {z' z''} {ρ : Reader z'' τ} (c : Code p π α) {t} (h : δ.Met z z' (ρ.bk t)) :
    ∀ r ∈ (lawWith ρ.g c t).support, δ.Met z z' (ρ.bk r.2) :=
  lawWith_inv (Inv := fun t => δ.Met z z' (ρ.bk t)) (fun x s hs r hr => by
    cases x with
    | inl x => exact Reader.closed_support (service_met δ z x _ hs) (ρ.serve x s r hr)
    | inr x => rw [(ρ.read x s r hr).1]; exact hs) c h
abbrev Pocket (p : Setup) (π : Primitives) := Book p.N π × Tab₂ p π
variable (m m' : Mem p π)
def Close₂ (t t' : Pocket p π) : Prop := t.1 = t'.1 ∧ t.2 = back δ z t'.2
/-- The shifted run holds an encapsulation that met the old key, or the other run holds one that met the new key. -/
def Broken (b b' : Book p.N π) : Prop := δ.Met z z b' ∨ δ.Met z (δ.seeds z) b
/-- From related states with `P` on the left, the two programs end with related results and states. -/
def Sim₂ (P : Pocket p π → Prop) (c : Code p π α) (c' : Code p π β) (Q : α → β → Prop) : Prop := ∀ t t', Close₂ δ z t t' → P t →
  Coupled (fun r r' => Q r.1 r'.1 ∧ Close₂ δ z r.2 r'.2 ∨ Broken δ z r.2.1 r'.2.1) 1 0 (lawWith (readerAt z keys 1 m).g c t)
    (lawWith (readerAt (δ.seeds z) (δ.drawn keys) 1 m').g c' t')
variable {δ z keys m m'}
namespace Sim₂
variable {P P' : Pocket p π → Prop} {α' β' : Type}
theorem pure {a : α} {b : β} {Q} (h : Q a b) : Sim₂ δ z keys m m' P (pure a) (pure b) Q := fun _ _ n _ => Coupled.pure (.inl ⟨h, n⟩)
theorem mono {c : Code p π α} {c' : Code p π β} {Q Q'} (h : Sim₂ δ z keys m m' P c c' Q) (hP : ∀ t, P' t → P t)
    (hQ : ∀ a b, Q a b → Q' a b) : Sim₂ δ z keys m m' P' c c' Q' :=
  fun t t' n a => (h t t' n (hP t a)).mono (fun _ _ r => r.imp_left fun r => ⟨hQ _ _ r.1, r.2⟩) le_rfl le_rfl
theorem bind {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'} {P' : α → Pocket p π → Prop}
    (h : Sim₂ δ z keys m m' P c c' Q) (hP : ∀ t a u, P t → (readerAt z keys 1 m).Runs c t a u → P' a u)
    (hf : ∀ a b, Q a b → Sim₂ δ z keys m m' (P' a) (f a) (f' b) Q') : Sim₂ δ z keys m m' P (c >>= f) (c' >>= f') Q' := by
  intro t t' n a
  rw [lawWith_seq, lawWith_seq]
  simpa using (coupled_on (h t t' n a)).bind fun r r' e => e.1.elim (fun k => hf _ _ k.1 _ _ k.2 (hP t _ _ a e.2)) fun k =>
    coupled_all fun y hy y' hy' => .inr (k.imp (fun k => met_stays δ z (ρ := readerAt (δ.seeds z) (δ.drawn keys) 1 m') _ k y' hy')
      fun k => met_stays δ z (ρ := readerAt z keys 1 m) _ k y hy)
/-- `P` survives code that signs nothing. -/
def Lasts (z : Seeds p.N π) (keys : ℕ → Party p → Key) (m : Mem p π) (P : Pocket p π → Prop) : Prop :=
  ∀ (α : Type) (c : Code p π α) t a u, Quiet c → P t → (readerAt z keys 1 m).Runs c t a u → P u
theorem seq {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'} (l : Lasts z keys m P) (q : Quiet c)
    (h : Sim₂ δ z keys m m' P c c' Q) (hf : ∀ a b, Q a b → Sim₂ δ z keys m m' P (f a) (f' b) Q') :
    Sim₂ δ z keys m m' P (c >>= f) (c' >>= f') Q' := h.bind (P' := fun _ => P) (fun t a u hp r => l _ c t a u q hp r) hf
theorem any {c : Code p π α} {c' : Code p π β} {Q} {f : α → Code p π α'} {f' : β → Code p π β'} {Q'}
    (h : Sim₂ δ z keys m m' P c c' Q) (hf : ∀ a b, Q a b → Sim₂ δ z keys m m' (fun _ => True) (f a) (f' b) Q') :
    Sim₂ δ z keys m m' P (c >>= f) (c' >>= f') Q' := h.bind (P' := fun _ _ => True) (fun _ _ _ _ _ => trivial) hf
theorem map {c : Code p π α} {c' : Code p π β} {Q} {f : α → α'} {f' : β → β'} {Q'} (h : Sim₂ δ z keys m m' P c c' Q)
    (hf : ∀ a b, Q a b → Q' (f a) (f' b)) : Sim₂ δ z keys m m' P (f <$> c) (f' <$> c') Q' := h.any fun a b q => pure (hf a b q)
theorem each {n : ℕ} {f : Fin n → Code p π α} {f' : Fin n → Code p π β} {Q : Fin n → α → β → Prop}
    (l : ∀ i t a u, P t → (readerAt z keys 1 m).Runs (f i) t a u → P u) (h : ∀ i, Sim₂ δ z keys m m' P (f i) (f' i) (Q i)) :
    Sim₂ δ z keys m m' P (each n f) (each n f') fun v v' => ∀ i, Q i (v i) (v' i) := by
  induction n with
  | zero => exact pure fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind (P' := fun _ => P) (l 0) fun a b q => (ih (fun i => l i.succ) fun i => h i.succ).any fun v v' q' =>
      pure fun i => i.cases q q'
theorem eachEq {n : ℕ} {f f' : Fin n → Code p π α} (l : Lasts z keys m P) (q : ∀ i, Quiet (f i))
    (h : ∀ i, Sim₂ δ z keys m m' P (f i) (f' i) Eq) : Sim₂ δ z keys m m' P (Common.each n f) (Common.each n f') Eq :=
  (each (fun i t a u hp r => l _ _ t a u (q i) hp r) h).mono (fun _ => id) fun _ _ => funext
theorem sample (l : PMF α) : Sim₂ δ z keys m m' P (sample l) (sample l) Eq := fun t t' n _ => by
  rw [lawWith_sample, lawWith_sample]
  exact Coupled.map ((Coupled.refl l).mono (fun _ _ e => .inl ⟨e, n⟩) le_rfl le_rfl)
theorem closed (c : Prog Empty Nil α) : Sim₂ δ z keys m m' P (closed c) (closed c) Eq := fun t t' n _ => by
  rw [lawWith_closed, lawWith_closed]
  exact Coupled.map ((Coupled.refl _).mono (fun _ _ e => .inl ⟨e, n⟩) le_rfl le_rfl)
theorem ite {c : Prop} [Decidable c] {a a' : Code p π α} {b b' : Code p π β} {Q} (ha : c → Sim₂ δ z keys m m' P a b Q)
    (hb : ¬ c → Sim₂ δ z keys m m' P a' b' Q) : Sim₂ δ z keys m m' P (if c then a else a') (if c then b else b') Q := by
  split; exacts [ha ‹_›, hb ‹_›]
/-- A call of the service. -/
theorem use' {x : Service p.N π} {Q : x.Reply → x.Reply → Prop} (f : x.Reply → x.Reply)
    (e : ∀ b, (fun r => (f r.1, r.2)) <$> service (Q := Empty) (R := Nil) p.C True True (δ.seeds z) x b = service p.C True True z x b)
    (hQ : ∀ b, Leaves (fun r => Q (f r.1) r.1 ∨ Broken δ z r.2 r.2) (service (Q := Empty) (R := Nil) p.C True True (δ.seeds z) x b)) :
    Sim₂ δ z keys m m' P (use x) (use x) Q := fun t t' n _ => by
  simp only [Records.use, lawWith_call, readerAt, under]
  rw [service_shut, service_shut (z := δ.seeds z), lawWith_closed, lawWith_closed, ← e, Env.law_map, n.1]
  exact Coupled.map (Coupled.map (coupled_of_map _ rfl fun y hy => (Reader.closed_support (hQ _) hy).imp_left fun q => ⟨q, rfl, n.2⟩))
theorem use {x : Service p.N π} (e : ∀ b, service (Q := Empty) (R := Nil) p.C True True (δ.seeds z) x b = service p.C True True z x b) :
    Sim₂ δ z keys m m' P (use x) (use x) Eq :=
  use' id (fun b => (id_map' _).trans (e b)) fun _ => lv_mono (lv_true _) fun _ _ => .inl rfl
/-- A read that both runs answer by one point, at its place and at its moved place. -/
theorem ask {x x' : In p π} {y : In p π ⊕ In p π} (f : Two In.Out In.Out (moved δ z y) → Two In.Out In.Out y)
    (hf : ∀ T : Tab₂ p π, back δ z T y = (T (moved δ z y)).map f) (law : (law₂ (moved δ z y)).map f = law₂ y)
    (j : Two In.Out In.Out y → x.Out) (j' : Two In.Out In.Out (moved δ z y) → x'.Out)
    (hx : look 1 z keys True m x = j <$> call y) (hx' : look 1 (δ.seeds z) (δ.drawn keys) True m' x' = j' <$> call (moved δ z y))
    {Q} (hQ : ∀ v, Q (j (f v)) (j' v)) : Sim₂ δ z keys m m' P (ask x) (ask x') Q := by
  intro t t' n _
  simp only [Records.ask, lawWith_call, readerAt, under, hx, hx', lawWith_map, PMF.map_comp]
  refine Coupled.map ((coupled_of_map (Rel := fun r r' => r = (f r'.1, back δ z r'.2)) _
    (n.2 ▸ read_moved δ z y f hf law t'.2) fun _ _ => rfl).mono ?_ le_rfl le_rfl)
  rintro _ r' rfl
  exact .inl ⟨hQ _, n.1, rfl⟩
end Sim₂
end Gyre.Records
