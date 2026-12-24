import GyreHelped.Engine.Proof.Bare.Mid
import GyreHelped.Proof.Layer.KFrame3
/-! # Names, numbers and the parts of `toBare`

How a name finds its nonce in the joint state, and how each part of the state that `toBare` reads changes when one record, one
pad or one value of `G` changes. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Find
variable {L : LockField} {N : ℕ}

/-- The number of a name's nonce: the place of its first record in `toLayer`'s list. -/
def Late.idx (lt : Late ν L N) (name : ν) : Option ℕ := lt.handed.findIdx? fun r => decide (r.name = name)

theorem Late.idx_spec {lt : Late ν L N} {name : ν} {n : ℕ} (h : lt.idx name = some n) :
    ∃ hd, lt.handed[n]? = some hd ∧ hd.name = name := by
  obtain ⟨hn, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨lt.handed[n], List.getElem?_eq_getElem hn, by simpa using hp⟩

theorem Late.find_eq (lt : Late ν L N) (name : ν) :
    lt.find name = (lt.idx name).bind fun n => (lt.handed[n]?).map (n, ·) := rfl

theorem Late.find_none {lt : Late ν L N} {name : ν} (h : lt.idx name = none) : lt.find name = none := by
  rw [Late.find_eq, h]; rfl

theorem Late.find_some {lt : Late ν L N} {name : ν} {n : ℕ} {hd : Handed ν N} (h : lt.idx name = some n)
    (hh : lt.handed[n]? = some hd) : lt.find name = some (n, hd) := by
  rw [Late.find_eq, h, Option.bind_some, hh]; rfl

/-- What reads only the number of a name's nonce reads `idx`. -/
theorem Late.find_bind {β : Type} (lt : Late ν L N) (name : ν) (G : ℕ → Option β) :
    ((lt.find name).bind fun f => G f.1) = (lt.idx name).bind G := by
  cases h : lt.idx name with
  | none => rw [Late.find_none h]; rfl
  | some n =>
    obtain ⟨hd, hh, -⟩ := Late.idx_spec h
    rw [Late.find_some h hh]; rfl

theorem Late.idx_inj {lt : Late ν L N} {name name' : ν} {n : ℕ} (h : lt.idx name = some n) (h' : lt.idx name' = some n) :
    name' = name := by
  obtain ⟨hd, hh, rfl⟩ := Late.idx_spec h
  obtain ⟨hd', hh', rfl⟩ := Late.idx_spec h'
  rw [hh] at hh'; cases hh'; rfl

theorem Late.idx_lt {lt : Late ν L N} {name : ν} {n : ℕ} (h : lt.idx name = some n) : n < lt.handed.length := by
  obtain ⟨hd, hh, -⟩ := Late.idx_spec h
  exact (List.getElem?_eq_some_iff.1 hh).1

/-- The numbers read the names alone. -/
theorem Late.idx_congr {lt lt' : Late ν L N} (h : lt'.handed.map Handed.name = lt.handed.map Handed.name) :
    lt'.idx = lt.idx := by
  funext name
  have e (l : List (Handed ν N)) : (l.findIdx? fun r => decide (r.name = name)) =
      (l.map Handed.name).findIdx? fun x => decide (x = name) := by
    rw [List.findIdx?_map]; rfl
  unfold Late.idx
  rw [e, e, h]

theorem Late.idx_set {lt lt' : Late ν L N} {n : ℕ} {hd hd' : Handed ν N} (hh : lt.handed[n]? = some hd)
    (hn : hd'.name = hd.name) (e : lt'.handed = lt.handed.set n hd') : lt'.idx = lt.idx := by
  refine Late.idx_congr ?_
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hh
  rw [e, List.map_set, hn]
  refine List.ext_getElem? fun i => ?_
  by_cases hi : n = i
  · subst hi; simp [hl]
  · rw [List.getElem?_set_ne hi]

theorem Late.idx_append {lt lt' : Late ν L N} {hd : Handed ν N} (h : lt.idx hd.name = none)
    (e : lt'.handed = lt.handed ++ [hd]) : lt'.idx = update lt.idx hd.name (some lt.handed.length) := by
  funext name
  unfold Late.idx at h ⊢
  rw [e, List.findIdx?_append]
  by_cases hn : name = hd.name
  · subst hn; rw [update_self, h]; simp
  · rw [update_of_ne hn]
    have : ([hd].findIdx? fun r => decide (r.name = name)) = none := by simp [Ne.symm hn]
    rw [this]; simp

theorem Joint.at_eq (u : Joint ν L N) (name : ν) :
    u.at name = (u.1.idx name).bind fun n => (u.2.nonces[n]?).map (n, ·) :=
  Late.find_bind u.1 name fun n => (u.2.nonces[n]?).map (n, ·)

theorem Joint.at_some {u : Joint ν L N} {name : ν} {n : ℕ} {r : NonceRec L N} :
    u.at name = some (n, r) ↔ u.1.idx name = some n ∧ u.2.nonces[n]? = some r := by
  rw [Joint.at_eq]
  cases h : u.1.idx name with
  | none => simp
  | some m =>
    cases h' : u.2.nonces[m]? with
    | none =>
      simp only [Option.bind_some, h', Option.map_none, Option.some.injEq]
      exact ⟨fun e => (by cases e), fun ⟨e, e'⟩ => by subst e; rw [h'] at e'; cases e'⟩
    | some r' =>
      simp only [Option.bind_some, h', Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨e, e'⟩ => (by subst e; subst e'; exact ⟨rfl, h'⟩), fun ⟨e, e'⟩ => by
        subst e; rw [h'] at e'; cases e'; exact ⟨rfl, rfl⟩⟩

theorem Joint.at_inj {u : Joint ν L N} {name name' : ν} {n : ℕ} {r r' : NonceRec L N} (h : u.at name = some (n, r))
    (h' : u.at name' = some (n, r')) : name' = name :=
  Late.idx_inj (Joint.at_some.1 h).1 (Joint.at_some.1 h').1

theorem Joint.at_congr {u u' : Joint ν L N} (hi : u'.1.idx = u.1.idx) (hn : u'.2.nonces = u.2.nonces) : u'.at = u.at := by
  funext name; rw [Joint.at_eq, Joint.at_eq, hi, hn]

/-- A change of the record of one nonce. -/
theorem Joint.at_set {u u' : Joint ν L N} {name : ν} {n : ℕ} {r r' : NonceRec L N} (h : u.at name = some (n, r))
    (hi : u'.1.idx = u.1.idx) (hn : u'.2.nonces = u.2.nonces.set n r') : u'.at = update u.at name (some (n, r')) := by
  obtain ⟨h1, h2⟩ := Joint.at_some.1 h
  have hl : n < u.2.nonces.length := (List.getElem?_eq_some_iff.1 h2).1
  funext name'
  by_cases e : name' = name
  · subst e
    rw [update_self, Joint.at_some, hi, hn]
    exact ⟨h1, List.getElem?_set_self hl⟩
  · rw [update_of_ne e, Joint.at_eq, Joint.at_eq, hi, hn]
    cases h' : u.1.idx name' with
    | none => rfl
    | some m =>
      have : n ≠ m := fun em => e (Late.idx_inj h1 (em ▸ h'))
      simp only [Option.bind_some, List.getElem?_set_ne this]

/-- A new nonce. -/
theorem Joint.at_append {u u' : Joint ν L N} {name : ν} {r : NonceRec L N}
    (hlen : u.1.handed.length = u.2.nonces.length)
    (hi : u'.1.idx = update u.1.idx name (some u.1.handed.length)) (hn : u'.2.nonces = u.2.nonces ++ [r]) :
    u'.at = update u.at name (some (u.2.nonces.length, r)) := by
  funext name'
  by_cases e : name' = name
  · subst e
    rw [update_self, Joint.at_some, hi, hn, update_self, hlen]
    exact ⟨rfl, by simp⟩
  · rw [update_of_ne e, Joint.at_eq, Joint.at_eq, hi, hn, update_of_ne e]
    cases h' : u.1.idx name' with
    | none => rfl
    | some m =>
      have : m < u.2.nonces.length := hlen ▸ Late.idx_lt h'
      simp only [Option.bind_some, List.getElem?_append_left this]
end Find

/-! ## Pads and values of `G`, read by names -/

section Lift
variable {ρ β Γ : Type} [Add Γ]
/-- Pads under digests of numbers, read under digests of names and moved by `sh`. -/
def liftPads (A : ν → Option (ℕ × ρ)) (sh : ρ → β → Γ) (pads : ℕ × β → Option Γ) : ν × β → Option Γ := fun d =>
  (A d.1).bind fun f => (pads (f.1, d.2)).map (· + sh f.2 d.2)

variable {A : ν → Option (ℕ × ρ)} {sh : ρ → β → Γ} {pads : ℕ × β → Option Γ} {name : ν} {n : ℕ} {r r' : ρ}
theorem liftPads_at (h : A name = some (n, r)) (b : β) : liftPads A sh pads (name, b) = (pads (n, b)).map (· + sh r b) := by
  simp only [liftPads, h, Option.bind_some]

theorem liftPads_update (h : A name = some (n, r)) (hs : sh r' = sh r) :
    liftPads (update A name (some (n, r'))) sh pads = liftPads A sh pads := by
  funext d
  by_cases e : d.1 = name
  · simp only [liftPads, e, update_self, h, Option.bind_some, hs]
  · simp only [liftPads, update_of_ne e]

theorem liftPads_new (h : A name = none) (hp : ∀ b, pads (n, b) = none) :
    liftPads (update A name (some (n, r))) sh pads = liftPads A sh pads := by
  funext d
  by_cases e : d.1 = name
  · simp only [liftPads, e, update_self, h, Option.bind_some, hp, Option.map_none, Option.bind_none]
  · simp only [liftPads, update_of_ne e]

theorem liftPads_put (h : A name = some (n, r)) (hinj : ∀ name' r', A name' = some (n, r') → name' = name) (b : β)
    (p : Γ) : liftPads A sh (putAt pads (n, b) p) = putAt (liftPads A sh pads) (name, b) (p + sh r b) := by
  funext d
  by_cases e : d = (name, b)
  · subst e; rw [putAt_self, liftPads_at h, putAt_self]; rfl
  · rw [putAt_ne _ e]
    unfold liftPads
    cases hA : A d.1 with
    | none => rfl
    | some f =>
      have : (f.1, d.2) ≠ (n, b) := fun e' => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e'
        exact e (Prod.ext (hinj d.1 f.2 (by rw [hA, ← e1])) e2)
      simp only [Option.bind_some, putAt_ne _ this]
end Lift

section Tab
variable {β γ V : Type}
/-- Two tables joined: the one at names first, then the one at numbers. -/
def joinTab (ix : ν → Option ℕ) (own : (ν × β) × γ → Option V) (tab : (ℕ × β) × γ → Option V) : (ν × β) × γ → Option V :=
  fun k => (own k).or ((ix k.1.1).bind fun n => tab ((n, k.1.2), k.2))

variable {ix : ν → Option ℕ} {own : (ν × β) × γ → Option V} {tab : (ℕ × β) × γ → Option V} {name : ν} {n : ℕ}
  {b : β} {c : γ}
theorem joinTab_own {k : (ν × β) × γ} {v : V} (h : own k = some v) : joinTab ix own tab k = some v := by
  simp only [joinTab, h, Option.some_or]
theorem joinTab_num (h : own ((name, b), c) = none) (hi : ix name = some n) :
    joinTab ix own tab ((name, b), c) = tab ((n, b), c) := by
  simp only [joinTab, h, hi, Option.none_or, Option.bind_some]
theorem joinTab_none {k : (ν × β) × γ} (h : own k = none) (hi : ix k.1.1 = none) : joinTab ix own tab k = none := by
  simp only [joinTab, h, hi, Option.none_or, Option.bind_none]

theorem joinTab_put_ne (hi : ix name = some n) (hinj : ∀ name', ix name' = some n → name' = name) (w : V)
    {k : (ν × β) × γ} (e : k ≠ ((name, b), c)) : joinTab ix own (putAt tab ((n, b), c) w) k = joinTab ix own tab k := by
  unfold joinTab
  cases hk : ix k.1.1 with
  | none => rfl
  | some m =>
    have : ((m, k.1.2), k.2) ≠ ((n, b), c) := fun e' => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      obtain ⟨e3, e4⟩ := Prod.mk.inj e1
      exact e (Prod.ext (Prod.ext (hinj _ (e3 ▸ hk)) e4) e2)
    simp only [Option.bind_some, putAt_ne _ this]

/-- A value written at a number, at a point where the table at names has none. -/
theorem joinTab_put (h : own ((name, b), c) = none) (hi : ix name = some n)
    (hinj : ∀ name', ix name' = some n → name' = name) (w : V) :
    joinTab ix own (putAt tab ((n, b), c) w) = putAt (joinTab ix own tab) ((name, b), c) w := by
  funext k
  by_cases e : k = ((name, b), c)
  · subst e; rw [joinTab_num h hi, putAt_self, putAt_self]
  · rw [putAt_ne _ e, joinTab_put_ne hi hinj w e]

/-- A value written at a number, at a point where the table at names has one, does not show. -/
theorem joinTab_put_own {v : V} (h : own ((name, b), c) = some v) (hi : ix name = some n)
    (hinj : ∀ name', ix name' = some n → name' = name) (w : V) :
    joinTab ix own (putAt tab ((n, b), c) w) = joinTab ix own tab := by
  funext k
  by_cases e : k = ((name, b), c)
  · subst e; rw [joinTab_own h, joinTab_own h]
  · exact joinTab_put_ne hi hinj w e

theorem joinTab_putOwn (k : (ν × β) × γ) (w : V) : joinTab ix (putAt own k w) tab = putAt (joinTab ix own tab) k w := by
  funext k'
  by_cases e : k' = k
  · subst e; rw [joinTab_own (putAt_self _ _ _), putAt_self]
  · rw [putAt_ne _ e]; unfold joinTab; rw [putAt_ne _ e]

theorem joinTab_new (hi : ix name = none) (ht : ∀ b c, tab ((n, b), c) = none) :
    joinTab (update ix name (some n)) own tab = joinTab ix own tab := by
  funext k
  unfold joinTab
  by_cases e : k.1.1 = name
  · rw [e, update_self, hi, Option.bind_some, ht]; rfl
  · rw [update_of_ne e]
end Tab

/-- Pads moved by a vector on `P` with sum zero have the law of pads. -/
theorem padLaw_shift {N : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ] {P : Finset (Fin N)} {v : Fin N → Γ}
    (h0 : ∀ j ∉ P, v j = 0) (hs : ∑ j ∈ P, v j = 0) (o : Option (Fin N → Γ)) :
    padLaw P (o.map (· + v)) = (padLaw P o).map (· + v) := by
  cases o with
  | none => simp only [Option.map_none, padLaw]; rw [Layer.fill_add 0 h0, hs, add_zero]
  | some p => simp only [Option.map_some, padLaw, PMF.pure_map]

theorem update_eq_putAt {D β : Type} [DecidableEq D] (tab : D → Option β) (k : D) (v : β) : update tab k (some v) = putAt tab k v := by
  funext k'
  by_cases e : k' = k
  · subst e; rw [update_self, putAt_self]
  · rw [update_of_ne e, putAt_ne _ e]

section Read
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C P : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
/-- A nonce of the signing layer read as one of the bare layer. -/
def barRec (r : NonceRec L N) : NonceRec L N := { r with share := barShares L C r }
/-- The moves of the pads of the three rounds. -/
def sh1 (r : NonceRec L N) (_ : Bytes) : Fin N → Fin 308 → Fq := shift1 L C r
@[inherit_doc sh1]
def sh2 (r : NonceRec L N) (b : Bytes × (Fin 308 → Fq)) : Fin N → Vec 5 Fq × Vec 6 Fq :=
  shift2 L a s C P K key r (chalAt H L a s r b.1 b.2)
@[inherit_doc sh1]
def sh3 (r : NonceRec L N) (b : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) : Fin N → Third L N :=
  shift3 L a s C P K key r (chalAt H L a s r b.1 b.2.1)

/-- `toBare` in parts. -/
theorem toBare_eq (u : Joint ν L N) : toBare H L a s C P K key u =
    ⟨some K, u.2.nonces.length, fun name => (u.at name).map fun f => barRec L C f.2, liftPads u.at (sh1 L C) u.2.pads1,
      liftPads u.at (sh2 H L a s C P K key) u.2.pads2, liftPads u.at (sh3 H L a s C P K key) u.2.pads3,
      joinTab u.1.idx u.1.table u.2.table⟩ := by
  unfold toBare
  congr 1
  funext k
  unfold joinTab
  rw [← Late.find_bind u.1 k.1.1 fun n => u.2.table ((n, k.1.2), k.2)]
  cases u.1.table k <;> rfl

theorem map_update_at {A : ν → Option (ℕ × NonceRec L N)} (name : ν) (n : ℕ) (r : NonceRec L N) :
    (fun x => (update A name (some (n, r)) x).map fun f => barRec L C f.2) =
      update (fun x => (A x).map fun f => barRec L C f.2) name (some (barRec L C r)) := by
  funext x
  by_cases e : x = name
  · subst e; rw [update_self, update_self]; rfl
  · rw [update_of_ne e, update_of_ne e]
end Read
end GyreHelped.Engine.Bare
