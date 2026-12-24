import Gyre.Records.Quantum.Proof.ShiftClaims
/-! # Links and masks in the two runs

A key from a link comes out moved by the offset of its ciphertext. Any other key is the same in both runs, and it is no hidden key
unless the run has met a touch. A member's test reads the keys of its dealers from their parcels, and each moved key comes out moved,
because the parcel of an honest dealer is the one that the dealer made. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β α' β' : Type}
attribute [local irreducible] column

/-- The claim `Sim` for the tables and the shifted tables. -/
abbrev SimS (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π) (f : π.kem.CT → ℕ → Prop) (ν : ℕ → Digest) (inlaid : Prop)
    (m : Mem p π) := @Sim p π α β T (δ.ghost z₀ T f) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m)
/-- No condition on the book and the list. -/
def Any (_ : Book p.N π) (_ : Log p π) : Prop := True
theorem Coupled.refl_on (q : PMF α) : Coupled (fun a b => a = b ∧ b ∈ q.support) 1 0 q q :=
  Coupled.of_joint (q.map fun a => (a, a)) (by rw [PMF.map_comp]; exact PMF.map_id q) (by rw [PMF.map_comp]; exact PMF.map_id q)
    fun c hc => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
      exact ⟨rfl, ha⟩

variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {m : Mem p π} {P : Book p.N π → Log p π → Prop}
section Frame
/-- A prefix that touches no hidden value, with what it leaves, then related code. -/
theorem Sim.bind_plain {c : Code p π α} (hc : PlainC c) {g' : α → Code p π β'} {g : α → Code p π α'}
    {R : α → Book p.N π → Log p π → Prop} {Q : β' → α' → Book p.N π → Log p π → Prop}
    (hw : ∀ b l, P b l → W T (withU z₀ u) ν inlaid m c b l R)
    (k : ∀ a b l, R a b l → SimS δ z₀ T u f ν inlaid m (fun b' l' => b' = b ∧ l' = l) (g' a) (g a) Q) :
    SimS δ z₀ T u f ν inlaid m P (c >>= g') (c >>= g) Q := fun b l hb => by
  simp only [lawE, walk_bind, fixed_bind, walk_plain δ z₀ T u _ ν inlaid m (δ.mem m) hc]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl_on _) fun r' r hr => ?_).mono (fun _ _ h => h) (by simp) (by simp)
  obtain ⟨rfl, hs⟩ := hr
  exact k r'.1 r'.2.1 r'.2.2 (leaves_support _ _ (hw b l hb) r' hs) _ _ ⟨rfl, rfl⟩
/-- Code that touches no hidden value gives one value. -/
theorem plainE {c : Code p π α} (hc : PlainC c) : SimS δ z₀ T u f ν inlaid m P c c fun a' a bk l => a' = a ∧ Any bk l :=
  (sim_plain δ z₀ T u _ ν inlaid m (δ.mem m) hc).mono (fun _ _ h => h) fun _ _ _ _ q => ⟨q, trivial⟩
/-- Code that gives related values, then related code. -/
theorem relB {c' : Code p π β} {c : Code p π α} {g' : β → Code p π β'} {g : α → Code p π α'} {R : β → α → Prop}
    {Q : β' → α' → Book p.N π → Log p π → Prop} (h : SimS δ z₀ T u f ν inlaid m P c' c fun a' a _ _ => R a' a)
    (k : ∀ a' a, R a' a → SimS δ z₀ T u f ν inlaid m Any (g' a') (g a) Q) : SimS δ z₀ T u f ν inlaid m P (c' >>= g') (c >>= g) Q :=
  h.bind fun a' a _ _ q => (k a' a q).mono (fun _ _ _ => trivial) fun _ _ _ _ q => q
/-- Code that gives one value, then related code. -/
theorem eqB {c' c : Code p π α} {g' : α → Code p π β'} {g : α → Code p π α'} {P' : Book p.N π → Log p π → Prop}
    {Q : β' → α' → Book p.N π → Log p π → Prop} (h : SimS δ z₀ T u f ν inlaid m P c' c fun a' a bk l => a' = a ∧ P' bk l)
    (k : ∀ a, SimS δ z₀ T u f ν inlaid m Any (g' a) (g a) Q) : SimS δ z₀ T u f ν inlaid m P (c' >>= g') (c >>= g) Q :=
  h.bind fun a' a _ _ q => by obtain ⟨rfl, -⟩ := q; exact (k a').mono (fun _ _ _ => trivial) fun _ _ _ _ q => q
/-- Code that gives one value, under two maps. -/
theorem eqM {c' c : Code p π α} {g' : α → β'} {g : α → α'} {P' : Book p.N π → Log p π → Prop}
    {Q : β' → α' → Book p.N π → Log p π → Prop} (h : SimS δ z₀ T u f ν inlaid m P c' c fun a' a bk l => a' = a ∧ P' bk l)
    (k : ∀ a bk l, Q (g' a) (g a) bk l) : SimS δ z₀ T u f ν inlaid m P (g' <$> c') (g <$> c) Q :=
  h.map fun a' a _ _ q => by obtain ⟨rfl, -⟩ := q; exact k ..
/-- One step for each party, with values related index by index. -/
theorem across {n : ℕ} {g' : Fin n → Code p π β} {g : Fin n → Code p π α} {Q : Fin n → β → α → Prop}
    (h : ∀ i, SimS δ z₀ T u f ν inlaid m Any (g' i) (g i) fun a' a _ _ => Q i a' a) :
    SimS δ z₀ T u f ν inlaid m P (each n g') (each n g) fun v' v _ _ => ∀ i, Q i (v' i) (v i) := by
  induction n generalizing P with
  | zero => exact Sim.pure fun _ _ _ i => i.elim0
  | succ n ih =>
    rw [each_succ, each_succ]
    refine relB ((h 0).mono (fun _ _ _ => trivial) fun _ _ _ _ q => q) fun a' a q =>
      relB (ih fun i => h i.succ) fun v' v q' => Sim.pure fun _ _ _ i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using q
    · simpa using q' i
/-- One value for each party. -/
theorem acrossE {n : ℕ} {g' g : Fin n → Code p π α} (h : ∀ i, SimS δ z₀ T u f ν inlaid m Any (g' i) (g i) fun a' a bk l => a' = a ∧ Any bk l) :
    SimS δ z₀ T u f ν inlaid m P (each n g') (each n g) fun v' v bk l => v' = v ∧ Any bk l :=
  (across (Q := fun _ => Eq) fun i => (h i).mono (fun _ _ q => q) fun _ _ _ _ q => q.1).mono (fun _ _ q => q) fun _ _ _ _ q => ⟨funext q, trivial⟩
/-- A read with related values. -/
theorem askR {x' x : In p π} {R : x'.Out → x.Out → Prop} (hx' : NotHash x') (hx : NotHash x)
    (h : R (rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) x') (rd T (withU z₀ u) ν inlaid m x)) :
    SimS δ z₀ T u f ν inlaid m P (Typed.ask x') (Typed.ask x) fun a' a _ _ => R a' a :=
  Sim.ask hx' hx fun _ _ _ => h
end Frame

section Links
theorem findSome_unique {ι : Type} {g : ι → Option α} {b : ι} {L : List ι} (hb : b ∈ L) (h : ∀ c, (g c).isSome → c = b) :
    L.findSome? g = g b := by
  induction L with
  | nil => cases hb
  | cons c L ih =>
    rw [List.findSome?_cons]
    cases e : g c with
    | some v => rw [← h c (by rw [e]; rfl), e]
    | none =>
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [e]; exact List.findSome?_eq_none_iff.2 fun d _ => by
          cases e' : g d with
          | none => rfl
          | some v => rw [h d (by rw [e']; rfl), e] at e'; cases e'
      · exact ih hb
theorem uniform_reaches (v : LinkKeys π) (b : Slot π) (ct : π.kem.CT) : (uniformKey True (withU z₀ v) b ct).isSome ↔ Reaches z₀ b ct := by
  rw [uniformKey_withU, Option.isSome_map, List.find?_isSome]
  simp [Reaches]
/-- The hidden key of a link's ciphertext is the key that the service gives for its slot. -/
theorem secret_reaches (hA : Apart z₀) (v : LinkKeys π) {b : Slot π} {ct : π.kem.CT} (h : Reaches z₀ b ct) :
    secret (withU z₀ v) ct = uniformKey True (withU z₀ v) b ct :=
  findSome_unique (List.mem_finRange b) fun c hc => by
    obtain ⟨t, ht⟩ := (uniform_reaches v c ct).1 hc
    obtain ⟨t', ht'⟩ := h
    exact hA.2 t c t' b (ht.trans ht'.symm)
theorem tied_reaches (hA : Apart z₀) {b : Slot π} {ct : π.kem.CT} (h : Reaches z₀ b ct) :
    ∃ K, uniformKey True (withU z₀ u) b ct = some K ∧ uniformKey True (withU z₀ (δ.uni u)) b ct = some (K + δ.U z₀ ct) ∧
      secret (withU z₀ u) ct = some K := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 ((uniform_reaches u b ct).2 h)
  have e := (secret_reaches hA u h).trans hK
  exact ⟨K, hK, by rw [← secret_reaches hA _ h, secret_uni, e]; rfl, e⟩
/-- Two replies with one ciphertext and tied keys. -/
def TiedO (δ : Shift p π) (z₀ : Seeds p.N π) (u : LinkKeys π) (s : Prop) (r' r : Option (π.kem.CT × Key)) : Prop :=
  r' = none ∧ r = none ∨ ∃ ct K' K, r' = some (ct, K') ∧ r = some (ct, K) ∧ Tied δ z₀ u s ct K' K
theorem TiedO.isSome {s : Prop} {r' r : Option (π.kem.CT × Key)} (h : TiedO δ z₀ u s r' r) : r'.isSome = r.isSome := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, -⟩ <;> rfl
theorem sim_link (hA : Apart z₀) (t : Tag π.seats) (b : Slot π) :
    SimS δ z₀ T u f ν inlaid m P (use (.link t b)) (use (.link t b)) fun r' r _ _ => TiedO δ z₀ u True r' r := fun bk l _ => by
  rw [walk_use, walk_use]
  obtain ⟨K, h, h', e⟩ := tied_reaches (δ := δ) (u := u) hA (b := b) (ct := (z₀.link t b).1) ⟨t, rfl⟩
  refine Coupled.pure (.inl ⟨.inr ⟨(z₀.link t b).1, K + δ.U z₀ (z₀.link t b).1, K, ?_, ?_, .inl ⟨trivial, e, rfl⟩⟩, rfl⟩)
  · show some (_, Option.getD (uniformKey True (withU z₀ (δ.uni u)) b (z₀.link t b).1) _) = _
    rw [h']; rfl
  · show some (_, Option.getD (uniformKey True (withU z₀ u) b (z₀.link t b).1) _) = _
    rw [h]; rfl
theorem service_wrap {z : Seeds p.N π} (a : Slot π) (ek : π.kem.EK) (b : Book p.N π) :
    Leaves (fun r => ∀ e ∈ r.1, ∃ k, (k, e) ∈ r.2.wraps) (service (Q := Empty) (R := Nil) p.C True True z (.wrap a ek) b) := by
  unfold service serveWith; dsimp only; split
  · exact fun _ h => nomatch h
  · split
    · rename_i y hy
      exact fun e he => ⟨y.1, Option.some.inj he ▸ List.mem_of_find?_eq_some hy⟩
    · exact leaves_map _ _ (leaves_all _ fun _ e he => ⟨_, by cases he; exact List.mem_cons_self⟩)
theorem sim_wrap (a : Slot π) (ek : π.kem.EK) :
    SimS δ z₀ T u f ν inlaid m P (use (.wrap a ek)) (use (.wrap a ek)) fun r' r _ _ => TiedO δ z₀ u False r' r := fun bk l _ => by
  rw [walk_plain δ z₀ T u _ ν inlaid m (δ.mem m) (PlainC.use (x := .wrap a ek) trivial)]
  refine (Coupled.refl_on _).mono ?_ le_rfl le_rfl
  rintro r _ ⟨rfl, hr⟩
  rw [walk_use] at hr
  have := leaves_support _ _ (leaves_map (P := fun r => ∀ e ∈ r.1, ∃ k, (k, e) ∈ r.2.1.wraps) _ _ (service_wrap a ek bk)) _ hr
  obtain ⟨_ | ⟨ct, K⟩, b, l⟩ := r
  · exact .inl ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  by_cases h : secret (withU z₀ u) ct = some K
  · obtain ⟨k, hk⟩ := this _ rfl
    exact .inr (.inr (.inl ⟨_, hk, h⟩))
  · exact .inl ⟨.inr ⟨ct, K, K, rfl, rfl, .inr ⟨not_false, h, rfl⟩⟩, rfl⟩
theorem TiedO.iff {s s' : Prop} {r' r : Option (π.kem.CT × Key)} (h : TiedO δ z₀ u s r' r) (e : s ↔ s') : TiedO δ z₀ u s' r' r :=
  propext e ▸ h
theorem sim_linkTo (hA : Apart z₀) (σ : Drawn p π) (a : Slot π) (i : Party p) (v : Digest) (c : Committee p) (ek : π.kem.EK) :
    SimS δ z₀ T u f ν inlaid m P (linkTo σ a i v c ek) (linkTo σ a i v c ek) fun r' r _ _ => TiedO δ z₀ u (Finds σ v ek) r' r := by
  have at' (g : Bool) (b : Slot π) (h : Finds σ v ek) :
      SimS δ z₀ T u f ν inlaid m P (linkAt c i g b) (linkAt c i g b) fun r' r _ _ => TiedO δ z₀ u (Finds σ v ek) r' r := by
    unfold linkAt
    cases seatOf π c i with
    | none => exact Sim.pure fun _ _ _ => .inl ⟨rfl, rfl⟩
    | some k => exact (sim_link hA _ b).mono (fun _ _ q => q) fun _ _ _ _ q => q.iff (by simp [h])
  unfold linkTo
  split
  · rename_i b _ h; exact at' _ _ (.inl (by rw [h]; rfl))
  · rename_i b _ h; exact at' _ _ (.inr (by rw [h]; rfl))
  · rename_i h h'
    exact (sim_wrap a ek).mono (fun _ _ q => q) fun _ _ _ _ q => q.iff (by simp [Finds, h, h'])
theorem sim_decaps (hA : Apart z₀) (b : Slot π) (ct : π.kem.CT) :
    SimS δ z₀ T u f ν inlaid m P (use (.decaps b ct)) (use (.decaps b ct)) fun K' K _ _ => Tied δ z₀ u (Reaches z₀ b ct) ct K' K := fun bk l _ => by
  rw [walk_use, walk_use]
  simp only [service, serveWith]
  by_cases h : Reaches z₀ b ct
  · obtain ⟨K, h₁, h₂, e⟩ := tied_reaches (δ := δ) (u := u) hA h
    rw [h₁, h₂]
    exact Coupled.pure (.inl ⟨.inl ⟨h, e, rfl⟩, rfl⟩)
  have n (v : LinkKeys π) : uniformKey True (withU z₀ v) b ct = none := by
    simpa using mt (uniform_reaches v b ct).1 h
  rw [n, n]
  by_cases e : secret (withU z₀ u) ct = some (π.opens (z₀.kem b).2 ct)
  · refine Coupled.pure (.inr (.inr (.inr ?_)))
    obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨t, rfl⟩ := (uniform_reaches u a ct).1 (by rw [ha]; rfl)
    exact ⟨t, a, b, fun q => h ⟨t, q ▸ rfl⟩, e⟩
  · exact Coupled.pure (.inl ⟨.inr ⟨h, e, rfl⟩, rfl⟩)
end Links

section Unmask
theorem key_sub (a b : Key) : a - b = a + b := by rw [sub_eq_add_neg]; congr 1; funext i; exact ZModModule.neg_eq_self (b i)
theorem unmask_proc (x : Proc p π) (b : Batch p π) (i : Party p) (a : Parcel π) (ans : Option (π.kem.CT × Key)) :
    unmask (δ.proc x) b i a ans = unmask x b i a ans := by
  unfold Shift.proc; split <;> rfl
/-- The reads of a mask and of a key's name, from the key of the link. -/
theorem sim_unmask_tail (hR : δ.Still m) {spare : Bool} {K K' : Key} {ct : π.kem.CT} {c : Key} {sid : Digest} {i j : ℕ} {κ : Digest}
    (h₁ : rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.mask spare K' ct sid i j κ) =
      rd T (withU z₀ u) ν inlaid m (.mask spare K ct sid i j κ) + δ.D sid i j)
    (h₂ : δ.D sid i j ≠ 0 → Sees m sid i j ∧ T.keys (sid, i) j = c - rd T (withU z₀ u) ν inlaid m (.mask spare K ct sid i j κ)) :
    SimS δ z₀ T u f ν inlaid m P
      (do let M ← ask (.mask spare K' ct sid i j κ); let r ← ask (.kappa (c - M) sid i j); pure (if r = κ then some (c - M) else none))
      (do let M ← ask (.mask spare K ct sid i j κ); let r ← ask (.kappa (c - M) sid i j); pure (if r = κ then some (c - M) else none))
      fun k' k _ _ => k' = k.map (· + δ.D sid i j) ∧ (δ.D sid i j ≠ 0 → ∀ k₀ ∈ k, Sees m sid i j ∧ T.keys (sid, i) j = k₀) := by
  refine relB (askR (x' := .mask spare K' ct sid i j κ) (x := .mask spare K ct sid i j κ)
    (R := fun M' M => M' = M + δ.D sid i j ∧ M = rd T (withU z₀ u) ν inlaid m (.mask spare K ct sid i j κ)) trivial trivial ⟨h₁, rfl⟩)
    fun M' M q => ?_
  obtain ⟨rfl, hM⟩ := q
  rw [← hM] at h₂
  have hk : c - (M + δ.D sid i j) = (c - M) + δ.D sid i j := by rw [key_sub, key_sub, add_assoc]
  refine relB (askR (x' := .kappa (c - (M + δ.D sid i j)) sid i j) (x := .kappa (c - M) sid i j) (R := Eq) trivial trivial
    (rd_move_kappa hR hk h₂)) fun r' r q => Sim.pure fun _ _ _ => ⟨?_, fun hD k₀ hk₀ => ?_⟩
  · rw [hk, q]; split <;> rfl
  · split at hk₀
    · obtain rfl := Option.some.inj hk₀
      exact h₂ hD
    · cases hk₀
/-- A member unmasks a parcel alike on both tables, with the key moved by the shift of its dealer. -/
theorem sim_unmask (hA : Apart z₀) (hR : δ.Still m) (x : Proc p π) (hf : ∀ ct l, f ct l ↔ Reaches z₀ x.slot ct) (b : Batch p π) (i : Party p)
    (a : Parcel π) (ans : Option (π.kem.CT × Key))
    (hex : δ.D b.sid (x.num i) (x.num x.party) ≠ 0 → (x.party, i) ∉ b.objections ∧ i ∉ x.objected ∧ Reaches z₀ x.slot a.ct ∧
      Sees m b.sid (x.num i) (x.num x.party) ∧ ∀ K ∈ secret (withU z₀ u) a.ct, a.c = T.keys (b.sid, x.num i) (x.num x.party) +
        rd T (withU z₀ u) ν inlaid m (.mask false K a.ct b.sid (x.num i) (x.num x.party) a.kappa)) :
    SimS δ z₀ T u f ν inlaid m P (unmask (δ.proc x) b i a ans) (unmask x b i a ans)
      fun k' k _ _ => k' = k.map (· + δ.D b.sid (x.num i) (x.num x.party)) ∧ (δ.D b.sid (x.num i) (x.num x.party) ≠ 0 →
        ∀ k₀ ∈ k, Sees m b.sid (x.num i) (x.num x.party) ∧ T.keys (b.sid, x.num i) (x.num x.party) = k₀) := by
  rw [unmask_proc]
  unfold unmask
  have hct : δ.D b.sid (x.num i) (x.num x.party) ≠ 0 → (if i ∈ x.objected then ans.getD (a.ct, a.c) else (a.ct, a.c)) = (a.ct, a.c) :=
    fun hD => if_neg (hex hD).2.1
  generalize (if i ∈ x.objected then ans.getD (a.ct, a.c) else (a.ct, a.c)) = e at hct
  obtain ⟨ct, c⟩ := e
  have hs : δ.D b.sid (x.num i) (x.num x.party) ≠ 0 →
      decide ((x.party, i) ∈ b.objections ∨ i ∈ x.objected ∧ ans.isSome = true) = false := fun hD =>
    decide_eq_false fun h => h.elim (hex hD).1 fun h => (hex hD).2.1 h.1
  dsimp only
  generalize decide ((x.party, i) ∈ b.objections ∨ i ∈ x.objected ∧ ans.isSome = true) = v at hs
  cases v
  · simp only [Bool.false_eq_true, if_false]
    refine relB (sim_decaps hA x.slot ct) fun K' K q => sim_unmask_tail hR (rd_move_mask q (hf ..) fun hD => ?_) fun hD => ?_
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hct hD); exact (hex hD).2.2.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hct hD)
      obtain ⟨-, -, h₁, h₂, h₃⟩ := hex hD
      refine ⟨h₂, ?_⟩
      rw [h₃ K (q.resolve_right fun n => n.1 h₁).2.1, key_sub, key_add_add]
  · have hD : δ.D b.sid (x.num i) (x.num x.party) = 0 := not_not.1 fun h => nomatch hs h
    simp only [if_true, pure_bind]
    exact sim_unmask_tail hR (by rw [rd_move_spare, hD, add_zero]) fun h => (h hD).elim
end Unmask
end Gyre.Records.Typed.Lifted
