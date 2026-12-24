import Gyre.Keyed.Quantum.Proof.ShiftClaims
/-! # A test in the two runs

A member's test reads the keys of its dealers from their parcels. On the shifted tables each moved key comes out moved,
because the parcel of an honest dealer is the one that the dealer made, unless the list clashes: its header carries the
dealer's signature, and the header names the parcel's digest. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β α' β' : Type}
attribute [local irreducible] column

section Frame
variable (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) (inlaid : Prop)
  (m m' : Mem p π)
/-- Code that touches no hidden value is the same program on both tables. -/
theorem serve_plain {c : Code p π α} (hc : PlainC c) (s : Book p.N π × Log p π) :
    c.serve (hostC (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m') s = c.serve (hostC T (withU z₀ u) ν inlaid m) s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hc b) s)
  | ask y k ih =>
    rcases y with x | x
    · show (hostC _ _ _ _ _ (.inl x) s).bind _ = (hostC _ _ _ _ _ (.inl x) s).bind _
      simp only [hostC, service_withU z₀ u hc.1]
      exact congrArg _ (funext fun r => ih r.1 (hc.2 r.1) r.2)
    · show (hostC _ _ _ _ _ (.inr x) s).bind _ = (hostC _ _ _ _ _ (.inr x) s).bind _
      cases x with
      | hash y => exact ih _ (hc.2 _) _
      | coin d => exact ih _ (hc.2 _) _
      | nonce n i t e => exact ih _ (hc.2 _) _
      | _ => exact hc.1.elim
theorem walk_plain {c : Code p π α} (hc : PlainC c) (b : Book p.N π) (l : Log p π) :
    walk (δ.table z₀ T) (withU z₀ (δ.uni u)) ν inlaid m' c b l = walk T (withU z₀ u) ν inlaid m c b l :=
  serve_plain δ z₀ T u ν inlaid m m' hc (b, l)
theorem Coupled.refl_on (q : PMF α) : Coupled (fun a b => a = b ∧ b ∈ q.support) 1 0 q q :=
  Coupled.of_joint (q.map fun a => (a, a)) (by rw [PMF.map_comp]; exact PMF.map_id q) (by rw [PMF.map_comp]; exact PMF.map_id q)
    fun c hc => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
      exact ⟨rfl, ha⟩
variable {δ z₀ T u ν inlaid m m'}
/-- A prefix that touches no hidden value, with what it leaves, then related code. -/
theorem Sim.bind_plain {P : Book p.N π → Log p π → Prop} {c : Code p π α} (hc : PlainC c) {f' : α → Code p π β'} {f : α → Code p π α'}
    {R : α → Book p.N π → Log p π → Prop} {Q : β' → α' → Book p.N π → Log p π → Prop}
    (hw : ∀ b l, P b l → W T (withU z₀ u) ν inlaid m c b l R)
    (k : ∀ a b l, R a b l → Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' (fun b' l' => b' = b ∧ l' = l) (f' a) (f a) Q) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (c >>= f') (c >>= f) Q := fun b l hb => by
  simp only [lawE, walk_bind, fixed_bind, walk_plain δ z₀ T u ν inlaid m m' hc]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl_on _) fun r' r hr => ?_).mono (fun _ _ h => h) (by simp) (by simp)
  obtain ⟨rfl, hs⟩ := hr
  exact k r'.1 r'.2.1 r'.2.2 (leaves_support _ _ (hw b l hb) r' hs) _ _ ⟨rfl, rfl⟩
/-- Steps that keep an invariant of the book and the list, one for each party. -/
theorem Sim.each {P : Book p.N π → Log p π → Prop} {n : ℕ} {f' : Fin n → Code p π β} {f : Fin n → Code p π α}
    {Q : Fin n → β → α → Prop}
    (h : ∀ i, Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (f' i) (f i) fun a' a b l => Q i a' a ∧ P b l) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (each n f') (each n f)
      fun v' v b l => (∀ i, Q i (v' i) (v i)) ∧ P b l := by
  induction n with
  | zero => exact Sim.pure fun b l hb => ⟨fun i => i.elim0, hb⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (h 0).bind fun a' a b l q => ?_
    refine (Sim.mono (ih fun i => h i.succ) (fun b' l' (e : b' = b ∧ l' = l) => e.1 ▸ e.2 ▸ q.2) fun _ _ _ _ q => q).bind fun v' v b₁ l₁ q' => ?_
    exact Sim.pure fun b₂ l₂ e => ⟨fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using q.1
      · simpa using q'.1 i, e.1 ▸ e.2 ▸ q'.2⟩
end Frame
section Exact
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes}
theorem eq_of_noClash {l : Log p π} (hc : ¬ Clash l) {a c : Node p π × Digest} (ha : a ∈ l) (hb : c ∈ l) (e : a.2 = c.2) :
    a.1 = c.1 := by
  by_contra n; exact hc ⟨a, ha, .inr ⟨c, hb, n, e⟩⟩
theorem roll_get (M : Members p) {j : Party p} (hj : (M j).isSome) {f : Party p → Digest} :
    ((roll M).map f)[(roll M).idxOf j]? = some (f j) := by
  have hm : j ∈ roll M := List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hj⟩
  rw [List.getElem?_map, List.getElem?_idxOf hm]; rfl
theorem rd_mask_spare {m : Mem p π} {b b' : Bool} (h : b = b') {K : Key} {ct : π.kem.CT} {sid : Digest} {i l : Party p} {κ : Digest} :
    rd T z ν inlaid m (.mask b K ct sid i l κ) = rd T z ν inlaid m (.mask b' K ct sid i l κ) := by subst h; rfl
/-- The parcel that an honest dealer's signed header names for a member is the dealer's own parcel, unless the list clashes. -/
theorem parcel_exact (henc : Function.Injective enc) {m : Mem p π} {l₀ l₂ : Log p π}
    (hS : Sound T z ν inlaid enc m l₀) (hl : l₀ <:+ l₂) (hc : ¬ Clash l₂) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) {i : Party p} (hi : i ∉ p.C) (hij : i ≠ x.party)
    {k : Head p} {a : Parcel π} {σ : π.sig.Sig}
    (hv : verdict z m.book i (enc (.header, T.hash (.head b.sid i k))) σ) (hh : (.head b.sid i k, T.hash (.head b.sid i k)) ∈ l₂)
    (hd : k.digests[(roll (listed b.M)).idxOf x.party]? = some (T.hash (.parcel (some a))))
    (hp : (.parcel (some a), T.hash (.parcel (some a))) ∈ l₂) :
    ∃ K, uniformKey p.C True z x.party a.ct = some K ∧
      a.c = (T.keys (b.sid, i)).1 x.party + rd T z ν inlaid m (.mask false K a.ct b.sid i x.party a.kappa) ∧
      a.kappa = rd T z ν inlaid m (.kappa ((T.keys (b.sid, i)).1 x.party) b.sid i x.party) := by
  rw [verdict, if_neg hi] at hv
  obtain ⟨-, u', d', e, hsg⟩ := hS.signed _ (hv.2 trivial)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (henc e)
  obtain ⟨y, hy, hyi, ⟨sid', M', O'⟩, hb', hw, hhw, hlog⟩ := hsg
  have e1 := eq_of_noClash hc hh (hl.subset hlog) rfl
  simp only [Node.head.injEq] at e1
  obtain ⟨hsid, -, rfl⟩ := e1
  subst hsid
  set b' : Batch p π := ⟨b.sid, M', O'⟩ with hb'def
  obtain ⟨ny, hny⟩ := List.mem_iff_getElem?.1 hy
  have fy := hS.procs ny y hny
  have fx := hS.procs n x hx
  obtain ⟨-, d2, -, d4⟩ := fy.dealt b' hb'
  obtain ⟨lx, mx, -, -, -, ox, -⟩ := fx.listed b hb
  obtain ⟨ly, -, -, -, -, oy, -⟩ := fy.listed b' hb'
  have e2 := eq_of_noClash hc (hl.subset lx) (hl.subset ly) rfl
  simp only [Node.list.injEq] at e2
  obtain ⟨-, hM, hO⟩ := e2
  rw [hhw] at d2
  obtain rfl := Option.some.inj d2
  simp only at hyi hlog
  subst hyi
  have hxC : x.party ∉ p.C := fx.honest.1
  have hMx : b'.M x.party = some (x.nonce, x.spare.1) := hM ▸ mx
  have hL : (listed b'.M x.party).isSome := by simp [listed, hMx]
  rw [hM] at hd
  have hd' := hd.symm.trans (roll_get (listed b'.M) hL (f := fun l => T.hash (.parcel (parcelAt T z ν inlaid m (rows y.job b'.M) b' y.party l))))
  have e3 := eq_of_noClash hc hp (hl.subset (d4 x.party (by simp [hMx]))) (Option.some.inj hd')
  simp only [Node.parcel.injEq] at e3
  have hno : (x.party, y.party) ∉ b'.objections := fun h => (oy _ h).2.2.2.elim hxC hi
  have hfind : (uniformKey p.C True z x.party (z.link y.party x.party).1).isSome := by
    unfold uniformKey
    rw [Option.isSome_map]
    exact List.find?_isSome.2 ⟨y.party, List.mem_finRange _, by simp [hi]⟩
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hfind
  have h1 : decide (x.party ≠ y.party) = true := decide_eq_true (Ne.symm hij)
  have h2 : decide ((x.party, y.party) ∈ b'.objections) = false := decide_eq_false hno
  simp only [parcelAt, hMx, Option.filter, h1, if_true, hno, if_false, linkOf, hxC, not_false_eq_true, hK, Option.getD_some,
    Option.map_some] at e3
  simp only [Option.bind, Option.some.injEq] at e3
  subst e3
  exact ⟨K, hK, by rw [rd_mask_spare h2], rfl⟩
end Exact

section Unmask
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {m m' : Mem p π}
theorem uniformKey_by_owner (v : Party p → Party p → Key) (l : Party p) (ct : π.kem.CT) :
    uniformKey p.C True (withU z₀ v) l ct = (owner z₀ l ct).map (v · l) := by
  simp only [uniformKey, owner, withU]; congr 2; funext i; exact decide_eq_decide.2 Iff.rfl
theorem opensAt_shift {j : Party p} (hj : j ∉ p.C) (ct : π.kem.CT) :
    opensAt (withU z₀ (δ.uni u)) j ct = opensAt (withU z₀ u) j ct + δ.U z₀ false j ct := by
  unfold opensAt
  rw [uniformKey_withU δ z₀ u hj]
  cases h : uniformKey p.C True (withU z₀ u) j ct with
  | some K => rfl
  | none =>
    have ho : owner z₀ j ct = none := by rw [uniformKey_by_owner] at h; exact Option.map_eq_none_iff.1 h
    simp [Shift.U, ho]; rfl
theorem walk_decaps {T : Table p π} {z : Seeds p.N π} {j : Party p} (hj : j ∉ p.C) (ct : π.kem.CT) (b : Book p.N π) (l : Log p π) :
    walk T z ν inlaid m (use (.decaps j ct)) b l = pure (opensAt z j ct, b, l) := by
  rw [walk_use]; simp only [service, serveWith, if_neg hj, opensAt]; cases uniformKey p.C True z j ct <;> rfl
theorem Sim.decaps {P : Book p.N π → Log p π → Prop} {j : Party p} (hj : j ∉ p.C) (ct : π.kem.CT) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (use (.decaps j ct)) (use (.decaps j ct))
      fun K' K b l => K = opensAt (withU z₀ u) j ct ∧ K' = K + δ.U z₀ false j ct ∧ P b l := fun b l hb => by
  rw [walk_decaps hj, walk_decaps hj, opensAt_shift hj]
  exact Coupled.pure (.inl ⟨⟨rfl, rfl, hb⟩, rfl⟩)
theorem key_sub (a b : Key) : a - b = a + b := by rw [sub_eq_add_neg]; congr 1; funext i; exact ZModModule.neg_eq_self (b i)
theorem unmask_proc (x : Proc p π) (b : Batch p π) (i : Party p) (a : Parcel π) (ans : Option (π.kem.CT × Key)) :
    unmask (δ.proc x) b i a ans = unmask x b i a ans := by
  unfold Shift.proc; split <;> rfl
end Unmask

section Unmask2
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {m m' : Mem p π}
/-- The reads of a mask and of a key's name, from the key of the link. -/
theorem sim_unmask_tail {P : Book p.N π → Log p π → Prop} (hin : ¬ inlaid) {spare : Bool} {K K' : Key} {ct : π.kem.CT} {c : Key}
    {sid : Digest} {i j : Party p} {κ : Digest} (hK : K' = K + δ.U z₀ spare j ct)
    (hx1 : (δ.U z₀ spare j ct ≠ 0 ∨ δ.D sid i j ≠ 0) → spare = false ∧ j ∉ p.C ∧ uniformKey p.C True (withU z₀ u) j ct = some K)
    (hx2 : δ.D sid i j ≠ 0 → i ∉ p.C ∧ (T.keys (sid, i)).1 j = c - rd T (withU z₀ u) ν inlaid m (.mask spare K ct sid i j κ)) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P
      (do let M ← ask (.mask spare K' ct sid i j κ); let r ← ask (.kappa (c - M) sid i j); pure (if r = κ then some (c - M) else none))
      (do let M ← ask (.mask spare K ct sid i j κ); let r ← ask (.kappa (c - M) sid i j); pure (if r = κ then some (c - M) else none))
      fun k' k bk l => (k' = k.map (· + δ.D sid i j) ∧ (δ.D sid i j ≠ 0 → ∀ k₀ ∈ k, (T.keys (sid, i)).1 j = k₀)) ∧ P bk l := by
  refine (Sim.ask (x' := .mask spare K' ct sid i j κ) (x := .mask spare K ct sid i j κ)
    (Q₁ := fun M' M bk l => M' = M + δ.D sid i j ∧ M = rd T (withU z₀ u) ν inlaid m (.mask spare K ct sid i j κ) ∧ P bk l)
    trivial trivial fun bk l hb => ⟨rd_move_mask δ z₀ T u ν inlaid m m' hK hx1, rfl, hb⟩).bind fun M' M bk l q => ?_
  obtain ⟨rfl, hM, hb⟩ := q
  have hk : c - (M + δ.D sid i j) = (c - M) + δ.D sid i j := by rw [key_sub, key_sub, add_assoc]
  refine (Sim.ask (x' := .kappa (c - (M + δ.D sid i j)) sid i j) (x := .kappa (c - M) sid i j)
    (Q₁ := fun r' r bk' l' => r' = r ∧ bk' = bk ∧ l' = l) trivial trivial fun bk' l' e =>
    ⟨rd_move_kappa δ z₀ T u ν inlaid m m' hk fun hD => ?_, e⟩).bind fun r' r bk' l' q => ?_
  · obtain ⟨hi, hk0⟩ := hx2 hD; exact ⟨hi, hk0.trans (by rw [hM])⟩
  · obtain ⟨rfl, rfl, rfl⟩ := q
    refine Sim.pure fun b₁ l₁ e => ⟨⟨?_, fun hD k₀ hk₀ => ?_⟩, e.1 ▸ e.2 ▸ hb⟩
    · rw [hk]; split <;> rfl
    · split at hk₀
      · obtain rfl := Option.some.inj hk₀
        exact (hx2 hD).2.trans (by rw [hM])
      · cases hk₀
end Unmask2

section Unmask3
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {m m' : Mem p π}
theorem U_true (j : Party p) (ct : π.kem.CT) : δ.U z₀ true j ct = 0 := by simp [Shift.U]
/-- A member unmasks a parcel alike on both tables, with the key moved by the shift of its dealer. -/
theorem sim_unmask {P : Book p.N π → Log p π → Prop} (hin : ¬ inlaid) (x : Proc p π) (b : Batch p π) (i : Party p) (a : Parcel π)
    (ans : Option (π.kem.CT × Key)) (hj : x.party ∉ p.C)
    (hex : δ.D b.sid i x.party ≠ 0 → (x.party, i) ∉ b.objections ∧ i ∉ x.objected ∧ i ∉ p.C ∧
      ∃ K, uniformKey p.C True (withU z₀ u) x.party a.ct = some K ∧
        a.c = (T.keys (b.sid, i)).1 x.party + rd T (withU z₀ u) ν inlaid m (.mask false K a.ct b.sid i x.party a.kappa)) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (unmask (δ.proc x) b i a ans) (unmask x b i a ans)
      fun k' k bk l => (k' = k.map (· + δ.D b.sid i x.party) ∧
        (δ.D b.sid i x.party ≠ 0 → ∀ k₀ ∈ k, (T.keys (b.sid, i)).1 x.party = k₀)) ∧ P bk l := by
  rw [unmask_proc]
  unfold unmask
  have hct : δ.D b.sid i x.party ≠ 0 → (if i ∈ x.objected then ans.getD (a.ct, a.c) else (a.ct, a.c)) = (a.ct, a.c) :=
    fun hD => if_neg (hex hD).2.1
  generalize he : (if i ∈ x.objected then ans.getD (a.ct, a.c) else (a.ct, a.c)) = e at hct
  obtain ⟨ct, c⟩ := e
  dsimp only
  split
  · rename_i hs
    have hD : δ.D b.sid i x.party = 0 := by
      by_contra hD
      have := (hex hD).1; have := (hex hD).2.1
      simp_all
    refine (Sim.pure (a' := π.opens x.spare.2 ct) (a := π.opens x.spare.2 ct) (Q := fun K' K bk l => K' = K ∧ P bk l)
      fun _ _ h => ⟨rfl, h⟩).bind fun K' K bk l q => ?_
    obtain ⟨rfl, hb⟩ := q
    refine (sim_unmask_tail hin (hK := by rw [hs, U_true, add_zero]) (fun h => ?_) (fun h => (h hD).elim)).mono
      (fun b₁ l₁ e => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q
    rw [hs, U_true] at h; exact (h.elim (· rfl) (· hD)).elim
  · rename_i hs
    refine (Sim.decaps (P := P) hj ct).bind fun K' K bk l q => ?_
    obtain ⟨hK0, hK, hb⟩ := q
    have hs' : decide ((x.party, i) ∈ b.objections ∨ i ∈ x.objected ∧ ans.isSome = true) = false := by simpa using hs
    refine (sim_unmask_tail hin (hK := by rw [hs', hK]) (fun h => ⟨hs', hj, ?_⟩) (fun hD => ⟨(hex hD).2.2.1, ?_⟩)).mono
      (fun b₁ l₁ e => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q
    · rcases h with h | hD
      · rw [hs'] at h
        unfold Shift.U at h
        rw [if_pos ⟨rfl, hj⟩] at h
        rw [uniformKey_by_owner] at *
        cases ho : owner z₀ x.party ct with
        | none => rw [ho] at h; exact (h rfl).elim
        | some o => rw [hK0]; unfold opensAt; rw [uniformKey_by_owner, ho]; rfl
      · obtain ⟨-, -, -, K₀, hK₀, -⟩ := hex hD
        rw [Prod.mk.inj (hct hD) |>.1]
        rw [hK0]; unfold opensAt; rw [Prod.mk.inj (hct hD) |>.1, hK₀]; rfl
    · obtain ⟨-, -, -, K₀, hK₀, hc⟩ := hex hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hct hD)
      have : K = K₀ := by rw [hK0]; unfold opensAt; rw [hK₀]; rfl
      subst this
      rw [hs', hc, key_sub, add_assoc, key_add_self, add_zero]
end Unmask3

section GivesTest
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}
theorem signed_gives (enc : Use × Digest → Bytes) (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) :
    Gives T z ν inlaid m bk (signed enc sid h s)
      (∀ i, (h i).elim True fun k => (s i).elim False fun σ => verdict z bk i (enc (.header, T.hash (.head sid i k))) σ)
      (⋃ i, (h i).elim ∅ fun k => {.head sid i k}) := by
  unfold signed
  refine Gives.map (fun v : Party p → Prop => ∀ i, v i) (Gives.each fun i => ?_)
  cases h i with
  | none => exact (Gives.pure True).mono rfl (by simp)
  | some k =>
    unfold signedBy
    refine ((Gives.hash (.head sid i k)).bind (B := ∅) ?_).mono rfl (by simp)
    unfold checked
    cases s i with
    | none => exact Gives.pure _
    | some σ =>
      exact Gives.verify (T := T) (z := z) (ν := ν) (inlaid := inlaid) (m := m) (b := bk) i (enc (.header, T.hash (.head sid i k))) σ
end GivesTest

section GivesTest2
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π}
theorem opened_gives (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) :
    Gives T z ν inlaid m bk (opened j r b D h w)
      ((j ∈ D ∧ p.T ≤ #D ∧ w j = none ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (listed b.M i).isSome ∧
        (i = j ∨ ∃ a ∈ w i, a.item.length = (if j ∈ seeded (listed b.M) i then 0 else r + 16) ∧
          k.digests[(roll (listed b.M)).idxOf j]? = some (T.hash (.parcel (w i))))),
       fun i => (h i).elim 0 fun k => rd T z ν inlaid m (.coin (T.hash (.gamma b.sid i k.digests))))
      ((⋃ i, {Node.parcel (w i)}) ∪ ⋃ i, (h i).elim ∅ fun k => {Node.gamma b.sid i k.digests}) := by
  unfold opened
  refine Gives.mono (A := (⋃ i, {Node.parcel (w i)}) ∪ ((⋃ i, (h i).elim ∅ fun k => {Node.gamma b.sid i k.digests}) ∪ ∅)) ?_ rfl ?_
  · refine Gives.bind (Gives.each fun i => Gives.hash (.parcel (w i))) ?_
    refine Gives.bind (Gives.each fun i => ?_) (Gives.pure _)
    cases h i with
    | none => exact Gives.pure _
    | some k =>
      unfold gamma
      exact ((Gives.hash (.gamma b.sid i k.digests)).bind (Gives.ask (.coin _))).mono rfl (by simp)
  · intro y hy; simpa using hy
end GivesTest2
end Gyre.Keyed.Typed.Lifted
