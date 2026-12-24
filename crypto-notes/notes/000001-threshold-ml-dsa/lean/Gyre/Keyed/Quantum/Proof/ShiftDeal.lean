import Gyre.Keyed.Quantum.Proof.ShiftClaims
import Gyre.Keyed.Quantum.Proof.Facts
/-! # A dealing in the two runs

The checks of a dealing run alike: their links differ only in uniform keys, which they read through `isSome`. The dealer
then reads its keys, which the shifted tables hold moved, and every read of its streams, its hashed keys and its masks lands
on the moved point. A mask of an honest member is never spare unless the list clashes, since no honest party objects to an
honest dealer, so each masked key is the same in both runs. A dealing whose key for a corrupt member is moved shows that key,
and after it the shift is live on neither side. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column
namespace Deal

theorem fixed_onT (T : Table p π) (c : Tabs p π α) : fixed T c = lawE (onT T c) := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih (T y)
theorem rel_of_pure {Rel : α → β → Prop} {a : α} {b : β} (c : Coupled Rel 1 0 (PMF.pure a) (PMF.pure b)) : Rel a b := by
  by_contra h
  have := c (fun x => if Rel x b then 0 else 1) (fun y => if y = b then 0 else 1) (fun x => by split <;> simp) (fun x y r => by
    by_cases hy : y = b
    · subst hy; simp [r]
    · simp only [hy, if_false]; split <;> simp)
  rw [mean_pure, mean_pure, if_neg h, if_pos rfl] at this
  norm_num at this
/-- One step for each party, with values related index by index. -/
theorem across {T T' : Table p π} {z z' : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
    {P : Book p.N π → Log p π → Prop} {n : ℕ} {f' : Fin n → Code p π β} {f : Fin n → Code p π α} {Q : Fin n → β → α → Prop}
    (h : ∀ i (P' : Book p.N π → Log p π → Prop), Sim T T' z z' ν inlaid m m' P' (f' i) (f i) fun a' a _ _ => Q i a' a) :
    Sim T T' z z' ν inlaid m m' P (each n f') (each n f) fun v' v _ _ => ∀ i, Q i (v' i) (v i) := by
  induction n generalizing P with
  | zero => exact Sim.pure fun _ _ _ i => i.elim0
  | succ n ih =>
    rw [each_succ, each_succ]
    refine Sim.bind (h 0 _) fun a' a _ _ q => Sim.bind (ih fun i => h i.succ) fun v' v _ _ q' => Sim.pure fun _ _ _ i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using q
    · simpa using q' i
theorem plain_elim {γ : Type} (o : Option γ) {x : Code p π α} {f : γ → Code p π α} (hx : PlainC x) (hf : ∀ e, PlainC (f e)) :
    PlainC (o.elim x f) := by
  cases o
  · exact hx
  · exact hf _
theorem plain_vetted (enc : Use × Digest → Bytes) (c : Record p π) (task : Digest) (M : Hellos p π) (hellos : Sigs p π)
    (o : Party p → Sigs p π) : PlainC (vetted enc c task M hellos o) := by
  unfold vetted
  refine (PlainC.each fun i => plain_elim _ (PlainC.pure _) fun _ => PlainC.signed ..).bind fun _ =>
    (PlainC.each fun l => PlainC.each fun i => plain_elim _ (PlainC.pure _) fun _ => (PlainC.signed ..).map _).bind fun _ =>
      PlainC.pure _
section
variable (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) (inlaid : Prop) (m m' : Mem p π)
  {P : Book p.N π → Log p π → Prop}
theorem sim_link {i : Party p} (hi : i ∉ p.C) (l : Party p) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (use (.link i l)) (use (.link i l))
      (fun r' r b _ => r' = r.map (fun e => (e.1, e.2 + δ.U z₀ false l e.1)) ∧ r = linkOf (withU z₀ u) b i l) := fun b l₀ _ => by
  rw [walk_use, walk_use]
  simp only [service, serveWith, if_neg hi]
  by_cases hl : l ∈ p.C
  · simp only [hl, not_true_eq_false, if_false]
    refine Coupled.pure (.inl ⟨⟨?_, by simp [linkOf, hl]⟩, rfl⟩)
    cases (b.links l).map (· i) with
    | none => rfl
    | some e => simp [Shift.U, hl]
  · simp only [hl, not_false_eq_true, if_true]
    refine Coupled.pure (.inl ⟨⟨?_, by simp [linkOf, hl]⟩, rfl⟩)
    simp only [withU] at *
    rw [show uniformKey p.C True ({ z₀ with uniform := δ.uni u } : Seeds p.N π) l (z₀.link i l).1 =
      (uniformKey p.C True ({ z₀ with uniform := u } : Seeds p.N π) l (z₀.link i l).1).map (· + δ.U z₀ false l (z₀.link i l).1) from
      uniformKey_withU δ z₀ u hl _]
    have ho : owner z₀ l (z₀.link i l).1 ≠ none := by
      unfold owner; rw [Ne, List.find?_eq_none]; push Not
      exact ⟨i, List.mem_finRange i, by simp [hi]⟩
    have hu : uniformKey p.C True ({ z₀ with uniform := u } : Seeds p.N π) l (z₀.link i l).1 ≠ none := by
      intro e; apply ho; unfold owner; unfold uniformKey at e
      rw [Option.map_eq_none_iff] at e
      rw [← e]; congr 1; funext j; exact decide_eq_decide.2 Iff.rfl
    obtain ⟨K, hK⟩ := Option.ne_none_iff_exists'.1 hu
    rw [hK]; rfl
end
section
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {m m' : Mem p π} {P : Book p.N π → Log p π → Prop}
theorem sim_checkList (enc : Use × Digest → Bytes) (c : Record p π) {x : Proc p π} (hx : x.party ∉ p.C) (M : Hellos p π)
    (hellos : Sigs p π) (o : Party p → Sigs p π) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P (checkList enc c x M hellos o) (checkList enc c x M hellos o)
      fun r' r _ _ => r' = r := by
  unfold checkList
  refine Sim.bind (Q := fun a' a _ _ => a' = a) (sim_plain δ z₀ T u ν inlaid m m' (plain_vetted ..)) fun v' v _ _ e => ?_
  subst e
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => rfl) fun _ => ?_
  refine Sim.bind (Sim.hash (Shift.table_hash δ z₀ T) _) fun sid' sid _ _ e => ?_
  obtain ⟨rfl, -⟩ := e
  refine Sim.bind (across (Q := fun l r' r => r' = r.map fun e => (e.1, e.2 + δ.U z₀ false l e.1))
    fun l _ => (sim_link δ z₀ T u ν inlaid m m' hx l).mono (fun _ _ h => h) fun _ _ _ _ e => e.1)
    fun v' v _ _ q => Sim.pure fun _ _ _ => ?_
  have hs : ∀ l, (v' l).isSome = (v l).isSome := fun l => by rw [q l]; cases v l <;> rfl
  simp only [hs]
end
section
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {m m' : Mem p π} {P : Book p.N π → Log p π → Prop}

theorem uniformKey_link {z : Seeds p.N π} {j l : Party p} (hj : j ∉ p.C) :
    ∃ K, uniformKey p.C True z l (z.link j l).1 = some K := by
  apply Option.ne_none_iff_exists'.1
  unfold uniformKey
  rw [Ne, Option.map_eq_none_iff, List.find?_eq_none]
  push Not
  exact ⟨j, List.mem_finRange j, by simp [hj]⟩
theorem sim_parcel_one {j : Party p} (hj : j ∉ p.C) (sid : Digest) (l : Party p) (mm : Digest × π.kem.EK) (s : Bool)
    (item : List Fq) (k' k : (Party p → Key) × (Party p → Key)) (hk1 : k'.1 l = k.1 l + δ.D sid j l) (hk2 : k'.2 = k.2)
    (hkT : k = T.keys (sid, j)) (hs : s = true → δ.D sid j l = 0) (hL : δ.D sid j l ≠ 0 → l ∉ p.C) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P
      (do
        let e? ← (if s = true then pure (some (π.wrap mm.2 (k'.2 l))) else use (.link j l))
        match e? with
        | some e => do
          let κ ← ask (.kappa (k'.1 l) sid j l)
          let c ← masked s e sid j l κ (k'.1 l)
          pure (some (⟨e.1, c, κ, item⟩ : Parcel π))
        | _ => pure none)
      (do
        let e? ← (if s = true then pure (some (π.wrap mm.2 (k.2 l))) else use (.link j l))
        match e? with
        | some e => do
          let κ ← ask (.kappa (k.1 l) sid j l)
          let c ← masked s e sid j l κ (k.1 l)
          pure (some (⟨e.1, c, κ, item⟩ : Parcel π))
        | _ => pure none) fun r' r _ _ => r' = r := by
  have kex : δ.D sid j l ≠ 0 → j ∉ p.C ∧ (T.keys (sid, j)).1 l = k.1 l := fun _ => ⟨hj, by rw [hkT]⟩
  have tail : ∀ {P' : Book p.N π → Log p π → Prop} (e' e : π.kem.CT × Key), e'.1 = e.1 → e'.2 = e.2 + δ.U z₀ s l e.1 →
      ((δ.U z₀ s l e.1 ≠ 0 ∨ δ.D sid j l ≠ 0) → s = false ∧ l ∉ p.C ∧ uniformKey p.C True (withU z₀ u) l e.1 = some e.2) →
      Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P'
        (do
          let κ ← ask (.kappa (k'.1 l) sid j l)
          let c ← masked s e' sid j l κ (k'.1 l)
          pure (some (⟨e'.1, c, κ, item⟩ : Parcel π)))
        (do
          let κ ← ask (.kappa (k.1 l) sid j l)
          let c ← masked s e sid j l κ (k.1 l)
          pure (some (⟨e.1, c, κ, item⟩ : Parcel π))) fun r' r _ _ => r' = r := by
    rintro P' ⟨ct', K'⟩ ⟨ct, K⟩ h1 h2 hx
    dsimp only at h1 h2 hx ⊢
    subst h1
    refine Sim.bind (Q := fun a' a _ _ => a' = a) (Sim.ask (by exact trivial) (by exact trivial) fun _ _ _ =>
      rd_move_kappa δ z₀ T u ν inlaid m m' hk1 kex) fun κ' κ _ _ eκ => ?_
    subst eκ
    unfold masked
    refine Sim.bind (Q := fun a' a _ _ => a' = a) (Sim.map (Q := fun a' a _ _ => a' = a + δ.D sid j l)
      (Sim.ask (by exact trivial) (by exact trivial) fun _ _ _ =>
        rd_move_mask δ z₀ T u ν inlaid m m' h2 hx) fun a' a _ _ e => ?_)
      fun c' c _ _ ec => Sim.pure fun _ _ _ => by rw [ec]
    rw [e, hk1, add_add_add_comm, key_add_self, add_zero]
  cases s with
  | true =>
    have hD := hs rfl
    rw [if_pos rfl, if_pos rfl, pure_bind, pure_bind, hk2]
    exact tail _ _ rfl (by simp [Shift.U]) fun h => by simp [Shift.U, hD] at h
  | false =>
    rw [if_neg (by decide), if_neg (by decide)]
    refine Sim.bind (Q := fun r' r b _ => r' = r.map (fun e => (e.1, e.2 + δ.U z₀ false l e.1)) ∧ r = linkOf (withU z₀ u) b j l)
      (sim_link δ z₀ T u ν inlaid m m' hj l) fun r' r b _ q => ?_
    obtain ⟨rfl, hr⟩ := q
    cases r with
    | none => exact Sim.pure fun _ _ _ => rfl
    | some e =>
      refine tail (e.1, e.2 + δ.U z₀ false l e.1) e rfl rfl fun h => ⟨rfl, ?_⟩
      have hl : l ∉ p.C := by
        rcases h with h | h
        · intro hl; apply h; simp [Shift.U, hl]
        · exact hL h
      refine ⟨hl, ?_⟩
      obtain ⟨K, hK⟩ := uniformKey_link (z := withU z₀ u) (l := l) hj
      simp only [linkOf, hl, not_false_eq_true, if_true, Option.some.injEq] at hr
      subst hr
      simp only [hK, Option.getD_some]
theorem sim_parcels {x : Proc p π} (hj : x.party ∉ p.C) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (U : Party p → Rows p Fq) (hobj : ∀ l, (o l x.party).isSome → l ∈ p.C) (hL : ∀ l, δ.dk (sid, x.party) l ≠ 0 → l ∉ p.C) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P
      (parcels x sid M o ((δ.table z₀ T).keys (sid, x.party)) U) (parcels x sid M o (T.keys (sid, x.party)) U) fun r' r _ _ => r' = r := by
  unfold parcels
  refine Sim.bind (across (Q := fun _ r' r => r' = r) fun l _ => ?_) fun w' w _ _ q => ?_
  · cases hml : Option.filter (fun y => decide (l ≠ x.party)) (M l) with
    | none => exact Sim.pure fun _ _ _ => rfl
    | some mm =>
      rw [Option.elim_some, Option.elim_some]
      exact sim_parcel_one hj sid l mm _ _ _ _ (by rw [Shift.table_keys]; rfl) (by rw [Shift.table_keys]) rfl
        (fun h => by by_contra hD; exact hL l hD (hobj l h)) (fun h => hL l h)
  · obtain rfl : w' = w := funext q
    exact Sim.map (Q := fun a' a _ _ => a' = a) (sim_plain δ z₀ T u ν inlaid m m' (PlainC.mapM (fun l => PlainC.hash _) _))
      fun _ _ _ _ e => by rw [e]

/-- The part of a dealing after the checks, with the keys `k`. -/
def dealCode (enc : Use × Digest → Bytes) (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (k : (Party p → Key) × (Party p → Key)) : Code p π (Sent p π × Proc p π) := do
  let s ← each p.N fun l => spread (rows x.job M) <$> ask (.stream (k.1 l) sid x.party l)
  let q : Rows p (Poly p) := fun t => through (listed M) x.party (s · t)
  let (w, d) ← parcels x sid M o k fun l t => (q t).at l - s l t
  let h : Head p := ⟨d, values (listed M) x.party (header (rows x.job M) q (← gamma sid x.party d)).sigma⟩
  let σ ← signOn enc x.party .header (.head sid x.party h)
  pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => (q t).at x.party } : Proc p π))
theorem plain_gamma (sid : Digest) (i : Party p) (d : List Digest) : PlainC (gamma (π := π) sid i d) :=
  (PlainC.hash _).bind fun _ => PlainC.ask trivial
theorem checkList_proc (δ : Shift p) (enc : Use × Digest → Bytes) (c : Record p π) (x : Proc p π) (M : Hellos p π) (hellos : Sigs p π)
    (o : Party p → Sigs p π) : checkList enc c (δ.proc x) M hellos o = checkList enc c x M hellos o := by
  cases h : x.batch with
  | none => rw [Shift.proc_of_none δ h]
  | some b => rw [Shift.proc_of_some δ h]; rfl
theorem sim_dealCode (enc : Use × Digest → Bytes) {x : Proc p π} (hj : x.party ∉ p.C) (hkeys : x.keys = fun _ => none)
    (hin : ¬ inlaid) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (hobj : ∀ l, (o l x.party).isSome → l ∈ p.C)
    (hL : ∀ l, δ.dk (sid, x.party) l ≠ 0 → l ∉ p.C) :
    Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m m' P
      (dealCode enc x sid M o ((δ.table z₀ T).keys (sid, x.party))) (dealCode enc x sid M o (T.keys (sid, x.party)))
      fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2 := by
  unfold dealCode
  refine Sim.bind (across (Q := fun _ a' a => a' = a) fun l _ => ?_) fun s' s _ _ hs => ?_
  · exact Sim.map (Q := fun a' a _ _ => a' = a) (Sim.ask (by exact trivial) (by exact trivial) fun _ _ _ =>
      rd_move_stream δ z₀ T u ν inlaid m m' hin (by rw [Shift.table_keys]; rfl) fun _ => ⟨hj, rfl⟩)
      fun _ _ _ _ e => by rw [e]
  · obtain rfl : s' = s := funext hs
    refine Sim.bind (Q := fun a' a _ _ => a' = a) (sim_parcels hj sid M o _ hobj hL) fun wd' wd _ _ e => ?_
    subst e
    obtain ⟨w, d⟩ := wd'
    refine Sim.bind (Q := fun a' a _ _ => a' = a) (sim_plain δ z₀ T u ν inlaid m m' (plain_gamma _ _ _)) fun γ' γ _ _ e => ?_
    subst e
    refine Sim.bind (Q := fun a' a _ _ => a' = a) (sim_plain δ z₀ T u ν inlaid m m' (PlainC.signOn ..)) fun σ' σ _ _ e => ?_
    subst e
    refine Sim.pure fun _ _ _ => ⟨rfl, ?_⟩
    rw [Shift.proc_of_some δ rfl]
    simp only [Shift.table_keys, hkeys, Option.map_none]
    rfl
end
section Law
variable {T : Table p π} {z : Seeds p.N π} {g : Stage} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes} {c : Record p π}
  {n : ℕ} {x : Proc p π} {M : Hellos p π} {a : Sigs p π} {o : Party p → Sigs p π} {m : Mem p π} {l₀ l₁ : Log p π} {b₁ : Book p.N π}
theorem onT_seq (c : Tabs p π α) (f : α → Tabs p π β) : onT T (c >>= f) = onT T c >>= fun a => onT T (f a) := via_bind ..
/-- The memory in which the dealer makes its parcels. -/
def streamsAt (ω : Late.Draws (kinds p π)) (n : ℕ) (x : Proc p π) (M : Hellos p π) (sid : Digest) (m : Mem p π)
    (U : Party p → Rows p Fq) : Mem p π :=
  { m with
    streams := Function.update m.streams (sid, x.party) (rows x.job M, fun l t =>
      (trim (rows x.job M) (ω.1.of n) t).at l - gaps (rows x.job M) (listed M) x.party U l t) }
theorem law_none (e : walk T z (nth ω.2) (g = 3) m (checkList enc c x M a o) m.book l₀ = pure (none, b₁, l₁)) :
    fixed T (dealAt g z ω enc c n x M a o m l₀) = PMF.pure ({}, m, l₀) := by
  rw [fixed_onT]
  unfold dealAt
  rw [onT_seq, onT_inside, e]
  rfl
theorem law_some {sid : Digest} (e : walk T z (nth ω.2) (g = 3) m (checkList enc c x M a o) m.book l₀ = pure (some sid, b₁, l₁)) :
    fixed T (dealAt g z ω enc c n x M a o m l₀) = (unif (Party p → Rows p Fq)).bind fun U =>
      (lawE (walk T z (nth ω.2) (g = 3) (streamsAt ω n x M sid m U) (dealCode enc x sid M o (T.keys (sid, x.party))) m.book l₁)).map
        fun y => (y.1.1, { streamsAt ω n x M sid m U with
          book := y.2.1, state := { m.state with procs := m.state.procs.set n y.1.2 } }, y.2.2) := by
  rw [fixed_onT]
  unfold dealAt
  rw [onT_seq, onT_inside, e]
  refine congrArg (PMF.bind _) (funext fun U => ?_)
  show lawE (onT T (inside z _ _ (streamsAt ω n x M sid m U) (logged (dealCode enc x sid M o (T.keys (sid, x.party))) l₁) >>= _)) = _
  rw [onT_seq, onT_inside]
  simp only [lawE, fixed_bind, fixed_map, PMF.bind_map]
  rfl
theorem leaves_serve_fst {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    {c : Prog Q R α} (hc : Leaves P c) (s : σ) : Leaves (fun r => P r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret a => exact hc
  | draw q k ih => exact fun b => ih b (hc b) s
  | ask x k ih => exact Common.Threshold.Witness.leaves_bind _ _ (leaves_all _ fun r => ih r.1 (hc r.1) r.2)
/-- A dealing leaves a process of the dealer in the batch. -/
theorem dealt_at {ν inlaid} {sid : Digest} {k b l r} (hr : r ∈ (lawE (walk T z ν inlaid m (dealCode enc x sid M o k) b l)).support) :
    r.1.2.party = x.party ∧ r.1.2.batch.map (·.sid) = some sid := by
  have h : Leaves (fun y : Sent p π × Proc p π => y.2.party = x.party ∧ y.2.batch.map (·.sid) = some sid) (dealCode enc x sid M o k) := by
    unfold dealCode
    refine Common.Threshold.Witness.leaves_bind _ _ (leaves_all _ fun s =>
      Common.Threshold.Witness.leaves_bind _ _ (leaves_all _ fun wd => ?_))
    obtain ⟨w, d⟩ := wd
    exact Common.Threshold.Witness.leaves_bind _ _ (leaves_all _ fun γ =>
      Common.Threshold.Witness.leaves_bind _ _ (leaves_all _ fun σ => ⟨rfl, rfl⟩))
  exact leaves_support _ _ (leaves_serve_fst _ h _) r hr
end Law
/-- A process of the dealer in a batch shows its keys for corrupt members. -/
theorem not_live (δ : Shift p) {mm : Mem p π} {L : List (Proc p π)} {n : ℕ} {y : Proc p π} {sid : Digest} {j l : Party p}
    (hn : n < L.length) (e : mm.state.procs = L.set n y) (hy : y.party = j ∧ y.batch.map (·.sid) = some sid) (hl : l ∈ p.C)
    (hd : δ.dk (sid, j) l ≠ 0) : ¬ δ.Live mm := fun h =>
  ((h.1 (sid, j) l (.inl hd)).2.2 hl).2 y (e ▸ List.mem_of_getElem? (i := n) (by simp [hn])) hy.1 hy.2
theorem listV_shift (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (enc : Use × Digest → Bytes)
    (b : Book p.N π) (c : Record p π) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) :
    listV (δ.table z₀ T) (withU z₀ (δ.uni u)) enc b c x M a o ↔ listV T (withU z₀ u) enc b c x M a o := by
  have hl (l : Party p) : (linkOf (withU z₀ (δ.uni u)) b x.party l).isSome = (linkOf (withU z₀ u) b x.party l).isSome := by
    unfold linkOf; split <;> rfl
  unfold listV
  simp only [hl]
  exact Iff.rfl
end Deal
open Deal in
theorem dealSim : DealSim := by
  intro p π δ z₀ T u ω enc m l₀ c n x M a o he S hL hr hx
  have F := S.procs n x hx
  have hj := F.honest.1
  have hn : n < m.state.procs.length := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨l₁, e₁, af⟩ := gives_checkList (T := T) (z := withU z₀ u) (ν := nth ω.2) (inlaid := (1 : Stage) = 3) (m := m) (b := m.book)
    enc c hj M a o l₀
  obtain ⟨l₁', e₁', -⟩ := gives_checkList (T := δ.table z₀ T) (z := withU z₀ (δ.uni u)) (ν := nth ω.2) (inlaid := (1 : Stage) = 3)
    (m := δ.mem m) (b := m.book) enc c hj M a o l₀
  replace af : After T l₀ l₁ _ := af
  have rel := sim_checkList (δ := δ) (z₀ := z₀) (T := T) (u := u) (ν := nth ω.2) (inlaid := (1 : Stage) = 3) (m := m) (m' := δ.mem m)
    (P := fun _ _ => True) enc c hj M a o m.book l₀ trivial
  rw [e₁, e₁'] at rel
  have logs : l₁' = l₁ ∨ (Clash l₁' ∧ Clash l₁) := (rel_of_pure rel).imp (fun h => congrArg Prod.snd h.2) id
  by_cases ok : listV T (withU z₀ u) enc m.book c x M a o
  swap
  · rw [if_neg ok] at e₁
    rw [if_neg fun h => ok ((listV_shift ..).1 h), ← checkList_proc δ] at e₁'
    rw [law_none e₁, law_none e₁']
    exact Coupled.pure (.inl ⟨rfl, rfl, rfl⟩)
  have hb : x.batch = none := ok.1.1
  rw [if_pos ok] at e₁ af
  rw [if_pos ((listV_shift ..).2 ok), Shift.table_hash] at e₁'
  rw [Shift.proc_of_none δ hb, law_some e₁, law_some e₁']
  generalize T.hash (.list x.task M {y | (o y.1 y.2).isSome}) = sid
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl _) fun U' U hU => Coupled.map ?_).mono (fun _ _ h => h) (by simp) (by simp)
  subst hU
  by_cases dead : Clash l₁' ∧ Clash l₁
  · exact Coupled.of_supports fun _ h' _ h => .inr (.inl
      ⟨clash_of_suffix (walk_grows' _ _ _ _ _ h') dead.1, clash_of_suffix (walk_grows' _ _ _ _ _ h) dead.2⟩)
  obtain rfl : l₁' = l₁ := logs.resolve_right dead
  have hc : ¬ Clash l₁' := fun h => dead ⟨h, h⟩
  by_cases shown : ∃ l ∈ p.C, δ.dk (sid, x.party) l ≠ 0
  · obtain ⟨l, hl, hd⟩ := shown
    exact Coupled.of_supports fun _ h' _ h => .inr (.inr
      ⟨not_live δ (L := m.state.procs.map δ.proc) (by simpa using hn) rfl (dealt_at h') hl hd, not_live δ hn rfl (dealt_at h) hl hd⟩)
  have hobj (l : Party p) (hs : (o l x.party).isSome) : l ∈ p.C := by
    by_contra hl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have := ok.1.2.2.2 l x.party
    rw [ht] at this
    exact hj (S.objection he af hc hr (List.ne_nil_of_mem (List.mem_of_getElem? hx)) hl (.inr (.inr ⟨l, x.party, hs, rfl⟩)) this.1)
  refine (sim_dealCode (P := fun _ _ => True) enc hj (F.idle hb).2.2.2.2.1 (by decide) sid M o hobj
    (fun l hd hl => shown ⟨l, hl, hd⟩) m.book l₁' trivial).mono (fun r' r h => ?_) le_rfl le_rfl
  rcases h with ⟨⟨h₁, h₂⟩, h₃⟩ | h
  · refine .inl ⟨h₁, ?_, (congrArg Prod.snd h₃ :)⟩
    dsimp only
    rw [h₂, h₃]
    simp only [Shift.mem, streamsAt, List.map_set]
  · exact .inr (.inl h)
end Gyre.Keyed.Typed.Lifted
