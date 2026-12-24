import Gyre.Records.Quantum.Proof.ShiftParts
/-! # A dealing in the two runs

The checks of a dealing run alike: their encapsulations differ only in the keys of links. The dealer then reads its keys, which the
shifted tables hold moved, and every read of its streams, its hashed keys and its masks lands on the moved point. The key for an
honest member travels under a link unless the list clashes, since no honest party objects to an honest dealer, so each masked key is
the same in both runs. A dealing at an address where a lone key or a key for a corrupt member is moved ends the shift. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column
namespace Deal

theorem fixed_onT (T : Table p π) (c : Tabs p π α) : fixed T c = lawE (onT T c) := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih (T y)
theorem plain_vetted (enc : Use × Digest → Bytes) (c : Record p π) (task : Digest) (M : Hellos p π) (sigs : Sigs p π)
    (o : Party p → Sigs p π) : PlainC (vetted enc c task M sigs o) := by
  unfold vetted
  refine (PlainC.each fun i => .elim _ (PlainC.pure _) fun _ => PlainC.signed ..).bind fun _ =>
    (PlainC.each fun l => PlainC.each fun i => .elim _ (PlainC.pure _) fun _ => (PlainC.signed ..).map _).bind fun _ =>
      PlainC.pure _
theorem plain_gamma (sid : Digest) (i : ℕ) (d : List Digest) : PlainC (gamma (p := p) (π := π) sid i d) :=
  (PlainC.hash _).bind fun _ => PlainC.ask trivial
theorem checkList_proc (δ : Shift p π) (enc : Use × Digest → Bytes) (σ : Drawn p π) (x : Proc p π) (M : Hellos p π) (sigs : Sigs p π)
    (o : Party p → Sigs p π) : checkList enc σ (δ.proc x) M sigs o = checkList enc σ x M sigs o := by
  unfold Shift.proc; split <;> rfl
theorem le_of_moved {δ : Shift p π} {sid : Digest} {i l : ℕ} (h : δ.D sid i l ≠ 0) : l ≤ p.T := by
  by_contra n
  exact h (dif_neg (by omega))

section
variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {m : Mem p π} {P : Book p.N π → Log p π → Prop} {enc : Use × Digest → Bytes}
/-- The checks of a dealing fail in both runs, or pass in both with tied links and with objections of corrupt members alone. -/
theorem sim_checkList [Inhabited π.kem.EK] (hA : Apart z₀) (he : Function.Injective enc) {l₀ : Log p π}
    (S : Sound T (withU z₀ u) ν inlaid enc m l₀) {n : ℕ} {x : Proc p π} (hx : m.state.procs[n]? = some x) (σ : Drawn p π) (M : Hellos p π)
    (a : Sigs p π) (o : Party p → Sigs p π) :
    SimS δ z₀ T u f ν inlaid m (fun bk l => bk = m.book ∧ l₀ <:+ l) (checkList enc σ x M a o) (checkList enc σ x M a o)
      fun r' r _ _ => r' = none ∧ r = none ∨ ∃ sid v' v, r' = some (sid, v') ∧ r = some (sid, v) ∧ x.batch = none ∧
        (∀ i, (M i).isSome → i ∈ x.duty.who.com.members) ∧ (∀ l, (o l x.party).isSome → l ∈ p.C) ∧
        ∀ l, TiedO δ z₀ u (Finds σ x.duty.purpose (x.duty.who.keys l)) (v' l) (v l) := by
  unfold checkList
  refine Sim.bind_plain (plain_vetted ..) (R := fun ok _ l => ok → Clash l ∨ ∀ l, (o l x.party).isSome → l ∈ p.C) (fun bk l hp => ?_)
    fun ok bk l q => Sim.ite (fun _ => Sim.pure fun _ _ _ => .inl ⟨rfl, rfl⟩) fun h => ?_
  · obtain ⟨rfl, hl⟩ := hp
    exact S.vetted_objects he hx hl M a o
  obtain ⟨hb, -, hM, ok⟩ := not_not.1 h
  rcases q ok with c | hobj
  · exact Sim.dead fun _ _ e => e.2 ▸ c
  refine eqB (plainE (PlainC.hash _)) fun sid => relB (across (Q := fun l r' r => TiedO δ z₀ u (Finds σ x.duty.purpose (x.duty.who.keys l)) r' r)
    fun l => Sim.ite (fun _ => sim_linkTo hA _ _ _ _ _ _) fun _ => Sim.pure fun _ _ _ => .inl ⟨rfl, rfl⟩) fun v' v q => Sim.pure fun _ _ _ => ?_
  simp only [fun l => (q l).isSome]
  split
  · exact .inr ⟨sid, v', v, rfl, rfl, hb, hM, hobj, q⟩
  · exact .inl ⟨rfl, rfl⟩
theorem sim_parcel_tail (hR : δ.Still m) {sid : Digest} {j l : ℕ} {s : Bool} {ct : π.kem.CT} {K' K k' k : Key} (item : List Fq)
    (hk : k' = k + δ.D sid j l) (ex : δ.D sid j l ≠ 0 → Sees m sid j l ∧ T.keys (sid, j) l = k)
    (hm : ∀ κ, rd (δ.ghost z₀ T f) (withU z₀ (δ.uni u)) ν inlaid (δ.mem m) (.mask s K' ct sid j l κ) =
      rd T (withU z₀ u) ν inlaid m (.mask s K ct sid j l κ) + δ.D sid j l) :
    SimS δ z₀ T u f ν inlaid m P
      (do let κ ← ask (.kappa k' sid j l)
          let c ← masked s (ct, K') sid j l κ k'
          pure (some (⟨ct, c, κ, item⟩ : Parcel π)))
      (do let κ ← ask (.kappa k sid j l)
          let c ← masked s (ct, K) sid j l κ k
          pure (some (⟨ct, c, κ, item⟩ : Parcel π))) fun r' r bk l => r' = r ∧ Any bk l := by
  refine eqB (askR (x' := .kappa k' sid j l) (x := .kappa k sid j l) (R := fun a' a => a' = a ∧ True) trivial trivial
    ⟨rd_move_kappa hR hk ex, trivial⟩) fun κ => ?_
  unfold masked
  refine eqB (P' := Any) (Sim.map (askR (x' := .mask s K' ct sid j l κ) (x := .mask s K ct sid j l κ) (R := fun a' a => a' = a + δ.D sid j l)
    trivial trivial (hm κ)) fun a' a _ _ e => ⟨?_, trivial⟩) fun c => Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
  rw [e, hk, add_add_add_comm, key_add_self, add_zero]
/-- What a dealing needs of the keys, the links and the shift. -/
structure Ready (δ : Shift p π) (z₀ : Seeds p.N π) (T : Table p π) (u : LinkKeys π) (f : π.kem.CT → ℕ → Prop) (m : Mem p π) (x : Proc p π)
    (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π) (v' v : Party p → Option (π.kem.CT × Key))
    (k' k : (Party p → Key) × (Party p → Key)) (s : Party p → Prop) : Prop where
  still : δ.Still m
  moved : ∀ l, k'.1 l = k.1 l + if (M l).isSome then δ.D sid (x.num x.party) (x.num l) else 0
  coins : k'.2 = k.2
  exact : ∀ l, (M l).isSome → δ.D sid (x.num x.party) (x.num l) ≠ 0 →
    Sees m sid (x.num x.party) (x.num l) ∧ T.keys (sid, x.num x.party) (x.num l) = k.1 l
  linked : ∀ l, (M l).isSome → δ.D sid (x.num x.party) (x.num l) ≠ 0 → ¬ (o l x.party).isSome ∧ s l
  tied : ∀ l, TiedO δ z₀ u (s l) (v' l) (v l)
  told : ∀ l, (M l).isSome → ∀ ct, f ct (x.num l) ↔ s l
variable {x : Proc p π} {sid : Digest} {M : Hellos p π} {o : Party p → Sigs p π} {v' v : Party p → Option (π.kem.CT × Key)}
  {k' k : (Party p → Key) × (Party p → Key)} {s : Party p → Prop}
theorem sim_parcels (R : Ready δ z₀ T u f m x sid M o v' v k' k s) (U : Party p → Rows p Fq) :
    SimS δ z₀ T u f ν inlaid m P (parcels x sid M o v' k' U) (parcels x sid M o v k U) fun r' r bk l => r' = r ∧ Any bk l := by
  unfold parcels
  refine eqB (acrossE fun l => ?_) fun w => plainE ((PlainC.mapM (fun l => PlainC.hash _) _).map _)
  cases hml : Option.filter (fun y => decide (l ≠ x.party)) (M l) with
  | none => exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
  | some mm =>
    have hM : (M l).isSome := by
      cases h : M l with
      | none => rw [h] at hml; cases hml
      | some _ => rfl
    have hk := R.moved l
    rw [if_pos hM] at hk
    rw [Option.elim_some, Option.elim_some, R.coins]
    by_cases ho : (o l x.party).isSome
    · have hD : δ.D sid (x.num x.party) (x.num l) = 0 := not_not.1 fun h => (R.linked l hM h).1 ho
      simp only [ho, if_true]
      exact sim_parcel_tail R.still _ hk (R.exact l hM) fun κ => by rw [rd_move_spare, hD, add_zero]
    · simp only [ho, Bool.false_eq_true, if_false]
      rcases R.tied l with ⟨e', e⟩ | ⟨ct, K', K, e', e, q⟩
      · rw [e', e]; exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
      · rw [e', e]
        exact sim_parcel_tail R.still _ hk (R.exact l hM) fun κ => rd_move_mask q (R.told l hM ct) fun h => (R.linked l hM h).2

/-- The part of a dealing after the checks, with the links `v` and the keys `k`. -/
def dealCode (enc : Use × Digest → Bytes) (x : Proc p π) (sid : Digest) (M : Hellos p π) (o : Party p → Sigs p π)
    (v : Party p → Option (π.kem.CT × Key)) (k : (Party p → Key) × (Party p → Key)) : Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := x.duty.rows M; let c := x.duty.who.com
  let s ← each p.N fun l => if (M l).isSome then spread r <$> ask (.stream (k.1 l) sid (x.num j) (x.num l)) else pure 0
  let q : Rows p (Poly p) := fun t => through c (listed M) j (s · t)
  let (w, d) ← parcels x sid M o v k fun l t => c.at (q t) l - s l t
  let h : Head p := ⟨d, values c (listed M) j (header r q (← gamma sid (x.num j) d)).sigma⟩
  let σ ← signOn enc j .header (.head sid (x.num j) (h.lines c))
  pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
    batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => c.at (q t) j } : Proc p π))
theorem sim_dealCode (R : Ready δ z₀ T u f m x sid M o v' v k' k s) (hkeys : x.keys = fun _ => none) (hin : ¬ inlaid) :
    SimS δ z₀ T u f ν inlaid m P (dealCode enc x sid M o v' k') (dealCode enc x sid M o v k) fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2 := by
  unfold dealCode
  refine eqB (acrossE fun l => Sim.ite (fun hM => ?_) fun _ => Sim.pure fun _ _ _ => ⟨rfl, trivial⟩) fun s => ?_
  · exact eqM (askR (x' := .stream (k'.1 l) sid (x.num x.party) (x.num l)) (x := .stream (k.1 l) sid (x.num x.party) (x.num l))
      (R := fun a' a => a' = a ∧ True) trivial trivial ⟨rd_move_stream hin R.still (by rw [R.moved, if_pos hM]) (R.exact l hM), trivial⟩)
      fun _ _ _ => ⟨rfl, trivial⟩
  refine eqB (sim_parcels R _) fun ⟨w, d⟩ => eqB (plainE (plain_gamma ..)) fun γ => eqB (plainE (PlainC.signOn ..)) fun σ =>
    Sim.pure fun _ _ _ => ⟨rfl, ?_⟩
  rw [Shift.proc_of_some δ rfl]
  simp only [hkeys, Option.map_none, R.coins, show k'.1 = _ from funext R.moved]
  rfl
end

section Law
variable (T : Table p π) (z : Seeds p.N π) (g : Stage) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
  (n : ℕ) (x : Proc p π) (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π) (m : Mem p π)
theorem onT_seq (c : Tabs p π α) (f : α → Tabs p π β) : onT T (c >>= f) = onT T c >>= fun a => onT T (f a) := via_bind ..
/-- The keys of a dealing, from the drawn spare keys and coins. -/
def keysOf (sid : Digest) (e : (Party p → Key) × (Party p → Key)) : (Party p → Key) × (Party p → Key) :=
  (fun l => if (M l).isSome then T.keys (sid, x.num x.party) (x.num l) else e.1 l, e.2)
/-- The memory in which the dealer makes its parcels. -/
def dealMem (sid : Digest) (U : Party p → Rows p Fq) (book : Book p.N π) : Mem p π :=
  { m.deals x sid M (fun l t => x.duty.who.com.at (trim (x.duty.rows M) (dealt ω.1 x.duty.who.com n) t) l -
      gaps (x.duty.rows M) x.duty.who.com (listed M) x.party U l t) with book }
/-- The law of a dealing after its checks. -/
def dealTail : Option (Digest × (Party p → Option (π.kem.CT × Key))) × Book p.N π × Log p π → PMF (Sent p π × Mem p π × Log p π)
  | (none, b, l) => PMF.pure ({}, { m with book := b }, l)
  | (some (sid, v), b, l) => (unif _).bind fun e => (unif (Party p → Rows p Fq)).bind fun U =>
    (lawE (walk T z (nth ω.2) (g = 3) (dealMem ω n x M m sid U b) (dealCode enc x sid M o v (keysOf T x M sid e)) b l)).map fun y =>
      (y.1.1, { dealMem ω n x M m sid U b with book := y.2.1, state := { m.state with procs := m.state.procs.set n y.1.2 } }, y.2.2)
theorem law_deal (l₀ : Log p π) : fixed T (dealAt g z ω enc n x M a o m l₀) =
    (lawE (walk T z (nth ω.2) (g = 3) m (checkList enc m.state.seeds x M a o) m.book l₀)).bind (dealTail T z g ω enc n x M o m) := by
  rw [fixed_onT]
  unfold dealAt
  rw [onT_seq, onT_inside]
  simp only [lawE, fixed_bind, fixed_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext ?_)
  rintro ⟨_ | ⟨sid, v⟩, b, l⟩
  · rfl
  refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun U => ?_))
  show lawE (onT T (inside z _ _ (dealMem ω n x M m sid U b) (logged (dealCode enc x sid M o v (keysOf T x M sid e)) l) >>= _)) = _
  rw [onT_seq, onT_inside]
  simp only [lawE, fixed_bind, fixed_map, PMF.bind_map]
  rfl
end Law
end Deal
open Deal in
theorem dealSim : DealSim := by
  intro p π _ δ z₀ T u ω enc m l₀ n x M a o hF hA S hL hx
  have F := S.procs n x hx
  rw [law_deal, law_deal, checkList_proc]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (sim_checkList (δ := δ) (f := linkedAt z₀ m.state (.deal n M a o)) hA hF.2.2.2 S hx m.state.seeds M a o
    m.book l₀ ⟨rfl, List.suffix_refl _⟩) ?_).mono (fun _ _ h => h) (by simp) (by simp)
  rintro ⟨r', w'⟩ ⟨r, b, l⟩ (⟨q, e⟩ | lost)
  swap
  · refine Coupled.of_supports fun _ _ y hy => .inr (or_assoc.1 (.inl ?_))
    rcases r with _ | ⟨sid, v⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact lost
    · simp only [dealTail, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
      obtain ⟨e, -, U, -, r, hr, rfl⟩ := hy
      exact walk_lost _ _ _ _ _ hr lost
  obtain rfl : w' = (b, l) := e
  rcases q with ⟨rfl, rfl⟩ | ⟨sid, v', v, rfl, rfl, hb, hM, hobj, tied⟩
  · exact Coupled.pure (.inl ⟨rfl, rfl, rfl⟩)
  rw [Shift.proc_of_none δ hb]
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl _) fun e' e he => ?_).mono (fun _ _ h => h) (by simp) (by simp)
  subst he
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (Coupled.refl _) fun U' U hU => Coupled.map ?_).mono (fun _ _ h => h) (by simp) (by simp)
  subst hU
  by_cases lone : δ.dr (sid, x.num x.party) = 0
  swap
  · exact Coupled.of_supports fun _ _ _ _ => .inr (.inr (.inr fun h => h.2.2 _ lone ⟨_, List.mem_cons_self, rfl⟩))
  by_cases shown : ∃ l ∈ p.C ∩ x.duty.who.com.members, δ.D sid (x.num x.party) (x.num l) ≠ 0
  · obtain ⟨l, hl, hd⟩ := shown
    exact Coupled.of_supports fun _ _ _ _ => .inr (.inr (.inr fun h => h.1 (sid, x.num x.party) (x.num l) (.inl hd)
      ⟨_, List.mem_cons_self, rfl, .inl (mem_image_of_mem _ hl)⟩))
  have R : Ready δ z₀ T u (linkedAt z₀ m.state (.deal n M a o)) (dealMem ω n x M m sid U' b) x sid M o v' v
      (keysOf (δ.ghost z₀ T (linkedAt z₀ m.state (.deal n M a o))) x M sid e') (keysOf T x M sid e')
      fun l => Finds m.state.seeds x.duty.purpose (x.duty.who.keys l) := by
    refine ⟨?_, fun l => ?_, rfl, fun l hl hD => ⟨⟨le_of_moved hD, _, List.mem_cons_self, rfl⟩, (if_pos hl).symm⟩, fun l hl hD => ?_, tied,
      fun l hl ct => ⟨?_, fun h => ⟨x, hx, l, hM l hl, rfl, h⟩⟩⟩
    · rintro c hc ⟨y, hy, e⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc ((show (sid, x.num x.party) = c from e) ▸ lone)
      · exact hL.2.2 c hc ⟨y, hy, e⟩
    · simp only [keysOf]
      split
      · exact keys_table δ z₀ T lone _
      · exact (add_zero _).symm
    · have hC : l ∉ p.C := fun h => shown ⟨l, mem_inter.2 ⟨h, hM l hl⟩, hD⟩
      exact ⟨fun h => hC (hobj l h), S.finds hx (hM l hl) hC⟩
    · rintro ⟨y, hy, j, hj, e, h⟩
      obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
      exact num_injOn F.task.who.ok hj (hM l hl) e ▸ h
  refine (sim_dealCode (P := Any) (enc := enc) (ν := nth ω.2) R (F.idle hb).2.2.2.2.1 (show ¬ ((1 : Stage) = 3) by decide) b l trivial).mono
    (fun r' r h => ?_) le_rfl le_rfl
  rcases h with ⟨⟨h₁, h₂⟩, h₃⟩ | h
  · refine .inl ⟨h₁, ?_, (congrArg Prod.snd h₃ :)⟩
    dsimp only
    rw [h₂, h₃]
    simp only [Shift.mem, dealMem, Mem.deals, List.map_set]
  · exact .inr (or_assoc.1 (.inl h))
end Gyre.Records.Typed.Lifted
