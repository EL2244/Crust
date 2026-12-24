import SeedEngine.Witness.GamePackedCover
import SeedEngine.Witness.GamePackedHonest
import SeedEngine.Keyed.Witness.Honest
import SeedEngine.Keyed.Proof.Values
/-! # From keys to streams: covers

On four holders with `f = 1` and one bundle. An honest packed batch passes on keys, and a function that gives the cover zero shows in
the first message of an honest party. -/
noncomputable section
namespace SeedEngine.Keyed.Witness.Covers
open Common Finset Function Classical Setting SeedEngine.Witness SeedEngine.Witness.Bundle SeedEngine.Proof.Promise
open SeedEngine.Witness.Small (Z Dg residues_Z card_Dg)
open scoped ENNReal

/-- Three starts and the first message of holder 1. The event: its message on the bundle is zero. -/
def firstAll (x : Fin 4 → Dg) : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.start (G := G) 1 x 0)
  let u : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 2 x 0)
  let w : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 3 x 0)
  let s : G.Sent ← call (Call.join (G := G) 1 1 ((u.map fun r => r.2 1).getD 0 + (w.map fun r => r.2 1).getD 0) fun _ => ())
  pure (∀ m : G.Msg, s = .round m → m (.bundle ()) = 0)

/-- Names the table and draws three salts. -/
def saltsOf (k : G.Table) : Prog G.Call (Call.Ans G) (Fin 4 → Dg) := do
  let _ ← call (Call.fix fun _ => k)
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let c : Option Dg ← call (Call.draw (G := G) 3)
  pure fun j => (if j = 1 then a else if j = 2 then b else c).getD default

/-- The whole attack on tables. -/
def attackOf (k : G.Table) : Prog G.Call (Call.Ans G) Prop :=
  saltsOf k >>= fun x => call (Call.hash (.name x)) >>= fun _ => firstAll x

/-- The state after the salts. -/
def ReadyOf (k t : G.Table) (x : Fin 4 → Dg) (s : G.Real) : Prop :=
  s.hid = t ∧ s.known = some (fun _ => k) ∧ ∀ i : Fin 4, i ≠ 0 → s.salt i = some (x i) ∧ s.count i = 1

theorem salts_of (k t : G.Table) : Runs (engine (profile zeros)) (saltsOf k) (begin t) (fun _ => none)
    fun x s T => T = (fun _ => none) ∧ ReadyOf k t x s := by
  refine runs_call.2 (ends_fix (X := profile zeros) ?_)
  dsimp only [begin, Option.getD]
  refine runs_call.2 (ends_draw (by decide) rfl fun a => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (by decide) rfl fun b => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (by decide) rfl fun c => ?_)
  exact ⟨rfl, rfl, rfl, fun i hi => by fin_cases i <;> simp at hi ⊢⟩

theorem cover_of {k : G.Table} (hc : ∀ r g B, ¬ Disjoint B G.corrupt → k.cover r g B = 0) (t : G.Table) (rid : Dg) :
    covering zeros (t.mix k) ⟨rid, []⟩ 1 (.bundle ()) = 0 ↔ t.cover (0 + 1 : ℕ) rid {1, 2, 3} () = 0 := by
  have : covering zeros (t.mix k) ⟨rid, []⟩ 1 (.bundle ()) = covering zeros (t.mix zero) ⟨rid, []⟩ 1 (.bundle ()) := by
    have e : (t.mix k).cover = (t.mix zero).cover := by
      funext r g B
      simp only [Table.mix]
      split_ifs with c
      · rfl
      · exact hc r g B c
    simp only [covering, e]
  rw [this, cover_zero]

theorem message_of {k t : G.Table} (hj : ∀ n, k.join n 0 1 = 0) (hc : ∀ r g B, ¬ Disjoint B G.corrupt → k.cover r g B = 0) {x s T rid} (hs : ReadyOf k t x s)
    (hT : T (.name x) = some rid) :
    Runs (engine (profile zeros)) (firstAll x) s T fun a _ _ => a ↔ t.cover (0 + 1 : ℕ) rid {1, 2, 3} () = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hs
  have fits : ∀ i salt address store, salt = some (x i) →
      Request.Fits (G := G) ⟨zeros, x, fun _ c => c.elim⟩ i salt 0 address store := fun i _ _ _ e =>
    ⟨mem_univ _, e, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩
  refine runs_call.2 (ends_start rfl (fits _ _ _ _ (h₃ 1 (by decide)).1) fun r₁ T₁ k₁ g₁ => ?_)
  dsimp only
  refine runs_call.2 (ends_start rfl (fits _ _ _ _ (by simpa using (h₃ 2 (by decide)).1)) fun r₂ T₂ k₂ g₂ => ?_)
  dsimp only
  refine runs_call.2 (ends_start rfl (fits _ _ _ _ (by simpa using (h₃ 3 (by decide)).1)) fun r₃ T₃ k₃ g₃ => ?_)
  obtain rfl := g₁.eq hT k₁
  obtain rfl := g₂.eq k₁ k₂
  obtain rfl := g₃.eq k₂ k₃
  have tb : s.table zeros = t.mix k := by simp only [Real.table, h₁, h₂, Option.getD_some]
  have join : ∀ (L : G.Live) (s' : G.Real) T' y Q, s'.runs 1 1 = .joining L → L.req.prog = zeros → L.view = ⟨r₃, []⟩ →
      s'.table zeros = t.mix k → y = ∑ j ∈ univ.erase 1, (t.mix k).join r₃ j 1 →
      (∀ m s'', (m (.bundle ()) = 0 ↔ t.cover (0 + 1 : ℕ) r₃ {1, 2, 3} () = 0) → Q (.round m, s'') T') →
      Ends (engine (profile zeros) (.join 1 1 y fun _ => ()) s') T' Q := fun L s' T' y Q a b c d f g => by
    refine ends_join a (by rw [b]) (by rw [f, b, c, d]) ?_
    obtain ⟨m, e₁, e₂⟩ := sending_cover b c (s'.table L.req.prog)
    dsimp only
    rw [e₁]
    exact g m _ (by rw [e₂, b, d, cover_of hc])
  refine runs_call.2 (join (opening s 1 ⟨zeros, x, fun _ c => c.elim⟩ 0 r₃) _ _ _ _ (by simp [put, (h₃ 1 (by decide)).2]) rfl rfl tb ?_
    fun m _ e => ⟨fun h => e.1 (h m rfl), fun k m' a => by cases a; exact e.2 k⟩)
  rw [show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide),
    show (t.mix k).join r₃ 0 1 = 0 from (if_neg fun k => k 0 (by simp) (by simp)).trans (hj _), zero_add, ← tb]
  simp [Real.table]

theorem half_of {k : G.Table} (hj : ∀ n, k.join n 0 1 = 0) (hc : ∀ r g B, ¬ Disjoint B G.corrupt → k.cover r g B = 0) :
    (real (profile zeros)).law (attackOf k) True ≤ 1 / 2 := by
  let E (t : G.Table) (rid : Dg) : Prop := t.cover (0 + 1 : ℕ) rid {1, 2, 3} () = 0
  have one (t : G.Table) : mean (lawWith (under (ro (Hash.law G)) (engine (profile zeros))) (attackOf k) (begin t, fun _ => none))
      (fun r => ind r.1) ≤ mean (unif Dg) fun rid => ind (E t rid) := by
    rw [attackOf, mean_lawWith_seq]
    refine mean_le _ fun ⟨x, s, T⟩ hr => ?_
    obtain ⟨rfl, h⟩ := (salts_of k t).support _ hr
    rw [mean_lawWith_call_seq, under, mean_map]
    simp only [engine, mean_lawWith_map, lawWith_call]
    rw [ro_none _ rfl, mean_map]
    exact mean_mono _ fun rid _ => mean_le _ fun r hr => ind_mono ((message_of hj hc h (update_self ..)).support r hr).1
  have half (rid : Dg) : mean (unif G.Table) (fun t => ind (E t rid)) ≤ 1 / 2 := by
    let e : G.Table ≃ G.Table := ⟨fun t => { t with cover := t.cover + 1 }, fun t => { t with cover := t.cover - 1 },
      fun t => by simp, fun t => by simp⟩
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_two]
    nth_rewrite 2 [← mean_unif_equiv e]
    rw [← mean_add]
    refine mean_le_one _ fun t => ?_
    by_cases a : E t rid
    · rw [ind_pos a, ind_neg, add_zero]
      show ¬ t.cover _ rid _ () + 1 = 0
      rw [a, zero_add]; exact one_ne_zero
    · rw [ind_neg a, zero_add]; exact ind_le_one _
  rw [Env.law_true]
  have all : mean (unif G.Table) (fun t => mean (unif Dg) fun rid => ind (E t rid)) ≤ 1 / 2 := by
    rw [mean_comm]
    exact mean_le _ fun rid _ => half rid
  refine le_trans ((mean_bind _ _ _).trans_le (mean_mono _ fun t _ => ?_)) all
  exact ((mean_map _ _ _).trans (mean_pure _ _)).trans_le (one t)

/-- Streams that are the values themselves, and one key. -/
@[reducible] def K : G.Keying where
  Key := Unit
  Raw u := Use.Ans G u
  read _ _ x := x
  Other := Empty
  Out x := x.elim
  out x := x.elim
  out' x := x.elim

/-- A weak function: all covers are zero. -/
def F0 : K.Fn := fun _ l => match l with
  | .inl (.join _ _ _) => (0 : G.Mac)
  | .inl (.seed a b) => Classical.arbitrary (Use.Ans G (.seed a b))
  | .inl (.pad _ _ _) => (0 : G.Msg)
  | .inl (.verdict _ _ _) => (0 : G.Ver)
  | .inl (.cover _ _ _) => (0 : (b : G.Bundle) → (G.carrier b).T)
  | .inr y => y.2.elim

/-- The attack for an environment that names keys. -/
def A : K.Holder Prop := do
  let _ ← call (R := KCall.Ans K) (KCall.fix fun _ => .inl ())
  let a : Option Dg ← call (R := KCall.Ans K) (.run (Call.draw (G := G) 1))
  let b : Option Dg ← call (R := KCall.Ans K) (.run (Call.draw (G := G) 2))
  let c : Option Dg ← call (R := KCall.Ans K) (.run (Call.draw (G := G) 3))
  let x : Fin 4 → Dg := fun j => (if j = 1 then a else if j = 2 then b else c).getD default
  let _ ← call (R := KCall.Ans K) (.run (Call.hash (.name x)))
  let _ ← call (R := KCall.Ans K) (.run (Call.start (G := G) 1 x 0))
  let u : Option (Dg × (Fin 4 → G.Mac)) ← call (R := KCall.Ans K) (.run (Call.start (G := G) 2 x 0))
  let w : Option (Dg × (Fin 4 → G.Mac)) ← call (R := KCall.Ans K) (.run (Call.start (G := G) 3 x 0))
  let s : G.Sent ← call (R := KCall.Ans K)
    (.run (Call.join (G := G) 1 1 ((u.map fun r => r.2 1).getD 0 + (w.map fun r => r.2 1).getD 0) fun _ => ()))
  pure (∀ m : G.Msg, s = .round m → m (.bundle ()) = 0)

/-- The table that it names. -/
def named (g : K.Streams) : G.Table :=
  Answers.table fun u => K.read zeros u (if u.key ∈ hiddenKeys {G.plus} then g (.inl u) else
    Keying.Named.at (K := K) (fun _ => .inl ()) F0 (.inl u))

theorem dressed (g : K.Streams) : A.via (dress {G.plus} F0 g) = attackOf (named g) := rfl

theorem named_join (g : K.Streams) (n) : (named g).join n 0 1 = 0 := by
  have : (Use.join (G := G) n 0 1).key ∉ hiddenKeys {G.plus} := by
    intro h
    have k := (mem_filter.1 h).2
    exact absurd (k.1 0 (by simp)) (by simp)
  exact if_neg this

theorem named_cover (g : K.Streams) (r d B) (c : ¬ Disjoint B G.corrupt) : (named g).cover r d B = 0 := by
  have : (Use.cover (G := G) r d B).key ∉ hiddenKeys {G.plus} := fun h => c (mem_filter.1 h).2.1
  exact if_neg this

theorem reads : K.Reads (profile zeros) 0 0 where
  pos := le_rfl
  near x y e u := by
    show statDist ((unif (Use.Ans G u)).map id) _ ≤ 0
    rw [PMF.map_id]; simp
  one := .inr ⟨zeros, fun _ _ _ => rfl⟩

theorem A_calls : A.Calls (fun _ => true) 40 := by
  simp [A, Prog.Calls, call, bind, Prog.bind, pure]

theorem bind_true {α : Type} (p : PMF α) (f : α → PMF Prop) : (p.bind f) True = mean p fun a => f a True := by
  rw [← mean_ind_true, mean_bind]; simp only [mean_ind_true]

theorem shaped : (profile zeros).Shaped := fun x y e => ((profile_ok zeros_good).good x y e).1.shape

/-- With covers that are zero under the hidden key, the attack wins surely on keys. -/
theorem keyed_sure : keyed (profile zeros) {G.plus} F0 A True = 1 := by
  rw [keyed, bind_true]
  refine (congrArg _ (funext fun k => ?_)).trans (mean_const _ _)
  rw [Proof.onTables G (profile zeros) shaped K zeros (fun _ _ _ => rfl) F0 {G.plus} (mem_singleton_self _), dressed, Env.law_serve,
    ← mean_ind_true, Env.mean_law]
  refine (mean_map _ _ _).trans ((mean_pure _ _).trans ?_)
  refine le_antisymm (mean_ind_le_one _ _) (le_mean _ fun r hr => (ind_pos ?_).ge)
  refine Runs.support (eng := engine (profile zeros)) (Q := fun a _ _ => a) ?_ r hr
  refine ((salts_of _ _).mono fun x s T h => ?_).bind
  refine runs_call.2 fun rid T' e _ => ?_
  exact (message_of (named_join _) (named_cover _) h.2 e).mono fun _ _ _ k => k.2 rfl

/-- On uniform streams the attack wins at most half of the time. -/
theorem unkeyed_half : (unkeyed (profile zeros) {G.plus} F0 A True).toReal ≤ 1 / 2 := by
  have one (g : K.Streams) : runOn (profile zeros) {G.plus} F0 g A True ≤ 1 := PMF.coe_le_one _ _
  have keeps : Counts.Keeps ⟨40, 40, 40, 40, 40⟩ A := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact A_calls.of_le fun _ _ => rfl
    · exact A_calls.of_le fun _ _ => rfl
    · exact A_calls.of_le fun _ _ => rfl
    · exact A_calls.of_le fun _ _ => rfl
    · exact Few.of_calls (fun c r h => rfl) A_calls ∅
  have a := (abs_apply_sub_le _ _ True).trans (Proof.toValues G (profile zeros) shaped K 0 0
    reads F0 {G.plus} (mem_singleton_self _) Prop A ⟨40, 40, 40, 40, 40⟩ 40 keeps (A_calls.of_le fun _ _ => rfl))
  have half : streamed {G.plus} F0 (real (profile zeros)) A True ≤ 1 / 2 := by
    rw [streamed, bind_true]
    exact mean_le _ fun g _ => by rw [dressed]; exact half_of (named_join g) (named_cover g)
  have h2 := ENNReal.toReal_mono (by simp) half
  simp only [readCost, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_zero, Nat.cast_zero, zero_mul, zero_div,
    add_zero] at a h2 ⊢
  have := abs_le.1 a
  linarith [this.2]

/-- **Control: weak covers show.** For a function that gives covers, MACs and pads the value zero under all keys, an attack that reads the
message on a bundle makes the PRF terms sum to one half or more. The claim does not single out the term of one key. -/
theorem cover_term : 1 / 2 ≤ terms (profile zeros) {G.plus} F0 ∅ A := by
  rw [← (Proof.toStreams G (profile zeros) K F0 {G.plus} A).1, keyed_sure]
  have := unkeyed_half
  simp only [ENNReal.toReal_one]
  linarith

/-- **An honest packed batch passes on keys,** for each keyed function to strings of bits and all named keys or streams, but for the chance
that the coin of a level meets a node. -/
theorem packed_passes (F : (bitKeying G).Fn) (k : (bitKeying G).Named) (x : Fin 4 → Bool → Z) :
    let X := profile products
    let p := plan (Answers.table fun u => (bitKeying _).read products u (k.at F (.inl u))) x
    mean (keyed X {G.plus} F ((p.run X).via (onKeys k))) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance := by
  intro X p
  refine honest_passes ok (fun _ y h => ?_) _ p good (plan_fits _ x) (not_refused _ x) _ (fun _ _ _ => rfl) F k rfl
  obtain rfl := Option.some.inj h
  exact good.shape

end SeedEngine.Keyed.Witness.Covers
