import Refine.LargeEngine.Proof.Relay.Deal.Merge
import Refine.LargeEngine.Proof.Run.Facts
import Refine.LargeEngine.Proof.Run.Draft
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem OnTable.mono {r d T p z c l c' l'} (h : OnTable r d T p z c l) (hc : c ≤ c') (hl : l ≤ l') : OnTable r d T p z c' l' :=
  { h with fits := ⟨h.fits.1, h.fits.2.trans (by omega)⟩
           replies := ⟨h.replies.1, h.replies.2.1, fun x m => (h.replies.2.2 x m).trans (Nat.mul_le_mul_left _ hl)⟩ }
theorem Phase.mono {r d y c l c' l' more more' o r' T p} (h : Phase r d y c l more o r' T p) (hc : c ≤ c') (hl : l ≤ l')
    (hm : ∀ z, y = .ok z → more z → more' z) : Phase r d y c' l' more' o r' T p := by
  cases y with
  | ok z => exact ⟨h.1, h.2.1.mono hc hl, h.2.2.1, hm z rfl h.2.2.2⟩
  | error e => exact h

section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ]
theorem hand_table {r d T z calls lanes} (p : Slice Text) (h : OnTable r d T p.val z calls lanes) (ht : Valid d.plan.terms) (κ) (count shift : Usize)
    (x v g w) (hu : InUse d.plan.terms ρ κ) (hκ : κ ≠ .Gate) (hs : shift.val < 2 ^ 62) (hx : MayHold ρ x g) (hv : MayHold ρ v w)
    (hf : Frame.Feeds ⟨d.plan.terms, κ, 0⟩ ρ g w count.val) (hc : calls < 2 ^ 50) (hl : lanes < 2 ^ 48) :
    supply.hand B d.plan.terms r.fits (κ, count, shift) (x, v) p ⦃ s f p' => Holds ρ s (hand d.plan.terms ρ κ count.val shift.val g w).2 ∧
      OnTable { r with fits := f } d T p'.val (d.handed z ρ κ count.val shift.val g w) (calls + 1) (lanes + count.val) ⦄ := by
  have c := h.fits.2
  refine spec_mono ((handed_holds.2 B ρ _ κ shift ht (informs_holds _ ht).1 hu hκ hs).1 r.fits count x v g w p z.replies h.fits.1 (by omega) hx hv hf
    h.replies.1 h.replies.2.1 fun l m => (h.replies.2.2 l m).trans_lt (by omega)) ?_
  rintro ⟨s, f, p'⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h.names, h.held, ⟨h3, by dsimp only at h4 ⊢; omega⟩, h.readers, h.texts, h2, by simpa [Desk.handed] using h.replies.2.1, fun l m => ?_⟩
  obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
  have a := h.replies.2.2 y.1 (List.fst_mem_of_mem_zipIdx m')
  have b := (hand_shape d.plan.terms ρ κ count.val shift.val g w ht).2.2 y.2
  rw [List.length_append]; omega

/-- The parity of the shifts on a cover over bits. -/
def withParity (ρ : Ring) (shifts : Grid) : Vector → Vector
  | some (.Bit, g) => some (.Bit, g.addScaled (parity ρ shifts) 1)
  | v => v
theorem add_parity_spec (a : base.Data) (v : Vector) (s) (shifts : Grid) (ha : IsData a v) (hs : Holds ρ s shifts)
    (hv : ∀ g, v = some (.Bit, g) → shifts.count = g.count ∧ g.planes ≤ shifts.planes) :
    relay.add_parity B a s ⦃ r => IsData r (withParity ρ shifts v) ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 B⟩
  rcases v with _ | ⟨σ, g⟩
  · rw [isData_none.1 ha]; simp [relay.add_parity, withParity, IsData]
  · cases σ <;> cases a <;> try exact ha.elim
    · unfold relay.add_parity
      step with gathered_holds.1 B ρ s shifts hs as ⟨p, hp⟩
      step with Calls.Planes.add_scaled_spec base.Bit.Insts.Large_engineBaseBaseU64 _ g ha p _ hp 1#u64 1 ⟨by simp [Good], by simp [scalar]⟩ (hv g rfl).1 (hv g rfl).2 as ⟨c, hc⟩
      exact hc
    all_goals simpa [relay.add_parity, withParity] using ha
theorem settle_spec (held : Slice base.Data) (V : List Vector) (s) (shifts : Grid) (spent : Bool) (h : AreData held.val V) (h0 : V ≠ [])
    (hs : Holds ρ s shifts) (hv : ∀ i, 1 ≤ i → ∀ g, V.getD i none = some (.Bit, g) → shifts.count = g.count ∧ g.planes ≤ shifts.planes) :
    relay.settle B held s spent ⦃ r => AreData r.val (V.mapIdx fun i v => if i = 0 then (if spent then none else v) else withParity ρ shifts v) ⦄ := by
  have l := h.length_eq
  have l0 := List.length_pos_of_ne_nil h0
  have loop : relay.settle_loop B ⟨1#usize, held.len⟩ held s ⦃ r => AreData r.val (V.mapIdx fun i v => if i = 0 then v else withParity ρ shifts v) ⦄ := by
    unfold relay.settle_loop
    refine index_loop _ (fun k (x : Slice base.Data) => 1 ≤ k ∧ AreData x.val (V.mapIdx fun i v => if 1 ≤ i ∧ i < k then withParity ρ shifts v else v))
      _ _ _ _ (by simp; omega) ?_ ?_ ?_
    · have : (V.mapIdx fun i v => if 1 ≤ i ∧ i < 1 then withParity ρ shifts v else v) = V :=
        List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_mapIdx, if_neg (by omega)]
      exact ⟨le_rfl, this.symm ▸ h⟩
    · intro k it it' x hk e ⟨k1, hx⟩
      have lx : x.val.length = V.length := by simpa using hx.length_eq
      have hk' : k.val < V.length := by simpa [l] using hk
      simp only [relay.settle_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a, back, e1, e2⟩
      have ia : IsData a (V.getD k.val none) := by
        have := forall₂_at hx (i := k.val) (by omega) none
        rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_mapIdx, if_neg (by omega)] at this
        rw [e1, List.getD_eq_getElem _ _ hk']; exact this
      step with add_parity_spec B a _ s shifts ia hs (hv k.val (by omega)) as ⟨a', ha⟩
      refine ⟨_, rfl, by omega, ?_⟩
      simp only [e2, Slice.set_val_eq]
      refine Eq.mp (congrArg (AreData _) (Eq.symm ?_)) (forall₂_set hx k.val ha)
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      rw [List.getElem_mapIdx, List.getElem_set, List.getElem_mapIdx]
      by_cases c : k.val = i
      · subst c; rw [if_pos rfl, if_pos (by omega), List.getD_eq_getElem _ _ hk']
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · intro it it' x e ⟨_, hx⟩
      simp only [relay.settle_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      convert hx using 1
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      have : i < V.length := by simpa using h1
      rw [List.getElem_mapIdx, List.getElem_mapIdx]
      by_cases c : i = 0
      · simp [c]
      · rw [if_neg c, if_pos (by simp; omega)]
  unfold relay.settle
  step with loop as ⟨x, hx⟩
  have lx : x.val.length = V.length := by simpa using hx.length_eq
  cases spent
  · simpa using hx
  · simp only [if_true]
    step as ⟨a, back, e1, e2⟩
    refine spec_mono (Slice.update_spec _ _ _ (by simp [e2]; omega)) fun y hy => ?_
    simp only [hy, e2, Slice.set_val_eq, List.set_set]
    refine Eq.mp (congrArg (AreData _) (Eq.symm ?_)) (forall₂_set hx 0 (show IsData .None none from trivial))
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    rw [List.getElem_mapIdx, List.getElem_set, List.getElem_mapIdx]
    by_cases c : i = 0 <;> simp [c, eq_comm]
end

/-- What the pool of drawn wires is. -/
theorem drawn_pool {P : Plan} (hP : Formed P) {k : ℕ} (hk : k < P.pools.val.length) (h : drawnLanes P k ≠ 0) :
    (∃ ρ s, (poolAt P k).1 = .Source ρ s) ∨ ∃ ρ, (poolAt P k).1 = .Lift ρ := by
  obtain ⟨i, m⟩ : ∃ i, i ∈ drawnOf P k := List.exists_mem_of_ne_nil _ fun c => h (by simp [drawnLanes, c])
  obtain ⟨m1, w, m2, rfl⟩ := mem_drawnOf m
  have := (hP.nodes i m1).2.2.2
  simp only [m2] at this
  rcases this.2.2 with h | h
  · exact .inl ⟨_, _, h.2.1⟩
  · exact .inr ⟨_, h.2.2.1⟩
/-- The corrections of pool k after its slices. -/
def settled (d : Desk) (k : ℕ) (V : List Vector) : List Vector :=
  let (P, code, lanes) := (d.plan, (poolAt d.plan k).1, drawnLanes d.plan k); let ρ := ringOf code
  V.mapIdx fun i v => if i = 0 then (if lanes = (poolAt P k).2.val then none else v) else
    withParity ρ (hand P.terms ρ (kindOf code) lanes k (some (gathered P k (P.terms.n.val * coords ρ) (gridAt V 0))) none).2 v
theorem pool_eq (d : Desk) (z : Table) (k : ℕ) : d.pool z k = ((partsOf (poolAt d.plan k).1).foldlM (d.merged k) ([], z.texts) >>= fun x =>
    if drawnLanes d.plan k = 0 then pure { z with texts := x.2, held := z.held ++ [x.1] } else
    pure (d.handed { z with texts := x.2, held := z.held ++ [settled d k x.1] } (ringOf (poolAt d.plan k).1) (kindOf (poolAt d.plan k).1)
      (drawnLanes d.plan k) k (some (gathered d.plan k (d.plan.terms.n.val * coords (ringOf (poolAt d.plan k).1)) (gridAt x.1 0))) none)) := rfl
theorem merged_all {d : Desk} (hP : Formed d.plan) {k : ℕ} (hk : k < d.plan.pools.val.length) : ∀ (l : List _) {z y},
    l.foldlM (d.merged k) z = .ok y → (∃ V, y.1 = z.1 ++ V ∧ List.Forall₂ (PartOk d.plan k) V l) ∧ y.2.length = z.2.length
  | [], _, _, e => by cases e; exact ⟨⟨[], by simp, .nil⟩, rfl⟩
  | x :: l, z, y, e => by
    rw [List.foldlM_cons] at e
    cases hx : d.merged k z x <;> rw [hx] at e
    · cases e
    · obtain ⟨⟨v, h1, h2⟩, h3⟩ := merged_shape hP hk hx
      obtain ⟨⟨V, h4, h5⟩, h6⟩ := merged_all hP hk l e
      exact ⟨⟨v :: V, by rw [h4, h1]; simp, .cons h2 h5⟩, h6.trans h3⟩

theorem hand_drawn_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] {r d T z calls lanes}
    (p : Slice Text) (k n : Usize) (nodes : Slice Usize) (held : Slice base.Data) (V : List Vector) (hP : Formed d.plan)
    (hk : k.val < d.plan.pools.val.length) (h : OnTable r d T p.val z calls lanes) (hρ : ρ = ringOf (poolAt d.plan k.val).1)
    (hn : nats nodes.val = drawnOf d.plan k.val) (hl : n.val = drawnLanes d.plan k.val) (h0 : n.val ≠ 0) (hV : AreData held.val V)
    (hs : List.Forall₂ (PartOk d.plan k.val) V (partsOf (poolAt d.plan k.val).1)) (hc : calls < 2 ^ 50) (hl' : lanes < 2 ^ 48) :
    relay.Relay.hand_drawn H r (kindOf (poolAt d.plan k.val).1, k) (nodes, n) held p ⦃ r' held' p' => AreData held'.val (settled d k.val V) ∧
      r'.view = r.view ∧ r'.held = r.held ∧ OnTable r' d T p'.val (d.handed z ρ (kindOf (poolAt d.plan k.val).1) n.val k.val
        (some (gathered d.plan k.val (d.plan.terms.n.val * coords ρ) (gridAt V 0))) none) (calls + 1) (lanes + n.val) ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 H.BaseInst⟩
  have um := Calls.wide
  have sm := hP.terms.small
  have ms := hP.mass; have := Build.pool_le d.plan k.val; have := Build.pools_le d.plan
  have ⟨ok1, ok2, ok3, ok4⟩ := hP.pools.2 k.val hk
  have cw : coords ρ ≤ 8 := by cases ρ <;> simp [coords]
  have : d.plan.terms.n.val * coords ρ ≤ 254 * 8 := Nat.mul_le_mul (by omega) cw
  have first : ∃ s v W, kindOf (poolAt d.plan k.val).1 = .Wire s ∧ InUse d.plan.terms ρ (.Wire s) ∧ V = v :: W ∧
      Sized v ρ (d.plan.terms.n.val * coords ρ) (poolAt d.plan k.val).2.val ∧ ∀ i, 1 ≤ i → ∀ g, V.getD i none = some (.Bit, g) →
        n.val = g.count ∧ g.planes ≤ (unknowns d.plan.terms ρ (.Wire s) []).length := by
    rcases drawn_pool hP hk (hl ▸ h0) with ⟨a, s, e⟩ | ⟨a, e⟩ <;> rw [e] at hs hρ ok1 ⊢ <;> subst hρ
    · obtain _ | ⟨h1, _ | _⟩ := hs
      exact ⟨s, _, _, rfl, ok1, rfl, h1, fun i hi g e => by cases i <;> simp at hi e⟩
    · obtain _ | ⟨h1, _ | ⟨⟨g', rfl, h2, h3⟩, _ | _⟩⟩ := hs
      refine ⟨_, _, _, rfl, parts_inUse ok1 (by simp [partsOf, ringOf]), rfl, h1, fun i hi g e' => ?_⟩
      obtain rfl : i = 1 := by rcases i with _ | _ | i <;> simp at hi e' ⊢
      obtain rfl : g' = g := by simpa using e'
      rw [(unknowns_length ..).1, h2, h3, hl, ok4 _ e]
      rcases ok1 with rfl | rfl <;> exact ⟨rfl, le_rfl⟩
  obtain ⟨s, v, W, e1, use, rfl, sz, cover⟩ := first
  obtain ⟨g1, g2, g3⟩ := sz.grid
  have l1 := hV.length_eq
  unfold relay.Relay.hand_drawn
  simp only [uncurry_apply_pair, h.names.1]
  step as ⟨a, ea⟩
  have ia : IsData a (some (ρ, v.grid)) := by rw [← g1, ea]; exact forall₂_at hV (i := 0) (by simp [l1]) none
  step as ⟨q, eq⟩
  subst eq
  step as ⟨w, ew⟩
  rw [← ew] at this
  step as ⟨m, em⟩
  rw [ew] at em
  step with gathered_spec H _ hP k.val hk nodes n m a _ hn hl ia (by omega) g3 as ⟨x, hx⟩
  rw [em] at hx
  have sh := gathered_shape d.plan k.val (d.plan.terms.n.val * coords q) v.grid
  rw [e1]
  step with hand_table H.BaseInst p h hP.terms (.Wire s) n k (some x) none (some _) none use (by simp) (by omega) hx trivial
    ⟨by omega, by rintro _ ⟨⟩; exact ⟨sh.1, sh.2.trans hl.symm⟩, by rintro _ ⟨⟩⟩ hc hl' as ⟨u, f, p', hu, ht⟩
  have hh := hand_shape d.plan.terms q (.Wire s) n.val k.val (some (gathered d.plan k.val (d.plan.terms.n.val * coords q) v.grid)) none hP.terms
  step as ⟨c1, c2, ec⟩
  obtain rfl : c2 = (poolAt d.plan k.val).2 := by rw [Build.poolAt_lt hk, ← ec]
  step with settle_spec H.BaseInst held _ u _ _ hV (by simp) hu (fun i hi g e => by rw [hh.1, hh.2.1]; exact cover i hi g e) as ⟨y, hy⟩
  refine ⟨?_, by rw [h.names.1] at ht; exact ht⟩
  simp only [settled, ← hρ, e1, ← hl] at hy ⊢
  simpa [gridAt, UScalar.eq_equiv] using hy

end Refine.LargeEngine
