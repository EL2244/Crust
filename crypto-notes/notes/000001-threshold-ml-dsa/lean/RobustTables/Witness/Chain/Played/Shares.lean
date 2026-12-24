import RobustTables.Witness.Chain.Played.Plan
import SeedEngine.Proof.SharingTools

/-! # Taken results share the nonces in the slots of the run -/
noncomputable section
namespace RobustTables.Chain.Witness.Played
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra Wording Tallying Committing)
open RobustTools.Witness.Batch (Fn Sure host begin)
open Firm Firm.Course Batch
open RobustTables.Batch.Witness.Run (Choice Host Behind Goes Misses turns known)
open RobustTables.Witness.Run (collect message entered Served trueReply)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {R : Y.firm.Course} [Fintype F.R.Slot] [Fintype F.R.R₁]
  {Q : Type} {A : Q → Type} {α β : Type}

/-- On a hand with streams alone, the points of a wire share its value, which lies in the ring of values. -/
theorem wire_shared {G : SeedEngine.Setting} (P : G.Program) (t : G.Sets → G.Stream) {k : Kind G.H G.σ} (w : G.Wire k) (e : G.Replies) :
    k.pts.Shares (k.slot w.slot) Set.univ G.f (fun j => P.wire w (some j) ⟨t, fun _ _ => none, 0, 0⟩ e) (P.wire w none ⟨t, fun _ _ => none, 0, 0⟩ e) ∧
      P.wire w none ⟨t, fun _ _ => none, 0, 0⟩ e ∈ k.W := by
  have z {s} (y : Option ((G.kind s).Map k)) : (y.map fun m => m.map 0).getD 0 = 0 := by cases y; exacts [rfl, map_zero _]
  simp only [Program.wire, Pi.zero_apply, z, sum_const_zero, add_zero]
  exact ⟨(Points.shares_point (k.isSlot _) _ _).add_const _, add_mem (sum_mem fun U _ => w.piece_mem _ _ _ _) (w.const_mem e)⟩
/-- The reductions of such points lie on a polynomial whose value is an integer. -/
theorem wire_down {C : Finset p.Party} (P : (F.setting C C').Program) (t : F.Streams) {n : Fin 22} (w : F.Line C C' (.ring n)) (e) {S : Type} [CommRing S]
    (φ : F.words.R →+* S) (π : Points p.Party S) {a : S} (pts : ∀ j, φ (F.words.pts.x j) = π.x j) (slot : φ (F.words.slot w.slot) = a) (ha : π.Slot a) :
    ∃ x : ℤ, ∀ j, φ (P.wire w (some j) ⟨t, fun _ _ => none, 0, 0⟩ e) = π.fill a C'.1 x (fun l => φ (P.wire w (some l) ⟨t, fun _ _ => none, 0, 0⟩ e)) j := by
  obtain ⟨sh, v, hv⟩ := wire_shared P t w e
  have down := Points.Shares.map_add (π' := π) (a' := a) φ.toAddMonoidHom (fun j z => (map_mul φ _ z).trans (by rw [pts]; rfl))
    (fun z => (map_mul φ _ z).trans (by rw [← slot]; rfl)) sh
  refine ⟨v.val, fun j => ((down.mono C'.2.ge).eq_fill ha (Set.subset_univ _) trivial).trans (congrArg (π.fill a C'.1 · _ j) ?_)⟩
  change φ _ = _
  rw [← hv, Int.cast_natCast, ← map_natCast φ, ← map_natCast F.words.alg, ZMod.natCast_zmod_val]
/-- The point of an output in a result. -/
theorem point_result {G : SeedEngine.Setting} {L : G.Live} (τ : G.Table) (j : G.H) {P v} (pr : L.req.prog = P) (vw : L.view = v) (vals : L.vals = fun _ _ => none)
    (car : L.car = 0) (las : L.las = 0) {s m u} (h : P.out s m = some u) :
    (((L.result τ j).held s m).map (·.point)).getD 0 = P.wire u.wire (some j) ⟨τ.src v.rid, fun _ _ => none, 0, 0⟩ (P.replies v.seen) := by
  simp only [Live.result, Live.world, pr, vw, vals, car, las, h, Option.map_some, Option.getD_some]

theorem shares : Shares := by
  intro p F Y C' E R _ _ Q A X N late W code key υ h o t ε y s e T req tk
  have fits : o.Fits := of_decide_eq_true (Option.filter_eq_some_iff.1 req).2
  obtain ⟨crew, items⟩ := T.joined.names.lots y.1 o.crew fits.2.1
  have named {a} (ha : a ∈ made Y o y.1) : ∃ i, a = Y.name y.1 o.crew i ∧ i.val < o.nonces := by
    obtain ⟨i, u | u | u, lt⟩ := ha <;> cases u
    exact ⟨i, rfl, lt⟩
  obtain ⟨v, τ, rid, -, res⟩ := tk.results
  let P := o.program (X.layout o)
  let pt (i : F.Index) (n : Fin 22) (z : Frame.Entry) (l : p.Party) : F.words.R :=
    P.wire (nonceWire (C := ∅) (C' := C') i n z) (some l) ⟨τ.src v.rid, fun _ _ => none, 0, 0⟩ (P.replies v.seen)
  have held (i : F.Index) (lt : i.val < o.nonces) (j) (hj : j ∈ o.crew) : (∀ z, (s.mine j (some (.attempt (Y.name y.1 o.crew i)))).x₁ z j = F.down₁ (pt i 16 (.inl z) j)) ∧
      ∀ z, (s.mine j (some (.attempt (Y.name y.1 o.crew i)))).x₂ z j = F.down₂ (pt i 15 (.inr z) j) := by
    obtain ⟨L, m, pr, vw, vals, car, las, -, mine⟩ := res j hj
    have at' : ∃ a, Y.At y.1 o.crew a (.attempt (Y.name y.1 o.crew i)) := ⟨i, .inl rfl⟩
    have same : at'.choose = i := by
      rcases at'.choose_spec with u | u | u
      exacts [(T.joined.names.names _ _ _ _ _ _ (Item.attempt.inj u)).2.2.symm, Item.noConfusion u, Item.noConfusion u]
    have out₁ (z) : P.out (.ring 16) (i, .inl z) = some ⟨nonceWire i 16 (.inl z), none, ∅⟩ := if_pos ⟨lt, rfl⟩
    have out₂ (z) : P.out (.ring 15) (i, .inr z) = some ⟨nonceWire i 15 (.inr z), none, ∅⟩ := if_pos ⟨lt, rfl⟩
    rw [mine, learn, dif_pos at', same]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := point_result τ j pr vw vals car las (out₁ z)
      simp only [owned, pt, P, this]
    · have := point_result τ j pr vw vals car las (out₂ z)
      simp only [owned, pt, P, this]
  have ok := T.joined.frame
  have one (a) (ha : a ∈ made Y o y.1) : ∃ (x : Pair) (n : Named F.R), ∀ j ∈ o.crew,
      (∀ i, (s.mine j (some (.attempt a))).x₁ i j = F.R.pts₁.fill (F.R.slot₁ (R.slotOf a)) C'.1 (x.1 i) (n.x₁ i) j) ∧
      ∀ i, (s.mine j (some (.attempt a))).x₂ i j = F.R.pts₂.fill (F.R.slot₂ (R.slotOf a)) C'.1 (x.2 i) (n.x₂ i) j := by
    obtain ⟨i, rfl, lt⟩ := named ha
    rw [T.slots t o y.1 i req lt]
    have sl := T.joined.fine.ok.rings.slots (F.nonceSlot i)
    choose x₁ h₁ using fun z => wire_down P (τ.src v.rid) (nonceWire i 16 (.inl z)) (P.replies v.seen) F.down₁ F.R.pts₁ ok.down₁.1 (ok.down₁.2.1 (F.nonceSlot i)) sl.2.1
    choose x₂ h₂ using fun z => wire_down P (τ.src v.rid) (nonceWire i 15 (.inr z)) (P.replies v.seen) F.down₂ F.R.pts₂ ok.down₂.1 (ok.down₂.2.1 (F.nonceSlot i)) sl.2.2
    exact ⟨(x₁, x₂), { x₁ := fun z l => F.down₁ (pt i 16 (.inl z) l), x₂ := fun z l => F.down₂ (pt i 15 (.inr z) l) }, fun j hj =>
      ⟨fun z => ((held i lt j hj).1 z).trans (h₁ z j), fun z => ((held i lt j hj).2 z).trans (h₂ z j)⟩⟩
  have : Nonempty (Named F.R) := ⟨{}⟩
  choose! x n hx using one
  exact ⟨x, n, fun j hj a _ ha => hx a ha j (crew ▸ hj)⟩

end RobustTables.Chain.Witness.Played
