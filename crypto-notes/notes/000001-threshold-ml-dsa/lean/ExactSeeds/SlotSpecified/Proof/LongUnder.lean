import ExactSeeds.SlotSpecified.Proof.LongStore
/-! # Few labels of seeds in batches and in runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Long
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine (Sets)
open SeedEngine.Setting (Call asks)
open SeedEngine.Specified (Top taking stream clocked)
open SeedEngine.Specified.Proof (realStage_some)
open SeedEngine.Specified.Proof.Join (taking_ind)
open SeedEngine.Specified.Proof.JoinSets (named_aside)
open SeedEngine.Keyed.Proof (Named asks_reads reading_zero asks_named)
open ExactSeeds.Joined.Specified.Proof.Labels (reads reads_some)
open Joined.Proof
open Joined.Proof.Long (Sparse Grown Names begins grown_serve calls_within engine_asking named_mono AllFine stray fine_asking)
open Joined.Proof.WholeCounts (Brief brief_asking quiet_fetch quiet_serve)
open Joined.Proof.Label (leaves_map leaves_seq leaves_all leaves_mono leaves_serve_result)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H}
  {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type} {kid : S.Kid} {key : G.H → G.Wires} {size : ℕ}

section Code
variable {Q : Type} {R : Q → Type} {hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z)}
  {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)} {o : Q → Bool}
/-- A fact on the state that each ask keeps, and that does not read the table of the oracle of runs. -/
theorem tenant_leaves {I : Finset kid.J.E.Dg → Lodger kid → Prop} {D} {w : Lodger kid} (i : I D w)
    (table : ∀ T, I D (w.1, w.2.1, T)) (ask : ∀ y salt, Leaves (fun r => Grown I D (begins (J := kid.J) (.inr y)).toNat (r.1.2, r.2))
      ((asking H C kid key (.inr y) w.1).serve (supplies Z kid hash under salt) w.2)) (x) :
    Leaves (fun r => Grown I D (opens x).toNat r.2) (tenant Z H C kid hash under key x w) := by
  cases x <;> simp only [tenant]
  case hash => exact leaves_map.2 (leaves_all (fun _ => ⟨D, Subset.rfl, le_self_add, i⟩) _)
  case oracle => exact leaves_map.2 (leaves_all (fun _ => ⟨D, Subset.rfl, le_self_add, table _⟩) _)
  case draw => exact leaves_map.2 (ask _ _)
  case ask => exact leaves_map.2 (ask _ _)
  case clock => exact leaves_map.2 (leaves_all (fun _ => ⟨D, Subset.rfl, le_self_add, i⟩) _)
theorem tenant_calls {v : Z.Label (mat kid) → Bool} (hh : ∀ z, (hash z).Calls o 0) (hu : ∀ j l, (under j l).Calls o (v l).toNat)
    {w : Lodger kid} (ask : ∀ y salt, ((asking H C kid key (.inr y) w.1).serve (supplies Z kid hash under salt) w.2).Calls o 0)
    (clock : ∀ j n t u, SeedEngine.Specified.realStage w.2.1 j n = some t → t.Due j u → v (.inl u) = false) (x) :
    (tenant Z H C kid hash under key x w).Calls o 0 := by
  cases x <;> simp only [tenant]
  case hash => exact (hh _).map
  case oracle => exact (quiet_fetch ..).map
  case draw => exact (ask _ _).map
  case ask => exact (ask _ _).map
  case clock i b u =>
    refine .map ?_
    cases (w.1.party i).books[b]? with
    | none => trivial
    | some K =>
      show (clocked _ _ _ _ _).Calls _ _
      unfold clocked
      split
      · rename_i t e
        split_ifs with d
        exacts [((calls_stream hh (hu ..)).mono (by rw [clock _ _ _ _ e d]; rfl)).map, trivial]
      · trivial
end Code

/-! ## Batches -/

def OfBatch (x : Z.top.Other) : Prop := ∃ kid u, x = ⟨kid, .inl u⟩
variable (Z) in
def batchLabels (U : S.E.Sets) (W : Names S) : Finset Z.top.Other :=
  univ.filter fun x => ∃ y ∈ W, ∃ V, x = ⟨y.1, .inl (.seed y.2 V)⟩ ∧ Z.lift _ (.inl V) = .inl U
theorem card_batchLabels (U) (W : Names S) : #(batchLabels Z U W) ≤ 1 * #W := by
  haveI (kid : S.Kid) : Nonempty kid.J.E.Sets := ⟨kid.J.E.plus⟩
  rw [one_mul]
  refine (card_le_card (t := W.image fun y => (⟨y.1, .inl (.seed y.2 (epsilon fun V => Z.lift (mat y.1) (.inl V) = .inl U))⟩ :
    Z.top.Other)) fun x hx => ?_).trans card_image_le
  obtain ⟨y, hy, V, rfl, e⟩ := (mem_filter.1 hx).2
  refine mem_image.2 ⟨y, hy, ?_⟩
  rw [lift_inj ((epsilon_spec (p := fun V => Z.lift (mat y.1) (.inl V) = .inl U) ⟨V, e⟩).trans e.symm)]
/-- The engine under the key has run on names in the set only. -/
def Listed (kid : S.Kid) (D : Finset kid.J.E.Dg) (w : Lodger kid) : Prop := Brief w.1 ∧ Named D w.2.1
/-- A label of a seed under a name outside the set. -/
def newName (D : Finset kid.J.E.Dg) : Z.Label (mat kid) → Bool
  | .inl u => decide (∃ n V, u = .seed n V ∧ n ∉ D)
  | .inr _ => false
theorem named_calls {D : Finset kid.J.E.Dg} {s} (n : Named D s) (c) :
    (asks kid.J.X c s).Calls (Sum.elim (fun _ => false) fun y => newName (Z := Z) D (.inl y.2.2)) 0 :=
  (asks_named n c).of_le (by
    rintro (_ | y) h
    exacts [h, decide_eq_true (of_decide_eq_true h)])

theorem sparse_batches (U) {A : Attacker Z P RB} {n} (hA : A.Calls opening n) (cap strong) :
    Sparse (reads (B := B) (P := P) U (OfBatch (Z := Z))) (1 * n) (whole H C cap strong A) ∅ := by
  refine sparse_whole (I := Listed) (fun _ _ h x hx => let ⟨y, hy, k⟩ := (mem_filter.1 hx).2; mem_filter.2 ⟨mem_univ _, y, h hy, k⟩)
    (card_batchLabels U) (fun _ _ _ _ h i => ⟨i.1, named_mono h i.2⟩) (fun kid key x w W i => ?_) (fun kid key x w D i => ?_)
    (fun _ => ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (by rcases h with h | h <;> cases h), fun _ _ _ h => by cases h⟩) hA cap strong
  · refine calls_store (w := newName (Joined.Proof.Long.under W kid)) (calls_streamed fun j l h => ?_) fun hh hu =>
      tenant_calls hh hu (fun y salt => ?_) (fun j m t u e d => ?_) x
    · obtain ⟨b, hb, out⟩ := of_decide_eq_true h
      obtain ⟨e, ⟨k, u, d⟩, rfl⟩ := reads_some U OfBatch hb
      obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
      cases eq_of_heq d
      obtain ⟨V, q⟩ := lift_seed e
      cases u <;> cases q
      exact decide_eq_true ⟨_, _, rfl, fun m => out (mem_filter.2 ⟨mem_univ _, ⟨kid, _⟩, (mem_filter.1 m).2, _, rfl, e⟩)⟩
    · cases h : begins (J := kid.J) (.inr y)
      · refine calls_within (I := fun s => Named (Joined.Proof.Long.under W kid) s.1) (fun c s e n => ⟨supplies_calls hh hu salt c s
          (fun c' _ => taking_ind _ _ (J := Named _) (M := fun _ p => p.Calls _ 0) (named_aside _) n (named_calls n c')
            fun _ _ _ _ _ _ _ h => named_calls h _) fun _ _ _ => rfl,
          leaves_mono (supplies_named salt c s _ n) fun r ⟨D, sub, le, m⟩ => ?_⟩)
          ((engine_asking (o := Call.starts) (u := begins) ?_ _ i.1).mono (by rw [h]; rfl)) i.2
        · rwa [eq_of_subset_of_card_le sub (by simpa [e] using le)]
        · constructor <;> simp [begins, Call.starts]
      · refine calls_within (I := fun _ => True) (fun c s e _ => ⟨supplies_calls hh hu salt c s ?_ fun _ _ _ => rfl,
          leaves_all (fun _ => trivial) _⟩)
          ((engine_asking (o := fun c => c.reads && !c.starts) (u := fun x => !begins x) ?_ _ i.1).mono (by rw [h]; rfl)) trivial
        · rintro c rfl
          refine taking_ind _ _ (J := fun _ => True) (M := fun _ p => p.Calls _ 0) (fun _ _ _ _ _ _ => leaves_all (fun _ => trivial) _)
            trivial (asks_reads (fun _ => rfl) fun j P p k => reading_zero fun u _ hu => ?_) ?_
          · cases k with
            | start => obtain ⟨_, rfl⟩ := hu; simp [newName]
            | _ => cases e
          · rintro _ _ _ _ _ _ rfl
            cases e
        · constructor <;> simp [begins, Call.starts, Call.reads]
    · refine decide_eq_false fun ⟨n, V, q, hn⟩ => ?_
      subst q
      obtain ⟨L, g, rfl⟩ := realStage_some e
      exact hn (d.2 ▸ i.2.1 j m L g)
  · refine leaves_map.2 (leaves_serve_result (P := fun r : x.Ans × Lodger kid => Grown (Listed kid) D (opens x).toNat r.2)
      (tenant_leaves i (fun _ => i) (fun y salt => ?_) x) _ _)
    refine leaves_mono (Label.leaves_and (leaves_serve_result (brief_asking (.inr y) i.1) _ _)
      (grown_serve (supplies_named salt) (engine_asking (u := begins) ?_ (.inr y) i.1) i.2)) fun r ⟨b, D', sub, le, n⟩ =>
        ⟨D', sub, le, b, n⟩
    constructor <;> simp [begins, Call.starts]

/-! ## Runs -/

def OfRun (x : Z.top.Other) : Prop := ∃ kid y, x = ⟨kid, .inr y⟩
variable (Z size) in
def runLabels (U : S.E.Sets) (W : Names S) : Finset Z.top.Other := univ.filter fun x => ∃ y ∈ W, ∃ j < size, ∃ V,
  x = ⟨y.1, Z.spot _ (.seed (y.1.J.digest y.2, (j : ℕ)) V)⟩ ∧ Z.lift (mat y.1) (Z.keyAt _ (.seed (y.1.J.digest y.2, (j : ℕ)) V)) = .inl U
theorem card_runLabels (U) (W : Names S) : #(runLabels Z size U W) ≤ size * #W := by
  haveI : Nonempty (Sets G.H Γ.f) := ⟨G.plus⟩
  refine (card_le_card (t := (range size ×ˢ W).image fun y => (⟨y.2.1, Z.spot _ (.seed (y.2.1.J.digest y.2.2, (y.1 : ℕ))
    (epsilon fun V => Z.lift (mat y.2.1) (Z.keyAt _ (.seed (y.2.1.J.digest y.2.2, (y.1 : ℕ)) V)) = .inl U))⟩ : Z.top.Other))
    fun x hx => ?_).trans (card_image_le.trans (by simp))
  obtain ⟨y, hy, j, l, V, rfl, e⟩ := (mem_filter.1 hx).2
  refine mem_image.2 ⟨(j, y), mem_product.2 ⟨mem_range.2 l, hy⟩, ?_⟩
  have := lift_inj ((epsilon_spec (p := fun V => Z.lift (mat y.1) (Z.keyAt _ (.seed (y.1.J.digest y.2, (j : ℕ)) V)) = .inl U)
    ⟨V, e⟩).trans e.symm)
  rw [Subtype.ext (map_injective _ (congrArg Subtype.val this))]
/-- A label of another step under the seed, outside the set. -/
def newRun (U : S.E.Sets) (W : Names S) : Z.Label (mat kid) → Bool
  | .inl _ => false
  | .inr y => decide (Z.lift _ y.1 = .inl U ∧ (⟨kid, .inr y⟩ : Z.top.Other) ∉ runLabels Z size U W)

theorem sparse_runs (small : ∀ A x y, (S.J A).order x = some y → y.r.attempts.length ≤ size) (U) {A : Attacker Z P RB} {n}
    (hA : A.Calls opening n) (cap strong) :
    Sparse (reads (B := B) (P := P) U (OfRun (Z := Z))) (size * n) (whole H C cap strong A) ∅ := by
  refine sparse_whole (I := fun _ D w => AllFine C size D w.1)
    (fun _ _ h x hx => let ⟨y, hy, k⟩ := (mem_filter.1 hx).2; mem_filter.2 ⟨mem_univ _, y, h hy, k⟩)
    (card_runLabels U) (fun _ _ _ _ h i j => (i j).mono h) (fun kid key x w W i => ?_) (fun kid key x w D i => ?_)
    (fun _ _ => ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => nomatch h⟩)
    hA cap strong
  · refine calls_store (w := newRun (size := size) U W) (calls_streamed fun j l h => ?_) fun hh hu =>
      tenant_calls hh hu (fun y salt => ?_) (fun _ _ _ _ _ _ => rfl) x
    · obtain ⟨b, hb, out⟩ := of_decide_eq_true h
      obtain ⟨e, ⟨k, u, d⟩, rfl⟩ := reads_some U OfRun hb
      obtain ⟨rfl, d⟩ := Sigma.mk.inj_iff.1 d
      cases eq_of_heq d
      exact decide_eq_true ⟨e, out⟩
    · refine calls_within (I := fun _ => True) (fun c s e _ => ⟨supplies_calls hh hu salt c s
        (fun _ _ => (Prog.Calls.none _ 0).of_le (by rintro (_ | _) h <;> cases h)) ?_, leaves_all (fun _ => trivial) _⟩)
        (fine_asking (small _) (.inr y) i).1 trivial
      rintro j u rfl
      refine decide_eq_false fun ⟨k, out⟩ => ?_
      obtain ⟨V, q⟩ := lift_seed k
      cases u <;> try cases q
      obtain ⟨r, m, l, lt, q⟩ := not_not.1 (of_decide_eq_false e)
      exact out (mem_filter.2 ⟨mem_univ _, ⟨kid, r⟩, (mem_filter.1 m).2, l, lt, _, q ▸ rfl, q ▸ k⟩)
  · exact leaves_map.2 (leaves_serve_result
      (P := fun r : x.Ans × Lodger kid => Grown (fun D (w : Lodger kid) => AllFine C size D w.1) D (opens x).toNat r.2)
      (tenant_leaves i (fun _ => i) (fun y salt => leaves_serve_result (fine_asking (small _) (.inr y) i).2 _ _) x) _ _)
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Long
