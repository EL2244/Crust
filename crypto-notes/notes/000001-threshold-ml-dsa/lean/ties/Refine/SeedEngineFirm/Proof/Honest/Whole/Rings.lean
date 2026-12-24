import Refine.SeedEngineFirm.Proof.Honest.Whole.Steady
import Refine.SeedEngineFirm.Proof.Honest.Check
/-! # The ring of a test, with its laws -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngine.Batch.Check (ListOn)
open Slots (Claims TestOk)
open Round (Lens lensK lensF lensP lensZ)
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P Q : Plan} {t : Test} {mk : Claims R → Spread}

/-- Vectors of the whole ring, read as lists. -/
structure Reads (P : Plan) (ring : Batch.Ring) (C : Field R T) (pt slot : ℕ → R) : Prop where
  back : ∀ l, C.values (C.wrap l) = l
  there : ∀ l, (C.wrap l).There
  add : ∀ a b, (C.wrap a).add (C.wrap b) = C.wrap (List.zipWith (· + ·) a b)
  neg : ∀ a, (C.wrap a).neg = C.wrap (a.map (- ·))
  lists : ∀ {c s U d y v}, 0 < c → Shared P ring c s U d y v → (∀ j ∈ members U, y j = C.wrap (C.values (y j))) ∧
    (C.values v).length = c ∧ ListOn pt slot U s d (fun j => C.values (y j)) (C.values v)
  shared : ∀ {s U d Y V}, ListOn pt slot U s d Y V → Shared P ring V.length s U d (fun j => C.wrap (Y j)) (C.wrap V)
theorem reads_of {ring} (h : Valid P.terms) (f : Pair.Free ring) (L : Lens P ring R) (e1 : L.val = C.values) (e2 : L.wrap = C.wrap) (e3 : L.pt = pt)
    (e4 : L.sl = slot) (back : ∀ c s U d y v, Values ring c v → (∀ j ∈ members U, (y j).Has ring c) →
      (∀ i < c, Batch.OnCurve pt (slot s) U d (fun j => (C.values (y j)).getD i 0) ((C.values v).getD i 0)) → Shared P ring c s U d y v) :
    Reads P ring C pt slot := by
  have hm : Degree (deg P) := (degree_of h).1
  subst e3 e4
  rw [← e1] at back
  refine ⟨?_, ?_, ?_, ?_, fun {c s U d y v} hc a => ?_, fun {s U d Y V} a => ?_⟩ <;> simp only [← e1, ← e2]
  exacts [L.back, fun _ => (L.wrap_has rfl).there, L.add, L.neg, by
    have has j hj := (L.has ..).1 (L.points_have (j := j) (Round.free_ne f).2 hc a hj)
    have hv := (Round.Values.told (m := deg P) a.1 (Round.placed_ok (.inl f))).has hm
    have lv := ((L.has ..).1 hv).2
    exact ⟨fun j hj => (has j hj).1, lv, fun j hj => (has j hj).2.trans lv.symm, L.curve hv a⟩,
    back _ _ _ _ _ _ (Round.values_of hm (Pair.told_of_has f (L.wrap_has rfl))) (fun j hj => L.wrap_has (a.1 j hj)) fun i _ => by
      simpa only [L.back] using a.2 i]

/-- What the proofs use of the ring of the test t. -/
structure Ringed (P : Plan) (t : Test) (C : Field R T) (pt slot : ℕ → R) (mk : Claims R → Spread) : Prop where
  ok : TestOk C P t
  sited : Track.Sited C pt slot P
  reads : Reads P t.ring C pt slot
  first : FirstIn C pt slot P t
  level : LevelIn C pt slot P t
  last : EndIn C pt slot P t
  inRing : ∀ X, InRing P t X ↔ X C pt slot
  words : ∀ Q, FirmOk Q → deg Q = deg P → ∀ c ∈ tallies Q, t ∈ c.tests.val → WordsIn C Q t
  addUp : ∀ Q c x y w i, deg Q = deg P → testAt Q c i = t → SumsIn Q c x y w i C mk → AddUp Q c x y w i
  spread : ∀ Q, deg Q = deg P → ∀ x, (∀ τ, Spread.first Q t x τ = (Slots.first C Q t x false τ 0).map (mk ·.1)) ∧ ∀ σ,
    (∀ l j, (mk σ).values Q t x l j = C.wrap (Slots.values C Q t σ x l j)) ∧ (∀ s, (mk σ).left Q x s = C.wrap [Slots.left C σ x s]) ∧
    ∀ l τ, (mk σ).fold Q t x l τ = (Slots.fold C Q t σ x l τ 0).map (·.1.map mk)
  held : ∀ l b σ, Spread.Held P t l b σ → ∃ τ, σ = mk τ
theorem ring_cases (h : FirmOk P) {c} (hc : c ∈ tallies P) (ht : t ∈ c.tests.val) :
    ∃ (R T : Type) (_ : CommRing R) (C : Field R T) (pt slot : ℕ → R) (mk : Claims R → Spread), Ringed P t C pt slot mk := by
  have r := Track.rules h ((h.tallies.2 c hc).tests t ht)
  have a := firstTracks P h c hc t ht
  have b := levelTracks P h c hc t ht
  have d := endCancels P h c hc t ht
  have w (Q) (F : FirmOk Q) c hc ht := commitWords Q F c hc t ht
  have v := h.terms
  have p : t.ring = .K ∨ t.ring = .F ∨ t.ring = .P26 ∨ ∃ n, t.ring = .L n := by
    generalize e : t.ring = ring at r
    cases ring <;> first | (simp; done) | exact absurd (e.symm.trans r.ring) (by simp [fieldP, Check.checkP])
  rcases p with e | e | e | ⟨n, e⟩ <;> simp only [e] at r a b d w
  · refine ⟨_, _, _, _, _, _, .k, r, Track.sitedK v, e ▸ reads_of v (.inr (.inl rfl)) (lensK v (.inl rfl)) rfl rfl rfl rfl
      fun _ _ _ _ _ _ a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).2, c⟩, a, b, d, fun X => by simp only [InRing, e],
      fun Q F _ => w Q F, fun Q c x y w i _ q s => by simpa only [AddUp, q, e] using s,
      fun Q _ x => ⟨fun τ => by simp only [Spread.first, e], fun σ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩, fun l b σ q => ?_⟩
    rcases σ with _ | _ | _ | ⟨_, _⟩ <;> cases b <;> first | exact ⟨_, rfl⟩ | exact q.elim | cases e.symm.trans q.1 | cases e.symm.trans q.1.choose_spec.1
  · refine ⟨_, _, _, _, _, _, .f, r, Track.sitedF v, e ▸ reads_of v (.inr (.inr (.inl rfl))) (lensF v) rfl rfl rfl rfl
      fun _ _ _ _ _ _ a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).2, c⟩, a, b, d, fun X => by simp only [InRing, e],
      fun Q F _ => w Q F, fun Q c x y w i _ q s => by simpa only [AddUp, q, e] using s,
      fun Q _ x => ⟨fun τ => by simp only [Spread.first, e], fun σ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩, fun l b σ q => ?_⟩
    rcases σ with _ | _ | _ | ⟨_, _⟩ <;> cases b <;> first | exact ⟨_, rfl⟩ | exact q.elim | cases e.symm.trans q.1 | cases e.symm.trans q.1.choose_spec.1
  · refine ⟨_, _, _, _, _, _, .p, r, Track.sitedP v, e ▸ reads_of v (.inr (.inr (.inr (.inl (.inr rfl))))) (lensP v) rfl rfl rfl rfl
      fun _ _ _ _ _ _ a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).2, c⟩, a, b, d, fun X => by simp only [InRing, e],
      fun Q F _ => w Q F, fun Q c x y w i _ q s => by simpa only [AddUp, q, e] using s,
      fun Q _ x => ⟨fun τ => by simp only [Spread.first, e], fun σ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩, fun l b σ q => ?_⟩
    rcases σ with _ | _ | _ | ⟨_, _⟩ <;> cases b <;> first | exact ⟨_, rfl⟩ | exact q.elim | cases e.symm.trans q.1 | cases e.symm.trans q.1.choose_spec.1
  · have := h.rings.1
    refine ⟨_, _, _, _, _, _, .l n.val, r.2.2, Track.sitedL v r.2.1, e ▸ reads_of v (.inr (.inr (.inr (.inr ⟨n, rfl, r.2.1, by omega⟩))))
      (lensZ v r.2.1 (.inr rfl)) rfl rfl rfl rfl fun _ _ _ _ _ _ a b c => ⟨a, fun j hj => by rw [(b j hj).1]; exact (rfl : n.val = n.val), fun j hj => (b j hj).2, c⟩,
      a, b, d, fun X => by simp only [InRing, e], fun Q F q => q ▸ w Q F, fun Q c x y w i q' q s => by simpa only [AddUp, q, e, q'] using s,
      fun Q q x => ⟨fun τ => by simp only [Spread.first, e, q], fun σ => ⟨fun _ _ => by simp only [Spread.values, q]; rfl,
        fun _ => by simp only [Spread.left, q]; rfl, fun _ _ => by simp only [Spread.fold, q]⟩⟩, fun l b σ q => ?_⟩
    rcases σ with _ | _ | _ | ⟨_, _⟩ <;> cases b <;> first | exact q.elim | cases e.symm.trans q.1 | skip
    obtain ⟨⟨a, ea, rfl⟩, -⟩ := q
    cases e.symm.trans ea
    exact ⟨_, rfl⟩
theorem ring_at (h : FirmOk P) {z} (r : IsRing P z) : ∃ (R T : Type) (_ : CommRing R) (C : Field R T) (pt slot : ℕ → R) (mk : Claims R → Spread),
    Ringed P (testAt P z.1 z.2) C pt slot mk := ring_cases h (bang_mem r.1) (bang_mem (by simpa [ringsOf] using r.2))

/-! ## A level and a place of Open, on lists -/
theorem two_f (F : FirmOk P) : 2 * P.terms.f.val < (members (preparers P)).card := F.parties.2.2.1
theorem curve_through {x : ℕ → R} {a : R} {S : ℕ} (hx : ∀ i ∈ members S, ∀ j ∈ members S, i ≠ j → IsUnit (x i - x j)) (y : ℕ → R) :
    Batch.OnCurve x a S ((members S).card - 1) y (∑ j ∈ members S, weight x a S j * y j) :=
  ⟨_, SeedEngine.Interp.natDegree_through x _ y, SeedEngine.Interp.eval_through .., fun _ hj =>
    SeedEngine.Interp.eval_through_node x _ hx y hj⟩
/-- What is handed in, less the mask M, shows G less the value of the mask, and the mask plus this reply shares G. -/
theorem level_lists (B : Ringed P t C pt slot mk) (F : FirmOk P) {Y M : ℕ → List R} {G μ : List R} (hM : AllOn pt slot P 0 M μ) (lG : G.length = μ.length)
    (lY : ∀ j, (Y j).length = μ.length) (sum : ∀ m, ∑ j ∈ members (preparers P), C.weight P.terms (preparers P) j 0 * (Y j).getD m 0 = G.getD m 0) :
    let e := C.wrap (List.zipWith (· + ·) G (μ.map (- ·)))
    Shared P t.ring μ.length 0 (preparers P) ((members (preparers P)).card - 1) (fun j => (C.wrap (Y j)).sub (C.wrap (M j))) e ∧
      AllOn pt slot P 0 (fun j => C.values ((C.wrap (M j)).add e)) G := by
  have card := two_f F
  have neg (l : List R) (i) : (l.map (- ·)).getD i 0 = -l.getD i 0 := getD_map0 _ neg_zero l i
  have ge (i) := getD_zip (· + ·) (add_zero _) (a := G) (b := μ.map (- ·)) (by simp [lG]) i
  refine ⟨?_, fun j hj => by simp [B.reads.add, B.reads.back, hM.1 j hj, lG], fun i => ?_⟩
  · have := B.reads.shared (s := 0) (U := preparers P) (d := (members (preparers P)).card - 1) (Y := fun j => List.zipWith (· + ·) (Y j) ((M j).map (- ·)))
      (V := List.zipWith (· + ·) G (μ.map (- ·))) ⟨fun j hj => by simp [lY, hM.1 j hj, lG], fun i => ?_⟩
    · simpa only [Vec.sub, B.reads.neg, B.reads.add, List.length_zipWith, lG, List.length_map, min_self] using this
    refine ((curve_through (fun a ha b hb => B.sited.points a (lt_of_member B.ok.plan.2.1 ha) b (lt_of_member B.ok.plan.2.1 hb))
      fun j => (Y j).getD i 0).add ((hM.2 i).mono (by omega)).neg).congr (fun j hj => ?_) ?_
    · rw [getD_zip _ (add_zero _) (by simp [lY, hM.1 j hj]), neg]
    · rw [ge, neg, ← sum i]; simp only [B.sited.weight]
  · refine ((hM.2 i).add (.const _ _ _ _ (G.getD i 0 + -μ.getD i 0))).congr (fun j hj => ?_) (by ring)
    simp only [B.reads.add, B.reads.back]
    rw [getD_zip _ (add_zero _) (by simp [hM.1 j hj, lG]), ge, neg]
/-- The values that the points of wire w in the table give in slot 0. -/
def interp (C : Field R T) (P : Plan) (A : Table) (w : ℕ) : Vec := C.wrap ((List.range (node P w).count.val).map fun i =>
  ∑ j ∈ members (preparers P), C.weight P.terms (preparers P) j 0 * (C.values (A.points j w)).getD i 0)
theorem interp_eq (B : Ringed P t C pt slot mk) (F : FirmOk P) {A : Table} {w G} (h : AllOn pt slot P 0 (fun j => C.values (A.points j w)) G)
    (l : G.length = (node P w).count.val) : C.values (interp C P A w) = G := by
  rw [interp, B.reads.back]
  refine list_ext (by simp) l fun i hi => ?_
  rw [Bridge.getD_range _ hi]
  exact Track.interp B.sited B.ok (h.2 i) (by have := two_f F; omega)

end Refine.SeedEngineFirm.Honest.Whole
