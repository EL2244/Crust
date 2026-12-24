import Aggregate.Circuit.Proof.Fidelity.Built
import Aggregate.Circuit.Proof.Fidelity.BuiltParts
import Aggregate.Circuit.Proof.Fidelity.BuiltPlay
import Aggregate.RingForm.Proof.Called
import Aggregate.RingForm.Proof.Pinned
open Aggregate.Iop.Entries Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Inner Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

/-!
# What registration and the outer relation give at the ring form's pinned systems

The proofs follow those for the module form, on the systems for the ring digest.
-/

open Classical Finset

namespace Aggregate.RingForm.Pinned
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Placement Aggregate.Iop.Fidelity.Built
open Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fidelity.Pinned (Rest kind made rekey names)
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] System.whole

theorem fields {Nw : ℕ} (G : Fixed Nw) (Y : KeyLists.Form Nw) (file P sol) :
    let F := KeyLists.pinned (atFiles file P G) Y sol
    F.absent = G.absent ∧ F.eA = G.eA ∧ F.root = G.root ∧ F.dig = G.dig := by
  have a : ∀ (G : Fixed Nw) c d, let F : Fixed Nw := { G with rows := c, ext := d }
      F.absent = G.absent ∧ F.eA = G.eA ∧ F.root = G.root ∧ F.dig = G.dig :=
    fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  have b : ∀ (G : Fixed Nw) c d, let F : Fixed Nw := { G with Ms := c, clear := d }
      F.absent = G.absent ∧ F.eA = G.eA ∧ F.root = G.root ∧ F.dig = G.dig :=
    fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  have a' : let F := KeyLists.pinned (atFiles file P G) Y sol; let H := atFiles file P G
      F.absent = H.absent ∧ F.eA = H.eA ∧ F.root = H.root ∧ F.dig = H.dig := a (atFiles file P G) _ _
  have b' : let H := atFiles file P G
      H.absent = G.absent ∧ H.eA = G.eA ∧ H.root = G.root ∧ H.dig = G.dig := b G _ _
  exact ⟨a'.1.trans b'.1, a'.2.1.trans b'.2.1, a'.2.2.1.trans b'.2.2.1, a'.2.2.2.trans b'.2.2.2⟩

theorem short_of {name file b y y₀ x pin L} (H : Has name file b y y₀ x pin L) (hs : Rec.small b = true)
    {p : Play Rest} (hy : p.y = made (name b) y (rekey x y.c.vk) pin L) {l} (hl : p.y.whole.1.1[p.c]? = some l) :
    Short p l := by
  have hw : p.y.whole = All.wholeRing ops Q.limb y {} := hy ▸ H.whole
  unfold Rec.small at hs
  rw [H.circuit.1] at hs
  dsimp only [Rec.whole] at hs
  rw [← hw] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨a, b'⟩, c⟩, d⟩ := hs.2 l (List.mem_of_getElem? hl)
  have e : (p.y.ran (Shown.unit p.u) p.σ l.left).opened =
      (l.left.rest.1.opened ++ l.left.rest.1.rest.opened).map (Paths.Opn.read p.σ) := by
    rw [hy, List.map_append]; rfl
  have f : (p.y.ran (Shown.unit p.u) p.σ l.left).last = view (Shown.unit p.u) p.σ l.left.rest.2.2.2 := by
    rw [hy]; rfl
  refine ⟨hl, shortPath_iff a, f ▸ shortLog_view b', by rw [e, List.length_map]; exact c,
    fun o ho => ?_, shortLog_view hs.1⟩
  rw [e] at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact (shortPath_iff (d o' ho')).map _

/-- A system has the class of its size under the key of this form. -/
theorem kind_of {name file} (hT : Tabled file) {b : ℕ} (hb : b ∈ Rec.bytes) {y} (hy : y ∈ system name file b) :
    y ∈ systems name file ∧ ∃ x ∈ classes, ∃ v, y.kind = kind (rekey x v) ∧ x.c.n = y.pinned.ln := by
  obtain ⟨y', y₀, x, p, L, h⟩ := has_of name file hT hb
  refine ⟨List.mem_filterMap.2 ⟨b, hb, hy⟩, x, h.cls.1, y'.c.vk, ?_⟩
  obtain rfl : y = _ := Option.some.inj (hy.symm.trans h.system)
  exact ⟨rfl, (congrArg (·.n) h.cls.2.2.2.2.2.2).symm⟩

/-- A record that holds the calls of registration holds the commitments, the root and the registered rows. -/
theorem called {Nw : ℕ} {F₀ F : Fixed Nw} {file} (hT : Tabled file) (hk : Set.InjOn (names F₀) {b | b ∈ Rec.bytes})
    (hN : 16335 ≤ Nw) {b : ℕ} (hb : b ∈ Rec.bytes) {y} (hy : y ∈ system (names F₀) file b) {l : Lst} {ps : List Vals}
    {σ : Salt} {D : Compressed.DB (Oracle.Cell Shown.sorts) Shown.sorts.Val} (hn : y.pinned.ln = (Entries.classOf l.length).ln)
    (hl : ¬ Refuses l) (h1 : F.absent = F₀.absent) (h2 : F.eA = F₀.eA) (h3 : F.root = (built limbs F₀).root)
    (hA : ∀ c ∈ regCells limbs F₀ (l.map Prod.fst) ps σ, Agrees limbs D c) :
    Called F (systems (names F₀) file) doms D l ps (build F 0x77 l ps σ) (Entries.classOf l.length) y
      (regCall limbs F₀ (l.map Prod.fst) ps σ) (fun t => (tree F₀ (l.map Prod.fst) ps σ t).rows) := by
  obtain ⟨hys, x, hx, v, e, n⟩ := kind_of hT hb hy
  exact called_key h1 h2 h3 (ok_tabled pinned_tables _ file hT hk).1 hys hx e (n.trans hn) hN hl hA

/-- Where the outer relation holds, the native runs of inner proof `c` and of the fold meet the rules of the game and the
rows of the circuit, and the statement of that proof has the entry's bitmap and the words of the witness. -/
theorem passes {Nw : ℕ} (F₀ : Fixed Nw) (file P) (sol : Solver) :
    let F₁ := atFiles file P (built limbs F₀)
    let F := KeyLists.pinned F₁ (KeyLists.each F₁) sol
    let ys := systems (names F₀) file
    ∀ (l : Lst) ps σ (z : Bundle (KeyLists.each F)) c ce,
    let keys := l.map Prod.fst
    let com := build F 0x77 l ps σ
    16335 ≤ Nw → Passed file P → Set.InjOn (names F₀) {b | b ∈ Rec.bytes} → ¬ Refuses l →
    Passes F (KeyLists.each F) com z → c < (KeyLists.each F).k z.cls →
    ∃ y ∈ system (names F₀) file z.cls.val, y ∈ ys ∧ y.pinned.ln = (Entries.classOf l.length).ln ∧ ∀ ch,
      let q := play F l ps com z c ce y (Tie.placement (P z.cls.val) y.whole.2)
        (regCall limbs F₀ keys ps σ) (fun t => (tree F₀ keys ps σ t).rows) ch ch
      let p := chained q
      let A := regCells limbs F₀ keys ps σ ++ playCells p
      let D := asked limbs A
      let s := y.pinned
      (Ruled ys doms F.eA D p ∧ Shown.Meets p ∧ Shown.Recorded doms D p ∧
        ClaimFold.Holds (MessageClaim.table s.MU s.M s.ln s.k s.key fun j =>
          MessageClaim.word ((p.msgList j).map Subtype.val)) (Fold.acc limbs embAlg p.σ (s.MU + s.M + 6))) ∧
      p.digested.l.bm = (z.nm c).1.bm ∧
      (∀ k < 16, ∀ x, p.digested.l.clear k x = (Top.clearAt k x).elim 0 fun _ => clearOf F z.cls z.W c k x) ∧
      (∃ lf, Short q lf) ∧ A.length ≤ 2 ^ 25 := by
  intro F₁ F ys l ps σ z c ce keys com hN hP hk hl hp hc
  have hW := witness_of F₁ sol com z hp
  obtain ⟨⟨hb, hsh, -, hmax⟩, hnm, -⟩ := id hp
  have hbb := mem_bytes hb
  have hT := tabled file hP
  have hn := (build_reads Nw F 0x77 l ps σ hN (by norm_num) hl).1
  obtain ⟨y, hy, H⟩ := hosts Nw (built limbs F₀) file P sol z.cls hP (by rw [table_eq _ F]; exact hb)
  have ok := (ok_tabled pinned_tables (names F₀) file hT hk).1
  obtain ⟨y', y₀, x, pin, L, Hs⟩ := has_of (names F₀) file hT hbb
  rw [names_built] at hy
  have hy : system (names F₀) file z.cls.val = some y := hy
  have hys : y ∈ ys := (kind_of hT hbb hy).1
  have hm : y = made (names F₀ z.cls.val) y' (rekey x y'.c.vk) pin L := Option.some.inj (hy.symm.trans Hs.system)
  obtain ⟨-, -, s3, s4, -⟩ := H.sizes
  rw [hn] at hsh hmax
  have hck : c < y.pinned.k := s3 ▸ hc
  obtain ⟨lf, hlf⟩ : ∃ lf, y.whole.1.1[c]? = some lf :=
    ⟨_, List.getElem?_eq_getElem (whole_length y ▸ hck)⟩
  have hln : y.pinned.ln = (Entries.classOf l.length).ln := hsh ▸ s4
  refine ⟨y, hy, hys, hln, fun ch => ?_⟩
  intro q p A D s
  have sh := short_of Hs (hP _ hbb).2.2 (p := q) hm hlf
  have hk4 : y.pinned.k ≤ 4 := by
    have := (ok.systems y hys).1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  obtain ⟨f1, f2, f3, f4⟩ := fields (built limbs F₀) (KeyLists.each F₁) file P sol
  have hat : y.kind.clearAt = Top.clearAt := by rw [hm]; rfl
  have C := called (F := F) (D := D) (ps := ps) (σ := σ) hT hk hN hbb hy hln hl
    (f1.trans (built_fields _ _).1) (f2.trans (built_fields _ _).2) f3 fun c hc => agrees_asked (List.mem_append_left _ hc)
  rw [← hsh] at C
  have r := End.parts_of F (ce := ce) (leaf := p.inner) (fold := p.fold) hn hys
    (ok.systems y hys).2.2.1 H hp hW hc C (fun j hj => ?_)
    (recorded_of sh fun c hc => agrees_asked (List.mem_append_right _ hc))
  · refine ⟨r.1, r.2.1, fun k hk16 i => ?_, ⟨lf, sh⟩, ?_⟩
    · cases ha : Top.clearAt k i with
      | none =>
        have e : p.y.kind.clearAt k i = none := (congrFun (congrFun hat k) i).trans ha
        simp only [Play.digested, Ran.Class.head, InnerGame.Head.on, e, Option.elim_none]
      | some a =>
        exact (End.clear_of H p rfl rfl rfl rfl hlf k hk16 i (by rw [hat, ha]; exact Option.some_ne_none a)).trans
          (End.inner_clear F z c k i)
    · have a := regCells_length limbs F₀ keys ps σ (by simpa [keys] using hmax)
      have b := playCells_length sh hk4
      rw [List.length_append]
      exact (Nat.add_le_add a b).trans (by norm_num)
  · obtain ⟨q₁, q2, q3⟩ := hnm j (s3 ▸ hj)
    refine (digest_of C.salt.1 q3 ?_ F₀ (List.mem_append_right _ ?_)).trans (by rw [← f4]; rfl)
    · have h1 : #(z.nm j).1.bm ≤ 2 ^ ((KeyLists.each F).shape z.cls).ln - 16 := q₁.2.2.2
      have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (index_class.1 _ hmax).2.1
      rw [hsh] at h1; omega
    · rw [cells_eq (p := p) hlf]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

end Aggregate.RingForm.Pinned
