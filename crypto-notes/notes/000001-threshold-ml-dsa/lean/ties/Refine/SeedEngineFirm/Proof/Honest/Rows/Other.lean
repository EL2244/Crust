import Refine.SeedEngineFirm.Proof.Honest.Rows.Reads
import Refine.SeedEngineFirm.Proof.Honest.Rows.Runs
/-! # The words of the holder and the messages in the shadow -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
open Vectors (IsBundle Pointed)
variable {R : Type} [CommRing R] {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {d r i : ℕ} {l : Load}
  {mg : ℕ → Bytes} {check : Option ℕ} {w w' v v' : Making}

/-- An honest run x, the memories of its two mirrors, and its digests up to round d. -/
structure Ctx (aes : Cipher) (k : keys.Keys) (x : Member) (G H : Mem) (vs : Slice (Array U8 64#usize)) (d : ℕ) : Prop where
  W : Words64
  L : Live k x
  past : Past aes k x
  pure : Pure aes k x x.mem
  once : Once x
  rowed : Rowed x.plan
  stands : ∃ s, Stands x.plan s x.mem
  split : Split x ⟨x.plan, false, G⟩ ⟨x.plan, true, H⟩
  views : vs.val.map (bytes ·.val) = x.views.take (d + 1) ∧ d < x.views.length
/-- The scenes of the holder and of the shadow. -/
def hold (aes : Cipher) (k : keys.Keys) (x : Member) (G : Mem) (vs : Slice (Array U8 64#usize)) (mg : ℕ → Bytes) (check : Option ℕ) : Scene :=
  ⟨x.plan, G, x.me, vs, mg, some fun r n => let y := vs.val.map (bytes ·.val)
    wordOf aes k (wordLabel y[0]! r y[r - 1]!) (preparers x.plan) (asks x.plan r) n x.me, check⟩
def shade (x : Member) (H : Mem) (vs : Slice (Array U8 64#usize)) (check : Option ℕ) : Scene := ⟨x.plan, H, x.me, vs, (x.sent.getD · []), none, check⟩
theorem point_exists {m} (hm : Degree m) (h : Pointed m l) (z : ∀ n, l.ring = .Z n → n.val = 17) : ∃ (R : Type) (_ : CommRing R), Nonempty (Point m l.ring R) := by
  rcases h.ring with (e | e | e) | ⟨n, e, p, -⟩ <;> rw [e]
  exacts [⟨_, _, ⟨onK hm⟩⟩, ⟨_, _, ⟨onQ hm⟩⟩, ⟨_, _, ⟨onS hm⟩⟩, ⟨_, _, ⟨onZ hm n p (by rw [z n e]; omega)⟩⟩]
theorem wire_ring {P : Plan} {p} (F : Framed P) (hp : p < P.steps.val.length) {a} (ha : a ∈ wiresOf (step P p)) : (node P a).ring = (step P p).ring := by
  have ⟨_, _, _, _, _, _, _, _, d, e, pa, _, ma, _, _, f, _⟩ := F.steps p hp
  simp only [wiresOf, dotWires, nats, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at ha
  rcases ha with ((⟨u, hu, ha⟩ | ⟨u, hu, ha⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact (d u hu).1.2.2.2.2.2.1
    cases q : (step P p).inner <;> simp only [q, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at ha
    · exact ha ▸ ((d u hu).2.2.2 q).2.1
    · rw [(e _ q).2.1]
      rcases ha with rfl | rfl
      exacts [(e _ q).2.2.1.2.2.2.2.2.1, (e _ q).2.2.2.2.1]
  · rcases List.mem_append.1 ha with ha | ha
    · exact ((f u hu).1.2.2 a ha).2.1
    · obtain ⟨z, hz, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨_, b, c⟩ := (f u hu).1.1 z (by simpa using hz)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact c.elim (·.2.2.2.1) (·.2.2.2.2.1)
      · exact List.mem_singleton.1 ha ▸ b.2.1
  exacts [(ma u hu).1.2.1, (pa.2 u hu).2.2.2.2.1.2.1]

namespace Ctx
variable (C : Ctx aes k x G H vs d)
include C
theorem typed : Typed x.plan x.mem.points ∧ Typed x.plan G.points ∧ Typed x.plan H.points :=
  let ⟨_, S⟩ := C.stands; let ⟨⟨_, a⟩, _, b⟩ := C.split.typed
  ⟨fun _ h t => (held_has S h t).1, fun _ h t => mirror_has a h t, fun _ h t => mirror_has b h t⟩
theorem three {u} (a : (x.mem.points u).There) (b : (G.points u).There) : (H.points u).There ∧ (G.points u).add (H.points u) = x.mem.points u :=
  ⟨(C.split.points u).1.1 b, (C.split.points u).2 b a⟩
theorem view (h : r ≤ d) : (vs.val.map (bytes ·.val))[r]! = x.views[r]! :=
  C.views.1 ▸ (view_at (List.take_prefix _ _) (by have := C.views.2; simp; omega)).symm
theorem sent_lt (h : r ≤ d) : r < x.sent.length := by have := C.views.2; have := C.L.views; rcases C.L.stage with c | c <;> omega
variable (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hl : l ∈ loads x.plan r)
include h1 h2 hl
theorem feeds {Y} (T : Typed x.plan Y) (n : ¬ IsWholeRing l.ring) (t : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (Y u).There) :
    ∀ a ∈ l.places x.plan, (step x.plan a.1).form.isSome ∧ Feeds (ring := l.ring) Y (step x.plan a.1) := fun a ha => by
  obtain ⟨-, b, -, c⟩ := load_places C.L.firm C.L.run h1 h2 hl ha
  have f := (C.rowed _ (step_mem b)).1.resolve_left (c ▸ n)
  exact ⟨f, c ▸ (place_feeds C.L.firm C.L.run T b f (t a ha)).1⟩
theorem inside (A : Point (deg x.plan) l.ring R) (t : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (x.mem.points u).There) :
    ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), ∀ y ∈ A.un (x.mem.points u), y ∈ A.S := fun a ha u hu => by
  obtain ⟨-, b, -, c⟩ := load_places C.L.firm C.L.run h1 h2 hl ha
  obtain ⟨s, S⟩ := C.stands
  have lt := wires_lt C.L.firm.toFramed b hu
  have e := (wire_ring C.L.firm.toFramed b hu).trans c
  exact A.typed _ _ _ (e ▸ S.point lt) (C.typed.1.has C.L.firm ⟨lt, e, rfl⟩ (t a ha u hu) fun n z => (((online_of C.L.firm C.L.run).places _ b).2 n (c.trans z)).2)
omit hl in
/-- The message of round r, cut into its vectors and its tail. -/
theorem message (hr : r < x.sent.length) : ∃ hd rest, let all := loads x.plan r; let ws := wordsAt aes k x.plan x.views x.me r
    (∀ i ≤ all.length, (x.sent.getD r []).drop (loadAt all i x.me) = (all.drop i).flatMap (vecOf x.plan x.mem.points hd x.me ws) ++ rest) ∧
    (∀ l ∈ all, l.senders.testBit x.me → (vecOf x.plan x.mem.points hd x.me ws l).length = l.bytes ∧ ∀ a ∈ l.places x.plan,
      (∀ u ∈ wiresOf (step x.plan a.1), (x.mem.points u).There) ∧ ((step x.plan a.1).form = none → Handing x.plan x.mem x.views x.me a.1 (hd a.1))) ∧
    ∀ c ∈ revealIn x.plan r, Entry x.plan x.mem x.views x.me c ((wordsAt aes k x.plan x.views x.me (r - 1)).drop (worded x.plan (r - 1)).length) rest := by
  obtain ⟨-, -, hd, rest, e, a, b⟩ := C.past.sent r h1 hr
  have F := C.L.firm
  have t (l) (hl : l ∈ loads x.plan r) (s : l.senders.testBit x.me) (u) (hu : u ∈ l.places x.plan) := let ⟨b1, _, b3, _⟩ := load_places F C.L.run h1 h2 hl hu
    a _ b1 (by rwa [Sends, b3])
  have len (l) (hl : l ∈ loads x.plan r) (s : l.senders.testBit x.me) :
      (vecOf x.plan x.mem.points hd x.me (wordsAt aes k x.plan x.views x.me r) l).length = l.bytes := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hl
    rw [← bang hi] at e
    by_cases n : IsWholeRing l.ring
    · obtain ⟨_, _, -, -, -, q, -⟩ := whole_reads F C.L.run h1 h2 hi e s rfl C.typed.1 n (t l hl s)
      exact q
    obtain ⟨pt, z⟩ := pointed_run F C.L.run h1 h2 hl n
    obtain ⟨R, _, ⟨A⟩⟩ := point_exists F.toFramed.degree pt fun n e => (z n e).1
    have f := C.feeds h1 h2 hl C.typed.1 n fun u hu => (t l hl s u hu).1
    obtain ⟨_, -, q, -⟩ := flat_reads C.W F C.L.run h1 h2 hi e s C.L.me.2.1 rfl A n (fun u hu => (f u hu).1)
      (terms_at F C.L.run h1 h2 hl A.toFlat fun u hu => (f u hu).2).2 (sumAt_mem A (C.inside h1 h2 hl A fun u hu => (t l hl s u hu).1))
    exact q
  refine ⟨hd, rest, fun i _ => ?_, fun l hl s => ⟨len l hl s, t l hl s⟩, b⟩
  rw [List.getD_eq_getElem _ _ hr, ← bang hr, e]
  refine cut_flat (fun l hl => ?_) rest i
  split
  exacts [len l hl ‹_›, by rw [vecOf, if_neg ‹_›]; rfl]
omit hl
variable (hd : r ≤ d) (hi : i < (loads x.plan r).length) (el : (loads x.plan r)[i]! = l) (sd : l.senders.testBit x.me)
include hd hi el sd
/-- What both scenes read for vector i: the weighted word, and the bytes of the vector. -/
theorem others {a b} (e : Gets ((hold aes k x G vs mg check).other r i) w a w') (e' : Gets ((shade x H vs check).other r i) v b v') :
    w' = w ∧ v' = v ∧ ∃ hd, let ws (n) := wordOf aes k (wordLabel x.views[0]! r x.views[r - 1]!) (preparers x.plan) (asks x.plan r) n x.me
      let lanes := ((l.places x.plan).map fun a => cnt x.plan a.1).sum
      let y := vecOf x.plan x.mem.points hd x.me (wordsAt aes k x.plan x.views x.me r) l
      (∀ a ∈ l.places x.plan, (∀ u ∈ wiresOf (step x.plan a.1), (x.mem.points u).There) ∧
        ((step x.plan a.1).form = none → Handing x.plan x.mem x.views x.me a.1 (hd a.1))) ∧
      a = (if IsWholeRing l.ring then l.word.elim (.zero l.ring l.count) fun n => weighedWord x.plan.terms l.ring lanes l.senders x.me (ws n)
        else wordPart x.plan l x.me ws) ∧
      ∃ u, b = u.neg ∧ (if IsWholeRing l.ring then decode l.ring lanes y else takeBundle (deg x.plan) l y) = some u := by
  obtain ⟨hd', rest, cut, f, -⟩ := C.message h1 h2 (C.sent_lt hd)
  obtain ⟨len, f⟩ := f l (el ▸ bang_mem hi) sd
  simp only [Scene.other, hold, shade, el, C.view (Nat.zero_le d), C.view (show r - 1 ≤ d by omega)] at e e'
  obtain ⟨ea, rfl⟩ := gets_pure e
  obtain ⟨y, u, e1, e2⟩ := gets_bind e'
  obtain ⟨z, e3, rfl⟩ := gets_map e2
  obtain ⟨e4, rfl⟩ := gets_except e3
  unfold Scene.bytesIn at e1
  split at e1
  swap
  · exact (gets_throw e1).elim
  obtain ⟨rfl, rfl⟩ := gets_pure e1
  dsimp only at e4
  rw [cut i hi.le, List.drop_eq_getElem_cons hi, ← bang hi, el, List.flatMap_cons, List.append_assoc, Nat.add_sub_cancel_left, List.take_left' len] at e4
  refine ⟨rfl, rfl, hd', f, ?_, z, rfl, e4⟩
  rw [ea]
  split <;> rfl
/-- A vector of points: the word V at the holder, and minus the term and the word in the shadow. -/
theorem flat_other (A : Point (deg x.plan) l.ring R) (n : ¬ IsWholeRing l.ring) {a b} (e : Gets ((hold aes k x G vs mg check).other r i) w a w')
    (e' : Gets ((shade x H vs check).other r i) v b v') : w' = w ∧ v' = v ∧
      (∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (x.mem.points u).There) ∧ ∃ V, A.At l.count a V ∧ A.At l.count b fun i =>
        -(sumAt A.toFlat x.plan x.mem.points l x.me (fun p i => flatAt A.toFlat x.mem.points (step x.plan p) i +
          (dotOf A.toFlat x.mem.points (step x.plan p)).getD i 0) i + V i) := by
  obtain ⟨a1, a2, hd', t, rfl, u, rfl, q⟩ := C.others h1 h2 hd hi el sd e e'
  have hl : l ∈ loads x.plan r := el ▸ bang_mem hi
  have f := C.feeds h1 h2 hl C.typed.1 n fun u hu => (t u hu).1
  obtain ⟨V, v1, -, z, v2, v3⟩ := flat_reads (hd := hd') C.W C.L.firm C.L.run h1 h2 hi el sd C.L.me.2.1 rfl A n (fun u hu => (f u hu).1)
    (terms_at C.L.firm C.L.run h1 h2 hl A.toFlat fun u hu => (f u hu).2).2 (sumAt_mem A (C.inside h1 h2 hl A fun u hu => (t u hu).1))
  rw [if_neg n] at q ⊢
  obtain rfl := Option.some.inj (q.symm.trans v2)
  exact ⟨a1, a2, fun u hu => (t u hu).1, V, v1, v3.neg⟩
end Ctx
/-- What waits for place p of a check: both parts add up to minus the weighted value less its mask. -/
def Rest (x : Member) (p : ℕ) (a b : Vec) : Prop := let s := step x.plan p
  a.Has s.ring s.count.val ∧ b.Has s.ring s.count.val ∧ ∃ y, Handing x.plan x.mem x.views x.me p y ∧ (∀ u ∈ s.mask, (x.mem.points u.val).There) ∧
    a.add b = ((masked x.mem.points s y).scale (weightsAt x.plan.terms s.senders.val x.me s.slot.val)).neg
theorem Ctx.whole_other (C : Ctx aes k x G H vs d) (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hd : r ≤ d) (hi : i < (loads x.plan r).length)
    (el : (loads x.plan r)[i]! = l) (sd : l.senders.testBit x.me) (n : IsWholeRing l.ring) {a b} (e : Gets ((hold aes k x G vs mg check).other r i) w a w')
    (e' : Gets ((shade x H vs check).other r i) v b v') : w' = w ∧ v' = v ∧ ∃ p s, l.places x.plan = [(p, s, 0)] ∧ Rest x p a b := by
  obtain ⟨a1, a2, hd', t, rfl, u, rfl, q⟩ := C.others h1 h2 hd hi el sd e e'
  obtain ⟨p, a, pl, wd, ha, -, b1, b2, b3⟩ := whole_reads C.L.firm C.L.run h1 h2 hi el sd rfl C.typed.1 n t
  have m : (p, (step x.plan p).slot.val, 0) ∈ l.places x.plan := pl ▸ List.mem_singleton_self _
  have ring := (load_places C.L.firm C.L.run h1 h2 (el ▸ bang_mem hi) m).2.2.2
  simp only [n, if_true, pl, wd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Option.elim] at q ⊢
  obtain rfl := Option.some.inj (q.symm.trans b1)
  exact ⟨a1, a2, p, _, rfl, ring ▸ b2, ring ▸ (b3.add b2).neg, _, ha, fun u hu => (t _ m).1 _ (by simp [wiresOf, nats, show _ = some u from hu]), has_cancel b2 b3⟩

end Refine.SeedEngineFirm.Honest.Rows
