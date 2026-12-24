import NistP.Small.X86.Sound
import NistP.Small.Words.Ifma
/-! # The fields ifma384 and ifma521 -/
namespace NistP.Small.X86
variable [Routines]
open Isa NistP.Arith NistP.Word Isa.Sym

variable {p : ℕ} {at' : List ℕ} {L : ℕ} {place}

/-! ## From the arithmetic checker to lanes -/

theorem raised_iff {c l v} : (raised p at' L).rep c l v ↔ Within (placed at' L c) (Ifma.span L c) l v := by
  unfold raised; dsimp only; split <;> [exact (show placed at' L c = powers at' from if_pos (by simp [Ifma.usual]; omega)).symm ▸ within_iff ‹_›; rfl]

def outer (L : Lane) : Bool := L.ins.all (fun | .elem c _ => c < 200 | _ => true) && L.outs.all fun | .elem c _ _ => c < 200 | _ => true

theorem raise {D x y l} (s : outer l) (h : Lane.Holds (limbFormat p (fun c => ⟨at', Ifma.most L c, none⟩) (inEights L)) D x y l) : l.Holds (raised p at' L) D x y :=
    fun fx vs hv pre o ho => by
  simp only [outer, Bool.and_eq_true, List.all_eq_true] at s
  have := h fx vs (List.forall₂_of_length_eq_of_get hv.length_eq fun i a b => by
    have k := s.1 _ (List.get_mem l.ins ⟨i, a⟩)
    have e := hv.get a b
    generalize l.ins.get _ = A at k e
    cases A <;> first | exact e | exact ⟨by simpa [raised, of_decide_eq_true k] using e.1, e.2⟩) pre o ho
  have k := s.2 o ho
  cases o <;> first | exact this | simpa [Out.Holds, raised, of_decide_eq_true k] using this

/-- The side is these groups of places with their spans and weights. -/
def sideIs (S : Side) (gs : List (List ℕ × List (ℕ × ℕ) × List ℤ)) : Bool :=
  S == ⟨gs.flatMap fun g => (g.1.zip g.2.1).map fun e => (e.1, ⟨e.2.1, e.2.2⟩), [], gs.map fun g => (g.1.zip g.2.2).map fun e => (e.1, e.2), [], []⟩ &&
    gs.all fun g => g.1.length == g.2.1.length && (g.1.zip g.2.1).all fun e => e.1 < vbase && S.words.get e.1 == ⟨e.2.1, e.2.2⟩ && e.2.2 < 2 ^ 64

theorem dec_within {lo hi : ℕ} {w : W} (h : hi < 2 ^ 64) : dec lo w ≤ hi ∧ dec lo w = w.toNat ∨ ¬dec lo w ≤ hi ∧ ¬(lo ≤ w.toNat ∧ w.toNat ≤ hi) := by
  have := w.isLt; unfold dec; omega

theorem fe_sum {rs : Ranges} {x : List W} : ∀ (pos : List ℕ) (at' : List ℤ), (∀ i ∈ pos, rs.int x i = (x.getD i 0).toNat) →
    Fe.val rs x ((pos.zip at').map fun e => (e.1, e.2)) = weighed at' (words x pos)
  | [], _, _ => by simp [Fe.val, weighed, words]
  | _ :: _, [], _ => by simp [Fe.val, weighed]
  | i :: pos, a :: at', h => by
    have := fe_sum pos at' fun j hj => h j (.tail _ hj)
    simp only [List.zip_cons_cons, List.map_cons, Fe.val, this, h i (.head _), weighed, words, List.sum_cons]

theorem side_iff {S gs} (h : sideIs S gs) (x : List W) :
    (S.InRange x ↔ ∀ g ∈ gs, Within (p := p) g.2.2 g.2.1 (words x g.1) (weighed g.2.2 (words x g.1))) ∧ (S.InRange x → S.res p x = gs.map fun g => (weighed g.2.2 (words x g.1) : ZMod p)) := by
  simp only [sideIs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, k⟩ := h
  have one : ∀ g ∈ gs, ∀ z ∈ g.1.zip g.2.1, S.words.int x z.1 = dec z.2.1 (x.getD z.1 0) ∧ (S.words.get z.1).hi = z.2.2 := fun g hg z hz => by
    obtain ⟨⟨a, b⟩, -⟩ := (k g hg).2 z hz
    rw [Ranges.int_lt _ _ a, b]; exact ⟨rfl, rfl⟩
  have range : S.InRange x ↔ ∀ g ∈ gs, ∀ z ∈ g.1.zip g.2.1, dec z.2.1 (x.getD z.1 0) ≤ z.2.2 := by
    have w : ∀ a ∈ S.words, ∃ g ∈ gs, ∃ z ∈ g.1.zip g.2.1, z.1 = a.1 := by rw [e]; simp only [List.mem_flatMap, List.mem_map]; rintro _ ⟨g, hg, z, hz, rfl⟩; exact ⟨g, hg, z, hz, rfl⟩
    refine ⟨fun r g hg z hz => ?_, fun r => ⟨fun a ha => ?_, by rw [e]; nofun, by rw [e]; nofun, by rw [e]; nofun⟩⟩
    · have := r.1 (z.1, ⟨z.2.1, z.2.2⟩) (by rw [e]; exact List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hz⟩)
      rwa [(one g hg z hz).1, (one g hg z hz).2] at this
    · obtain ⟨g, hg, z, hz, q⟩ := w a ha
      rw [← q, (one g hg z hz).1, (one g hg z hz).2]; exact r g hg z hz
  refine ⟨range.trans (forall₂_congr fun g hg => ?_), fun r => ?_⟩
  · simp only [Within, words, List.length_map, (k g hg).1, List.zip_map_left, List.forall_mem_map, Prod.map, id, true_and, and_true]
    refine forall₂_congr fun z hz => ?_
    have := dec_within (lo := z.2.1) (w := x.getD z.1 0) ((k g hg).2 z hz).2
    have lo : (z.2.1 : ℤ) ≤ dec z.2.1 (x.getD z.1 0) := by unfold dec; omega
    omega
  · have el : S.elems = gs.map fun g => (g.1.zip g.2.2).map fun e => (e.1, e.2) := by rw [e]
    rw [Side.res, Side.vals, el, List.map_map, List.map_map]
    refine List.map_congr_left fun g hg => ?_
    simp only [Function.comp]
    rw [fe_sum g.1 g.2.2 fun i hi => ?_]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hz : (g.1[j], g.2.1[j]'((k g hg).1 ▸ hj)) ∈ g.1.zip g.2.1 := List.mem_iff_getElem.2 ⟨j, by have := (k g hg).1; simp; omega, by simp⟩
    have := dec_within (lo := (g.2.1[j]'((k g hg).1 ▸ hj)).1) (w := x.getD g.1[j] 0) ((k g hg).2 _ hz).2
    have b := range.1 r g hg _ hz
    rw [(one g hg _ hz).1]; dsimp only at *; omega

def group (at' : List ℕ) (L : ℕ) (a : ℕ × List ℕ) : List ℕ × List (ℕ × ℕ) × List ℤ := (a.2, Ifma.span L a.1, placed at' L a.1)

theorem on_groups {I O f P g c e x D w} {gs : List (ℕ × List ℕ)} (h : Refines p I O f P g) (i : sideIs I (gs.map (group at' L)))
    (o : sideIs O [group at' L (c, List.range w)]) (hg : ∀ vs : List (ZMod p × List ℕ), vs.length = gs.length → g (vs.map (·.1)) = [e.value vs fun _ => []])
    (r : ∀ j, (D.fn "" []).getD j [] = []) : Lane.Holds (raised p at' L) D x ((List.range w).map ((f x).getD · 0)) ⟨"", gs.map fun a => .elem a.1 a.2, [.elem c (List.range w) e], []⟩ := by
  refine Lane.plain fun vs hv a ha => ?_
  simp only [List.forall₂_map_left_iff, Arg.Holds, raised_iff] at hv
  have l : vs.length = gs.length := hv.length_eq.symm
  have both : (∀ a ∈ gs, Within (p := p) (placed at' L a.1) (Ifma.span L a.1) (words x a.2) (weighed (placed at' L a.1) (words x a.2))) ∧
      gs.map (fun a => (weighed (placed at' L a.1) (words x a.2) : ZMod p)) = vs.map (·.1) := by
    clear l hg i
    induction hv with
    | nil => simp
    | cons a _ ih => exact ⟨List.forall_mem_cons.2 ⟨⟨a.1.1, a.1.2.1, rfl⟩, ih.1⟩, by simp only [List.map_cons, ih.2, a.1.2.2]⟩
  have ri := ((side_iff (p := p) i x).1).2 (List.forall_mem_map.2 both.1)
  obtain ⟨-, ro, v⟩ := h x ri
  rw [(side_iff i x).2 ri, (side_iff o _).2 ro, List.map_map] at v
  erw [both.2, hg vs l] at v
  have w := (side_iff (p := p) o _).1.1 ro _ (.head _)
  obtain rfl := List.mem_singleton.1 ha
  simp only [Out.Holds, raised_iff, funext r, words_range fun _ => List.mem_range.1]
  exact ⟨w.1, w.2.1, List.singleton_inj.1 v⟩

theorem on_spans {I O f P g cs c e x D} (h : Refines p I O f P g) (i : sideIs I ((cs.zipIdx.map fun a => (a.1, List.range' (L * a.2) L)).map (group at' L)))
    (o : sideIs O [group at' L (c, List.range L)]) (hg : ∀ vs : List (ZMod p × List ℕ), vs.length = cs.length → g (vs.map (·.1)) = [e.value vs fun _ => []])
    (r : ∀ j, (D.fn "" []).getD j [] = []) : Lane.Holds (raised p at' L) D x ((List.range L).map ((f x).getD · 0)) (onElems L cs c e) :=
  on_groups h i o (fun vs l => hg vs (by simpa using l)) r

/-- A lane, and the same for each argument of an outer class that consists of zeros. -/
theorem with_zeros {C : Curve} {cs c e x y D} {l : List ℕ} (n : ∀ c, (Ifma.most L c).length = L) (k : l.all fun i => cs[i]?.any (· < 200)) (h : (onElems L cs c e).Holds (raised C.p at' L) D x y) :
    ((onElems L cs c e) :: l.map (onElems L cs c e).zeroed).Forall (Lane.Holds (raised C.p at' L) D x y) := by
  refine List.forall_iff_forall_mem.2 (List.forall_mem_cons.2 ⟨h, List.forall_mem_map.2 fun i hi => Lane.zeroed_at rfl i (fun d pos q => ?_) h⟩)
  have := List.all_eq_true.1 k i hi
  simp only [onElems, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff, Function.comp, Arg.elem.injEq] at q
  obtain ⟨a, ha, rfl, rfl⟩ := q
  rw [ha] at this
  have z := zero_limbs (C := C) (cls := fun c => ⟨at', Ifma.most L c, none⟩) (place := inEights L) (L := L) (fun c => ⟨n c, nofun⟩) a
  simpa [raised, of_decide_eq_true this] using z

theorem sound_ifma {C : Curve} {R : C.S} {F : Field} {t} (n : F.halves = false) (pl : F.scans.place = inEights L) (fit : F.scans.Fit C.p fun c => ⟨at', Ifma.most L c, none⟩)
    (lt : F.scans.plain < 200 ∧ F.scans.signed < 200) (eq : F.limbs = L) (long : ∀ c, (Ifma.most L c).length = L)
    (h : ∀ G, Gives G (F.fns C.p C.n t) → ∀ i, Means (raised C.p at' L) (ideal C R) (G.fn i) (F.width i) (F.baseLanes C.p C.n t i)) : Sound C R (raised C.p at' L) F t :=
  fun G g j tr f r ht e => by
    have plain := Judge.test_any (T := F.scans) (fun _ s x k => raise (by unfold Seek.lane; split <;> simp [outer, lt]) (pl ▸ Seek.lane_holds fit k x)) (h G g) j tr f
    simp only [Field.test, n] at e
    split at e
    · contradiction
    case h_3 => exact plain r ht e
    split at e
    · cases e
    obtain ⟨r', e', rfl⟩ := Option.map_eq_some_iff.1 e
    have ok := plain r' ht e'
    have ok := And.intro (fun x M (hM : M ∈ r'.1.map fun L => if L.ins.length ≤ 5 then L.regroup else L) => show M.Holds _ _ x _ by
      obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hM; split <;> [exact Lane.regroup_holds (ok.1 x K hK); exact ok.1 x K hK]) ok.2
    refine ⟨fun x M hM => (List.mem_append.1 hM).elim (ok.1 x M) fun hM => ?_, ok.2⟩
    obtain ⟨K, hK, hM⟩ := List.mem_flatMap.1 hM
    split at hM
    case isFalse => cases hM
    rename_i c
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hM
    refine Lane.zeroed_at (by simpa using c) i (fun d pos q => ?_) (ok.1 x K hK)
    have := (List.mem_filter.1 hi).2
    simp only [q, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    have z := zero_limbs (C := C) (cls := fun c => ⟨at', Ifma.most L c, none⟩) (place := inEights L) (L := L) (fun c => ⟨long c, nofun⟩) d
    simpa [raised, this.1, this.2, eq, List.map_const'] using z

end NistP.Small.X86
