import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Refine.MoulinMajorityFull.Proof.KeyMakingLate
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog}

def after4 (r : Row) (kept e sq : ℕ → Fp) (pv : ℕ → ℕ → Fp) : Program Fp (Outputs Fp) :=
  (cubesP (after 33 kept) sq >>= sixthP r e).par (all 6 fun i => gateRest e i (pv i)) >>= bothRest r kept e

theorem step4 {m1 m2 : Prog} (r : Row) (kept e : ℕ → Fp) {sq : ℕ → Fp} {pv : ℕ → ℕ → Fp}
    (h : Steps pts ys m m1 [mulShared 5632 (after 33 kept) (after 33 kept)] [Program.done sq])
    (hg : Steps pts ys m1 m2 [gatesP e] [all 6 fun i => gateRest e i (pv i)]) :
    Steps pts ys m m2 [makingC r kept e] [after4 r kept e sq pv] := by
  have fl : (mulShared 5632 (after 33 kept) (after 33 kept)).Flies := trivial
  rw [makingC_eq]
  refine (((h.bind fl (cubesP (after 33 kept))).bind (fl.bind _).1 (sixthP r e)).par hg).bind ?_ _
  exact Program.flies_par ((fl.bind _).1.bind _).1.live (steps_one.1 hg).1 (.inl ((fl.bind _).1.bind _).1)

theorem nexts_zipBind {α β : Type} (l : List (Program Fp α)) (fs : List (α → Program Fp β)) (hn : fs.length = l.length)
    (fl : ∀ p ∈ l, p.Flies) (r : List (Fp × Fp)) :
    nexts (List.zipWith (· >>= ·) l fs) r = List.zipWith (· >>= ·) (nexts l r) fs := by
  induction l generalizing fs r with
  | nil => cases fs <;> simp_all [nexts]
  | cons p l ih =>
    cases fs with
    | nil => simp at hn
    | cons f fs =>
      obtain ⟨-, e1, e2⟩ := (fl p (by simp)).bind f
      simp only [List.zipWith_cons_cons, nexts, e1, e2]
      rw [ih fs (by simpa using hn) (fun q hq => fl q (by simp [hq]))]

theorem flatMap_zipBind {α β : Type} (l : List (Program Fp α)) (fs : List (α → Program Fp β)) (hn : fs.length = l.length)
    (fl : ∀ p ∈ l, p.Flies) : (List.zipWith (· >>= ·) l fs).flatMap Program.first = l.flatMap Program.first := by
  induction l generalizing fs with
  | nil => cases fs <;> simp_all
  | cons p l ih =>
    cases fs with
    | nil => simp at hn
    | cons f fs =>
      obtain ⟨-, e1, -⟩ := (fl p (by simp)).bind f
      simp only [List.zipWith_cons_cons, List.flatMap_cons, e1]
      rw [ih fs (by simpa using hn) (fun q hq => fl q (by simp [hq]))]

theorem steps_binds {α β : Type} {l l' : List (Program Fp α)} (h : Steps pts ys m m' l l') (fl : ∀ p ∈ l, p.Flies)
    (fs : List (α → Program Fp β)) (hn : fs.length = l.length) :
    Steps pts ys m m' (List.zipWith (· >>= ·) l fs) (List.zipWith (· >>= ·) l' fs) := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.getElem_zipWith]
    exact Program.Flies.live ((fl _ (List.getElem_mem _)).bind _).1
  · rw [flatMap_zipBind l fs hn fl]; exact h2
  · rw [flatMap_zipBind l fs hn fl, nexts_zipBind l fs hn fl, h3]

def lessAt (k : ℕ) (L : List (Fp × Fp)) : Program Fp Fp := (fun l => (l.headD 0).1) <$> mergeRounds k L

def keyAnd (r : Row) (kept e : ℕ → Fp) (p : Program Fp ((ℕ → Fp) × (ℕ → Fp) × Fp)) (pv : ℕ → ℕ → Fp)
    (k : ℕ) (K : ℕ → List (Fp × Fp)) : Program Fp (Outputs Fp) :=
  p.par (all 6 fun i => lessAt k (K i) >>= goodThen (pv i)) >>= bothRest r kept e
def after5 (r : Row) (kept e sq y : ℕ → Fp) (pv : ℕ → ℕ → Fp) (K : ℕ → List (Fp × Fp)) : Program Fp (Outputs Fp) :=
  keyAnd r kept e (rootsP (after 33 kept) sq y >>= sixthP r e) pv 4 K
def after6 (r : Row) (kept e tv hv : ℕ → Fp) (pv : ℕ → ℕ → Fp) (K : ℕ → List (Fp × Fp)) : Program Fp (Outputs Fp) :=
  keyAnd r kept e ((Program.done tv).par (gramRest r hv)) pv 3 K

theorem boards_refl (m : Prog) : Boards pts ys m m [] := by simp [Boards, masksAt]

theorem gateRest_eq (e : ℕ → Fp) (i : ℕ) (p : ℕ → Fp) :
    gateRest e i p = lessAt 5 ((candNum e i p).segmentsC P) >>= goodThen p := rfl

theorem gates_round {n : ℕ} (L L' : ℕ → List (Fp × Fp)) (pv : ℕ → ℕ → Fp)
    (h : Steps pts ys m m' ((List.range 6).map fun i => mergeRounds (n + 1) (L i)) ((List.range 6).map fun i => mergeRounds n (L' i)))
    (fl : ∀ i < 6, (mergeRounds (n + 1) (L i)).Flies) :
    Steps pts ys m m' [all 6 fun i => lessAt (n + 1) (L i) >>= goodThen (pv i)] [all 6 fun i => lessAt n (L' i) >>= goodThen (pv i)] := by
  have h1 := h.map (fun l => (l.headD 0).1)
  have mapFlies : ∀ (p : Program Fp (List (Fp × Fp))), p.Flies → ((fun l => (l.headD 0).1) <$> p).Flies := by
    intro p hp; cases p <;> exact hp
  have fl' : ∀ p ∈ ((List.range 6).map fun i => mergeRounds (n + 1) (L i)).map ((fun l => (l.headD 0).1) <$> ·), p.Flies := by
    intro p hp
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact mapFlies _ (fl i hi)
  have h2 := steps_binds h1 fl' ((List.range 6).map fun i => goodThen (pv i)) (by simp)
  have e : ∀ X : ℕ → Program Fp (List (Fp × Fp)), List.zipWith (· >>= ·) (((List.range 6).map X).map ((fun l => (l.headD 0).1) <$> ·))
      ((List.range 6).map fun i => goodThen (pv i)) = (List.range 6).map fun i => ((fun l => (l.headD 0).1) <$> X i) >>= goodThen (pv i) := by
    intro X; simp [List.map_map, List.zipWith_map, Function.comp_def, List.zipWith_self]
  rw [e, e] at h2
  have h3 := (Steps.beside h2).map_one (fun l i => l.getD i 0)
  simpa only [all_eq, lessAt] using h3

theorem map_sends {α β : Type} (g : α → β) (p : Program Fp α) : (g <$> p).Flies ↔ p.Flies := by cases p <;> exact Iff.rfl

theorem all_sends {α : Type} [Zero α] {f : ℕ → Program Fp α} {n : ℕ} (h : ∀ i < n, (f i).Flies) (hn : 0 < n) :
    (all n f).Flies := by
  rw [all_eq, map_sends]
  have hl : ∀ p ∈ (List.range n).map f, p.Live := by
    intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp; exact Program.Flies.live (h i (List.mem_range.1 hi))
  exact (live_beside hl).2.2.1 ⟨f 0, List.mem_map.2 ⟨0, List.mem_range.2 hn, rfl⟩, h 0 hn⟩

theorem lessAt_sends {k : ℕ} {L : List (Fp × Fp)} (h : (mergeRounds (k + 1) L).Flies) (f : Fp → Program Fp ((ℕ → Fp) × Fp)) :
    (lessAt (k + 1) L >>= f).Flies := ((map_sends _ _).2 h).bind f |>.1

theorem all_congr {α : Type} [Zero α] {f g : ℕ → Program Fp α} {n : ℕ} (h : ∀ i < n, f i = g i) : all n f = all n g := by
  rw [all_eq, all_eq, List.map_congr_left fun i hi => h i (List.mem_range.1 hi)]

theorem keyAnd_sends {k : ℕ} {r : Row} {kept e : ℕ → Fp} {p : Program Fp ((ℕ → Fp) × (ℕ → Fp) × Fp)} {pv : ℕ → ℕ → Fp}
    {L : ℕ → List (Fp × Fp)} (hp : p.Live) (fl : ∀ i < 6, (mergeRounds (k + 1) (L i)).Flies) :
    (p.par (all 6 fun i => lessAt (k + 1) (L i) >>= goodThen (pv i))).Flies ∧ (keyAnd r kept e p pv (k + 1) L).Flies := by
  have ha : (all 6 fun i => lessAt (k + 1) (L i) >>= goodThen (pv i)).Flies := all_sends (fun i hi => lessAt_sends (fl i hi) _) (by norm_num)
  have := Program.flies_par hp ha.live (.inr ha)
  exact ⟨this, (this.bind _).1⟩

theorem stepBoth {m1 m2 : Prog} {k : ℕ} (r : Row) (kept e : ℕ → Fp) {p q : Program Fp ((ℕ → Fp) × (ℕ → Fp) × Fp)} (pv : ℕ → ℕ → Fp)
    (L L' : ℕ → List (Fp × Fp)) (hk : Steps pts ys m m1 [p] [q])
    (hr : Steps pts ys m1 m2 ((List.range 6).map fun i => mergeRounds (k + 1) (L i)) ((List.range 6).map fun i => mergeRounds k (L' i)))
    (fl : ∀ i < 6, (mergeRounds (k + 1) (L i)).Flies) :
    Steps pts ys m m2 [keyAnd r kept e p pv (k + 1) L] [keyAnd r kept e q pv k L'] :=
  (hk.par (gates_round L L' pv hr fl)).bind (keyAnd_sends (r := r) (kept := kept) (e := e) (steps_one.1 hk).1 fl).1 _

theorem after4_eq (r : Row) (kept e sq : ℕ → Fp) (pv : ℕ → ℕ → Fp) (L : ℕ → List (Fp × Fp))
    (hL : ∀ i < 6, L i = (candNum e i (pv i)).segmentsC P) :
    after4 r kept e sq pv = keyAnd r kept e (cubesP (after 33 kept) sq >>= sixthP r e) pv 5 L := by
  unfold after4 keyAnd
  rw [all_congr (g := fun i => lessAt 5 (L i) >>= goodThen (pv i)) fun i hi => by rw [gateRest_eq, hL i hi]]

theorem step5 {m1 m2 : Prog} (r : Row) (kept e sq y : ℕ → Fp) (pv : ℕ → ℕ → Fp)
    (L L' : ℕ → List (Fp × Fp)) (hL : ∀ i < 6, L i = (candNum e i (pv i)).segmentsC P)
    (hc : Steps pts ys m m1 [reveal 5632 [(after 33 kept, sq)] 0] [Program.done y])
    (hr : Steps pts ys m1 m2 ((List.range 6).map fun i => mergeRounds 5 (L i)) ((List.range 6).map fun i => mergeRounds 4 (L' i)))
    (fl : ∀ i < 6, (mergeRounds 5 (L i)).Flies) :
    Steps pts ys m m2 [after4 r kept e sq pv] [after5 r kept e sq y pv L'] := by
  have ft : (reveal 5632 [(after 33 kept, sq)] (0 : ℕ → Fp)).Flies := trivial
  rw [after4_eq r kept e sq pv L hL]
  exact stepBoth r kept e pv L L' ((hc.bind ft (rootsP (after 33 kept) sq)).bind (ft.bind _).1 (sixthP r e)) hr fl

theorem after5_eq (r : Row) (kept e sq y : ℕ → Fp) (pv : ℕ → ℕ → Fp) (K : ℕ → List (Fp × Fp)) (h : ∀ i < 5632, y i ≠ 0) :
    after5 r kept e sq y pv K =
      keyAnd r kept e ((tiedP e (MoulinMajority.keyOf (after 33 kept) sq y)).par (MoulinMajority.gram r (MoulinMajority.keyOf (after 33 kept) sq y))) pv 4 K := by
  rw [after5, rootsP, need, if_pos h, ← sixthP_eq]; rfl
theorem after5_fail (r : Row) (kept e sq y : ℕ → Fp) (pv : ℕ → ℕ → Fp) (K : ℕ → List (Fp × Fp)) (h : ¬ ∀ i < 5632, y i ≠ 0) :
    after5 r kept e sq y pv K = .fail := by
  rw [after5, rootsP, need, if_neg h, keyAnd]
  generalize (all 6 fun i => lessAt 4 (K i) >>= goodThen (pv i)) = q
  cases q <;> rfl

theorem step6 {m1 m2 m3 : Prog} (r : Row) (kept e sq y tv hv : ℕ → Fp) (pv : ℕ → ℕ → Fp) (L L' : ℕ → List (Fp × Fp))
    (h : ∀ i < 5632, y i ≠ 0) (ht : Steps pts ys m m1 [tiedP e (MoulinMajority.keyOf (after 33 kept) sq y)] [Program.done tv])
    (hg : Steps pts ys m1 m2 [MoulinMajority.gram r (MoulinMajority.keyOf (after 33 kept) sq y)] [gramRest r hv])
    (hr : Steps pts ys m2 m3 ((List.range 6).map fun i => mergeRounds 4 (L i)) ((List.range 6).map fun i => mergeRounds 3 (L' i)))
    (fl : ∀ i < 6, (mergeRounds 4 (L i)).Flies) :
    Steps pts ys m m3 [after5 r kept e sq y pv L] [after6 r kept e tv hv pv L'] := by
  rw [after5_eq r kept e sq y pv L h]
  exact stepBoth r kept e pv L L' (ht.par hg) hr fl

def afterRounds (r : Row) (kept : ℕ → Fp) (e : ℕ → Fp) (tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp)
    (k : ℕ) (K : ℕ → List (Fp × Fp)) : Program Fp (Outputs Fp) :=
  keyAnd r kept e (Program.done (tv, gs)) pv k K

theorem step7 {m1 m2 : Prog} (r : Row) (kept e tv hv : ℕ → Fp) (pv : ℕ → ℕ → Fp) (gs : (ℕ → Fp) × Fp)
    (L L' : ℕ → List (Fp × Fp)) (hg : Steps pts ys m m1 [gramRest r hv] [Program.done gs])
    (hr : Steps pts ys m1 m2 ((List.range 6).map fun i => mergeRounds 3 (L i)) ((List.range 6).map fun i => mergeRounds 2 (L' i)))
    (fl : ∀ i < 6, (mergeRounds 3 (L i)).Flies) :
    Steps pts ys m m2 [after6 r kept e tv hv pv L] [afterRounds r kept e tv gs pv 2 L'] :=
  stepBoth r kept e pv L L' ((Boards.steps_done (boards_refl m) tv).par hg) hr fl

theorem stepRound {k : ℕ} (r : Row) (kept e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp)
    (L L' : ℕ → List (Fp × Fp))
    (hr : Steps pts ys m m' ((List.range 6).map fun i => mergeRounds (k + 1) (L i)) ((List.range 6).map fun i => mergeRounds k (L' i)))
    (fl : ∀ i < 6, (mergeRounds (k + 1) (L i)).Flies) :
    Steps pts ys m m' [afterRounds r kept e tv gs pv (k + 1) L] [afterRounds r kept e tv gs pv k L'] :=
  stepBoth r kept e pv L L' (Boards.steps_done (boards_refl m) (tv, gs)) hr fl

def after10 (r : Row) (kept : ℕ → Fp) (e : ℕ → Fp) (tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp)
    (y : ℕ → ℕ → Fp) : Program Fp (Outputs Fp) :=
  (Program.done (tv, gs)).par (all 6 fun i => goodAfter (pv i) (y i)) >>= bothRest r kept e

theorem goodThen_sends (p : ℕ → Fp) (lt : Fp) : (goodThen p lt).Flies := trivial

theorem step10 (r : Row) (kept e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp) (L : ℕ → List (Fp × Fp))
    (K : List (List (Fp × Fp))) (y : ℕ → ℕ → Fp) (hK : ∀ i < 6, L i = K.getD i [])
    (hr : Steps pts ys m m' [all 6 fun i => goodThen (pv i) (resultOf K i)] [all 6 fun i => goodAfter (pv i) (y i)]) :
    Steps pts ys m m' [afterRounds r kept e tv gs pv 0 L] [after10 r kept e tv gs pv y] := by
  have eg : (all 6 fun i => lessAt 0 (L i) >>= goodThen (pv i)) = all 6 fun i => goodThen (pv i) (resultOf K i) :=
    all_congr fun i hi => by rw [hK i hi]; rfl
  have hd := Steps.par (Boards.steps_done (boards_refl m) (tv, gs)) hr
  unfold afterRounds keyAnd after10
  rw [eg]
  refine Steps.bind hd ?_ _
  have ha : (all 6 fun i => goodThen (pv i) (resultOf K i)).Flies := all_sends (fun i _ => goodThen_sends _ _) (by norm_num)
  exact Program.flies_par trivial ha.live (.inr ha)

def gatesDone (pv : ℕ → ℕ → Fp) (y : ℕ → ℕ → Fp) (i : ℕ) : (ℕ → Fp) × Fp := if i < 6 then (pv i, y i 0) else 0

theorem goodAfter_bit (p y : ℕ → Fp) (h : y 0 = 0 ∨ y 0 = 1) : goodAfter p y = Program.done (p, y 0) := by
  have : ∀ i < 1, y i = 0 ∨ y i = 1 := fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact h
  simp [goodAfter, needC, this]; rfl

theorem all_done {α : Type} [Zero α] (n : ℕ) (g : ℕ → α) :
    (all n fun i => (Program.done (g i) : Program Fp α)) = Program.done fun i => if i < n then g i else 0 := by
  rw [all_eq]
  have e : (List.range n).map (fun i => (Program.done (g i) : Program Fp α)) = ((List.range n).map g).map Program.done := by
    simp [List.map_map, Function.comp_def]
  rw [e, beside_done]
  show Program.done _ = _
  congr 1; funext i; by_cases hi : i < n <;> simp [hi, List.getD_eq_getElem?_getD]

theorem after10_eq (r : Row) (kept e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp) (y : ℕ → ℕ → Fp)
    (h : ∀ i < 6, y i 0 = 0 ∨ y i 0 = 1) : after10 r kept e tv gs pv y = makingRest r kept e (tv, gs, gatesDone pv y) := by
  unfold after10
  rw [all_congr (g := fun i => Program.done (pv i, y i 0)) fun i hi => goodAfter_bit _ _ (h i hi), all_done]
  rfl

def foundOf (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) : List ℕ := (List.range 6).filter fun c => (z.2.2 c).2 = 1
def candsOf (e : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) (i : ℕ) : MoulinMajority.Num Fp :=
  let c := (foundOf z).getD i 0; ⟨22, after (30720 + 44 * c) (keyB e), (z.2.2 c).1⟩
def xOf (r : Row) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) (i : ℕ) : Fp :=
  if i = 0 then ((r.sc1 : Fp) ^ 2)⁻¹ • z.2.1.1 0 else z.2.1.2
def makingEnd (kept : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) (bits : ℕ → Fp) : Program Fp (Outputs Fp) :=
  pure ⟨fun _ => none, fun
    | .key => fun i => if i < 2816 then z.1 i else z.2.1.1 (i - 2816) | .quotient => after 2816 z.1 | .testBits => bits
    | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | _ => 0⟩

theorem makingRest_eq (r : Row) (kept e : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp))
    (h : 2 ≤ (foundOf z).length) : makingRest r kept e z = keyTestC r (candsOf e z) (xOf r z) >>= makingEnd kept z := by
  obtain ⟨tied, ⟨gm, x1⟩, gates⟩ := z
  simp only [foundOf] at h
  simp only [makingRest, needC, if_pos h]
  rfl

end Refine.MoulinMajorityFull.Key
