import Refine.Yedoma.Statement.Lines
import Refine.Yedoma.Proof.Adders
import ExactSeeds.Proof.LinesFold
import ExactSeeds.Proof.LinesRoundSteps
/-! # Members and numbers in the clear -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {k n : ℕ} {t : List W}

namespace Reading
/-- The digits of a list of members in lane l, and zeros above them. -/
def digitsAt (V : Reading σ W S) (ds : List (Member W)) (l i : ℕ) : Bit := V.value (ds.getD i .Zero) l
/-- The member a holds f. -/
def Val (V : Reading σ W S) (u : V.World) (n : ℕ) (a : Member W) (f : ℕ → Bit) : Prop :=
  V.Fits u n [a] ∧ V.Each u n fun l => V.value a l = f l
/-- The members hold the digits of f. -/
def Num (V : Reading σ W S) (u : V.World) (n : ℕ) (ds : List (Member W)) (f : ℕ → ℕ) : Prop :=
  V.Fits u n ds ∧ V.Each u n fun l => V.digitsAt ds l = bit (f l)
theorem Later.val (h : V.Later k t u u') {a f} (x : V.Val u n a f) : V.Val u' n a f := ⟨h.fits x.1, h.each x.2⟩
theorem Later.num (h : V.Later k t u u') {a f} (x : V.Num u n a f) : V.Num u' n a f := ⟨h.fits x.1, h.each x.2⟩
theorem Later.all (h : V.Later k t u u') {c x} (y : V.All u n c x) : V.All u' n c x := ⟨y.1, fun w m => h.has (y.2 w m)⟩
theorem Later.allShown (h : V.Later k t u u') {c x} (y : V.AllShown u n c x) : V.AllShown u' n c x := ⟨y.1, fun w m => h.shows (y.2 w m)⟩
theorem Fits.getD {l : List (Member W)} (x : V.Fits u n l) (i : ℕ) : V.Fits u n [l.getD i .Zero] := by
  by_cases h : i < l.length
  · exact x.one (by simp [h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
theorem Fits.val {a} (x : V.Fits u n [a]) : V.Val u n a (V.value a) := ⟨x, fun _ _ _ => rfl⟩
theorem val_zero : V.Val u n .Zero 0 := ⟨fits_zero, fun _ _ _ => rfl⟩
theorem val_one : V.Val u n .One 1 := ⟨fits_one, fun _ _ _ => rfl⟩
theorem Num.digit {ds f} (x : V.Num u n ds f) (i : ℕ) : V.Val u n (ds.getD i .Zero) fun l => bit (f l) i :=
  ⟨x.1.getD i, x.2.mono fun _ _ e => congrFun e i⟩
theorem Is.val {w f} (x : V.Is u w n f) : V.Val u n (.Is w) f := ⟨fits_is.2 x.1, x.2⟩
theorem number_eq (ds : List (Member W)) (l : ℕ) : V.number ds l = num ds.length (V.digitsAt ds l) := by
  unfold number
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds a ih =>
    rw [List.map_append, Nat.ofDigits_append, ih, List.length_append, List.length_singleton, num_succ]
    congr 1
    · exact num_congr fun i hi => by simp [digitsAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · simp [digitsAt, List.getD_eq_getElem?_getD, mul_comm]
theorem digits_eq (ds : List (Member W)) (l : ℕ) : V.digitsAt ds l = bit (V.number ds l) := by
  rw [number_eq, bit_num]; funext i; unfold below
  split
  · rfl
  · simp [digitsAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ds.length ≤ i by omega)]
theorem digits_is (x : List W) (l : ℕ) : V.digitsAt (x.map .Is) l = V.row x l := by
  funext i; unfold digitsAt row
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases x[i]? <;> rfl
theorem row_bits (x : List W) (l : ℕ) : V.row x l = bit (num x.length (V.row x l)) := by
  have := V.digits_eq (x.map .Is) l
  rwa [number_eq, List.length_map, digits_is] at this
theorem All.fits {c x} (h : V.All u n c x) : V.Fits u n (x.map .Is) := fun w m => h.2 w (by simpa using m)
theorem All.digits {c x} (h : V.All u n c x) : V.Num u n (x.map .Is) fun l => num c (V.row x l) :=
  ⟨h.fits, fun _ l _ => (digits_is x l).trans (h.1 ▸ row_bits x l)⟩
end Reading

namespace Chain
variable (C : Chain G V)
include C
theorem hasSmall {w} {s} (hs : V.Holds s u) (h : V.Has u w n) : n < lanes := (C.count s u w n hs h).2.1
theorem needs {p : Prop} {f : Unit → Does σ β} {q tb} (h : p) (hf : V.Gives k u (f ()) q tb) : V.Gives k u (Refine.Yedoma.need p >>= f) q tb :=
  C.bind (C.need (k := 0) h) (by omega) fun _ _ _ e => e ▸ hf
theorem entries {l : List α} {i : ℕ} {f : α → Does σ β} {q tb} (h : i < l.length) (hf : V.Gives k u (f l[i]) q tb) :
    V.Gives k u (Refine.Yedoma.entry l i >>= f) q tb := C.bind (C.entry (k := 0) h) (by omega) fun _ _ _ e => e.1 ▸ e.2 ▸ hf
theorem counted {w} {f : ℕ → Does σ β} {q tb} (h : V.Has u w n) (hf : V.Gives k u (f n) q tb) : V.Gives k u (G.lanesOf w >>= f) q tb :=
  C.bind (C.lanesOf (k := 0) h) (by omega) fun _ _ _ e => e.1 ▸ e.2 ▸ hf
end Chain

namespace Units
variable (C : Units G V n)
include C
theorem sum' {l : List (Member W)} (h : V.Fits u n l) :
    V.Gives l.length u (G.sum l) fun a u' => V.Val u' n a fun k => (l.map (V.value · k)).sum :=
  (Proof.sum_holds C h).mono (by omega) fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, rfl⟩
theorem place' {p : List (Member W × Member W)} {l : List (Member W)} (hp : ∀ x ∈ p, V.Fits u n [x.1, x.2]) (hl : V.Fits u n l)
    (few : p.length < 256) : V.Gives (16 * p.length + l.length + 18) u (G.place p l) fun a u' =>
      V.Val u' n a fun k => (p.map fun x => V.value x.1 k * V.value x.2 k).sum + (l.map (V.value · k)).sum := by
  refine (Proof.place_holds C few ?_ ?_ hl).mono (by omega) fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, rfl⟩
  · intro w m; obtain ⟨x, m, e⟩ := List.mem_map.1 m; exact hp x m w (by simp [e])
  · intro w m; obtain ⟨x, m, e⟩ := List.mem_map.1 m; exact hp x m w (by simp [e])
omit C in
theorem zip_agree (l : List (Member W)) (k : ℕ) :
    ((l.zip l.tail).map fun y => 1 + V.value y.1 k + V.value y.2 k).prod = agree (V.digitsAt l k) 0 (l.length - 1) := by
  induction l with
  | nil => simp [agree]
  | cons a l ih =>
    cases l with
    | nil => simp [agree]
    | cons b l =>
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih, agree_split (V.digitsAt (a :: b :: l) k) (Nat.zero_le 1) (by omega : 1 ≤ l.length + 1), agree_one, add_comm l.length 1, agree_shift]
      congr 2; funext i; simp [Reading.digitsAt, add_comm 1 i]
theorem equal' {l : List (Member W)} (h : V.Fits u n l) :
    V.Gives (36 * l.length) u (G.equal l) fun a u' => V.Val u' n a fun k => agree (V.digitsAt l k) 0 (l.length - 1) :=
  (Proof.equal_holds C h).imp fun _ _ _ h => ⟨h.1, h.2.1.mono fun k _ e => e.trans (zip_agree l k)⟩
theorem wire' (hn : n < lanes) {a : Member W} {f} (h : V.Val u n a f) : V.Gives 2 u (G.wire n a) fun w u' => V.Is u' w n f :=
  (Proof.wire_holds C hn h.1).imp fun _ _ l x => ⟨x.1, (x.each.and (l.each h.2)).mono fun _ _ e => e.1.trans e.2⟩
theorem wires' (hn : n < lanes) {l : List (Member W)} (h : V.Fits u n l) :
    V.Gives (2 * l.length) u (G.wires l n) fun x u' => V.All u' n l.length x ∧ V.Each u' n fun k => V.row x k = V.digitsAt l k := by
  refine (Proof.wires_holds C hn h).imp fun x u' _ h =>
    ⟨⟨h.1, fun w m => ?_⟩, fun a k hk => funext fun i => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (h.2 i hi).1
  · by_cases hi : i < x.length
    · have := (h.2 i hi).2 a k hk
      simpa [Reading.row, Reading.digitsAt, hi, h.1 ▸ hi, List.getD_eq_getElem?_getD] using this
    · simp [Reading.row, Reading.digitsAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (show l.length ≤ i by omega)]
theorem joined' {cols : List (List (Member W))} {c width : ℕ} (h : ∀ x ∈ cols, V.Fits u n x ∧ x.length ≤ c) (hc : c ≤ 16) :
    V.Gives (width * (38 * c + 29)) u (G.add cols width .Joined) fun r u' =>
      r.1.length = width ∧ V.Num u' n r.1 fun l => V.total cols width l % 2 ^ width :=
  (Proof.add_units C u cols width .Joined c (by omega) (fun x m => ⟨(h x m).2, (h x m).1⟩) nofun).imp
    fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.2.2.2.mono fun l _ e => by rw [Reading.digits_eq, e.1]⟩

theorem two {a b f g} (x : V.Val u n a f) (y : V.Val u n b g) : V.Gives 2 u (G.sum [a, b]) fun r u' => V.Val u' n r (f + g) :=
  (C.sum' (Reading.fits_cons.2 ⟨x.1, y.1⟩)).imp fun _ _ l h =>
    ⟨h.1, (h.2.and ((l.each x.2).and (l.each y.2))).mono fun _ _ e => by simp [e.1, e.2.1, e.2.2]⟩
theorem three {a b c f g h} (x : V.Val u n a f) (y : V.Val u n b g) (z : V.Val u n c h) :
    V.Gives 3 u (G.sum [a, b, c]) fun r u' => V.Val u' n r (f + g + h) :=
  (C.sum' (Reading.fits_cons.2 ⟨x.1, Reading.fits_cons.2 ⟨y.1, z.1⟩⟩)).imp fun _ _ l h =>
    ⟨h.1, (h.2.and ((l.each x.2).and ((l.each y.2).and (l.each z.2)))).mono fun _ _ e => by
      simp [e.1, e.2.1, e.2.2.1, e.2.2.2, add_assoc]⟩
theorem no' {a f} (x : V.Val u n a f) : V.Gives 2 u (G.no a) fun r u' => V.Val u' n r (1 + f) :=
  (C.two x Reading.val_one).imp fun _ _ _ h => by rwa [add_comm] at h
theorem mul' {a b f g} (x : V.Val u n a f) (y : V.Val u n b g) : V.Gives 34 u (G.mul a b) fun r u' => V.Val u' n r (f * g) :=
  (C.place' (p := [(a, b)]) (l := []) (by simpa using Reading.fits_cons.2 ⟨x.1, y.1⟩) Reading.fits_nil (by simp)).imp fun _ _ l h =>
    ⟨h.1, (h.2.and ((l.each x.2).and (l.each y.2))).mono fun _ _ e => by simp [e.1, e.2.1, e.2.2]⟩
end Units
end Refine.Yedoma
