import Potluck.Static.Run
import Potluck.Threshold.Shift
import Potluck.Threshold.Lagrange
/-! The linear algebra of hop 2. -/
namespace Faest.Static.LinAlg
open Prog hiding pure bind
open Group (Sid Coins Request)
open Thr.Shamir Thr.Hid Run
set_option linter.unusedSectionVars false

section
variable {m : Nat} [GF.IsField m] {ι : Type}
theorem sumL_filter (l : List ι) (p : ι → Bool) (f : ι → GF m) : sumL (l.filter p) f = sumL l fun i => if p i then f i else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, sumL_cons, ih, GF.zero_add]

theorem sumL_sym (l : List ι) {e : ι → ι → GF m} (hs : ∀ i j, e i j = e j i) (hd : ∀ i, e i i = 0) :
    (sumL l fun i => sumL l (e i)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, sumL_add, ih, hd, fun i => hs i a, GF.zero_add, GF.add_zero]; exact GF.add_self _

theorem sumL_pick [DecidableEq ι] {l : List ι} (hl : l.Nodup) {i} (hi : i ∈ l) (f : ι → GF m) :
    sumL l f = f i + sumL (l.filter (· ≠ i)) f := by
  have := sumL_single hl hi (f := fun j => if j = i then f j else 0) fun j h => ite_eq_right h
  rw [ite_eq_left rfl] at this
  rw [sumL_filter, ← this, ← sumL_add]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i <;> simp [h, GF.zero_add, GF.add_zero]

/-- Symmetric masks cancel, so the last answer is the total plus the others. -/
theorem last_answer [DecidableEq ι] {l : List ι} (hl : l.Nodup) {i} (hi : i ∈ l) (x : ι → GF m) {e : ι → ι → GF m}
    (hs : ∀ i j, e i j = e j i) : sumL (l.filter (· ≠ i)) (e i) + x i =
      (sumL (l.filter (· ≠ i)) fun j => sumL (l.filter (· ≠ j)) (e j) + x j) + sumL l x := by
  have h := sumL_pick hl hi fun j => sumL (l.filter (· ≠ j)) (e j) + x j
  have z : (sumL l fun j => sumL (l.filter (· ≠ j)) (e j)) = 0 := by
    simp only [sumL_filter]
    exact sumL_sym l (fun i j => by rw [hs i j]; by_cases h : i = j <;> simp [h, Ne.symm]) (by simp)
  rw [sumL_add, z, GF.zero_add] at h
  rw [h]; exact aux _ _
where aux (a b : GF m) : a = b + (a + b) := by grind
end

variable {G : Group} [GF.IsField G.C.P.lam] (E : Setup G) {k : Nat}

theorem exists_van (hc : E.corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) : ∃ z, Van E.corrupt z := by
  obtain ⟨z, hz⟩ := ((Deg.prod E.corrupt (fun _ => 1) fun i => (G.point i).inverse).mono (n' := G.t - 1 + 1) (by omega)).coeffs
  have h1 : (prodL E.corrupt fun j => 1 + 0 * (G.point j).inverse) = 1 := prodL_one fun _ => by rw [GF.zero_mul, GF.add_zero]
  rw [h1] at hz
  exact ⟨z, fun i => hz (G.point i), fun i hi => prodL_zero (f := fun j => 1 + G.point i * (G.point j).inverse) hi
    (by rw [GF.mul_inverse (point_ne_zero hn i), GF.add_self])⟩

theorem plus_comm (a b : Vector G.K k) : G.plus a b = G.plus b a := vext fun _ => by rw [plus_get, plus_get, GF.add_comm]
theorem reg_right (a : Vector G.K k) : Reg (G.plus · a) := Reg.of_inj fun _ _ => plus_inj
theorem reg_left (a : Vector G.K k) : Reg (G.plus a) := (reg_right a).congr fun _ => plus_comm _ _

theorem foldr_get {ι : Type} (l : List ι) (f : ι → Vector G.K k) (b) (c : Fin k) :
    ((l.map f).foldr G.plus b)[c] = sumL l (fun i => (f i)[c]) + b[c] := by
  induction l with
  | nil => exact (GF.zero_add _).symm
  | cons a l ih => rw [List.map_cons, List.foldr_cons, plus_get, ih, sumL_cons, GF.add_assoc]

theorem map_get {α β : Type} (v : Vector α k) (f : α → β) (c : Fin k) : (v.map f)[c] = f v[c] := Vector.getElem_map ..

theorem members_nodup (Q : G.Quorum) : (G.members Q).Nodup := (List.nodup_finRange _).filter _
theorem pair_eq {i j a b : G.Party} : G.pair i j = G.pair a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [Group.pair, Fin.le_def]; split <;> split <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega

/-- Signer `i`'s additive share of `w`, before masking. -/
def own (Q : G.Quorum) (i : G.Party) (w : G.Word) : G.Word := w.map (G.weight (G.members Q) i * G.vanishing E.corrupt i * ·)

def part (Q : G.Quorum) (e : G.Party × G.Party → G.Word) (w : G.Word) (i : G.Party) : G.Word :=
  ((E.peers Q i).map fun j => e (G.pair i j)).foldr G.plus (own E Q i w)

theorem last_part {z} (hz : Van E.corrupt z) (ht : 0 < G.t) (hn : G.n < 2 ^ G.C.P.lam) {Q i} (hQ : G.t ≤ (G.members Q).length)
    (hi : i ∈ G.members Q) (hh : i ∉ E.corrupt) (e w) : part E Q e w i = ((E.peers Q i).map (part E Q e w)).foldr G.plus w := by
  refine vext fun c => ?_
  have pe (i) : E.peers Q i = ((G.members Q).filter (· ∉ E.corrupt)).filter (· ≠ i) := by
    simp [Setup.peers, Bool.and_comm]
  have one : (sumL (G.members Q) fun i => G.weight (G.members Q) i * G.vanishing E.corrupt i) = 1 := by
    have := sumL_weight hn ht (members_nodup Q) hQ (Vector.replicate 1 1) (Vector.ofFn fun d => Vector.replicate 1 (z d)) 0 (by decide)
    simpa only [Group.shareOf, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate, Fin.eta, hz.eq] using this
  have tot : (sumL ((G.members Q).filter (· ∉ E.corrupt)) fun i => (own E Q i w)[c]) = w[c] := by
    refine Eq.trans ?_ ((congrArg (w[c] * ·) one).trans (GF.mul_one _))
    rw [sumL_filter]
    refine Eq.trans (congrArg _ (funext fun j => ?_)) (sumL_mul ..)
    rw [own, map_get]
    by_cases h : j ∈ E.corrupt
    · rw [ite_eq_right (by simpa using h), hz.zero j h, GF.mul_zero, GF.mul_zero]
    · rw [ite_eq_left (by simpa using h), GF.mul_comm]
  rw [foldr_get, ← tot]
  simp only [part, foldr_get, pe]
  exact last_answer ((members_nodup Q).filter _) (List.mem_filter.2 ⟨hi, by simpa using hh⟩) (fun i => (own E Q i w)[c])
    (e := fun i j => (e (G.pair i j))[c]) fun i j => by rw [pair_eq.2 (.inr ⟨rfl, rfl⟩)]

theorem eval_lin (s D : G.Ticket) (e mu) : G.eval (G.addMul s e D) mu = G.addMul (G.eval s mu) e (G.eval D mu) := by
  refine vext fun c => ?_
  rw [addMul_get]
  unfold Group.eval
  rw [get_ofFn, get_ofFn, get_ofFn]
  simp only [addMul_nat]
  split
  · simp only [GF.add_zero]
  · exact aux ..
where aux (s t r a b c u v e : G.K) :
    s + e * a + (u * (t + e * b) + v * (r + e * c)) = s + (u * t + v * r) + e * (a + (u * b + v * c)) := by grind

theorem round1_eq {c d : Coins G} {i tk} (h : c.s = G.addMul d.s (G.vanishing E.corrupt i) tk) (Q mu known ms) :
    G.round1 c i Q mu (known :: ms) = G.round1 d i Q mu [known, ms.foldr G.plus (own E Q i (G.eval tk mu))] := by
  simp only [Group.round1, List.foldr_cons, List.foldr_nil, h, eval_lin]
  generalize G.eval d.s mu = x, G.eval tk mu = y
  refine congrArg _ (vext fun j => ?_)
  rw [plus_get, ← List.map_id ms, foldr_get, foldr_get, own, map_get, map_get, map_get, addMul_get]
  exact aux ..
where aux (s w x v y : G.K) : s + w * (x + v * y) = s + w * v * y + w * x := by grind

theorem release_congr (c : Code G) {ch3 x y} (h : c.release ch3 x = c.release ch3 y) (p e) :
    c.release ch3 (G.addMul p e x) = c.release ch3 (G.addMul p e y) := by
  simp only [Code.release, List.map_inj_left] at h ⊢
  intro row hr
  have aux (r p x : G.K) : r * (p + e * x) = r * p + e * (r * x) := by clear h; grind
  simp only [addMul_get, aux, sumOver_add, sumOver_mul, h row hr]

/-- Masked shares of `x` are masked shares of zero under shifted pads. -/
theorem X_masked {S : Sig} {σ : Type} (H : Query → G.C.Ans) (h : Handler S G.C.O σ) (sid : Sid G) (x : Vector G.K k) (pad s F) :
    X H h (maskedShares sid x pad) s F = avg fun r => F (sid.signers.map fun i => G.plus (G.shareOf x r i) (pad i)) s := by
  simp only [maskedShares, bind_eq, pure_eq, X_bind, X_pure, X_samples _ _ (((Thr.samples_random _).vec _).vec _)]

theorem masked_le {z} (hz : Van E.corrupt z) (l : List G.Party) (x : Vector G.K k) {p p' : G.Party → Vector G.K k}
    (hp : ∀ i ∈ l, p i = G.addMul (p' i) (G.vanishing E.corrupt i) x) (F F' : List (Vector G.K k) → Rat) (hF : ∀ v, F v ≤ F' v) :
    (avg fun r => F (l.map fun i => G.plus (G.shareOf x r i) (p i))) ≤
      avg fun r => F' (l.map fun i => G.plus (G.shareOf G.zeros r i) (p' i)) := by
  rw [← avg_inj (bump z x) (fun _ _ => bump_inj) fun r => F (l.map fun i => G.plus (G.shareOf x r i) (p i))]
  refine avg_mono fun r => ?_
  rw [List.map_congr_left (g := fun i => G.plus (G.shareOf G.zeros r i) (p' i)) fun i hi => by
    rw [share_eq hz G.zeros x, plus_zeros, hp i hi]]
  exact hF _

/-! ## The honest coins, from the dummy pads `d` and the MAC keys `o` -/

abbrev CV (G : Group) := Vector (Coins G) G.n

def mix (tk : G.Ticket) (nodes : G.Nodes) (o d : CV G) : CV G := Vector.ofFn fun i =>
  ⟨G.addMul d[i].s (G.vanishing E.corrupt i) tk, o[i].δ, o[i].β, G.addMul d[i].pad (G.vanishing E.corrupt i) nodes⟩

theorem ticket_merge (a sid) {x y : CV G} (g) (h : ∀ i : G.Party, x[i].δ = y[i].δ ∧ x[i].β = y[i].β) :
    G.ticket a (E.merge sid x g) = G.ticket a (E.merge sid y g) :=
  ticket_congr a (fun i => by split; exact (h i).1; rfl) fun i => by split; exact (h i).2; rfl

theorem avg_mix (tk : CV G → G.Ticket) (htk : ∀ x y : CV G, (∀ i : G.Party, x[i].δ = y[i].δ ∧ x[i].β = y[i].β) → tk x = tk y)
    (nodes) (F : CV G → Rat) : avg F = avg fun o => avg fun d => F (mix E (tk o) nodes o d) := by
  have := avg_inj (fun p : CV G × CV G => (mix E (tk p.1) nodes p.1 p.2, mix E G.zeros G.zeros p.2 p.1)) ?_ fun p => F p.1
  · rw [avg_prod, avg_prod] at this
    simp only [avg_const] at this
    exact this.symm
  rintro ⟨o, d⟩ ⟨o', d'⟩ h
  have h1 (i : G.Party) := congrArg (fun p : CV G × CV G => p.1[i]) h
  have h2 (i : G.Party) := congrArg (fun p : CV G × CV G => p.2[i]) h
  simp only [mix, get_ofFn, Coins.mk.injEq] at h1 h2
  rw [htk o o' fun i => ⟨(h1 i).2.1, (h1 i).2.2.1⟩] at h1
  have ext {a b : Coins G} (h1 : a.s = b.s) (h2 : a.δ = b.δ) (h3 : a.β = b.β) (h4 : a.pad = b.pad) : a = b := by
    cases a; cases b; simp only [Coins.mk.injEq]; exact ⟨h1, h2, h3, h4⟩
  exact Prod.ext (vext fun i => ext (addMul_inj (h2 i).1) (h1 i).2.1 (h1 i).2.2.1 (addMul_inj (h2 i).2.2.2))
    (vext fun i => ext (addMul_inj (h1 i).1) (h2 i).2.1 (h2 i).2.2.1 (addMul_inj (h1 i).2.2.2))

end Faest.Static.LinAlg
