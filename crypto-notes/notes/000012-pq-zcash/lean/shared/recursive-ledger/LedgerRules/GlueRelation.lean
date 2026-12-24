import LedgerRules.WholeCircuitCheck
import LedgerRules.SignatureLaneRows
/-! The row back end, the glue of null (k = 0), sgx (1), sgt (2) as a relation over any gate algebra; on values it gives the recursive design's step. Rows that follow from packed rows of the compiled circuit. -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (v : Vars W N B) (d : Nat) (alg : U)
def polA : W := auOf A alg d (v.n 2) [v.w 6, v.w 7]
/-- a row at o: words key, token key, message, public word of the row file, siblings; bits active, sides -/
def rowsA : List Nat → N → N → Cks W N B × N × N
  | [], n, l => ([], n, l)
  | o :: r, n, l => let p := pth v (o + 4) d; let i := A.bits (p.map (·.1)); let y := rowsA r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.add i (A.cN 1)) l)
    ((.slot 1, .eqW A.tt (v.w (o + 3)) (A.H 1033 [v.w o, v.w (o + 2)])) :: (.slot 2, .eqW (v.b o) (A.climb DomainTagNumber.kn (A.H DomainTagNumber.kl [v.w o, v.w (o + 1)]) p) (v.w 6)) :: (.slot 3, .eqW (v.b o) (v.w (o + 2)) (v.w 4)) ::
      (.slot 4, .isT (v.b o) (A.le (A.cN 1) n)) :: (.slot 5, .isT (v.b o) (A.le l i)) :: (.slot 6, .eqW (v.b o) (v.w 5) (polA A v d alg)) :: y.1, y.2)
variable (k : Nat) (os : List Nat)
/-- words 0 public, 1 child's root, 2 x, 3 ca, 4 msg, 5 au, 6 kr, 7 hv; numbers need, last, t; bits on, la, keep -/
def runA := rowsA A v d alg os (A.selN (v.b 0) (v.n 0) (v.n 2)) (A.selN (v.b 0) (v.n 1) (A.cN 0))
def glueK : Cks W N B := let h := A.H 1024 [v.w 2, v.w 3]
  (.slot 7, .eqW (v.b 0) (if k = 0 then A.z else v.w 2) (A.H 1030 [A.n2 (v.n 0) (v.n 1), v.w 4, v.w 5])) :: (.slot 8, .isT (A.not (v.b 0)) (A.le (A.cN 1) (v.n 2))) ::
    (.slot 9, .eqW (A.not (v.b 0)) (v.w 5) (polA A v d alg)) :: (runA A v d alg os).1 ++ if k = 0 then [] else
    [(.slot 10, .eqW (v.b 0) (v.w 1) h), (.slot 11, if k = 1 then .eqW (v.b 2) (v.w 1) h else .eqN A.tt (runA A v d alg os).2.1 (A.cN 0))]
def glueP : List W := let y := (runA A v d alg os).2; let t := A.H 1030 [A.n2 y.1 (A.selN (v.b 1) (A.cN (0 - 1)) y.2), v.w 4, v.w 5]
  (if k = 0 then [A.sel (v.b 2) (A.H 1024 [t, A.z]) A.z] else if k = 1 then [A.H 1024 [t, A.sel (v.b 2) (v.w 3) A.z], v.w 1] else [v.w 1, v.w 5, v.w 4]) ++ os.map fun o => v.w (o + 3)
end
/-- the relation of the row file: public word H(key, message), one port -/
def rowR : Rel Ck := ⟨fun _ _ => [], fun A v => A.H 1033 [v.w 0, v.w 1], fun _ v => [v.w 0, v.w 1]⟩
theorem row_nat : rowR.Natural := fun h _ => ⟨rfl, (h.H _ [_, _]).symm, rfl⟩
def glueR (d : Nat) (alg : U) (k : Nat) (os : List Nat) : Rel Ck := ⟨fun A v => glueK A v d alg k os, fun _ v => v.w 0, fun A v => glueP A v d alg k os⟩
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (v : Vars W N B) {d : Nat} {alg : U}
include h
theorem pol_hom : f.w (polA A v d alg) = polA A' (after f v) d alg := by simp only [polA, auOf, h.H, h.pk, h.cN, map_cons, map_nil]; rfl
theorem rows_hom : ∀ os n l, rowsA A' (after f v) d alg os (f.n n) (f.n l) = Prod.map (mapC f) (Prod.map f.n f.n) (rowsA A v d alg os n l)
  | [], _, _ => rfl
  | o :: r, n, l => by
    have e := rows_hom r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.add (A.bits ((pth v (o + 4) d).map (·.1))) (A.cN 1)) l)
    have p : ((pth v (o + 4) d).map (·.1)).map f.b = (pth (after f v) (o + 4) d).map (·.1) := by simp only [pth, map_map]; rfl
    simp only [h.sub, h.selN, h.add, h.bits, h.cN, p, map_cons, map_nil] at e
    simp only [rowsA, show (after f v).b o = f.b (v.b o) from rfl, e, Prod.map, mapC, map_cons, map_nil, Chk.map, h.tt, h.H, h.climb, h.le, h.cN, h.bits, p, pth_hom, pol_hom h]; rfl
theorem run_hom (os) : runA A' (after f v) d alg os = Prod.map (mapC f) (Prod.map f.n f.n) (runA A v d alg os) := by simp only [runA, ← rows_hom h, h.selN, h.cN]; rfl
end
theorem glue_nat (d alg k os) : (glueR d alg k os).Natural := fun {_ _ _ _ _ _ f _ _} h v => by
  refine ⟨?_, rfl, ?_⟩ <;> simp only [glueR, glueK, glueP, run_hom h, Prod.map, mapC] <;> (repeat' split) <;>
    simp only [cons_append, map_cons, map_append, map_nil, map_map, Chk.map, h.z, h.H, h.n2, h.not, h.le, h.cN, h.tt, h.sel, h.selN, pol_hom h] <;> rfl
variable {W : Type} [DecidableEq W] (o : Ops W) (v : Vars W U Bool) (d : Nat) {alg : U} {sg : W → W → Bool}
def rowW (i : Nat) : Bool × Rb W × W := (v.b i, ⟨[v.w i, v.w (i + 1)], [], [], pth v (i + 4) d⟩, v.w (i + 2))
def gwW (k : Nat) (os : List Nat) : Gw W := ⟨k == 0, v.b 0, v.b 1, k < 2 && v.b 2, v.n 0, v.n 1, v.n 2, v.w 1, if k = 0 then zero o else v.w 2, v.w 3, v.w 4, v.w 5, v.w 6, v.w 7, os.map (rowW v d)⟩
variable {o v d}
theorem rowsA_ok : ∀ os n l, Ok (rowsA (val o) v d alg os n l).1 → ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → rows o sg d (v.w 6) (v.w 4) (os.map (rowW v d)) n l = some (rowsA (val o) v d alg os n l).2) ∧
    ∀ i ∈ os, v.w (i + 3) = o.H 1033 [v.w i, v.w (i + 2)] ∧ (v.b i → v.w 5 = polA (val o) v d alg)
  | [], _, _, _ => ⟨fun _ => rfl, nofun⟩
  | i :: r, n, l, h => by
    simp only [Ok, rowsA, forall_mem_cons, Chk.ok] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h⟩ := h
    have ih := rowsA_ok r _ _ h
    refine ⟨fun s => ?_, ⟨eq_of_beq h1, fun e => eq_of_beq (by rwa [e] at h6)⟩, ih.2⟩
    rw [← ih.1 s.2, map_cons, rowW, rows, ite_eq_left]
    · cases v.b i
      · exact congrFun (congrArg _ (UInt64.sub_zero n).symm) l
      · rfl
    · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth], s.1⟩, ?_⟩
      revert h2 h3 h4 h5; cases v.b i
      · intros; rfl
      · simp +contextual [Row.under, Row.place, Chk.ok, Alg.le, val, -UInt64.lt_one_iff]
/-- the checks give the step on the witness named by v; each row's public word is H(key, message) -/
theorem glue_ok {k os y q kn} (h : (glueR d alg k os).Holds o v y q) (m : k ≠ 0 → v.w 1 ∈ kn) : let z := (runA (val o) v d alg os).2
    ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → (gwW o v d k os).run o sg d alg kn = some z) ∧ (1 < k → z.1 = 0) ∧ q = (if k < 2 then Gw.root o (gwW o v d k os, z) :: [v.w 1].take k else [v.w 1, v.w 5, v.w 4]) ++
      os.map fun i => o.H 1033 [v.w i, v.w (i + 2)] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [glueR, glueK, cons_append, forall_mem_cons, forall_mem_append, Chk.ok] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have r := rowsA_ok (sg := sg) _ _ _ h4
  refine ⟨fun s => (ite_eq_left ?_).trans (r.1 s), fun e => ?_, congr (congrArg _ ?_) (map_congr_left fun i m => (r.2 i m).1)⟩
  · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨?_, h1⟩, by revert h2; simp only [gwW]; cases v.b 0 <;> simp [Alg.le, val, -UInt64.lt_one_iff]; exact decide_eq_true⟩, ?_⟩
    · match k, m, h5 with
      | 0, _, _ => exact beq_self_eq_true _
      | 1, m, e => have a := e _ (.head _); have b := e _ (.tail _ (.head _)); revert a b; simp only [gwW, contains_iff_mem.2 (m nofun)]; cases v.b 0 <;> cases v.b 2 <;> simp +contextual [val]
      | _ + 2, m, e => have a := e _ (.head _); revert a; simp only [gwW, contains_iff_mem.2 (m nofun)]; cases v.b 0 <;> simp +contextual [val]
    · cases e : (os.map (rowW v d)).any (·.1)
      · simpa [gwW, e, val, hc, polC, polA, auOf] using h3
      · obtain ⟨_, a, b⟩ := any_eq_true.1 e; obtain ⟨i, u, rfl⟩ := mem_map.1 a; exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((r.2 i u).2 b)))
  · match k, e, h5 with | _ + 2, _, e => exact eq_of_beq (b := 0) (e _ (.tail _ (.head _)))
  · match k with
    | 0 | 1 => cases e : v.b 2 <;> simp only [Gw.root, Gw.top, gwW, e] <;> rfl
    | _ + 2 => rfl
end LedgerRules.RecursiveRows
namespace CompiledCircuits
open TowerField RowChecker Leaf
/-- advice (premises, conclusions): three bits in one packed row; (a + n + 2 b + 4 c) x = 0 for bits a, b, c; 1 x = 0 -/
inductive Dv | tri (p q u : Kv) | cut (n : Bool) (a b c x : Kv) | lin (x : Kv)
def Dv.rows : Dv → List Rq × List Rq
  | tri p q u => let z := [p, q, u, p, q, u]; ([prs p (fx 0 z), prs u (fx 1 z), prs (add q u) (fx 2 z)], [([(p, p)], p), ([(q, q)], q), ([(u, u)], u)])
  | cut n a b c x => let e := add (ck (bitK n)) a
      ([([(a, a)], a), ([(b, b)], b), ([(c, c)], c), ([(add e (add (scl 2 b) (scl 4 c)), x)], [])], [([(e, x)], []), ([(b, x)], []), ([(c, x)], [])])
  | lin x => ([([(ck 1, x)], [])], [([], x)])
def more (T : Array RowChecker.Row) (ds : List Dv) : Array RowChecker.Row := let i := index T
  T ++ (ds.flatMap fun e => if e.rows.1.all fun q => T[i.find (toRow q)]? = some (toRow q) then e.rows.2.map toRow else []).toArray
def Rel.checkD (R : Rel ν) (cv : Nat → Leaf.Dg) (b : ByteArray) (cap : Nat) (ds : List Dv) (p : Prog) (L : Lay) : Bool := let T := more (tableC b) ds; CompiledCircuits.check T cap (R.stm cv) (index T).find p L
end CompiledCircuits
#print axioms LedgerRules.RecursiveRows.glue_ok
#print axioms LedgerRules.RecursiveRows.glue_nat
