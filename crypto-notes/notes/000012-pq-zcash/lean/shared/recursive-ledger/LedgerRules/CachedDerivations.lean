import LedgerRules.CachedGlueNatural
import LedgerRules.GlueRowsToSteps
import LedgerRules.HistoryBehindPort
/-! checkX, checkY => Holds; derivations of caches from linked objects. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows
/-- checkX on the plain algebra: the same text for hs, hv, up, val, which make no call with a free key -/
def Rel.checkY (R : Rel ν) (cv : Nat → Dg) (b : ByteArray) (cap : Nat) (bs : List Nat) (ds : List Dv) (es : List Dw) (p : Prog) (L : Lay) : Bool := let T := tabX b bs ds es; CompiledCircuits.check T cap (R.stm cv) (index T).find p L
theorem Dw.ok {w} (one : w 168 = 1#64) (e : Dw) (h : ∀ q ∈ e.rows.1, Holds w q) : ∀ q ∈ e.rows.2, Holds w q := by
  cases e <;> simp only [rows, List.forall_mem_cons, holds_mul, holds_zero, ev_add, ev_ck one, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  · rw [← h]; constructor <;> (kq; ring)
  · rw [h.1, h.2.1, h.2.2]; rfl
theorem tabX_holds {w b bs ds es} (one : w 168 = 1#64) (s : (glueC b).Sat w) (bit : ∀ c ∈ bs, Bit (w c)) : ∀ r ∈ tabX b bs ds es, r.Holds w := fun r m => by
  have h := more_holds (ds := ds) one fun r m => (Array.mem_append.1 m).elim (tableC_holds s r) fun (m : r ∈ (bs.map fun c => toRow ([(vr c, vr c)], vr c)).toArray) => by
    obtain ⟨c, u, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 m)
    rw [holds_toRow, holds_mul, ev_vr]; exact (kmul_idem _).2 (bit c u)
  refine (Array.mem_append.1 m).elim (h r) fun m => ?_
  obtain ⟨e, -, m⟩ := List.mem_flatMap.1 (List.mem_toArray.1 m)
  split at m
  · obtain ⟨q, u, rfl⟩ := List.mem_map.1 m
    exact (holds_toRow q).2 (e.ok one (fun q z => (holds_toRow q).1 (h _ (Array.mem_of_getElem? (of_decide_eq_true (List.all_eq_true.1 ‹_› q z))))) q u)
  · cases m
/-- the words of an instance whose tags 68 and 1044 are the two calls with a free key (cv = 0 there) -/
def Free (o : LedgerRules.Ops W4) (c : Cf) : Prop := (∀ k j, o.H 68 [decW k, decW j] = decW (cmpC c 32 10 k ⟨j.a, 0, 0, 0⟩ Z)) ∧ ∀ k g w, o.H 1044 [decW k, decW g, decW w] = decW (cmpC c 40 27 k g ⟨w.a, 0, 0, 0⟩)
theorem homX {ρ : Env} {o cv} (h : RealOn o ρ.c cv decW encW) (hx : ρ.x = extH o decW encW) (f : Free o ρ.c) : Hom (evF ρ decW) (tmX cv) (val o) :=
  { CompiledCircuits.hom h hx with
    H := fun t xs => by
      simp only [tmX]; split
      · rename_i k j; exact (congrArg decW (v4_call ..)).trans (f.1 (V4 ρ k) (V4 ρ j)).symm
      · rename_i k g w; exact (congrArg decW (v4_call ..)).trans (f.2 (V4 ρ k) (V4 ρ g) (V4 ρ w)).symm
      · exact hT h hx _ _ }
namespace FrameRows
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {R : Rel Ck} (hN : R.Natural) {x : Ob} (s : x.Sat Lg) {bs : List Nat} {ds es p L} (bit : ∀ c ∈ bs, Bit (x.2 c))
include hL
section
include hN s bit
theorem relY (k : R.checkY I.cv x.1.b x.1.cap bs ds es p L = true) : R.Holds I.o (wit L decW x.2) (decW (d4 x.2 169)) ((grp ((p.port.map (·.2)).map x.2)).map decW) :=
  have z := check_sat hL (extH I.o decW encW) s.1 s.2.1 k (tabX_holds s.1 s.2.2 bit)
  wit_eq L x.2 realC _ ▸ (stm_iff (ρ := L.env x.2 realC _) hN I.real rfl (by simpa using (congrArg List.length z.2.2).symm)).1 z
theorem relX (f : Free I.o realC) (k : R.checkX I.cv x.1.b x.1.cap bs ds es p L = true) : R.Holds I.o (wit L decW x.2) (decW (d4 x.2 169)) ((grp ((p.port.map (·.2)).map x.2)).map decW) := by
  obtain ⟨z, u, q⟩ := check_sat hL (extH I.o decW encW) s.1 s.2.1 k (tabX_holds s.1 s.2.2 bit)
  obtain ⟨a, b, c⟩ := hN (homX (ρ := L.env x.2 realC (extH I.o decW encW)) (cv := I.cv) I.real rfl f) vars
  rw [← wit_eq L x.2 realC (extH I.o decW encW), Rel.Holds, a, b, c, ← q]
  refine ⟨?_, congrArg decW (D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl)).symm, by simp only [Rel.stmX, grp_flat, List.map_map]; rfl⟩
  simpa only [Rel.stmX, List.forall_mem_flatMap, List.forall_mem_map, zeros_iff (ρ := L.env x.2 realC (extH I.o decW encW)) I.real] using z
end
/-- pay as a leaf for V without the child (premise Two; its rows: stepR and kid_of) -/
theorem out_app {P H Au} {u : Cut P H} (hu : u.R.Natural) (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) {Gs j gs} (c : u.R.checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true)
    (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) (r : let i := u.inp (wit L decW x.2); x.1.read x.2 = [.v i.1 i.2]) : x.App I P u.out Au := fun _ v _ => have h := leaf hL s k hu c f
  r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 h.1⟩))⟩, v⟩, h.2.1 ▸ .head _⟩
example {P d m R} : (cutQuad P false true d m R).out = CachedHistory.outQuad P true d m := rfl
/-- T (e.g. Der) passes from the children's roots to the object's -/
def Ob.Keeps (T : W4 → Prop) (x : Ob) : Prop := (∀ o ∈ x.1.g.ks, T (decW (d4 (x.σ o) 6))) → T (decW (d4 (x.σ 0) 300))
/-- ports that start with the frame's -/
theorem aligned (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) (n : x.1.g.kids ≤ 2) (r : List Nat) : (grp ((x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ r).map x.2)).map decW =
    decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) ++ (grp (r.map x.2)).map decW := by
  rw [List.map_append, List.map_append, List.map_take, List.map_take, List.map_drop, (fr hL s k).2.2, Cfg.ks]
  match x.1.g.kids, n with | 0, _ | 1, _ | 2, _ => rfl
/-- with st = hs_step, bd_step, up_step (c = the children's words in the text) on the Holds of relX or relY -/
theorem keeps {T} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) {c e : List W4} (n : x.1.g.kids = c.length) (m : c.length ≤ 2) {r v y}
    (h : R.Holds I.o v y ((grp ((x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ r).map x.2)).map decW)) (t : (R.port (val I.o) v).tail = c ++ e) (st : (∀ a ∈ c, T a) → ∃ z, R.port (val I.o) v = z :: (c ++ e) ∧ T z) : x.Keeps T := fun g => by
  have q := h.2.2.trans (aligned hL s k (by omega) r)
  rw [q] at t st
  obtain ⟨z, a, b⟩ := st ((List.append_inj t (by simp [Cfg.ks, n])).1 ▸ List.forall_mem_map.2 g)
  exact (List.cons.inj a).1 ▸ b
section
open LedgerRules.ChainCircuits.CachedHistory
variable {P : LedgerRules.ChainCircuits.Par} {d : Nat} {D : Cs W4} {E : Nat → W4} {v : Vars W4 U Bool} {y : W4} {r : List Nat} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) (hE : ∀ k ≤ 8, cw (val I.o) E k = emp I.o k)
local notation "Pq" => List.map decW (grp (List.map (Prod.snd x) (List.take 8 (Kd.F (Prod.fst x)) ++ List.take 4 (List.drop 14 (Kd.F (Prod.fst x))) ++ r)))
variable (D v) in
/-- the calls of up, bd, hs lie in D -/
def UpC (o : LedgerRules.Ops W4) : Prop := cr (v.w 1) (v.w 2) (v.w 3) ∈ D ∧ cr (v.w 4) (v.w 5) (v.w 6) ∈ D ∧ (∀ i < 8, let p := 20 + 12 * i; let s := fun a b => CachedHistory.Un.c o ⟨a, b, v.w (p+1), v.b (p+2)⟩
    s (v.n p) (v.n (p+1)) ∈ D ∧ s (v.n p) (if v.b (p+1) then v.n (p+3) else v.n (p+1)) ∈ D ∧ s (v.n (p+2)) (v.n (p+3)) ∈ D ∧ Ev o D (CachedHistory.hc o (s (v.n (p+2)) (v.n (p+3)))) (pth v (p+4) 8)) ∧
  Full o D (fun i => v.w (20 + 12 * i)) 3 0 ∧ Full o D (slO (val o) v) 3 0 ∧ Ev o D (CachedHistory.full o (fun i => v.w (20 + 12 * i)) 3 0) (pth v 10 5) ∧ Ev o D (CachedHistory.full o (slO (val o) v) 3 0) (pth v 10 5) ∧
  cr (if v.b 1 then v.w 2 else v.w 4) (v.w 2) ((val o).climb 1026 (CachedHistory.full o (slO (val o) v) 3 0) (pth v 10 5)) ∈ D
variable (P D E v) in
def BdC (o : LedgerRules.Ops W4) (n : Nat) : Prop := cr (v.w 4) (v.w 5) (v.w 6) ∈ D ∧ lnE P E o D v n 7 ∧ (∀ i < 8, let y := lnA (val o) E v n i; let s : CachedHistory.Un W4 := ⟨y.2.1, y.1.1, y.2.2, true⟩
    s.c o ∈ D ∧ Ev o D (CachedHistory.hc o (s.c o)) (pth v (22 + (n + 12) * i) 8) ∧ CachedHistory.Un.c o ⟨y.2.1, y.1.1, y.1.2, false⟩ ∈ D) ∧ Page o 5 D (bdF (val o) E v n) ∧ cr (v.w 4) (v.w 5) (CachedHistory.pad o (CachedHistory.full o (bdF (val o) E v n) 3 0) 5) ∈ D
variable (P D v) in
def HsC (o : LedgerRules.Ops W4) (sv : Bool) (n : Nat) : Prop := LedgerRules.ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) ∈ D ∧ liftC o (lfL P o v (v.w 4) n) ⊆ D ∧ (∀ j < 8, (port o (v.n 1) sv (prow v j)).c o ∈ D) ∧ Page o 5 D (hsF (val o) v sv) ∧
  cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hsF (val o) v sv) 3 0) 5) ∈ D
include s k hE
theorem up_keeps (n : x.1.g.kids = 2) (h : (upR E).Holds I.o v y Pq) : UpC D v I.o → x.Keeps (CachedHistory.Der I.o P true d 5 D) := fun ⟨a, b, c, e, f, g, i, j⟩ =>
  keeps hL s k (c := [_, _]) (e := []) n (Nat.le_refl _) h rfl fun t => h.2.2 ▸ up_step hE h (t _ (.head _)) (t _ (.tail _ (.head _))) a b c e f g i j
theorem bd_keeps {m} (l : m < 2 ^ 20) (n : x.1.g.kids = 1) (h : (bdR E m).Holds I.o v y Pq) : BdC P D E v I.o m → x.Keeps (CachedHistory.Der I.o P true d 5 D) := fun ⟨a, b, c, e, f⟩ =>
  keeps hL s k (c := [_]) (e := []) n (Nat.le_succ _) h rfl fun t => h.2.2 ▸ bd_step hE l h (t _ (.head _)) a b c e f
/-- kid: what the imported circuit's verifier attests on the port rows -/
theorem hs_keeps {sv m} (hP : P.Ok) (n : x.1.g.kids = 0) (h : (hsR P E sv m).Holds I.o v y Pq) (kid : CachedHistory.Kid I.o P true d D (v.w 1) ((List.range 8).map (prow v)) sv) : HsC P D v I.o sv m → x.Keeps (CachedHistory.Der I.o P true d 5 D) :=
  fun ⟨a, b, c, e, f⟩ => keeps hL s k (c := []) (e := [_]) n (Nat.zero_le _) h rfl fun _ => h.2.2 ▸ hs_step hP hE h kid a b c e f
end
/-- linked objects that keep T: Lost, or T holds of every child of x -/
theorem kept {T n ka} {l : List Ob} (g : ∀ y ∈ x :: l, y.Sat Lg ∧ check y.1.g y.1.b y.1.cap y.1.p y.1.L = true ∧ y.1.g.n = n ∧ y.1.g.ka = ka) (t : ∀ y ∈ l, y.1.pub ∧ y.Keeps T) (k : Links l) (j : Link x l) :
    Lost n ka (x.σ 0) (x :: l) ∨ ∀ o ∈ x.1.g.ks, T (decW (d4 (x.σ o) 6)) := Classical.or_iff_not_imp_left.2 fun z => by
  have : ∀ r ⊆ l, Links r → ∀ a ∈ heads (x :: l), ∀ y ∈ r, kh (fV realC) 0 n a ka = d4 y.2 169 → T (decW (d4 a 6)) := fun r => by
    induction r with
    | nil => exact fun _ _ _ _ => nofun
    | cons y r ih =>
      intro s k a m; have ⟨u, s⟩ := List.cons_subset.1 s; have ih := ih s k.2
      refine List.forall_mem_cons.2 ⟨fun e => ?_, ih a m⟩
      obtain ⟨p, c, rfl, rfl⟩ := g y (.tail _ u); have f := fr hL p c; have i : ∀ o ∈ 0 :: y.1.g.ks, y.σ o ∈ heads (x :: l) := fun o q => List.mem_flatMap.2 ⟨y, .tail _ u, List.mem_map_of_mem q⟩
      rw [show d4 a 6 = d4 (y.σ 0) 6 from Classical.byContradiction fun w => z (.inl ⟨a, .tail _ m, _, .tail _ (i 0 (.head _)), e.trans f.1, w⟩), f.2.1.resolve_right fun h => z (.inr ⟨y, .tail _ u, h⟩)]
      exact (t y u).2 fun o q => let ⟨v, w, e⟩ := (k.1 (t y u).1).kid hL p c q; ih _ (i o (.tail _ q)) v w e
  obtain ⟨p, c, rfl, rfl⟩ := g x (.head _)
  exact fun o q => let ⟨v, w, e⟩ := j.kid hL p c q; this l (List.Subset.refl _) k _ (List.mem_append_left _ (.tail _ (List.mem_map_of_mem q))) v w e
#print axioms relX
#print axioms up_keeps
#print axioms bd_keeps
#print axioms hs_keeps
#print axioms kept
#print axioms out_app
end FrameRows
end CompiledCircuits
