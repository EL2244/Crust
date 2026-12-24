import LedgerRules.RegistryCacheVal
import ServiceJoin.CacheIdsKeepDerivations
/-! Rows => the cache's Der passes up (keepsC); val's step and Val (valC). -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
section
variable {o : LedgerRules.Ops W4} {P : Par} {E : ℕ → W4} {v : Vars W4 U Bool} {«D» : Cs W4}
theorem ev_ofJ : ∀ {p x}, evL o x p ⊆ D → CachedHistory.Ev o D x p
  | [], _, _ => trivial | _ :: _, _, h => ⟨h (.head _), ev_ofJ (cons_subset.1 h).2⟩
theorem full_ofJ {g} : ∀ {k i}, fullL o g k i ⊆ D → Full o D g k i
  | 0, _, _ => trivial | _ + 1, _, h => have z := append_subset.1 (cons_subset.1 h).2; ⟨h (.head _), full_ofJ z.1, full_ofJ z.2⟩
theorem page_ofJ {g} (h : pageL o g ⊆ D) : Page o 5 D g := have z := append_subset.1 h; ⟨full_ofJ z.1, fun _ l => z.2 (mem_map_of_mem (mem_range.2 l))⟩
theorem at8J {g : ℕ → Cs W4} (h : (range 8).flatMap g ⊆ D) {i} (l : i < 8) : g i ⊆ D := fun _ m => h (mem_flatMap.2 ⟨i, mem_range.2 l, m⟩)
theorem hs_of {sv n} (h : hsL o P v sv n ⊆ D) : HsC P D v o sv n := by
  simp only [hsL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d, e, -⟩ := h
  exact ⟨a, b, fun _ l => c (mem_map_of_mem (mem_range.2 l)), page_ofJ d, e⟩
theorem val_of (h : valL o P v ⊆ D) : ValC P D v o := by
  simp only [valL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, c, fun _ l => by have := cons_subset.1 (at8J d l); exact ⟨this.1, ev_ofJ this.2⟩, b⟩
end
theorem head4 : ∀ l : List TowerField.K, (CompiledCircuits.grp (l.take 4)).head? = (CompiledCircuits.grp l).head?
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl
theorem h_out (o : LedgerRules.Ops W4) (sv u) : (hR sv).out (val o) u = o.H (if sv then 1042 else 1040) ([u.w 0] ++ (wordsQuad (val o) (u.w 0) ((range 8).map (frow u))).tail) := rfl
variable {c : CompiledCircuits.Cfg} {b : ℕ → ByteArray} {f : ℕ → Ad} {xb : ℕ → ℕ → Bool} {e : AdC} (n : c.ts = 1) {«D» : Cs W4} {T : ℕ → ℕ → UInt64} {w : Asg}
local notation "I" => CompiledCircuits.Cfg.instQ c n (CompiledCircuits.Cfg.chid c) QuadByteHash.p12
theorem cE_ok : ∀ k ≤ 8, CachedHistory.cw (val (I).o) (cE c) k = emp (I).o k := fun k _ => ((I).real.num (encW (cE c k))).trans ((I).real.de _)
attribute [local irreducible] Rel.checkC Rel.checkCL Rel.checkGJ Rel.checkY glueC FrameRows.check okQ cE hsR Jn.hvR Jn.dvR Jn.upR valR hsL ListInstance.hvL ListInstance.dvL ListInstance.upL valL
/-- the file's first port is its word, and the be columns hold bits -/
theorem fil_ok {i p hr l} {ports : List (LedgerRules.ChainCircuits.Row W4 U Bool)} (s : (ob c b f p (i, w)).Sat Leaf.RealLg) (hN : (flR c i).Natural) (k : filOk c b e i = true) (z : ¬ (i = 2 ∨ i = 4)) (nc : NC (I).o.H (zero (I).o) D)
    (a : opnL (I).o (wit (e.op i).2 decW w) (tagC i) ∈ D) : let u := l ++ (wordsQuad (val (I).o) hr ports).tail; l.length = (if tagC i = 1041 then 3 else 1) → (tagC i, u) ∈ D →
    (flR c i).out (val (I).o) (wit (file e i).2 decW w) = (I).o.H (tagC i) u →
    ((CompiledCircuits.grp (((pc (file e i)).take 4).map w)).map decW).head? = some ((I).o.H (tagC i) u) ∧ ∀ y ∈ bes e i, Bit (w y) := fun ll m q => by
  simp only [filOk, Bool.and_eq_true, decide_eq_true_eq] at k; obtain ⟨⟨k1, k2⟩, k3, k4⟩ := k
  have r := relC_sound real_graph (I).real s.1 s.2.1 s.2.2 (moved_nat hN _ _) k1
  have t : ((CompiledCircuits.grp (((pc (file e i)).take 4).map w)).map decW).head? = some ((I).o.H (tagC i) (l ++ (wordsQuad (val (I).o) hr ports).tail)) := by
    rw [map_take, head?_map, head4, ← head?_map]
    exact (congrArg head? r.2.2).symm.trans (congrArg some ((eq_of_beq ((forall_mem_append.1 r.1).2 _ (.head _))).trans q))
  refine ⟨t, be_bits («I» := (I)) real_graph s nc k2 (fun y u => ?_) (by rw [ll]; split <;> rfl) a m (by rw [← t, ← k4, map_take, head?_map, head?_map, head4]; rfl)⟩
  rw [bes, ite_eq_right z] at u; obtain ⟨j, g, rfl⟩ := mem_map.1 u; have u := mem_range.1 g
  exact ⟨j, u, by rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl⟩
variable (ok : c.ok = true) (nx : NC (CompiledCircuits.Cfg.instQ c n c.chid QuadByteHash.p12).o.H (zero (CompiledCircuits.Cfg.instQ c n c.chid QuadByteHash.p12).o) D)
include ok nx
theorem hsC {i} (m : i = 1 ∨ i = 3) (r : Rows b xb i w) (fr : FrameRows.check (fr c i) (b i) (cap i) (f i).1 (f i).2 = true) (k : cacOk c b f e i = true) (u : calC c e (I) T i w ⊆ D)
    (kid : if i = 3 then Svc c e (I) D w else CachedHistory.Kid (I).o c.P true c.dQuad D (gq e i w).1 (gq e i w).2 false) : (ob c b f true (i, w)).Keeps (Jn.Der (I).o c.P true c.dQuad 5 D) := by
  have s : (ob c b f true (i, w)).Sat Leaf.RealLg := r.sat (by rcases m with rfl | rfl <;> rfl)
  have z : ¬ (i = 2 ∨ i = 4) := by omega
  have t : tagC i = if decide (i = 3) then 1042 else 1040 := by rcases m with rfl | rfl <;> rfl
  have kd : (ob c b f true (i, w)).1.g.kids = 0 := by rcases m with rfl | rfl <;> rfl
  simp only [cacOk, calC, glR, show i ≠ 2 by omega, show i ≠ 4 by omega, show i ≠ 10 by omega, ite_false, or_self, Bool.and_eq_true, decide_eq_true_eq, cons_subset, append_subset] at k u
  obtain ⟨k1, k2, k3, -⟩ := k; obtain ⟨u1, u2, u3, u4, -⟩ := u
  have fl : flR c i = hR (i = 3) := ite_eq_right (by omega)
  obtain ⟨y, bit⟩ := fil_ok n (l := [(gq e i w).1]) (hr := (gq e i w).1) (ports := (gq e i w).2) s (by rw [fl]; exact h_nat _) k2 z nx u1 (by rcases m with rfl | rfl <;> rfl) u3 (by rw [fl, t]; exact h_out ..)
  rw [t] at u2 u3 y
  rcases m with rfl | rfl
  · have h := relJ («I» := (I)) (hs_nat c.P (cE c) false S.lh) s bit (freeJ c n) k1; rw [show map _ (e.g 1).1.port = _ from k3] at h
    exact hs_keepJ (u := wit (file e 1).2 decW w) s fr (cE_ok n) (c.ok_P ok) kd nx h u2 u3 y kid (hs_of u4)
  · have h := relJ («I» := (I)) (Jn.hv_nat c.P (cE c) S.lv) s bit (freeJ c n) k1; rw [show map _ (e.g 3).1.port = _ from k3] at h
    exact hv_keepJ (u := wit (file e 3).2 decW w) s fr (cE_ok n) (c.ok_P ok) kd nx h u2 u3 y kid u4
/-- hs needs its child's rows (tabQ), hv the service's -/
theorem keepsC (d : c.m = 8) {i} (m : i ∈ [1, 2, 3, 4]) (r : Rows b xb i w) (fr : FrameRows.check (fr c i) (b i) (cap i) (f i).1 (f i).2 = true) (k : cacOk c b f e i = true) (u : calC c e (I) T i w ⊆ D)
    (h1 : i = 1 → c.cut.inn (I).o ((hR false).port (val (I).o) (wit e.h.p.2 decW w)) (rowsT c e.h T w)) (h3 : i = 3 → Svc c e (I) D w) : (ob c b f true (i, w)).Keeps (Jn.Der (I).o c.P true c.dQuad 5 D) := by
  simp only [mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl
  · refine hsC n ok nx (.inl rfl) r fr k u ⟨_, ?_, fun _ z => u (.tail _ (.tail _ (.tail _ (mem_append_right _ z))))⟩
    have := (h1 rfl).2 _ _ (by rw [d]; rfl) rfl; rw [show (c.ts == 1) = true from beq_iff_eq.2 n] at this
    exact this
  all_goals have s : (ob c b f true (_, w)).Sat Leaf.RealLg := r.sat rfl
  · obtain ⟨k1, k3⟩ := Bool.and_eq_true_iff.1 k
    have h := relJ («I» := (I)) (Jn.up_nat (cE c)) s (bs := []) nofun (freeJ c n) k1; rw [show map _ (e.g 2).1.port = _ from of_decide_eq_true k3] at h
    exact up_keepJ s fr (cE_ok n) rfl h u
  · exact hsC n ok nx (.inr rfl) r fr k u (h3 rfl)
  · obtain ⟨k1, k3⟩ := Bool.and_eq_true_iff.1 k
    have h := relJ («I» := (I)) (Jn.dv_nat (cE c) S.lb) s (bs := []) nofun (freeJ c n) k1; rw [show map _ (e.g 4).1.port = _ from of_decide_eq_true k3] at h
    exact dv_keepJ s fr (cE_ok n) rfl h u
theorem valC (d : c.m = 8) {sg lk rr a alg} (r : Rows b xb 10 w) (fm : Frm (ob c b f false (10, w)) [S.hc]) (k : cacOk c b f e 10 = true) (u : calC c e (I) T 10 w ⊆ D) :
    let x := ob c b f false (10, w); let i := vin c e w
    App2 (I) c.P (outQuad c.P true c.dQuad c.m) sg lk rr a alg x [.baseStep (.v i.1 i.2)] ∧ (Jn.Der (I).o c.P true c.dQuad 5 D (decW (Leaf.d4 (x.σ 1000) 6)) → Jn.Val (I).o c.P true c.dQuad 5 D i.1.anc i.2.e (i.2.hist.take c.m)) := by
  have s : (ob c b f false (10, w)).Sat Leaf.RealLg := r.sat rfl
  simp only [cacOk, calC, glR, Nat.reduceEqDiff, ite_false, ite_true, or_self, Bool.and_eq_true, decide_eq_true_eq, cons_subset, append_subset, all_cons] at k u
  obtain ⟨k1, k2, k3, k5⟩ := k; obtain ⟨u1, u3, u4⟩ := u
  have bit := (fil_ok n (l := [_, _, _]) (hr := (vin c e w).2.hr) (ports := (vin c e w).2.hist.take 8) s (o_nat c.vt_nat) k2 (by decide) nx u1 rfl u3 rfl).2
  have h := relJ («I» := (I)) (val_nat c.P) s bit (freeJ c n) k1
  rw [show map _ (e.g 10).1.port = _ from k3] at h; rw [d]
  exact val_appJ real_graph s fm rfl nx (c.ok_P ok) c.vt_nat h k5 (val_of u4) u3
omit ok nx in
/-- the test of hs holds tabQ's premise -/
theorem cac_h (k : cacOk c b f e 1 = true) : okQ c (hR false) (b 1) e.j e.h = true := by
  simp only [cacOk, Nat.reduceEqDiff, ite_false, or_self, Bool.and_eq_true, decide_false, Bool.false_or] at k; exact k.2.2.2
#print axioms keepsC
#print axioms valC
end CompiledCircuits.DerivationTables
