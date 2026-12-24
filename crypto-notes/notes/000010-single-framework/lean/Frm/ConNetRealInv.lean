import Frm.ConNetRealStep
import Frm.ConRevLate
namespace Frm.Con
open Skel Skel.Dist Classical Lean.Grind Frm.Sig
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

def Rnd.lift : Rnd Pt Unit → X → Rnd Pt X
  | .idle, _ => .idle | .com _ h, k => .com k h | .listed _ L, k => .listed k L | .shown _ L, k => .shown k L | .done L, _ => .done L
noncomputable def fillP (ap : List (Appr Pt In)) (st : Sess Pt In → Pt → Rnd Pt Unit) (n : CLab Pt In → X) : NPS Pt In X :=
  fun i => (ap.filter fun a => decide (a.1 = i), fun s => (st s i).lift (n (i, s)))
def fillC (cs : List (CLab Pt In × Option Y)) (n : CLab Pt In → X) : Cs Pt In Y :=
  cs.map fun c => ⟨c.1, c.2.getD (S.φ (n c.1)), c.2.isSome⟩
noncomputable def fillN (u : LR Pt In X Y HX HY) (n : CLab Pt In → X) : NS Pt In X Y HX HY :=
  (fillP u.appr u.F.st n, ((u.key, u.given), (fillC S u.F.cs n, (u.F.log, u.τ))))
abbrev Fx (Pt In X : Type) := CLab Pt In → Option X
noncomputable def lawN (fx : Fx Pt In X) (c : CLab Pt In) : Dist X := match fx c with | some v => .pure v | none => unif S.uX
noncomputable def mixN (fx : Fx Pt In X) (l : List (CLab Pt In)) : Dist (CLab Pt In → X) := prodF (lawN S fx) (fun _ => 0) l

theorem mix_some {fx : Fx Pt In X} {l n} (h : (mixN S fx l).Supp n) {c} (hc : c ∈ l) {v} (e : fx c = some v) : n c = v := by
  have := prodF_supp h c hc
  simp only [lawN, e] at this; exact supp_pure this
theorem mix_draw {fx : Fx Pt In X} {l} (hn : l.Nodup) {c} (hc : c ∈ l) (e : fx c = none) (G) :
    (mixN S fx l).E G = (unif S.uX).E fun v => (mixN S (put fx c (some v)) l).E G := by
  unfold mixN
  rw [prodF_extract _ _ hn hc 0 G]
  simp only [lawN, e]
  refine E_congr _ fun v => ?_
  rw [prodF_extract _ _ hn hc 0 G]
  simp only [lawN, put_self, E_pure]
  refine prodF_congr _ (fun j _ => ?_) _
  by_cases a : j = c
  · subst a; rw [setAt_self, setAt_self]; exact fun _ => rfl
  · rw [setAt_ne _ _ a, setAt_ne _ _ a]; simp only [lawN, put_ne _ _ a]; exact fun _ => rfl
theorem mix_cons {fx : Fx Pt In X} {l c} (e : fx c = none) (G) :
    (mixN S fx (c :: l)).E G = (mixN S fx l).E fun n => (unif S.uX).E fun k => G (setAt n c k) := by
  rw [E_comm]; simp only [mixN, prodF, lawN, e, E_bind, E_map]

theorem fillP_appr (ap : List (Appr Pt In)) (st) (n : CLab Pt In → X) (i W m) :
    Approved (fillP ap st n i).1 i W m ↔ Approved ap i W m := by simp [Approved, fillP]
theorem fillP_cons (ap : List (Appr Pt In)) (st) (n : CLab Pt In → X) (a) :
    put (fillP ap st n) a.1 (a :: (fillP ap st n a.1).1, (fillP ap st n a.1).2) = fillP (a :: ap) st n := funext fun j => by
  by_cases e : j = a.1
  · subst e; simp [put_self, fillP]
  · rw [put_ne _ _ e]; simp [fillP, List.filter_cons, Ne.symm e]
theorem fillP_put (ap : List (Appr Pt In)) (st) {n n' : CLab Pt In → X} (i s g) (h : ∀ c, c ≠ (i, s) → n' c = n c) :
    put (fillP ap st n) i ((fillP ap st n i).1, put (fillP ap st n i).2 s (g.lift (n' (i, s)))) =
      fillP ap (put st s (put (st s) i g)) n' := funext fun j => by
  by_cases e : j = i
  · subst e
    rw [put_self]
    refine Prod.ext rfl (funext fun s' => ?_)
    by_cases e' : s' = s
    · subst e'; simp only [fillP, put_self]
    · simp only [fillP, put_ne _ _ e', h (j, s') fun z => e' (Prod.mk.inj z).2]
  · rw [put_ne _ _ e]
    refine Prod.ext rfl (funext fun s' => ?_)
    simp only [fillP, h (j, s') fun z => e (Prod.mk.inj z).1]
    by_cases e' : s' = s
    · subst e'; simp only [put_self, put_ne _ _ e]
    · simp only [put_ne _ _ e']
theorem fillP_same (p : NPS Pt In X) (i) : put p i ((p i).1, (p i).2) = p := put_id p i

theorem fillC_labels (F : Front Pt In Y) (n : CLab Pt In → X) (s L) :
    F.Labels s L ↔ ∀ p ∈ s.2.1.map fun j => (L j, (j, s)), (fillC S F.cs n)[p.1]?.map (·.lab) = some p.2 := by
  simp only [Front.Labels, fillC, List.forall_mem_map, List.getElem?_map, Option.map_map]; rfl
theorem fillC_values (F : Front Pt In Y) (n : CLab Pt In → X) (s L B) :
    F.Values s L B ↔ ∀ p ∈ s.2.1.map fun j => (L j, B j), ∃ b, (fillC S F.cs n)[p.1]? = some ⟨b, p.2, true⟩ := by
  simp only [Front.Values, fillC, List.forall_mem_map, List.getElem?_map]
  refine forall_congr' fun j => forall_congr' fun _ => exists_congr fun b => ?_
  cases F.cs[L j]? with
  | none => simp
  | some c => obtain ⟨a, _ | y⟩ := c <;> simp
theorem fillC_open (cs : List (CLab Pt In × Option Y)) (n : CLab Pt In → X) {h c} (e : cs[h]? = some (c, none)) :
    (fillC S cs n).modify h (fun c => { c with opened := true }) = fillC S (cs.modify h fun z => (z.1, some (S.φ (n c)))) n := by
  refine List.ext_getElem? fun j => ?_
  simp only [fillC, List.getElem?_modify, List.getElem?_map]
  by_cases a : h = j
  · subst a; simp [e]
  · cases cs[j]? <;> simp [a]
theorem fillC_new (cs : List (CLab Pt In × Option Y)) (n : CLab Pt In → X) (c k) (h : ∀ z ∈ cs, z.2 = none → z.1 ≠ c) :
    fillC S cs n ++ [⟨c, S.φ k, false⟩] = fillC S (cs ++ [(c, none)]) (setAt n c k) := by
  simp only [fillC, List.map_append, List.map_cons, List.map_nil, setAt_self, Option.getD_none, Option.isSome_none]
  congr 1
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨a, _ | y⟩ := z
  · rw [setAt_ne _ _ (h _ hz rfl)]
  · rfl

def KeyOk (u : LR Pt In X Y HX HY) (l : List (CLab Pt In)) (fx : Fx Pt In X) (i : Pt) (s : Sess Pt In) : Rnd Pt Unit → Prop
  | .idle => (i, s) ∉ l ∧ fx (i, s) = none
  | .com _ h => (i, s) ∈ l ∧ fx (i, s) = none ∧ u.F.cs[h]? = some ((i, s), none)
  | .listed _ L => (i, s) ∈ l ∧ fx (i, s) = none ∧ u.F.cs[L i]? = some ((i, s), none)
  | .shown _ _ => (i, s) ∈ l ∧ fx (i, s) = some (u.kk s i)
  | .done _ => True
structure NInv (u : LR Pt In X Y HX HY) (l : List (CLab Pt In)) (fx : Fx Pt In X) : Prop where
  nd : l.Nodup
  key : ∀ i s, KeyOk u l fx i s (u.F.st s i)
  cs : ∀ z ∈ u.F.cs, z.2 = none → z.1 ∈ l
theorem KeyOk.move {u u' : LR Pt In X Y HX HY} {l l' fx fx' i s g} (h : KeyOk u l fx i s g) (hl : (i, s) ∈ l' ↔ (i, s) ∈ l)
    (hf : fx' (i, s) = fx (i, s)) (hk : u'.kk s i = u.kk s i)
    (hc : ∀ h : Nat, u.F.cs[h]? = some ((i, s), none) → u'.F.cs[h]? = some ((i, s), none)) : KeyOk u' l' fx' i s g := by
  cases g <;> simp only [KeyOk, hl, hf, hk] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.1, hc _ h.2.2⟩
  · exact ⟨h.1, h.2.1, hc _ h.2.2⟩
  · exact h
theorem st_put (st : Sess Pt In → Pt → Rnd Pt Unit) (s i g s' j) :
    put st s (put (st s) i g) s' j = if (j, s') = (i, s) then g else st s' j := by
  by_cases e : s' = s
  · subst e; by_cases e' : j = i <;> simp [put, e']
  · simp [put, e]
theorem NInv.step {u u' : LR Pt In X Y HX HY} {l l' fx fx'} (h : NInv u l fx) (i s g) (e : u'.F.st = put u.F.st s (put (u.F.st s) i g))
    (nd : l'.Nodup) (hg : KeyOk u' l' fx' i s g) (hl : ∀ c, c ≠ (i, s) → (c ∈ l' ↔ c ∈ l)) (hf : ∀ c, c ≠ (i, s) → fx' c = fx c)
    (hk : ∀ j s', (j, s') ≠ (i, s) → u'.kk s' j = u.kk s' j)
    (hc : ∀ c, c ≠ (i, s) → ∀ h : Nat, u.F.cs[h]? = some (c, none) → u'.F.cs[h]? = some (c, none))
    (cs : ∀ z ∈ u'.F.cs, z.2 = none → z.1 ∈ l') : NInv u' l' fx' := by
  refine ⟨nd, fun j s' => ?_, cs⟩
  rw [e, st_put]; split
  · next a => cases a; exact hg
  · next a => exact (h.key j s').move (hl _ a) (hf _ a) (hk _ _ a) (hc _ a)
theorem NInv.same {u u' : LR Pt In X Y HX HY} {l fx} (h : NInv u l fx) (e : u'.F.st = u.F.st) (hk : u'.kk = u.kk)
    (hc : u'.F.cs = u.F.cs ∨ ∃ c y, u'.F.cs = u.F.cs ++ [(c, some y)]) : NInv u' l fx := by
  refine ⟨h.nd, fun j s => e ▸ (h.key j s).move .rfl rfl (by rw [hk]) fun a b => ?_, fun z hz b => ?_⟩
  · rcases hc with c | ⟨c, y, c'⟩
    · rw [c, b]
    · rw [c']; exact app_keep _ b
  · rcases hc with c | ⟨c, y, c'⟩
    · exact h.cs z (c ▸ hz) b
    · rw [c'] at hz
      rcases List.mem_append.1 hz with a | a
      · exact h.cs z a b
      · cases List.mem_singleton.1 a; cases b

end Frm.Con
