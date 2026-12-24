import RecursiveVerifier.NamedTableLevels
import RecursiveVerifier.WideVerifier
/-! The named table at the built field, for wide and narrow shapes, with one output type. No rank, no tags. -/
open Classical
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
/-- statement and words sent with the root; fold coins (wide: by level; narrow: rows, then l3); seeds; g -/
abbrev Ov := (List K × List K) × List (List FF) × (ℕ → KK × KK) × List K
variable (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc) (U : List (Tab (List K))) (o : Ov) (v : ℕ → K)
namespace Shw
variable (w : Shw)
noncomputable def VN : IOP (List K) HiddenFolds.Cl (List K) Ov := (w.s.pn.VWK (w.ls.map (·.lw dE)) (w.l0.lw w.d0) fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)).bind
  fun k => .ret ((k.1, []), k.2.1, fun j => k.2.2.1 (.ofNat _ j), k.2.2.2)
theorem VN_eq : ((w.VN kl G).bind fun o => .ret o.1) = w.VL kl G := by rw [VN, bind3, VL, Pn.VW_eq, bind3]; rfl
/-- v = the words of the table that the extractor names -/
def Tb : Prop := ∃ f, w.s.pn.DecW (w.ls.map (·.lw dE)) (w.l0.lw w.d0) U (o.2.1, fun j => o.2.2.1 j, o.2.2.2) f ∧ ∀ i, Pn.wd (8 - w.l0.R) f (i + 256 * w.s.zb) = ek (v i)
def DecN : Prop := ∃ v, w.Tb U o v ∧ RowsW w.s kl (G o.1.1) o.1.1 v
variable {w kl G U o v} (h : w.ok)
include h
theorem Tb.one {v'} (a : w.Tb U o v) (b : w.Tb U o v') : v = v' := by
  obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases Pn.DecW.one (pn_ok h) (ch _ _ w.d0 h.2.1) a b; exact funext fun i => ek_inj ((p i).symm.trans (q i))
theorem know_rows [Fintype HiddenFolds.Cl] (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (e : ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * w.s.zb < 2 ^ (w.s.nb + 8)) : (w.VN kl G).Safe (1 / 2 ^ 132) (w.DecN kl G) [] := by
  have k := Pn.knowW (pn_ok h) (ch _ _ w.d0 h.2.1) h.2.2.1 (by positivity) (list_ok h) φ64 φ_io (fun s ρ => show φ64 (w.d0 s ρ) = w.d0 s ρ by simp only [d0, TowerProofs.trunc]; split; exacts [φ_io _, map_zero _])
    (fr := fun x => (wf (w.N kl G x) (w.s.nb - 11)).frontW dE fun j => ek (x.getD j 0)) (Rel := fun x => (w.N kl G x).Rel fun j => ek (x.getD j 0)) fun x W u n =>
    (Wf.frontW_safe dE _ (wf_ok' h e x) (fun y => φ_sum _ (u y)) n).mono fun _ y => y.2
  refine (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ x _ ⟨f, a, u, r⟩ => ?_) k)
  choose v t using fun y => φ_fix (u y); rw [show Pn.wd _ f = fun y => ek (v y) from funext t] at r
  exact ⟨_, ⟨f, by simpa only [Fin.ofNat_val_eq_self] using a, fun _ => t _⟩, rows (x := (x.1.getD · 0)) hk (hG _) r⟩
end Shw
namespace Shp
variable (s : Shp)
noncomputable def VU : IOP (List K) HiddenFolds.Cl (List K) Ov := ((s.builtIop fun q r => mbL (kl q r)).VK fun x q r => mgL (256 * s.zb) (G x q r)).bind fun k => .ret (k.1, [k.2.1, [k.2.2.1]], fun j => k.2.2.2.1 (.ofNat _ j), k.2.2.2.2)
theorem VU_eq : ((s.VU kl G).bind fun o => .ret o.1) = s.VL kl G := by rw [VU, bind3, VL, NarrowIop.V_eq]; rfl
def Tb : Prop := let Z := s.builtIop fun q r => mbL (kl q r)
  ∃ f, Z.Dec U (o.1, o.2.1.getD 0 [], (o.2.1.getD 1 []).getD 0 0, fun j => o.2.2.1 j, o.2.2.2) f ∧ ∀ i, Z.wd f (i + 256 * s.zb) = ek (v i)
variable {s kl G U o v} (h : s.ok)
include h
theorem Tb.one {v'} (a : s.Tb kl U o v) (b : s.Tb kl U o v') : v = v' := by
  obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases NarrowIop.Dec.one (builtIop_ok _ h) a b; exact funext fun i => ek_inj ((p i).symm.trans (q i))
theorem knowU [Fintype HiddenFolds.Cl] (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ x q r, ∀ e ∈ G x q r, e.1 + 256 * s.zb < 2 ^ (s.nb + 8)) : (s.VU kl G).Safe (1 / 2 ^ 132) (fun U o => ∃ v, s.Tb kl U o v ∧ RowsW s kl (G o.1.1) o.1.1 v) [] :=
  (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ o _ ⟨f, a, b, c⟩ => by
      choose w e using fun y => φ_fix (b y); rw [show NarrowIop.wd _ f = fun y => ek (w y) from funext e] at c
      exact ⟨_, ⟨f, by simpa only [Fin.ofNat_val_eq_self, List.getD_cons_zero, List.getD_cons_succ] using a, fun _ => e _⟩, rows (x := (o.1.1.getD · 0)) hk (hG _) c⟩)
    (NarrowIop.know (builtIop_ok _ h) _ (fun _ => fr_ok _ h _) (list_ok h) φ64 φ_io s.φ_dc φ_sum))
end Shp
/-- a narrow or a wide shape; kl = the block lists that it reads -/
abbrev Sx := Shp ⊕ Shw
namespace Sx
variable (x : Sx)
def s : Shp := x.elim id (·.s)
def ok : Prop := x.elim (·.ok) fun w => w.ok ∧ ∀ q r, 6 ≤ r / 128 % 8 → kl q r = []
noncomputable def VL := x.elim (·.VL kl G) (·.VL kl G)
noncomputable def VN := x.elim (·.VU kl G) (·.VN kl G)
def Tb : Prop := x.elim (·.Tb kl U o v) (·.Tb U o v)
/-- the named table satisfies the rows -/
def Dec : Prop := ∃ v, x.Tb kl U o v ∧ RowsW x.s kl (G o.1.1) o.1.1 v
theorem VN_eq : ((x.VN kl G).bind fun o => .ret o.1) = x.VL kl G := by cases x; exacts [Shp.VU_eq .., Shw.VN_eq ..]
variable {x kl G U o v} (h : x.ok kl)
include h
theorem Tb.one {v'} (a : x.Tb kl U o v) (b : x.Tb kl U o v') : v = v' := by cases x; exacts [Shp.Tb.one h a b, Shw.Tb.one h.1 a b]
theorem know [Fintype HiddenFolds.Cl] (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ y q r, ∀ e ∈ G y q r, e.1 + 256 * x.s.zb < 2 ^ (x.s.nb + 8)) : (x.VN kl G).Safe (1 / 2 ^ 132) (x.Dec kl G) [] := by
  cases x; exacts [Shp.knowU h hk hG, Shw.know_rows h.1 hk h.2 hG]
#print axioms know
#print axioms Tb.one
#print axioms VN_eq
end Sx
end RecursiveVerifier
