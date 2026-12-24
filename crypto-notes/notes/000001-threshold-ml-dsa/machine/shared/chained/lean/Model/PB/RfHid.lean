import Model.PB.RfLoop
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}

theorem tab_congr {α : Type} {n : Nat} {f f' : Nat → α} (e : ∀ m, m < n → f m = f' m) : tab n f = tab n f' :=
  List.map_congr_left fun m c => e m (List.mem_range.1 c)
theorem hid_kg {n : Nat} {R ω t fx} (e : g.s.runs[n]? = some (R, ω, t, fx)) (hk : R.kind = .keygen) : g.hid k n = hidK k g.w := by
  simp only [G2.hid, e, hk]
theorem hid_bat {n R x} (hB : IsBat g n R x) : g.hid k n =
    hidB k (g.bat R n).f (g.bat R n).K (liveOf R x.cs) R.inX (g.bat R n).xk (g.bat R n).d := by
  obtain ⟨_, hk, ω, t, e⟩ := hB
  simp only [G2.hid, e, hk, G2.bat]
theorem kr_conv {t : KSt} {w : Nat → Int} {V : List (List Int)} (e : t.w = some w) (e' : t.tied = false) (hV : TieOk (.tie V)) :
    k.kr E t (.tie V) = Dist.pure (.ints (d2Of k w V), { t with tied := true }) := by
  obtain ⟨a, b, c⟩ := t
  cases (show a = some w from e); cases (show c = false from e')
  simp only [FKey.kr]
  rw [if_neg (fun z => z.elim nofun fun z => z hV)]; rfl
theorem kr_shift {t : KSt} {w : Nat → Int} (x : Nat → Fq) (e : t.w = some w) (e' : t.e = none) :
    k.kr E t (.shift x) = Dist.pure (.t (tOf (E.xa k.rho) k.s), { t with e := some x }) := by
  obtain ⟨a, b, c⟩ := t
  cases (show a = some w from e); cases (show b = none from e')
  simp only [FKey.kr]
  rw [if_pos ⟨rfl, rfl⟩]
theorem sure_kg {q a} {t : KSt} (e : k.kr E ps.kr q = Dist.pure (a, t)) :
    Sure (fun2 E k cap.blk ps (.kg q)) τ fun r τ' => τ' = τ ∧ r = (.kg a, { ps with kr := t }) := by
  simp only [fun2, e]
  exact Sure.coin_pure (Eqv.refl _) (Sure.ret ⟨rfl, rfl⟩)
theorem LB.setD2 {hu he : VH} (L : LB E cap k j hu he g s ps τ) (hnk : j < g.s.nk) {n i V v} (hn : n ∈ g.s.lin)
    (hf : he.Formed n i (.tee V) v) :
    LB E cap k j hu he g { s with d2 := some (d2Of k g.w V) } { ps with kr := { ps.kr with tied := true } } τ :=
  { L with
    kr := by have := L.kr; rw [if_neg (by omega)] at this ⊢; rw [this]; rfl
    d2n := fun c => by cases c
    d2s := fun d c => by cases c; exact ⟨n, hn, i, V, v, hf, rfl⟩ }
theorem LB.setTe {hu he : VH} (L : LB E cap k j hu he g s ps τ) (hnk : j < g.s.nk) (c0 : s.te = none) {n i ρ d v} (hn : n ∈ g.s.lin)
    (hf : he.Formed n i (.tz ρ d) v) :
    LB E cap k j hu he g { s with te := some (shiftOf g.s.vq d, tOf (E.xa k.rho) k.s) }
      { ps with kr := { ps.kr with e := some (shiftOf g.s.vq d) } } τ :=
  { L with
    kr := by have := L.kr; rw [if_neg (by omega)] at this ⊢; rw [this]; rfl
    ten := fun c => by cases c
    tes := fun x c => by cases c; exact ⟨n, hn, i, ρ, d, v, hf, rfl⟩
    phs := fun φ m => by
      obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, z, _⟩, _⟩ := L.phs φ m
      rw [c0] at z; cases z }

attribute [local irreducible] pickPts FKey.key FKey.kr Env.chal muProg form hidK hidB hk d2Of tab tOf

def Post (E : Env) (cap : Caps) (k : FKey) (j : Nat) (h : VH) (g : G2) (n : Nat) (i : Id) (w : What) (v : Vec)
    (r : (Vec × SSt) × FS) (τ : Tb) : Prop :=
  r.1.1 = form E (g.hid k n) (hk k) w ∧ LB E cap k j h ((.form n i w, .vec v) :: h) g r.1.2 r.2 τ ∧ Covers g r.1.2 r.2 n v w
/-- The same for a whole entry. -/
def PostE (E : Env) (cap : Caps) (k : FKey) (j : Nat) (h : VH) (g : G2) (n : Nat) (i : Id) (w : What)
    (r : (VA × SSt) × FS) (τ : Tb) : Prop :=
  r.1.1 = .vec (g.entry E k n i w) ∧ LinkB E cap k j ((.form n i w, .vec (g.entry E k n i w)) :: h, g) (r.1.2, r.2) τ

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {i : Id} {v : Vec}
include hI L0

theorem hid_keygen (hs : Short k.s) (hp : k.pass = true) {R ω t x} (hn : n ∈ g.s.lin) (e : g.s.runs[n]? = some (R, ω, t, some x))
    (hk : R.kind = .keygen) :
    Sure ((hidden E s R x.cs n .seed).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i .seed v) ∧
    (∀ ρ d, Legal E h cap (.form n i (.tz ρ d)) →
      Sure ((hidden E s R x.cs n (.tz ρ d)).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i (.tz ρ d) v)) ∧
    ∀ V, Legal E h cap (.form n i (.tee V)) →
      Sure ((hidden E s R x.cs n (.tee V)).via (fun2 E k cap.blk) ps) τ (Post E cap k j h g n i (.tee V) v) := by
  have hh := hid_kg (k := k) e hk
  have hnk : j < g.s.nk := nk_of_lin hI.1 hn
  have hkr : ps.kr = if g.s.nk ≤ j then {} else ⟨some g.w, s.te.map (·.1), s.d2.isSome⟩ := L0.kr
  rw [if_neg (by omega)] at hkr
  refine ⟨Sure.ret ⟨by rw [hh, hid_seed], LB.of_link hI L0 _, trivial⟩, fun ρ d hl => ?_, fun V hl => ?_⟩
  · have hρ := (truth_tz hI hn (.inl hl)).1
    have hv : form E (g.hid k n) (PB.hk k) (.tz ρ d) = ⟨[], tOf (E.xa k.rho) k.s⟩ := by rw [hh, hρ, hid_tz]
    have L1 := LB.of_link hI L0 (.form n i (.tz ρ d), .vec v)
    cases c : s.te with
    | some y =>
      obtain ⟨_, _, _, _, _, _, _, a3⟩ := L0.tes y c
      simp only [hidden, c]
      exact Sure.ret ⟨by rw [hv, a3], L1, fun _ z => by rw [c] at z; cases z⟩
    | none =>
      have vq : s.vq = g.s.vq := by rw [L0.core]; rfl
      have L2 := L1.setTe hnk c hn (i := i) (ρ := ρ) (d := d) (v := v) List.mem_cons_self
      rw [← vq] at L2
      simp only [hidden, c]
      refine (sure_kg (E := E) (cap := cap) (k := k) (kr_shift (w := g.w) (shiftOf s.vq d) (by rw [hkr]) (by rw [hkr, c]; rfl))).bind
        fun o τ1 ⟨e1, e2⟩ => ?_
      subst e1 e2
      exact Sure.ret ⟨hv.symm, L2, fun _ z => by cases z⟩
  · obtain ⟨hV, hu⟩ := truth_tee hI hn hl
    have hb := (sums_iff hs).2 (_root_.of_decide_eq_true hp)
    have hv : form E (g.hid k n) (PB.hk k) (.tee V) =
        ⟨[0, 0] ++ tab 49 (fun l => (d2Of k g.w V l : FP)), tab 49 fun l => (d2Of k g.w V l : Fq)⟩ := by
      rw [hh, hid_tee E k g.w _ V, hb.1, hb.2, show (1 : FP) - 1 = 0 by grind]
    have L1 := LB.of_link hI L0 (.form n i (.tee V), .vec v)
    have L2 := L1.setD2 hnk hn (v := v) (i := i) (V := V) List.mem_cons_self
    cases c : s.d2 with
    | some d =>
      obtain ⟨n', a1, i', V', v', a2, a3⟩ := L0.d2s d c
      rw [hu n' a1 i' V' v' a2] at a3
      have e2 : ps = { ps with kr := { ps.kr with tied := true } } := by
        have : ps.kr.tied = true := by rw [hkr, c]; rfl
        rw [← this]
      simp only [hidden, c, a3]
      exact Sure.ret ⟨hv.symm, e2 ▸ L2, fun _ z => by cases z⟩
    | none =>
      simp only [hidden, c]
      refine (sure_kg (E := E) (cap := cap) (k := k) (kr_conv (w := g.w) (by rw [hkr]) (by rw [hkr, c]; rfl) hV)).bind fun o τ1 ⟨e1, e2⟩ => ?_
      subst e1 e2
      exact Sure.ret ⟨hv.symm, L2, fun _ z => by cases z⟩

end

end E2E.PB.Rf
