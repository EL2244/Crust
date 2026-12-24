import Gyre.Async.Quantum.Proof.Attackers.LazyBox
import Gyre.Async.Quantum.Proof.Attackers.LazyZero
open Gyre.Async.Coupling Gyre.Async.Game Gyre.Async.Hashed Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {p : Game.Setup L} {u : Public}
  {H : Bytes → Common.Out} {z : Circ Fq (V L) ℕ} {s : Sd L}

theorem Moved.rows (hz : Moved p u H z) : z.rows = (p.circuit u H).rows := by
  rcases hz with rfl | ⟨m, c, s, y, a, b, e, rfl⟩
  · rfl
  · rw [← e]; rfl
theorem Moved.prods (hz : Moved p u H z) (s η vals k) : (z.prods s η vals k).length = ((p.circuit u H).prods s η vals k).length := by
  rcases hz with rfl | ⟨m, c, s', y, a, b, e, rfl⟩
  · rfl
  · rw [← e]
    show (if _ then _ else _ : List _).length = _
    split
    · rfl
    · rw [List.length_map, List.length_zipIdx]
theorem layout_le (hz : Moved p u H z) (h : Ranged p s) (prev) : ((untabled p u z).layout s prev).length ≤ 2 ^ 28 + 64 := by
  have h1 : z.rows s prev ≤ 2 ^ 28 := hz.rows ▸ h.1.rows_le u H prev
  have h2 := Luck.chunks_le s
  have h3 := Luck.rounds_le s prev
  have h4 : masks s prev ≤ 34 := by unfold masks; split <;> omega
  have e : (untabled p u z).layout s prev = (List.range (z.rows s prev)).map .a ++
    (if prev = [] then (List.range s.chunks).map .share ++ (List.range s.chunks).map .opn else []) ++
    (List.range (masks s prev + 1)).map .mask := rfl
  rw [e]
  split <;> simp only [List.length_append, List.length_map, List.length_range, List.length_nil] <;> omega
theorem sized (hz : Moved p u H z) (h : Ranged p s) : Sized (untabled p u z) (2 ^ 34) (2 ^ 23) s := by
  refine ⟨h.2, h.1.f_le, fun prev => (layout_le hz h prev).trans_lt (by norm_num), fun pub st pt hm => ?_⟩
  cases st with
  | pre k =>
    have e : (untabled p u z).stepVals .none s pub (.pre k) pt =
      (untabled p u z).preVals s ((untabled p u z).shapeOn .none s pub) pub.vals k ((untabled p u z).wires .none s pub pt) := rfl
    have hm' : (untabled p u z).circ.mode s ((untabled p u z).shapeOn .none s pub) k = .mul := hm
    rw [e, Ctx.preVals, if_pos hm', List.length_map]
    exact (hz.prods _ _ _ _).trans_le ((Luck.prods_le u H s _ _ k).trans ((h.1.len _ k).trans (by norm_num)))
  | _ => cases hm

abbrev Roots (L : Type) := Sd L → ℕ → List Shape → List ℕ → List (List (Leaf ℕ (V L))) → List (List (Leaf ℕ (V L)))
def excOf (p : Game.Setup L) (b : C L) (r : Roots L) : C L :=
  { p.excused b with
    forms := fun s i prev N ro ms e => if e = 2 ∧ b.honest s i then
      mend (b.forms s i prev N ro ms) (atZero b s i ⟨prev, N, r s i prev N ro, ms, []⟩) else b.forms s i prev N ro ms e }
theorem exc_rds {c : C L} {μ₀ ρ μ₁ μ : ℕ} {b : ((i : ι) → X i) → C L} {r : ((i : ι) → X i) → Roots L}
    (h : Rds (Ranged p) c μ₀ μ₀ b) (hl : ∀ s, Ranged p s → ∀ prev, (c.layout s prev).length ≤ 2 ^ 28 + 64)
    (hr : ∀ s i prev N ro, Ranged p s → N.length ≤ 128 → Rd ρ fun t => r t s i prev N ro)
    (dealt : ∀ t s i prev N ro ms e (x y : Val → V L), (∀ v ∈ c.layout s prev, x v = y v) →
      ((b t).forms s i prev N ro ms e).lin x = ((b t).forms s i prev N ro ms e).lin y)
    (l₁ : μ₀ ≤ μ₁) (l₂ : 3 * μ₀ + (ρ + (2 ^ 28 + 64) * 64) ≤ μ) : Rds (Ranged p) c μ₁ μ fun t => excOf p (tab c (b t)) (r t) where
  strm s n i l key v := Rd.ite (p := c.honest s i ∧ v = .point (.mask 60)) (fun _ => .const _) fun _ => h.strm s n i l key v
  pad := h.pad
  colW s i prev N ro := (h.colW s i prev N ro).mono l₁
  coefW s i prev N ro := (h.coefW s i prev N ro).mono l₁
  digestW dg := (h.digestW dg).mono l₁
  weight s ds st j hs := (h.weight s ds st j hs).mono l₁
  masked s i prev N ro x hs := (h.masked s i prev N ro x hs).mono l₁
  forms s i prev N ro ms e hs hN := by
    have hφ : Rd μ₀ fun t => (b t).forms s i prev N ro ms e := by simpa only [ite_self] using h.forms s i prev N ro ms e hs hN
    refine Rd.ite (p := e = 2 ∧ c.honest s i) (fun he => ?_) fun _ => hφ.mono (by split <;> omega)
    rw [if_pos he.2]
    exact (mend_rd h he.2 hs hs.1.f_le prev hN ro ms (hl s hs prev) (hr s i prev N ro hs hN)
      fun t e => dealt t s i prev N ro ms e).mono l₂
  chkMasked s η pub st j dg v x hs := (h.chkMasked s η pub st j dg v x hs).mono l₁
  chkForms s η pub st j pf e hs := (h.chkForms s η pub st j pf e hs).mono l₁
  mulMasked s ys pub st j hh ts x hs := (h.mulMasked s ys pub st j hh ts x hs).mono l₁
  mulForms s ys pub st j pf e hs := (h.mulForms s ys pub st j pf e hs).mono l₁
  maskedDealt := h.maskedDealt
  formsDealt t s i prev N ro ms e x y he := by
    have hd e := h.formsDealt t s i prev N ro ms e x y he
    show (if _ then _ else _ : Form Fq (V L) Val).lin x = (if _ then _ else _ : Form Fq (V L) Val).lin y
    split
    · simp only [mend, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, he _ List.mem_cons_self]
      exact congrArg (· + _) (hd 2)
    · exact hd e

variable {h : ((i : ι) → X i) → In (V L) → Ans L} {τ τ' : ((i : ι) → X i) → Place (V L) → V L}
theorem link_rd (hh : Flat h) : ∀ (n : ℕ) (v : List (V L)) (k : ℕ) {a : ℕ} {y : ((i : ι) → X i) → Ans L},
    v.length ≤ 2 * n → Rd a y → Rd (a + n) fun t => link (h t) (y t) k v
  | _, [], _, _, _, _, hy => hy.mono (Nat.le_add_right ..)
  | _, [_], _, _, _, _, hy => hy.mono (Nat.le_add_right ..)
  | 0, _ :: _ :: _, _, _, _, l, _ => by simp at l
  | n + 1, a :: b :: v, k, _, _, l, hy => by
    have := link_rd hh n v (k + 1) (by simp only [List.length_cons] at l; omega)
      (Rd.app (fun t (w : Ans L) => h t (.next w.1 k [a, b])) hy fun _ => hh _)
    exact this.mono (by omega)
theorem calls_rd (hh : Flat h) (hτ : Flat τ) (y : Place (V L)) (l : wide y ≤ 58) :
    Rd 31 fun t => inField sidOf (Hashed.calls (h t) (τ t)) y := by
  refine Rd.comp (a := fun t => Hashed.calls (h t) (τ t) y) (fun v => inField sidOf (fun _ => v) y) ?_
  cases y with
  | deal s i n Hd =>
    have h0 := hh (.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] })
    exact Rd.comp Prod.snd (Rd.ite (p := n = 0) (fun _ => h0.mono (by omega)) fun _ => link_rd hh 29 Hd.masked 2 l
      (Rd.app (fun t (w : Ans L) => h t (.totals w.1 (Hd.roots.drop s.n))) h0 fun _ => hh _))
  | kings dg => exact ((hh (.kings dg)).comp Prod.snd).mono (by omega)
  | check s st j last pf =>
    obtain ⟨_ | dg, hs, ts, ms⟩ := pf
    · exact .const _
    · exact Rd.comp Prod.snd (link_rd hh 29 ms 1 l
        (Rd.app (fun t (w : Ans L) => h t (.check s st j dg.deal w.1 ts)) (hh (.kings dg)) fun _ => hh _))
  | _ => exact (hτ _).mono (by omega)
theorem muls_rd (hh : Flat h) (y : MulCall (V L)) (l : y.pf.masked.length ≤ 58) :
    Rd 31 fun t => inField (·.s) (muls (h t)) y := by
  have h0 := hh (.prove y.s y.ds y.st y.j y.pf.hashes)
  have h1 : Rd 31 fun t => muls (h t) y :=
    Rd.comp Prod.snd (Rd.ite (p := y.n = 0) (fun _ => h0.mono (by omega)) fun _ => link_rd hh 29 y.pf.masked 2 l
      (Rd.app (fun t (w : Ans L) => h t (.next w.1 1 y.pf.ts)) h0 fun _ => hh _))
  exact h1.factor fun _ _ e => by unfold inField; rw [e]
theorem keys_rd (hτ : Flat τ) (hn : s.n ≤ 128) (b i) : Rd 128 fun t => keys (τ t) s b i :=
  Rd.map (k := 128) (L := s.positions) (fun l _ => (hτ (.key s b i l)).comp fun a => (List.range (s.f + 1)).map fun x => diag (nth a x))
    (by rw [Sid.positions, List.length_range']; exact hn)
def ownStrm (p : Game.Setup L) (τ τ' : Place (V L) → V L) : Strm L := fun s b i l key v =>
  if p.pair s i l then τ' (.stream s b i l 0 v) else τ (.stream s b i l key v)
theorem ownStrm_rd (hτ : Flat τ) (hτ' : Flat τ') (s b i l key v) : Rd 1 fun t => ownStrm p (τ t) (τ' t) s b i l key v :=
  Rd.ite (fun _ => hτ' _) fun _ => hτ _
theorem digs_rd {h' : ((i : ι) → X i) → In (V L) → Ans L} (hh : Flat h) (hh' : Flat h') :
    RdD fun t => digs p (h t) (h' t) := by
  have pick (b : Prop) [Decidable b] (y) : Rd 1 fun t => (((if b then h' t else h t) y).1 : ℕ) := by
    by_cases e : b
    · simp only [if_pos e]; exact (hh' y).comp fun a => (a.1 : ℕ)
    · simp only [if_neg e]; exact (hh y).comp fun a => (a.1 : ℕ)
  exact ⟨fun _ _ => pick _ _, fun _ => (hh _).comp fun a => (a.1 : ℕ), fun _ _ => (hh _).comp fun a => (a.1 : ℕ),
    fun _ _ _ _ _ => pick _ _⟩

end Gyre.Async.Quantum.Lazy
