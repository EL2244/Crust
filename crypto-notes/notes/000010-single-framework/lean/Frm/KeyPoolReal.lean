import Frm.KeyPoolBad
import Frm.RunLiveMain
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Live Frm.Ad
variable {Pt Pb In Sl X O HX HY J K α : Type}

theorem each_eq' {Q Y σ : Type} {st : Step σ Q Y} (φ : List Pt → σ) {f : Pt → Prog Q Y Unit} {U : List Pt}
    (h : ∀ V, ∀ i ∈ U, ∀ F, ((f i).run st (φ V)).E F = F ((), φ (i :: V))) (F : List Unit × σ → Rat) :
    ∀ l V, l ⊆ U → ((each f l).run st (φ V)).E F = F (l.map fun _ => (), φ (l.reverse ++ V))
  | [], _, _ => E_ret _ _ _ _
  | i :: l, V, s => by
    rw [each, E_run_bind, h V i (s List.mem_cons_self), E_run_map]
    refine (each_eq' φ h (fun r => F (() :: r.1, r.2)) l _ fun _ x => s (List.mem_cons_of_mem _ x)).trans ?_
    rw [List.reverse_cons, List.append_assoc]; rfl
def srcCall {A C : Type} (q : A) : NP Pt Pb In Sl X O HX HY A C Unit := .ask (.inr (.inr (.inl (.inr q)))) fun _ => .ret ()
section
variable {A C : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (uY : List HY) (S : Src Pt Pb X A C)
theorem real_init (f) : (scheme Γ P uY ((vbox B).on S)).init.E f = S.init.E fun s => f (fun _ => {}, (((vbox B).t0, s), [])) :=
  (E_map _ _ _).trans ((E_bind ((vbox B).on S).init (fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)) _).trans
    ((E_map _ _ _).trans (E_congr _ fun s =>
      (E_map (fun t => (((vbox B).t0, s), t)) (Dist.pure ([] : Table HX HY)) _).trans (E_pure _ _))))
theorem real_src (ps b s τ q f) : ((srcCall q).run (scheme Γ P uY ((vbox B).on S)).sys.step (ps, ((b, s), τ))).E f =
    (S.adv s q).E fun r => f ((), (ps, ((b, r.2), τ))) :=
  (E_ask _ _ _ _ _).trans ((on_adv (run Γ P) (((vbox B).on S).par (oracle uY)) ps ((b, s), τ) _ _).trans
    ((padv_l ((vbox B).on S) (oracle uY) (b, s) τ _ _).trans ((E_map (fun r => (Sum.inr r.1, (b, r.2))) (S.adv s q) _).trans (E_congr _ fun r =>
      E_ret (scheme Γ P uY ((vbox B).on S)).sys.step () (ps, ((b, r.2), τ)) f))))
end
/-- The parties V approve m and get the key and the record g of the set W. Then the network delivers. -/
noncomputable def wholeRun (once : Bool) (W V : List Pt) (g : Nat) (a : Sl) (m : In) (d : Nat) :
    NP Pt Pb In Sl X O HX HY (SA Pt) (Pb ⊕ Bool) (List (List (Option O))) :=
  approveAll m ((each (fun i => srcCall (.give i)) V).bind fun _ => (srcCall (.new g W)).bind fun _ =>
    (each (fun i => srcCall (.hand g i)) V).bind fun _ => Live.session once V a m d) V
noncomputable abbrev approvedBy (m : In) (V : List Pt) : Pt → PSt Pt Pb In Sl X O := psOf (V.map (·, m, none))

variable [CommRing K] [Mod K X] [Mod K O] {Γ : Prg Pt Pb In Sl X O HX HY} {idx : Sl → Option Nat} {d : Nat} (hs : Shape Γ idx d)
  (hl : Maps Γ (Lin K)) (h0 : Γ.o0 = 0) {mk : List Pt → Pb} {n : Nat} {uY : List HY} (hY : uY ≠ []) {P : Pol Pt} {Q : List Pt → Prop}
  {W V : List Pt} (ok : P.ok W) (hQ : Q W) (hV : ∀ i, i ∈ V ↔ i ∈ W ∧ P.cor i = false) (hn : V.Nodup) (ne : V ≠ []) {g : Nat} {a : Sl}
  (hg : g < n) (ha : idx a = some g) (hw : ∀ p, Γ.W a [p, mk W] = some W)
include hs hl h0 hY ok hQ hV hn ne hg ha hw
omit hg in
theorem ready_runs {gen : Dist X} {pub : X → Pb} {D : X → Dist X} (m : In) (k x : X) {U : List Pt} (mem : ∀ i ∈ V, i ∈ U)
    (G : List (List (Option O)) → Rat) :
    ((Live.session Γ.once V a m d).run (scheme Γ P uY ((vbox (linBox K P.cor Q)).on (stdSrc gen pub D mk n))).sys.step
      (approvedBy m U, ((⟨fun _ => none, [], []⟩, ⟨k, U, put (fun _ => none) g (some (W, x)), U.map (g, ·)⟩), []))).E (fun r => G r.1) =
      ((trace Γ a [pub k, mk W] m (two k x) d []).prog.run (lazy uY) []).E fun r => G (delivered Γ V d r.1) := by
  have eG : Γ.G a = [0, g + 1] := by rw [hs.groups, ha]; rfl
  have := session_run (Γ := Γ) (P := P) (B := linBox K P.cor Q) (S := stdSrc gen pub D mk n) (a := a) (m := m)
    (rec := fun y => (two (pub k) (mk W) y, two k x y)) (W := W) (V := V)
    (I := fun s => s = ⟨k, U, put (fun _ => none) g (some (W, x)), U.map (g, ·)⟩)
    ⟨rfl, lin_reads _ _, by rw [eG]; exact hw _, ok, hQ, hV, hn, ne,
      fun _ => by show Lin K [] fun _ => Γ.o0; rw [h0]; exact ⟨fun _ _ r => by rw [Lss.smul_zero, add_zero K], fun _ _ _ => rfl⟩, fun vs => ?_⟩
    (fun s e i hi y hy => ⟨mass_pure _, fun r hr => ?_⟩) hY d (ps := approvedBy m U) (b := ⟨fun _ => none, [], []⟩)
    ⟨nofun, fun i hi => ⟨congrFun (psOf_ph _ i) _, .inl (psOf_appr (List.mem_map.2 ⟨i, mem i hi, rfl⟩)), fun r ⟨_, x⟩ => nomatch x⟩⟩ rfl [] G
  · rw [eG] at this
    exact (E_map _ _ _).symm.trans (this.trans (E_map _ _ _))
  · have := hl a ((Γ.G a).map fun y => two (pub k) (mk W) y) m vs
    revert this; generalize Γ.next a _ _ vs = c
    induction c with
    | ret o => exact id
    | ask x k ih => exact fun h y => ih y (h y)
  · cases supp_pure hr; subst e
    rw [eG] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨if_pos (mem i hi), rfl⟩
    · exact ⟨(if_pos (List.mem_map.2 ⟨i, mem i hi, rfl⟩)).trans (by simp [put, two]), rfl⟩
/-- **A session of a standard program completes from the start**, for the parties over openings of linear maps. -/
theorem std_completes {gen : Dist X} {pub : X → Pb} {D : X → Dist X} (m : In) (G : List (List (Option O)) → Rat) :
    ((wholeRun Γ.once W V g a m d).out (scheme Γ P uY ((vbox (linBox K P.cor Q)).on (stdSrc gen pub D mk n))).sys).E G =
      gen.E fun k => (D k).E fun x => ((trace Γ a [pub k, mk W] m (two k x) d []).prog.run (lazy uY) []).E fun r =>
        G (delivered Γ V d r.1) := by
  let S := stdSrc gen pub D mk n
  let R := scheme Γ P uY ((vbox (linBox K P.cor Q)).on S)
  let ψ : List Pt → SSt Pt X → R.σ := fun U s => (approvedBy m U, ((⟨fun _ => none, [], []⟩, s), []))
  refine (E_out _ _ _).trans ((real_init _ P _ uY S _).trans
    ((E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (E_congr _ fun k => ?_)))
  have src : ∀ U s q f, ((srcCall q).run R.sys.step (ψ U s)).E f = (S.adv s q).E fun r => f ((), ψ U r.2) := fun U s q f =>
    real_src _ P _ uY S _ _ s _ q f
  refine (approveAll_eq (st := R.sys.step) (fun U => ψ U { k := k })
    (fun U i f => (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))) _ _ V []).trans ?_
  have mem : ∀ i ∈ V, i ∈ V.reverse ++ [] := fun i h => by simpa using h
  refine (E_run_bind _ _ _ _ _).trans ((each_eq' (st := R.sys.step) (U := V) (fun l => ψ (V.reverse ++ []) { k := k, given := l })
    (f := fun i => srcCall (.give i)) (fun l i _ f => (src _ _ (.give i) _).trans (E_pure _ _)) _ V [] fun _ x => x).trans ?_)
  refine (E_run_bind _ _ _ _ _).trans ((src _ _ (.new g W) _).trans ?_)
  refine (congrArg (Dist.E · _) (if_pos ⟨hg, rfl⟩)).trans ((E_map _ (D k) _).trans (E_congr _ fun x => ?_))
  refine (E_run_bind _ _ _ _ _).trans ((each_eq' (st := R.sys.step) (U := V)
    (fun l => ψ (V.reverse ++ []) ⟨k, V.reverse ++ [], put (fun _ => none) g (some (W, x)), l.map (g, ·)⟩)
    (f := fun i => srcCall (.hand g i)) (fun l i hi f => (src _ _ (.hand g i) _).trans ?_) _ V [] fun _ x => x).trans ?_)
  · exact (congrArg (Dist.E · _) (if_pos ⟨(W, x), by simp [put], ((hV i).1 hi).1⟩)).trans (E_pure _ _)
  · exact ready_runs hs hl h0 hY ok hQ hV hn ne ha hw m k x mem G
/-- **A session on a pool completes**: each honest member of W gets the echo and the values of Γ under the key j that the input names. -/
theorem pool_completes {F : Alg X Pb In α HX HY} {D : Dist X} (x0 : X) (u : List J) (j0 j : J) (m : In) (G : List (List (Option O)) → Rat) :
    ((wholeRun Γ.once W V g a (j, m) d).out
      (scheme (pool Γ j0) P uY ((vbox (linBox K P.cor Q)).on (poolSrc F x0 u D mk n))).sys).E G =
      (many F x0 u).gen.E fun k => D.E fun x => ((trace Γ a [F.pub (k j), mk W] m (two (k j) x) d []).prog.run (lazy uY) []).E fun r =>
        G (delivered Γ V d r.1) := by
  refine (std_completes (mk := fun W _ => mk W) (pool_shape hs j0) (pool_lin hl j0) h0 hY ok hQ hV hn ne hg ha
    (fun p => hw (p j0)) (j, m) G).trans ?_
  simp only [E_map, trace_pool, two_at]; rfl
end Frm.Key
