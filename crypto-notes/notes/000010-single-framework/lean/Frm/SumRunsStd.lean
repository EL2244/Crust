import Frm.SumRuns
import Frm.DlInv
import Frm.SumMain
import Frm.SigLate
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
open Frm.Std (SA stdSrc two trace)
variable {Pt Pb In Sl X O HX HY : Type}

/-- The calls that give the key to the members of W, draw the record g + 1 for W and hand it to the members. -/
def prepare (g : Nat) (W : List Pt) : Prog (SA Pt) (Pb ⊕ Bool) Unit :=
  (inTurn (fun i => .ask (.give i) fun _ => .ret ()) W).bind fun _ => .ask (.new g W) fun _ => inTurn (fun i => .ask (.hand g i) fun _ => .ret ()) W
def records (pub : X → Pb) (mk : List Pt → Pb) (W : List Pt) (k x : X) : Nat → Pb × X
  | 0 => (pub k, k)
  | _ + 1 => (mk W, x)
variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat} {W : List Pt}
theorem values_records (k x : X) : values (records pub mk W k x) = two k x := funext fun g => by cases g <;> rfl
theorem give_all : ∀ (l : List Pt) (s : Std.SSt Pt X), Runs (Dl.sA gen pub D mk n) (inTurn (fun i => .ask (.give i) fun _ => .ret ()) l) s
    { s with given := l.reverse ++ s.given }
  | [], _ => fun _ => E_ret _ _ _ _
  | i :: l, s => fun F => by
    simp only [inTurn, Prog.bind, E_ask, Dl.sA, stdSrc, E_pure]
    refine (give_all l _ F).trans ?_; simp
theorem hand_all {x : X} : ∀ (l : List Pt) (s : Std.SSt Pt X), l ⊆ W → s.slot g = some (W, x) →
    Runs (Dl.sA gen pub D mk n) (inTurn (fun i => .ask (.hand g i) fun _ => .ret ()) l) s
      { s with handed := (l.reverse.map (g, ·)) ++ s.handed }
  | [], _, _, _ => fun _ => E_ret _ _ _ _
  | i :: l, s, u, h => fun F => by
    simp only [inTurn, Prog.bind, E_ask, Dl.sA, stdSrc, if_pos (show ∃ z, s.slot g = some z ∧ i ∈ z.1 from ⟨_, h, u List.mem_cons_self⟩), E_pure]
    refine (hand_all l { s with handed := (g, i) :: s.handed } (fun _ y => u (List.mem_cons_of_mem _ y)) h F).trans ?_; simp
noncomputable def ready (g : Nat) (W : List Pt) (k x : X) : Std.SSt Pt X :=
  { k := k, given := W.reverse ++ [], slot := put (fun _ => none) g (some (W, x)), handed := W.reverse.map (g, ·) ++ [] }
theorem prepare_runs (hg : g < n) (k : X) (F) : ((prepare g W).run (Dl.sA gen pub D mk n) { k := k }).E F =
    (D k).E fun x => F ((), ready g W k x) := by
  rw [prepare, E_run_bind, give_all, E_ask]
  simp only [Dl.sA, stdSrc, hg, and_self, if_true, E_map]
  exact E_congr _ fun x => hand_all (gen := gen) (pub := pub) (D := D) (mk := mk) (n := n) (x := x) W _ (fun _ y => y)
    (by simp only [put_self]) F

/-- The slot a names the key and the record g + 1, its set is the allowed set W with an honest member, and its maps may open. -/
structure StdSlot (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (pub : X → Pb) (mk : List Pt → Pb) (n : Nat)
    (a : Sl) (g : Nat) (W : List Pt) (m : In) : Prop where
  lt : g < n
  names : Γ.G a = [0, g + 1]
  set : ∀ k, Γ.W a [pub k, mk W] = some W
  ok : P.ok W
  nodup : W.Nodup
  one : ∃ i ∈ W, P.cor i = false
  adm : ∀ k vs φ, Yields (Γ.next a [pub k, mk W] m vs) (some φ) → B.adm (Γ.G a) φ
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {a : Sl} {m : In} {uY : List HY}
theorem StdSlot.data (h : StdSlot Γ P B pub mk n a g W m) (k x : X) : data (records pub mk W k x) (Γ.G a) = [pub k, mk W] := by
  rw [h.names]; rfl
theorem StdSlot.session (h : StdSlot Γ P B pub mk n a g W m) (k x : X) :
    Session Γ P B (stdSrc gen pub D mk n) (ready g W k x) a m W (records pub mk W k x) where
  set := h.data k x ▸ h.set k
  ok := h.ok
  nodup := h.nodup
  one := h.one
  gives i hi _ j hj := by
    rw [h.names] at hj
    rcases List.mem_cons.1 hj with rfl | hj
    · intro F; simp [stdSrc, ready, records, hi]
    · cases List.mem_singleton.1 hj; intro F; simp [stdSrc, ready, records, hi, put_self]
  adm := h.data k x ▸ h.adm k
def getKey {β : Type 1} (k : Pb → β) (no : β) : Pb ⊕ Bool → β | .inl p => k p | .inr _ => no

/-- Prepare the slot, read the public key, and run j steps. -/
noncomputable def wholeS (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (claim : List O → O) (P : Pol Pt) (mk : List Pt → Pb)
    (a : Sl) (g : Nat) (W : List Pt) (m : In) (j : Nat) : DP Pt Pb In Sl X O HX HY (SA Pt) (Pb ⊕ Bool) (List O) :=
  (inR (inR (inL (inR ((prepare g W).bind fun _ => call .pub))))).bind
    (getKey (fun p => drive Γ kind claim P a [p, mk W] W m j []) (Prog.ret []))
theorem prep_pub (hg : g < n) (k : X) (F) : (((prepare g W).bind fun _ => call .pub).run (Dl.sA gen pub D mk n) { k := k }).E F =
    (D k).E fun x => F (.inl (pub k), ready g W k x) := by
  rw [E_run_bind, prepare_runs hg]; exact E_congr _ fun x => (E_call _ _ _ _).trans (E_pure _ _)
theorem gated_std_told {kind claim Q'} (hc : B.cor = P.cor) (hB : Reads B) (h : StdSlot Γ P B pub mk n a g W m)
    (hQ : ∀ k, Admits Γ kind B Q' a [pub k, mk W] W m) (j : Nat) :
    Eqv ((wholeS Γ kind claim P mk a g W m j).out (schemeS Γ kind P uY ((gbox B Q').on (stdSrc gen pub D mk n))).sys)
      (gen.bind fun k => (D k).bind fun x => ((told Γ kind claim a [pub k, mk W] m (two k x) j []).prog.run (lazy uY) []).map (·.1)) :=
    fun F => by
  let S := stdSrc gen pub D mk n
  have up : ∀ (T : Prog (SA Pt) (Pb ⊕ Bool) (Pb ⊕ Bool)) ps z s τ G, ((inR (inR (inL (inR T)))).run (sysS Γ kind P B Q' uY S)
      (ps, ((z, s), τ))).E G = (T.run (Dl.sA gen pub D mk n) s).E fun r => G (r.1, (ps, ((z, r.2), τ))) := fun T ps z s τ G =>
    (E_inR (s1 := reA S uY Γ kind P B Q') id (fun _ _ _ => sysS_r ..) _ _ G).trans
      ((E_inR (s1 := rA S uY B Q') (fun z => (ps, z)) (fun _ _ _ => reA_low ..) _ ((z, s), τ) _).trans
        ((E_inL (s1 := gA S B Q') (fun z => (z, τ)) (fun _ _ _ => rA_l ..) _ (z, s) _).trans
          (E_inR (s1 := S.adv) (fun s => (z, s)) (fun _ _ _ => gA_r ..) T s _)))
  refine (Comp.E_out _ _ _).trans ((E_reI S uY Γ kind P B Q' fun z => ((wholeS Γ kind claim P mk a g W m j).run
    (sysS Γ kind P B Q' uY S) z).E fun r => F r.1).trans ((ora_init S uY _).trans ((E_map (fun k => ({ k := k } : Std.SSt Pt X)) gen _).trans ?_)))
  rw [E_bind]
  refine E_congr_supp fun k hk => ?_
  rw [wholeS, E_run_bind, up, prep_pub h.lt, E_bind]
  refine E_congr_supp fun x hx => ?_
  have := session_told (claim := claim) (uY := uY) hc (h.session (gen := gen) (D := D) k x) (h.data k x ▸ hQ k) hB
    j (fun _ => {}) (fun _ _ _ => rfl)
    ⟨fun _ => none, [], []⟩ (fun _ _ => .inl rfl) [] [] F
  rw [h.data, values_records, E_map] at this
  exact this
/-- **Conditional release on the standard source runs from the start**, if the claimed values are true for all keys and slots. -/
theorem gated_std_complete {kind claim Q'} (hc : B.cor = P.cor) (hB : Reads B) (h : StdSlot Γ P B pub mk n a g W m)
    (hQ : ∀ k, Admits Γ kind B Q' a [pub k, mk W] W m)
    (ht : ∀ k x vs φ, gen.Supp k → (D k).Supp x → kind (vs.length + 1) = .silent → Yields (Γ.next a [pub k, mk W] m vs) (some φ) →
      claim vs = φ (two k x)) (j : Nat) :
    Eqv ((wholeS Γ kind claim P mk a g W m j).out (schemeS Γ kind P uY ((gbox B Q').on (stdSrc gen pub D mk n))).sys)
      (gen.bind fun k => (D k).bind fun x => ((trace Γ a [pub k, mk W] m (two k x) j []).prog.run (lazy uY) []).map (·.1)) := fun F => by
  rw [gated_std_told hc hB h hQ j F, E_bind, E_bind]
  refine E_congr_supp fun k hk => ?_
  rw [E_bind, E_bind]
  refine E_congr_supp fun x hx => ?_
  rw [E_map, E_map]
  exact told_true (fun vs φ => ht k x vs φ hk hx) _ j [] [] nofun
/-- **Conditional release on the standard source runs from the start whenever the claims are true.** -/
theorem gated_std_claims {kind claim Q'} (hc : B.cor = P.cor) (hB : Reads B) (h : StdSlot Γ P B pub mk n a g W m)
    (hQ : ∀ k, Admits Γ kind B Q' a [pub k, mk W] W m) (j : Nat) {F : List O → Rat} (hF : ∀ vs, 0 ≤ F vs) :
    (gen.bind fun k => (D k).bind fun x => ((trace Γ a [pub k, mk W] m (two k x) j []).prog.run (lazy uY) []).map (·.1)).E
        (fun vs => if Kept kind claim vs then F vs else 0) ≤
      ((wholeS Γ kind claim P mk a g W m j).out (schemeS Γ kind P uY ((gbox B Q').on (stdSrc gen pub D mk n))).sys).E F := by
  rw [gated_std_told hc hB h hQ j F]
  simp only [E_bind, E_map]
  exact E_mono _ fun k => E_mono _ fun x => told_kept hF j [] [] nofun

/-- The premises hold for Schnorr signatures, for every allowed set with an honest member, whoever else is corrupt. -/
theorem late_slot {K Y : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K Y] (G : Sig.Sigma K X Y In HX HY) (P : Pol Pt)
    (Q : List Pt → Prop) (hg : g < n) (ok : P.ok W) (nd : W.Nodup) (one : ∃ i ∈ W, P.cor i = false) (m : In) :
    StdSlot (Sig.late G) P ⟨P.cor, Q, Rd, 0⟩ (G.alg (Pt := Pt)).pub Sig.mkSlot n g g W m :=
  ⟨hg, rfl, fun _ => rfl, ok, nd, one, fun _ vs φ y => by
    have : ∀ {q : Option ((Nat → X) → Y × X) → Prop} {p : HP HX HY _} {o}, Std.All q p → Yields p o → q o := fun h y => by
      induction y with
      | ret a => exact h
      | ask y _ ih => exact ih (h y)
    exact this ((Sig.late_shape G).reads _ _ _ _) y φ rfl⟩
section
variable {K Y : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K Y] (G : Sig.Sigma K X Y In HX HY) (P : Pol Pt) (uY : List HY)
/-- The commitment and the response of a signature on a fresh oracle. -/
noncomputable def signed : Dist (List (Y × X)) :=
  G.gen.bind fun x => (unif G.uX).bind fun k => (unif uY).map fun h => [(G.φ k, 0), (0, k + Mod.smul (G.chal h) x)]
theorem late_trace (g : Nat) (W : List Pt) (m : In) : Eqv (G.gen.bind fun x => (unif G.uX).bind fun k =>
    ((trace (Sig.late G) g [G.alg.pub x, Sig.mkSlot W] m (two x k) 2 []).prog.run (lazy uY) []).map (·.1)) (signed G uY) := fun F => by
  simp only [signed, E_bind, E_map, trace, Sig.late, Sig.Sigma.alg, Std.hbind, HP.prog, List.nil_append, List.cons_append, E_ask, E_ret,
    E_lazy_none (show look ([] : Table HX HY) _ = none from rfl), two]
variable (hg : g < n) (ok : P.ok W) (nd : W.Nodup) (one : ∃ i ∈ W, P.cor i = false) (m : In)
include hg ok nd one
/-- **Schnorr signatures in two rounds are produced** with conditional release, for every allowed set with an honest member. -/
theorem schnorr_runs :
    Eqv ((wholeS (Sig.late G) first (fun _ => (0, 0)) P Sig.mkSlot g g W m 2).out (schemeS (Sig.late G) first P uY
      ((gbox ⟨P.cor, fun _ => False, Rd, 0⟩ fun x => P.ok x.r.W).on (stdSrc G.gen G.alg.pub (fun _ => unif G.uX) Sig.mkSlot n))).sys)
      (signed G uY) := fun F =>
  (gated_std_complete rfl (fun _ _ h => h) (late_slot G P _ hg ok nd one m) (fun _ _ _ _ _ _ => ok)
    (fun _ _ _ _ _ _ h => by unfold first at h; split at h <;> cases h) 2 F).trans (late_trace G uY g W m F)
end

/-- A sum, a claimed step, then conditional sums. -/
def claimSecond : Nat → Kind := fun n => if n = 1 then .sum else if n = 2 then .silent else .gated
/-- A signer that may reject: on the key k and the record x, the commitment w x, then for c = H(enc y m) with y the reported
commitment the accept value acc k x c and the response z k x c. -/
def rejecting (Pt Pk : Type) (enc : O → In → HX) (w : X → O) (acc z : X → X → HY → O) (o0 : O) :
    Prg Pt (Pk ⊕ List Pt) In Nat X O HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := p[1]?.bind Sum.getRight?
  next a _ m vs := match vs with
    | [] => .ret (some fun v => w (v (a + 1)))
    | [y] => .ask (enc y m) fun c => .ret (some fun v => acc (v 0) (v (a + 1)) c)
    | [y, _] => .ask (enc y m) fun c => .ret (some fun v => z (v 0) (v (a + 1)) c)
    | _ => .ret none
  o0 := o0
/-- **A claimed accept value.** The coordinator claims yes. It obtains the response exactly when the accept value is yes. -/
theorem rejecting_runs {Pk : Type} (pk : X → Pk) (enc : O → In → HX) (w : X → O) (acc z : X → X → HY → O) (o0 yes : O) (x0 : X)
    (hg : g < n) (ok : P.ok W) (nd : W.Nodup) (one : ∃ i ∈ W, P.cor i = false) :
    Eqv ((wholeS (rejecting Pt Pk enc w acc z o0) claimSecond (fun _ => yes) P .inr g g W m 3).out
      (schemeS (rejecting Pt Pk enc w acc z o0) claimSecond P uY
        ((gbox ⟨P.cor, fun _ => False, Rd, x0⟩ fun x => P.ok x.r.W).on (stdSrc gen (fun k => .inl (pk k)) D .inr n))).sys)
      (gen.bind fun k => (D k).bind fun x => (unif uY).map fun c => if acc k x c = yes then [w x, yes, z k x c] else [w x, yes]) :=
  fun F => (gated_std_told rfl (fun _ _ h => h) ⟨hg, rfl, fun _ => rfl, ok, nd, one, fun _ vs φ y v v' e => by
      have e0 := e 0 (by simp [rejecting])
      have e1 := e (g + 1) (by simp [rejecting])
      match vs, y with
      | [], y => cases y; simp only [e1]
      | [_], .ask _ y => cases y; simp only [e0, e1]
      | [_, _], .ask _ y => cases y; simp only [e0, e1]
      | _ :: _ :: _ :: _, y => cases y⟩ (fun _ _ _ _ _ _ => ok) 3 F).trans (by
    simp only [E_bind, E_map]
    refine E_congr _ fun k => E_congr _ fun x => ?_
    simp [told, rejecting, claimSecond, vals, Std.hbind, HP.prog, Holds, two]
    rw [E_ask, E_lazy_none (show look ([] : Table HX HY) _ = none from rfl)]
    refine E_congr _ fun c => ?_
    rw [E_ask, E_lazy_some (y := c) (by simp [look])]
    by_cases e : acc k x c = yes <;> simp only [e, if_true, if_false, HP.prog, E_ret])

end Frm.Sum
