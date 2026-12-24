import Frm.LateMain
import Base.Meets
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp
variable {Pt Pb L In Sl X O HX HY A C A' C' : Type} {δ : Rat}

/-- The only quorum of W is W. -/
def whole (W V : List Pt) : Prop := V = W
noncomputable def toQ (Pt L X O A C : Type) : Simu (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (QN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) where
  τ := Unit
  t0 := ()
  step _ q := (call (match q with
    | .inl .log => .inl .log | .inl (.allow i r) => .inl (.allow i r r.W) | .inr a => .inr a)).map fun c => (c, ())
/-- F_open equals F_open with quorum delivery when the quorum is the whole set. -/
theorem box_qbox (B : BoxPar Pt X O) (S : Src Pt Pb X A C) :
    Realizes 0 ((box (L := L) B).on S) (toQ Pt L X O A C) ((qbox B whole).on S) :=
  Le.of_sim (fun a b => a = b.2 ∧ ∀ i r v, (i, r, v) ∈ a.1.log → i ∈ r.W)
    (fun f f' hf _ => le2 (on_init S (box B) f) ((simu_init _ (toQ Pt L X O A C) f').trans (on_init S (qbox B whole) _))
      (E_mono _ fun s => hf _ ((), (⟨fun _ => none, [], []⟩, s)) ⟨rfl, nofun⟩))
    (fun ⟨b, s⟩ ⟨⟨⟩, _⟩ q ⟨e, h⟩ f f' hf _ => by
      subst e
      refine le2 (E_wrap (box B).hon S.hon b s q f) ((E_map _ (wrap (box B).hon S.hon (b, s) q) _).trans (E_wrap _ _ _ _ _ _)) ?_
      cases q with
      | info i g => simp only [box, E_run_map]; exact E_mono _ fun r => hf _ _ ((), (_, r.2)) ⟨rfl, h⟩
      | opn i r =>
        simp only [box]; split
        · next c =>
          simp only [E_run_map]
          refine E_mono _ fun x => hf _ _ ((), (_, x.2)) ⟨rfl, fun j r' v m => ?_⟩
          dsimp only at m; split at m
          · rcases List.mem_cons.1 m with m | m
            · cases m; exact c.2.1
            · exact h _ _ _ m
          · exact h _ _ _ m
        · simp only [E_ret]; exact hf _ _ ((), (b, s)) ⟨rfl, h⟩
      | get i r => simp only [box, E_ret]; exact hf _ _ ((), (b, s)) ⟨rfl, h⟩)
    fun ⟨b, s⟩ ⟨⟨⟩, _⟩ q ⟨e, h⟩ f f' hf _ => by
      subst e
      refine Rat.le_trans ?_ (le_of_eq' ((E_wrap (toQ Pt L X O A C).step ((qbox B whole).on S).adv () (b, s) q f').trans
        ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))).symm)
      rcases q with (_ | ⟨i, r⟩) | a
      · exact le2 (on_advL S (box B) b s _ f) (on_advL S (qbox B whole) b s _ _)
          (by simp only [box, qbox, E_ret]; exact hf _ _ ((), (b, s)) ⟨rfl, h⟩)
      · refine le2 (on_advL S (box B) b s _ f) (on_advL S (qbox B whole) b s _ _) ?_
        simp only [box, qbox]
        by_cases c : b.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → b.Asked j r
        · rw [if_pos c, if_pos (show Arrives B.cor whole b i r r.W from ⟨c.1, c.1.elim (h i r), fun _ x => x, rfl, c.2⟩), E_ret, E_ret]
          exact hf _ _ ((), (_, s)) ⟨rfl, h⟩
        · rw [if_neg c, if_neg (show ¬ Arrives B.cor whole b i r r.W from fun x => c ⟨x.1, x.2.2.2.2⟩), E_ret, E_ret]
          exact hf _ _ ((), (b, s)) ⟨rfl, h⟩
      · exact le2 (on_advR S (box B) b s _ f) (on_advR S (qbox B whole) b s _ _) (E_mono _ fun r => hf _ _ ((), (b, r.2)) ⟨rfl, h⟩)

variable (Γ : Prg Pt Pb In Sl X O HX HY) (P P' : Pol Pt) (Z : Par Pt) (B : BoxPar Pt X O)
/-- The simulator of the scheme on an MPC layer with the simulator σ. -/
noncomputable def simOn (σ : Simu A' C' (QN Pt (Lab Sl In) X O ⊕ A) (BD Pt (Lab Sl In) X O ⊕ C)) :=
  (((σ.right (Dl Pt (Lab Sl In) X O) Unit).left HX HY).right (Ev Pt Sl In) Unit).comp (sim Γ P Z B A C)
/-- **On any MPC layer for F_open with quorum delivery.** -/
theorem quorum_engine (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (hP : Counts Γ.once In P P' Z) (uY : List HY)
    (S : Src Pt Pb X A C) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((qbox B Z.quo).on S)) :
    Realizes δ (scheme Γ P Z uY R) (simOn Γ P Z B σ) (ideal Γ P' B.x0 uY S) :=
  (((h.under proc).parL (oracle uY)).serial (run Γ P Z) (quorum_realizes Γ P P' Z B hc hB hM hP uY S)).mono (le_of_eq' (Rat.add_zero δ))

theorem counts_whole (once : Bool) (hq : Z.quo = whole) : Counts once In P P Z :=
  ⟨rfl, fun _ W _ ok => ⟨fun _ V q _ _ all => ⟨W, ok, by
      rw [hq] at q; cases q; exact fun i a b => (all i a b).imp_right (·.2)⟩,
    fun _ i a b c => ⟨W, ok, i, a, b, c.imp_right (·.2)⟩⟩⟩
/-- **Late signer sets and resets on any MPC layer for F_open.** -/
theorem late_engine (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hq : Z.quo = whole) (hM : Meets Γ P Z) (uY : List HY)
    (S : Src Pt Pb X A C) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box B).on S)) :
    Realizes δ (scheme Γ P Z uY R) (simOn Γ P Z B (σ.comp (toQ Pt (Lab Sl In) X O A C))) (ideal Γ P B.x0 uY S) :=
  quorum_engine Γ P P Z B hc hB hM (counts_whole P Z _ hq) uY S
    (hq ▸ (h.trans (box_qbox B S)).mono (le_of_eq' (Rat.add_zero δ)))
/-- **Programs with reusable slots need no premise**: all parties may be reset, and each session may name any allowed set. -/
theorem resets_free (ho : Γ.once = false) (hc : B.cor = P.cor) (hB : BoxPar.Reads B) (hq : Z.quo = whole) (uY : List HY)
    (S : Src Pt Pb X A C) {R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ} (h : Realizes δ R σ ((box B).on S)) :
    Realizes δ (scheme Γ P Z uY R) (simOn Γ P Z B (σ.comp (toQ Pt (Lab Sl In) X O A C))) (ideal Γ P B.x0 uY S) :=
  late_engine Γ P Z B hc hB hq (fun o => absurd (ho.symm.trans o) nofun) uY S h

/-- With quorums, an input counts as signed once the honest parties of a quorum have approved it with no name. -/
def quorumPol : Pol Pt := ⟨P.cor, fun V => P.ok V ∨ ∃ W, P.ok W ∧ Z.quo W V ∧ V ⊆ W ∧ ∃ i ∈ V, P.cor i = false⟩
theorem counts_quorum (once : Bool) (hn : Z.named = false) : Counts once In P (quorumPol P Z) Z :=
  ⟨rfl, fun _ W _ ok => ⟨fun _ V q s h all => ⟨V, .inr ⟨W, ok, q, s, h⟩, fun i a b => .inl ((all i a b).resolve_right (by simp [hn]))⟩,
    fun _ i a b c => ⟨W, .inl ok, i, a, b, .inl (c.resolve_right (by simp [hn]))⟩⟩⟩
/-- Adding the quorums keeps an honest member in each allowed set. -/
theorem quorumPol_honest (h : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (V) (o : (quorumPol P Z).ok V) : ∃ i ∈ V, P.cor i = false :=
  o.elim (h V) fun ⟨_, _, _, _, x⟩ => x

/-- **Counting.** Sessions begin only on slots with at most m holders, of which at most f are corrupt and at most e resettable,
and quorums have at least T holders: 2T − m > f + e gives the premise. With quo = whole, T bounds the sets W. -/
theorem meets_of_count {m T f e : Nat}
    (hH : ∀ a p H W, Γ.W a p = some H → Z.use H W →
      H.length ≤ m ∧ (H.filter P.cor).length ≤ f ∧ (H.filter Z.res).length ≤ e)
    (hU : ∀ H W, Z.use H W → W ⊆ H) (hV : ∀ W V, P.ok W → Z.quo W V → V.Nodup ∧ T ≤ V.length) (h : m + f + e < 2 * T) :
    Meets Γ P Z := fun _ a p H V V' hh ⟨W, o, u, q, s, i⟩ ⟨W', o', u', q', s', i'⟩ =>
  Comp.Late.meets_of_count (P := ⟨P.cor, fun V => V.Nodup ∧ T ≤ V.length⟩) (hold := (· = H)) (res := Z.res)
    (fun _ e => e ▸ hH a p H W hh u) (fun _ x => x) h H V V' rfl (hV W V o q) (hV W' V' o' q')
    (fun _ x => hU H W u (s x)) (fun _ x => hU H W' u' (s' x)) i i'
/-- The test of the parties: W lies among the holders H, which are at most m distinct parties. -/
def Among (m : Nat) (H W : List Pt) : Prop := W ⊆ H ∧ H.Nodup ∧ H.length ≤ m
/-- **Counting, for every program.** If parties test the number of holders, the count needs no premise on the program or the source. -/
theorem meets_tested {m T : Nat} {bad res : List Pt} (hb : ∀ j, P.cor j = true → j ∈ bad) (hr : ∀ j, Z.res j = true → j ∈ res)
    (hU : ∀ H W, Z.use H W → Among m H W) (hV : ∀ W V, P.ok W → Z.quo W V → V.Nodup ∧ T ≤ V.length)
    (h : m + bad.length + res.length < 2 * T) : Meets Γ P Z :=
  meets_of_count Γ P Z (fun _ _ H W _ u => let ⟨_, n, l⟩ := hU H W u
    ⟨l, Comp.Late.len_le (n.filter _) fun j x => hb j (List.mem_filter.1 x).2,
      Comp.Late.len_le (n.filter _) fun j x => hr j (List.mem_filter.1 x).2⟩) (fun H W u => (hU H W u).1) hV h

end Frm.Late
