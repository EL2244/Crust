import NilasRoot.Proof.Units
import Refine.NilasRoot.Proof.Game.Test
import NilasRoot.Main
/-! # The composition with approvers that pass over an empty vouch -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root Vouched Fields Signed Held testVouches testSigned sharedH labelled place nilasLeaf asNilas
  toLeaf toRoot leafWith answerR start)

variable (Y : Setting) (n : ℕ)
def lenient (k m σ : Bytes) : Common.P Prop := if σ = [] then pure True else Y.K.verify k m σ
def check (c : Vouched Y.I) : Nilas.Code Bytes Y.row.b (Option Fields) :=
  if c.S = [] then pure (held c) else testVouches Y.P (judge (lenient Y)) (recast c c.L c.vouches)
def unapproved (c : Vouched Y.I) (f : Fields) (s : Signed) (g : Held Y.P Y.I) : Prop :=
  ∃ j ∈ c.S, ∃ p k, g.2.keys[p]? = some k ∧ p ∉ g.2.corrupt ∧ c.L.key j = some k.1 ∧
    (∀ x ∈ c.S.zip c.vouches, c.L.key x.1 = some k.1 → x.2 ≠ []) ∧
    g.2.approvals p ⟨f.h, c.S, f.key g.1.1 s, f.terms⟩ (Nilas.formatted s.ctx s.M) < s.sigs.length
variable {Y}
/-- What the lenient test gives on a table. -/
def takes (g : Y.Table) (k m σ : Bytes) : Prop := σ = [] ∨ Common.fixed g ((Y.K.verify k m σ).via Nilas.hashH) = PMF.pure True
theorem fixed_lenient (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) (g : Y.Table) (k m σ : Bytes) :
    Common.fixed g ((lenient Y k m σ).via Nilas.hashH) = PMF.pure (takes g k m σ) := by
  unfold lenient takes
  split_ifs with h
  · exact congrArg PMF.pure (by simp [h])
  · obtain ⟨v, e⟩ := noDraw_value g (_root_.NilasRoot.noDraw_via (f := Nilas.hashH) (nd k m σ) fun _ _ => trivial)
    rw [e]
    exact congrArg PMF.pure (propext ⟨fun w => .inr (by rw [eq_true w]), fun w => (pure_inj (w.resolve_left h)) ▸ trivial⟩)
theorem fixed_check (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) (g : Y.Table) (c : Vouched Y.I) (h : c.S ≠ []) :
    Common.fixed g (check Y c) = PMF.pure (passed Y.P (g (.list c.L)) (takes g) (recast (v := lenient Y) c c.L c.vouches)) := by
  rw [check, if_neg h]
  exact fixed_test (P := Y.P) g _ (fixed_lenient nd g) (recast (v := lenient Y) c c.L c.vouches)
theorem fixed_foreign (g : Y.Table) (f : Fields) : Common.fixed g (check Y (foreign (some f))) = PMF.pure (some f) := by
  rw [check, if_pos (show (foreign (Y := Y) (some f)).S = [] from rfl)]
  refine congrArg PMF.pure ((dif_pos f.fit).trans (congrArg some ?_))
  obtain ⟨h, _, _, _, _⟩ := f
  exact congrArg (fun h => (⟨h, _, _, _, _⟩ : Fields)) (funext fun i => by
    show (List.ofFn h).getD i 0 = h i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn])
theorem fixed_signed (g : Y.Table) (a f s) : Common.fixed g (testSigned Y.P Y.I a f s) = PMF.pure (f.terms.notBefore ≤ s.now ∧
    s.now ≤ f.terms.notAfter ∧ s.ctx.length ≤ 255 ∧ s.sigs.Nodup ∧
      ∀ x ∈ s.sigs.map (Nilas.Split.Valid (P := Y.P) (I := Y.I) g (f.key a s) (Nilas.formatted s.ctx s.M)), x) := by
  refine (fixed_bind ..).trans ?_
  rw [fixed_mapM g _ _ _ fun _ _ => Nilas.Split.fixed_accepts (P := Y.P) (I := Y.I) g .., PMF.pure_bind]; rfl

theorem win_le {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p q : Prog Z V Prop}
    (h : ∀ g, Common.fixed g p True ≤ Common.fixed g q True) (T) :
    Ladder.win (_root_.NilasRoot.ans ν) p T ≤ Ladder.win (_root_.NilasRoot.ans ν) q T := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  rw [_root_.NilasRoot.win_lazy, _root_.NilasRoot.win_lazy, ← mean_ind_true, ← mean_ind_true]
  refine (lazy_eq_integral ν p ind T).trans_le (le_of_le_of_eq (MeasureTheory.lintegral_mono fun g => ?_)
    (lazy_eq_integral ν q ind T).symm)
  exact (mean_ind_true _).trans_le ((h _).trans_eq (mean_ind_true _).symm)

theorem ind_le' {p : Prop} {x : ENNReal} (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split_ifs with c; exacts [h c, zero_le]
def last (o : Vouched Y.I × Signed) (s : Held Y.P Y.I) : Nilas.Code Bytes Y.row.b Prop :=
  check Y o.1 >>= fun x => x.elim (pure False) fun f => testSigned Y.P Y.I s.1.1 f o.2 >>= fun ok =>
    pure (ok ∧ unapproved Y o.1 f o.2 s)
theorem last_le (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) (g : Y.Table) (a keys) (m : Nilas.State Y.P Y.I) (c : Vouched Y.I)
    (s : Signed) : Common.fixed g (last (c, s) ((a, keys), m)) True ≤ Common.fixed g (Nilas.wins Y.P Y.I a
      ⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩, s.now, s.ctx, s.M, s.sigs⟩ m) True := by
  by_cases hS : c.S = []
  · refine le_trans (le_of_eq ?_) zero_le
    rw [last, check, if_pos hS, LawfulMonad.pure_bind]
    cases held c with
    | none => exact PMF.pure_apply_of_ne _ _ (by simp)
    | some f =>
      have e : Common.fixed g (testSigned Y.P Y.I a f s >>= fun ok => pure (ok ∧ unapproved Y c f s ((a, keys), m))) = _ :=
        (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_signed g a f s)).trans (PMF.pure_bind ..))
      refine (congrArg (· True) e).trans (PMF.pure_apply_of_ne _ _ fun e => ?_)
      obtain ⟨-, j, hj, -⟩ := of_eq_true e.symm
      exact absurd (hS ▸ hj) List.not_mem_nil
  have e : Common.fixed g (last (c, s) ((a, keys), m)) = _ :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_check nd g c hS)).trans (PMF.pure_bind ..))
  rw [e]
  cases h : passed Y.P (g (.list c.L)) (takes g) (recast (v := lenient Y) c c.L c.vouches) with
  | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
  | some f =>
    have e : Common.fixed g (testSigned Y.P Y.I a f s >>= fun ok => pure (ok ∧ unapproved Y c f s ((a, keys), m))) = _ :=
      (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_signed g a f s)).trans (PMF.pure_bind ..))
    obtain ⟨sh, rfl, hv⟩ := passed_some h
    refine (congrArg (· True) e).trans_le ?_
    refine ((mean_ind_true _).symm.trans (mean_pure ..)).trans_le ?_
    refine ind_le' fun ⟨⟨t1, t2, t3, t4, t5⟩, j, hj, p, k, hk, hc, hL, hne, ha⟩ => ?_
    have T : Nilas.Split.TestsOK (P := Y.P) (I := Y.I) g a
        (⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩, s.now, s.ctx, s.M, s.sigs⟩ : Nilas.Output Y.I) :=
      ⟨sh.1, ⟨t1, t2, sh.2.2.1, sh.2.2.2⟩, t3, t5⟩
    obtain ⟨x, hx⟩ := Nilas.Split.first_place (P := Y.P) (I := Y.I) g T hj hL
    have xm := List.mem_of_find?_eq_some hx
    have xk : c.L.key x.1 = some k.1 := by simpa using List.find?_some hx
    obtain ⟨k', hk', w⟩ := hv x xm
    obtain rfl : k' = k.1 := Option.some.inj (Eq.trans hk'.symm xk)
    have w := w.resolve_left (hne x xm xk)
    rw [Nilas.Split.fixed_jwins (P := Y.P) (I := Y.I)]
    refine le_trans ?_ (mean_ind_mono _ fun vs _ h => ⟨T, t4, p, k, hk, hc, h, ha⟩)
    rw [Nilas.Split.mean_passed (P := Y.P) (I := Y.I) g T hk hx]
    exact ((congrArg (· True) w).trans (PMF.pure_apply_self _)).ge

theorem forge_le (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) (B) :
    (leaf Y n).forge B ≤ Nilas.chance Y.P Y.I n (asNilas Y.P Y.I B) := by
  have : ∀ z : Nilas.Point Bytes Y.row.b, Countable z.Ans := fun z => by cases z <;> infer_instance
  have e : (leaf Y n).forge B = (Env.random (sharedH.sum (labelled Y.I.PK Y.P.b)).ν).Pr (Prog.via place
      (start Y.P Y.I n >>= fun y => (B y.1).serve (answerR (n := n) Y.P Y.I) y.2 >>= fun r => last r.1 r.2)) := by
    rw [_root_.NilasRoot.via_bind, _root_.NilasRoot.Leaf.forge, _root_.NilasRoot.Challenger.adv]
    refine congrArg _ (congrArg (Bind.bind ((start Y.P Y.I n).via place)) (funext fun y => ?_))
    rw [_root_.NilasRoot.via_bind, _root_.NilasRoot.via_serve,
      ← show (nilasLeaf Y.P Y.I n).answer = _ from funext fun x => funext (_root_.NilasRoot.answer_place Y.P Y.I x)]
    refine congrArg _ (funext fun r => ?_)
    rw [last, _root_.NilasRoot.via_bind]
    refine congrArg _ (funext ?_)
    rintro (_ | f)
    · rfl
    · rw [Option.elim_some, Option.elim_some, _root_.NilasRoot.via_bind]; rfl
  rw [e, _root_.NilasRoot.pr_lazy, _root_.NilasRoot.win_lazy, _root_.NilasRoot.lazy_place, Nilas.chance]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← _root_.NilasRoot.win_lazy, ← _root_.NilasRoot.win_lazy]
  simp only [Nilas.game, start, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine Ladder.win_bind_mono _ _ _ fun a _ => Ladder.win_bind_mono _ _ _ fun k _ => ?_
  rw [asNilas, _root_.NilasRoot.serve_map, _root_.NilasRoot.via_map, bind_map_left, _root_.NilasRoot.serve_route,
    _root_.NilasRoot.via_serve, _root_.NilasRoot.serve_image (fun g : Nilas.State Y.P Y.I => ((a.1, List.ofFn k.1), g))
      (H := answerR (n := n) Y.P Y.I), bind_map_left]
  · exact Ladder.win_bind_mono _ _ _ fun r _ => win_le _ (fun g => last_le nd g ..) _
  · rintro ((y | x) | x) g
    iterate 2 rfl
    exact congrArg (fun p => _ <$> Prog.via _ p) (Ladder.bind_ret _).symm

variable {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} (F : Face Y root)
theorem forms_read {both : Prop} {f : Fields} {m : Bytes} (h : Forms both f m) :
    ¬ Free both m ∧ _root_.NilasRoot.X509.readForm m = some (_root_.NilasRoot.X509.view f) := by
  rcases h with rfl | ⟨b, a, sr, M, hM, rfl⟩
  · obtain ⟨h1, h2⟩ := _root_.NilasRoot.X509.formed (anchors := fun (_ : Unit) _ => True) (serial := id) (x := ()) (f := f) (.inl rfl)
    have nu := _root_.NilasRoot.X509.formed_no_unit (anchors := fun (_ : Unit) _ => True) (serial := id) (x := ()) (f := f) (.inl rfl)
    refine ⟨fun c => c.elim h1 fun c => c.elim (fun c => ?_) nu, h2⟩
    have := (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 c.2).2).1
    revert this; decide
  · obtain ⟨h1, h2⟩ := _root_.NilasRoot.X509.formed (anchors := fun (_ : Unit) _ => True) (serial := fun _ => sr) (x := ()) (f := f)
      (.inr ⟨a, trivial, M, hM, rfl⟩)
    have nu := _root_.NilasRoot.X509.formed_no_unit (anchors := fun (_ : Unit) _ => True) (serial := fun _ => sr) (x := ())
      (f := f) (.inr ⟨a, trivial, M, hM, rfl⟩)
    exact ⟨fun c => c.elim h1 fun c => c.elim (fun c => c.1 b) nu, h2⟩
theorem read_formed {f : Fields} {m : Bytes} (h : Forms F.both f m) :
    (join F n).read m = some (some (_root_.NilasRoot.X509.view f)) :=
  (if_neg (forms_read h).1).trans (congrArg some ((if_pos ⟨f, h⟩).trans (forms_read h).2))
theorem verify_view (f : Fields) : (join F n).verify (some (_root_.NilasRoot.X509.view f)) = (leaf Y n).passes f := by
  have h : ∃ f', _root_.NilasRoot.X509.view f' = _root_.NilasRoot.X509.view f := ⟨f, rfl⟩
  funext s g
  refine (dif_pos h).trans ?_
  have e := h.choose_spec
  generalize h.choose = f' at e
  obtain ⟨_, r, t, τ, _⟩ := f
  obtain ⟨_, r', t', τ', _⟩ := f'
  obtain ⟨-, a, rfl⟩ := _root_.NilasRoot.X509.View.mk.inj e
  obtain ⟨rfl, rfl⟩ : r' = r ∧ t' = t := PK.encode_inj a
  rfl
theorem join_ok (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) : (join F n).Ok :=
  ⟨fun _ _ _ h => read_formed n F h, fun _ h => if_pos h, fun c => by
    show NoDraw ((check Y c).via place)
    unfold check; split_ifs
    · trivial
    · exact _root_.NilasRoot.noDraw_check Y.P (judge (lenient Y)) (fun k m σ => by
        show NoDraw (lenient Y k m σ)
        unfold lenient; split_ifs; exacts [trivial, nd k m σ]) _, verify_view n F⟩
theorem under (nd : ∀ k m σ, NoDraw (Y.K.verify k m σ)) : let J := join F n
    (∀ all own w₀ qI, Nilas.Bounded Y.I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
      J.Costs all w₀ ((n + 1) * qI + Y.T + 5) (1 + 128 * qI) own) ∧
    ∀ A : J.game.Adversary (_root_.NilasRoot.Output J × Vouched Y.I),
      let B := asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run A)
      J.broken A ≤ J.rootTerm A + Nilas.chance Y.P Y.I n B ∧
      ∀ N U w w₀ qI, Nilas.Bounded Y.I qI → root.toChallenger.Works true Sum.isLeft w₀ →
        (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (_root_.NilasRoot.Move.toLeaf (Y := J) (·.1.isOffer)) U ∧
          Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
        Nilas.Moves Y.P Y.I B N U w ∧
        (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted Y.P Y.I B (q + (w₀ + (1 + 128 * qI)) * (N + 1)) N U w) ∧
        ∀ v : Rules, v.Bounds Sum.isLeft A →
          (v.under (max · 1) ((w₀ + (1 + 128 * qI)) * (N + 2))).Bounds Nilas.Move.isOracle B :=
  _root_.NilasRoot.under_check Y.P Y.I (fun c => (check Y c).via place) (unapproved Y) (fun qI => 1 + 128 * qI)
    (fun qI hI c => (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact Prog.Calls.call_one _)
      (show (check Y c).Calls (fun _ => true) (1 + 128 * qI) by
        unfold check; split_ifs
        · trivial
        · exact calls_judge (P := Y.P) (v := lenient Y) (fun k m σ => by unfold lenient; split_ifs; exacts [trivial, hI.2.2 k m σ]) _)).mono (by simp))
    (forge_le n nd) Z₀ root _ _ _ _ _ _ _ (join_ok n F nd)
end Refine.NilasRoot.Code
