import Refine.Freshet.Statement.Prepare.Tight
import Refine.Freshet.Proof.Carry.Top
import Refine.Freshet.Proof.Carry.Stays
import Refine.Freshet.Proof.Game.Dealt.Laid
/-! # The reduction to the model forges only on a forgery -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas.Code (sigOf keyOf)
open Refine.RangeKeys.Spec (zeros)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open _root_.RangeKeys (leaves_serve_inv)
open scoped ENNReal
namespace Win
/-- A coupling of two laws bounds tests in the other direction too. -/
theorem coupled_back {α β : Type} {S : α → β → Prop} {u : PMF α} {q : PMF β} (h : Coupled S 1 0 u q) {G : α → ℝ≥0∞} {J : β → ℝ≥0∞}
    (hG : ∀ x, G x ≤ 1) (hJ : ∀ y, J y ≤ 1) (le : ∀ x y, S x y → J y ≤ G x) : mean q J ≤ mean u G := by
  have sum {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (hF : ∀ x, F x ≤ 1) : mean p (fun x => 1 - F x) + mean p F = 1 := by
    rw [← mean_add]; exact (congrArg _ (funext fun x => tsub_add_cancel_of_le (hF x))).trans (mean_const p 1)
  have := h (fun x => 1 - G x) (fun y => 1 - J y) (fun _ => tsub_le_self) fun x y r => tsub_le_tsub_left (le x y r) 1
  rw [one_mul, add_zero] at this
  refine (ENNReal.add_le_add_iff_left (mean_ne_top q (g := fun y => 1 - J y) fun _ => tsub_le_self)).1 ?_
  exact ((sum q hJ).trans (sum u hG).symm).le.trans (add_le_add this le_rfl)
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {E : Fin Y.G.D ↪ Party Y}
  {o : Code.Output}
/-- What the model's judge needs: a token for each honest party of the card, a signature that passes, and too few votes. -/
theorem judged_needs {F : Dealing.Forgery Y.G} {t m} {w} (hw : w ∈ (Common.fixed T (judged ⟨a, k, F, t, m⟩)).support) (yes : w) :
    (∀ i, F.who i ∉ Y.C → F.vouches i ≠ none) ∧
      Common.fixed (fun x => (T (.h x) : Out)) (accepts call 55 F.pk (Core.formatted F.salt F.M) F.sig) = PMF.pure True ∧
      (m.finalizers a F.pk F.M).card < Y.s.n - 2 * Y.s.f := by
  obtain ⟨P, hP⟩ : ∃ P, Common.fixed (fun x => (T (.h x) : Out)) (accepts call 55 F.pk (Core.formatted F.salt F.M) F.sig) = PMF.pure P := ⟨_, rfl⟩
  rw [judged, Fix.map, Dealing.passes, Fix.then (Fix.each_pure fun i => rfl), Fix.then ((fixed_accepts ..).trans hP), Fix.pure, PMF.pure_map,
    PMF.mem_support_pure_iff] at hw
  subst hw
  obtain ⟨⟨card, -, -, p⟩, few⟩ := yes
  exact ⟨fun i hi c => (nomatch c.symm.trans (card i hi)), hP.trans (congrArg _ (eq_true p)), few⟩
theorem failed_loses (ok : Y.Ok) {pk τ M salt σ t m w}
    (hw : w ∈ (Common.fixed T (judged ⟨a, k, ⟨pk, τ, E, fun _ => none, M, salt, σ⟩, t, m⟩)).support) : ¬ w := fun yes => by
  have all (i) : E i ∈ Y.C := by_contra fun c => (judged_needs hw yes).1 i c rfl
  have := Finset.card_le_card (s := Finset.univ.map E) (t := Y.C) fun j hj => let ⟨i, _, e⟩ := Finset.mem_map.1 hj; e ▸ all i
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, ok.corrupt] at this
  exact Nat.not_succ_le_self _ this
theorem key_for (ok : Y.Ok) (κ : Fin Y.U) (f : Fin Y.K → Vec 6 Fq) {p : ℕ} (n : Fin Y.K) (hn : n.val = p / Y.row.L) :
    ((shapeOf (Y.sh κ)).terms (List.ofFn fun c => (PK.of a (f c)).encode).flatten).keyFor p = (PK.of a (f n)).encode := by
  rw [Terms.keyFor, show ((shapeOf (Y.sh κ)).terms _).span = Y.row.L from (shape_eq ok κ).2, ← hn]
  exact keyAt_flatten _ (fun _ => PK.length_encode _) n
/-- Each finalize vote of the code is one of the model, under the same key. -/
theorem finalizer (h : Rel T a k s t m) (tab : Tabled s) {pk : PK} {M : Bytes} {n : Fin Y.K} (hn : n.val = Y.view M / Y.row.L) {i : Party Y} (hi : i ∉ Y.C)
    (e : (i, pk.encode, M) ∈ s.finals) : i ∈ m.finalizers a pk M := by
  obtain ⟨κ, τ, u, p, vote, key⟩ := tab _ e
  dsimp only at p vote key
  cases hg : s.group with
  | none => rw [(h.idle hg).2.2.2.2.2.1.1] at e; cases e
  | some grp =>
    obtain ⟨-, -, -, -, -, -, lifts, facts, -⟩ := h.group grp hg
    have L := (lifts κ i).2 hi
    rw [p] at L
    obtain ⟨ne, y, hy, rfl⟩ := ((facts κ).votes i).1 _ _ vote
    have lt : Y.view y.1 < Y.K * Y.row.L := (Nat.div_lt_iff_lt_mul h.ok.keys.2).1 (hn ▸ n.isLt)
    cases z : t.hall.proc κ i <;> rw [z] at L <;> try exact L.elim
    obtain ⟨rfl, V⟩ := L
    have second := V.second ⟨_, lt⟩
    rw [show t.sent κ i true (⟨_, lt⟩ : Fin Y.G.V) = some y from hy] at second
    obtain ⟨_, _, -, -, -, keys, -⟩ := V.plan
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, κ, ⟨_, lt⟩, _, by simp [Dealing.Setting.global], keys _, ?_,
      (second.resolve_left fun c => ne (by rw [c.1])).2.1⟩
    rw [key, V.table.2.2.2.1, key_for h.ok κ _ (Dealing.keyOf (G := Y.G) ⟨_, lt⟩) rfl]
/-- A forgery in the model at the end of the reduction's run is a forgery on the code. -/
theorem forges (h : Rel T a k s t m) (tab : Tabled s) : ∀ r ∈ (below T a k (closing a E o t) m).support,
    ∀ w ∈ (Common.fixed T (judged ⟨a, k, r.1.1, r.1.2, r.2⟩)).support, w → Unvoiced T a o s := by
  intro r hr w hw yes
  unfold closing at hr
  dsimp only at hr
  split at hr
  swap; · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact absurd yes (failed_loses h.ok (hr ▸ hw))
  rename_i _ c e _ read
  rw [if_neg h.running] at hr
  split at hr
  swap; · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact absurd yes (failed_loses h.ok (hr ▸ hw))
  rename_i κ j b n found hn
  split at hr
  swap; · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact absurd yes (failed_loses h.ok (hr ▸ hw))
  have he := List.mem_of_find?_eq_some found
  have hb : b = c.tab ++ c.terms.bytes := by simpa using List.find?_some found
  obtain ⟨hn, p, hp, len, formed⟩ : n.val = Y.view (bytes o.M.val) / Y.row.L ∧ c.Takes Formed (bytes o.M.val) (bytes o.fin.val) := by
    unfold chosen at hn; split at hn <;> cases hn; exact Exists.choose_spec ‹_›
  obtain ⟨good, h64⟩ : c.terms.Ok Y.s ∧ c.tab.length = 64 := by
    unfold readCard at read
    cases d : readTerms Y.s (bytes o.card.val) 64 with
    | error _ => rw [d] at read; cases read
    | ok y =>
      rw [d] at read
      change (if _ then _ else _) = _ at read
      split at read <;> cases read
      refine ⟨(Dealt.terms_ok d).1, List.length_take_of_le (not_lt.1 fun c => ?_)⟩
      rw [readTerms, if_pos (.inl c.le)] at d; cases d
  obtain ⟨-, ⟨x, e, -⟩, -⟩ := h.vouched.2.2 _ he
  have terms := Code.terms_inj h.ok.size good (terms_ok h.ok κ (length_flatten _ fun _ => PK.length_encode _))
    (List.append_inj (hb.symm.trans e) (by rw [h64, List.length_ofFn])).2
  have key := terms ▸ key_for h.ok κ (t.keys κ j) n hn
  rw [below_bind, below_move, Dealing.host] at hr
  obtain ⟨σ, t', rfl⟩ : ∃ σ t', r = ((⟨PK.of a (t.keys κ j n), c.tab ++ zeros n, ‹_›, σ, bytes o.M.val, fix 48 (bytes o.fin.val),
      sigOf ((bytes o.fin.val).drop 48)⟩, t'), m) := by
    split at hr <;>
    · change r ∈ (PMF.bind (PMF.pure _) _).support at hr
      rw [PMF.pure_bind, below_pure, PMF.mem_support_pure_iff] at hr
      exact ⟨_, _, hr⟩
  obtain ⟨-, acc, few⟩ := judged_needs hw yes
  obtain rfl := (view_eq h.ok κ (terms ▸ hp :)).1
  have msg : Core.formatted (fix 48 (bytes o.fin.val)) (bytes o.M.val) = Nilas.formatted [] ((bytes o.fin.val).take 48 ++ bytes o.M.val) := by
    rw [Core.formatted, Refine.Nilas.ofFn_fix_le 48 _ (by omega)]; rfl
  refine ⟨(c, _), by rw [read]; rfl, h.vouched.1 ▸ List.mem_map.2 ⟨_, he, hb⟩, ⟨_, hp, len, formed.1, formed.2, by rw [key, keyOf_encode, ← msg]; exact acc⟩,
    lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) few⟩
  rw [Finset.mem_filter, key] at hi
  exact finalizer h tab hn hi.2.1 hi.2.2
theorem stopped_loses (ok : Y.Ok) (h : t.Stopped) : ∀ r ∈ (below T a k (closing a E o t) m).support,
    ∀ w ∈ (Common.fixed T (judged ⟨a, k, r.1.1, r.1.2, r.2⟩)).support, ¬ w := by
  intro r hr w hw
  unfold closing at hr
  dsimp only at hr
  split at hr
  · rw [if_pos h, below_pure, PMF.mem_support_pure_iff] at hr; exact failed_loses ok (hr ▸ hw)
  · rw [below_pure, PMF.mem_support_pure_iff] at hr; exact failed_loses ok (hr ▸ hw)
end Win

open Hid Refine.Freshet.Whole.Top in
theorem tight : Tight := by
  intro _ Y E A ok
  rw [← model_eq, whole, odds]
  refine lintegral_mono fun T => ?_
  simp only [← mean_ind_true, played, Fix.bind, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_pure]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  let φ (r : (Dealing.Forgery Y.G × Kept Y) × Dealing.State Y.G) := mean (Common.fixed T (judged ⟨a, k, r.1.1, r.1.2, r.2⟩)) ind
  let w₀ : Watch Y := ⟨[], ⊥, False, False⟩
  have e : mean (below T a k (finish a (fun i => (k i).1) E A) .empty) φ = mean (below T a k
      ((A (a, fun i => (k i).1)).serve (watch a fun i => (k i).1) (.start, w₀)) .empty) fun r =>
        mean (below T a k (Win.closing a E r.1.1 r.1.2.1) r.2) φ := by
    rw [Win.finish_eq, below_bind, mean_bind, ← serve_abs (h := watch a fun i => (k i).1) Prod.fst (fun _ _ => by
      rw [watch, Functor.map_map]; exact id_map _) _ (.start, w₀), below_map, mean_map]
  refine e.le.trans (Win.coupled_back (coupled_support (follows_run _ (rel_start ok) (w := w₀) ⟨rfl, le_rfl, id, id, nofun, nofun, nofun, nofun⟩))
    (fun _ => ind_le_one _) (fun _ => mean_le_one _ fun _ => mean_le_one _ ind_le_one) fun u v ⟨r, hu, _⟩ => ?_)
  refine mean_le _ fun x hx => mean_le _ fun w hw => ind_mono fun yes => ?_
  rcases r with r | r | ⟨e, r, -⟩
  · exact .inl r
  · exact absurd yes (Win.stopped_loses ok r x hx w hw)
  · exact .inr (e ▸ Win.forges r (Keyed.fixed_leaves _ (leaves_serve_inv (host_tabled T a k) _ fun _ c => (List.not_mem_nil c).elim) u hu) x hx w hw yes)

end Refine.Freshet.Whole
