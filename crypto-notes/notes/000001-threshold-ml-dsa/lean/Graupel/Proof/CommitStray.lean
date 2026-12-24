import Common.Hops.Proof.HiddenBase
import Graupel.Proof.CommitClash
import Graupel.Proof.CommitGuard
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game Gains onSide)
open Common.Hop (Caller Seen logger lower raise)
open scoped ENNReal
variable {S : Setup}

theorem mean_ind {α : Type} (p : PMF α) (X : Set α) : p.toOuterMeasure X = mean p fun x => ind (x ∈ X) := by
  rw [PMF.toOuterMeasure_apply, mean]
  exact tsum_congr fun x => by by_cases h : x ∈ X <;> simp [Set.indicator, ind, h]
theorem redraw (h : Handle S) (F : (Handle S → Dig) → ℝ≥0∞) : avg (unif (Handle S → Dig)) F =
    avg (unif Dig) fun c => avg (unif (Handle S → Dig)) fun σ => F (update σ h c) := by
  convert Key.avg_redraw h F
def sown (s : State S) (σ : Handle S → Dig) (h : Handle S) : Dig := (s.stage h).mark.getD (σ h)
abbrev fixedHost (σ : Handle S → Dig) := midHost S (fun h => pure (σ h)) false
theorem plant_le (p : Prog (Call S) (Call.Reply S) Bool) : ∀ (s : Late S) T,
    wins (Mid.dist S) (midHost S (fun _ => unif Dig) false) (fun _ s => s.1.stray) p s T ≤
      avg (unif (Handle S → Dig)) fun σ => wins (Mid.dist S) (fixedHost (sown s.1 σ)) (fun _ s => s.1.stray) p s T := by
  induction p with
  | ret a => exact fun s T => by simp only [wins_ret, avg_const, le_refl]
  | draw q f ih => exact fun s T => by simp only [wins_draw]; rw [avg_comm]; exact avg_mono _ fun b => ih b s T
  | ask x f ih =>
    rintro ⟨s, g⟩ T
    have same {β : Type} {p : Prog _ (Mid S) β} {P : β → Prop} (hp : Leaves P p) (T) {F : β → _ → ℝ≥0∞} {G : (Handle S → Dig) → β → _ → ℝ≥0∞}
        (h : ∀ b T, P b → F b T ≤ avg (unif _) fun σ => G σ b T) :
        after (Mid.dist S) p T F ≤ avg (unif _) fun σ => after (Mid.dist S) p T (G σ) :=
      (after_on (F := F) hp T h).trans (avg_comm ..).le
    simp only [wins_ask]
    rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩ <;> simp only [fixedHost, midHost, lateHost, after_map]
    · exact same (leaves_true _) T fun _ T _ => ih _ _ T
    · exact same (leaves_true _) T fun _ T _ => ih _ _ T
    · by_cases ok : s.stage h = .new ∧ S.kind st = h.1
      · simp only [lot_new ok.1 ok.2, after_bind, after_sample, after_pure]
        rw [redraw h]
        refine avg_mono _ fun c => ?_
        have e (σ : Handle S → Dig) : sown s (update σ h c) = sown (s.sealAt h st c) σ := funext fun h' => by
          by_cases u : h' = h
          · subst u; simp [sown, State.sealAt, ok.1, Stage.mark]
          · simp [sown, State.sealAt, u]
        have e' (σ : Handle S → Dig) : sown (s.sealAt h st c) σ h = c := by simp [sown, State.sealAt, Stage.mark]
        simp only [e, e']
        refine le_trans ?_ (avg_mono _ fun σ => (avg_pure c _).ge)
        rw [avg_comm]
        exact avg_mono _ fun b => ih _ (s.sealAt h st c, _) T
      · simp only [lot_no ok, after_pure]; exact ih _ _ T
    · simp only [after_bind, after_map]
      refine same (leaves_true _) T fun x T _ => ?_
      by_cases e : ∃ st c, s.stage h = .sealed st c
      · obtain ⟨st, c, e⟩ := e
        have a (n) : sown (s.openAt h st (c, x) n) = sown s := funext₂ fun σ h' => by
          by_cases u : h' = h
          · subst u; simp [sown, State.openAt, e, Stage.mark]
          · simp [sown, State.openAt, u]
        simp only [opens_sealed e, after_map]
        exact same (leaves_true _) T fun n T _ => a n ▸ ih _ (s.openAt h st (c, x) n, g) T
      · simp only [opens_no fun st c u => e ⟨st, c, u⟩, after_pure]; exact ih _ _ T
    · simp only [State.test, Bool.false_eq_true, false_and, if_false, after_map]
      exact same (leaves_true _) T fun _ T _ => ih _ _ T

variable (σ : Handle S → Dig)
def planted : Game Unit (Call.Reply S) Bool :=
  .on (Mid.dist S) (pure ((), .start S, fun _ => none)) (fixedHost σ) fun b _ => pure b
def watch : S.O ⊕ Cell S → Bool := Sum.isRight
def rare : (z : S.O ⊕ Cell S) → Set (Mid S z)
  | .inl _ => ∅
  | .inr k => {y | ∃ r, y.1 = σ (S.kind k.stem, r)}
theorem rare_le (k : Cell S) : (Mid.dist S (.inr k)).toOuterMeasure (rare σ (.inr k)) ≤ .ofReal (eSeal S) := by
  have : (Mid.dist S (.inr k)).toOuterMeasure (rare σ (.inr k)) =
      mean (unif Dig) fun c => ind (c ∈ Set.range fun r => σ (S.kind k.stem, r)) := by
    rw [mean_ind]
    refine (mean_unif_prod _).trans (congrArg _ (funext fun c => ?_))
    simp only [rare, Set.mem_ofPred_eq, Set.mem_range, eq_comm (a := c), mean_const]
  rw [this, eSeal, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  refine (mean_unif_set _ S.runs ?_).trans (by rw [card_dig, Nat.cast_pow, Nat.cast_ofNat])
  rw [← Set.image_univ]
  exact (Set.encard_image_le _ _).trans (by simp)
theorem place_stem {s : State S} {st n k} (e : s.place st n = .inr k) : k.stem = st := by
  unfold State.place at e
  split at e
  · cases e; rfl
  · split at e
    · split_ifs at e; cases e; rfl
    · cases e; rfl
def Sown (s : State S) : Prop := ∀ h st c, (s.stage h = .sealed st c ∨ ∃ x, s.stage h = .opened st (c, x)) →
  c = σ h ∧ S.kind st = h.1
def Found (l : Seen (Mid S)) : Prop := ∃ a ∈ l, a.2 ∈ rare σ a.1
def logHost (x : Call S) (s : Late S × Seen (Mid S)) : Prog _ (Mid S) (x.Reply × Late S × Seen (Mid S)) :=
  if x.isOra then (fun r => (r.1, r.2, s.2)) <$> fixedHost σ x s.1
  else (fun r => (r.1.1, r.1.2, r.2)) <$> (fixedHost σ x s.1).serve (logger watch) s.2
theorem log_le (p : Prog (Call S) (Call.Reply S) Bool) :
    wins (Mid.dist S) (fixedHost σ) (fun _ s => s.1.stray) p (.start S, fun _ => none) (fun _ => none) ≤
      wins (Mid.dist S) (logHost σ) (fun _ s => decide (Found σ s.2)) p ((.start S, fun _ => none), [])
        fun _ => none := by
  refine wins_le (fun s T t T' => s = t.1 ∧ T = T' ∧ Sown σ s.1 ∧ (s.1.stray → Found σ t.2)) (fun _ => False)
    (fun _ _ d => d.elim) (fun _ _ d => d.elim) (fun _ _ _ _ _ r e => decide_eq_true (r.2.2.2 e)) ?_ _ _ _ _ _
    ⟨rfl, rfl, by simp [Sown, State.start], nofun⟩
  rintro x ⟨s, f⟩ T ⟨_, l⟩ _ F F' ⟨rfl, rfl, a, b⟩ le - -
  rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩ <;>
    simp only [logHost, Call.isOra, if_true, Bool.false_eq_true, if_false, fixedHost, midHost, lateHost]
  · simp only [after_map]; exact after_mono _ _ fun _ _ => le _ _ _ _ _ ⟨rfl, rfl, a, b⟩
  · simp only [after_map]; exact after_mono _ _ fun _ _ => le _ _ _ _ _ ⟨rfl, rfl, a, b⟩
  · by_cases ok : s.stage h = .new ∧ S.kind st = h.1
    · rw [lot_new ok.1 ok.2]
      refine (after_draw ..).trans_le (le_trans (avg_le_avg fun c m => ?_) (after_draw ..).ge)
      obtain rfl : c = σ h := (PMF.mem_support_pure_iff _ _).1 m
      refine (after_draw ..).trans_le (le_trans (avg_mono _ fun y => ?_) (after_draw ..).ge)
      refine pure_le (le _ _ _ _ _ ⟨rfl, rfl, fun h' st' c' m => ?_, b⟩)
      by_cases u : h' = h
      · subst u
        simp only [State.sealAt, update_self, Stage.sealed.injEq, reduceCtorEq, exists_false, or_false] at m
        exact ⟨m.2.symm, m.1 ▸ ok.2⟩
      · exact a h' st' c' (by simpa [State.sealAt, u] using m)
    · rw [lot_no ok]; exact pure_le (le _ _ _ _ _ ⟨rfl, rfl, a, b⟩)
  · have one (x : S.Stream) : after (Mid.dist S) ((fun r => (r.1, r.2, f)) <$> s.opens h x) T F ≤ after (Mid.dist S)
        ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1, r.2, f)) <$> s.opens h x).serve (logger watch) l) T F' := by
      by_cases e : ∃ st c, s.stage h = .sealed st c
      · obtain ⟨st, c, e⟩ := e
        rw [opens_sealed e]
        refine (after_draw ..).trans_le (le_trans (avg_mono _ fun n => ?_) (after_draw ..).ge)
        refine pure_le (le _ _ _ _ _ ⟨rfl, rfl, fun h' st' c' m => ?_, b⟩)
        by_cases u : h' = h
        · subst u
          simp only [State.openAt, update_self, Stage.opened.injEq, reduceCtorEq, false_or, Prod.mk.injEq] at m
          obtain ⟨_, rfl, rfl, -⟩ := m
          exact a _ _ _ (.inl e)
        · exact a h' st' c' (by simpa [State.openAt, u] using m)
      · rw [opens_no fun st c u => e ⟨st, c, u⟩]; exact pure_le (le _ _ _ _ _ ⟨rfl, rfl, a, b⟩)
    cases f h with
    | some x => exact one x
    | none => exact (after_draw ..).trans_le ((avg_mono _ one).trans (after_draw ..).ge)
  · simp only [State.test, Bool.false_eq_true, false_and, if_false, State.read]
    cases e : s.place st n with
    | inl y => exact pure_le (le _ _ _ _ _ ⟨rfl, rfl, a, fun u => b (by simpa using u)⟩)
    | inr k =>
      have one (y : Value S) (T) := le (passes c y) ({ s with
          named := (st, c) :: s.named, stray := s.stray || decide (s.Bars st c n ∧ True ∧ y.1 = c) }, f) T (_, ⟨.inr k, y⟩ :: l) T
        ⟨rfl, rfl, a, fun u => by
          rcases Bool.or_eq_true_iff.1 u with u | u
          · obtain ⟨w, m, r⟩ := b u; exact ⟨w, List.mem_cons_of_mem _ m, r⟩
          · obtain ⟨u, -, rfl⟩ := of_decide_eq_true u
            obtain ⟨⟨i, j⟩, r, (rfl : _ = i)⟩ : ∃ h, y.1 = σ h ∧ S.kind st = h.1 := by
              rcases u with ⟨h, u⟩ | ⟨⟨h, x, u⟩, -⟩
              exacts [⟨h, a h _ _ (.inl u)⟩, ⟨h, a h _ _ (.inr ⟨x, u⟩)⟩]
            exact ⟨_, List.mem_cons_self, j, by rw [place_stem e]; exact r⟩⟩
      refine (after_ask (Sum.inr k) _ T F).trans_le (le_trans ?_ (after_ask (Sum.inr k) _ T F').ge)
      exact peek_le _ rfl (fun y => pure_le (by simpa [watch] using one y T)) fun _ y => pure_le (by simpa [watch] using one y _)
end Graupel.Proof.Commit
