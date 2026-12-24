import Moulin.Proof.Designs.Mb.ClashPickRho
import MoulinHelped.Live.Proof.KeyOfBatch
import MoulinHelped.Live.Proof.TableSize
/-! # A key lies with its matrix in a small set only rarely

A key generation draws its key and the seed of its matrix apart from the past, so ExpandA is new at that seed but with
a small chance. -/
open MoulinMajority MoulinMajority.Live
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinHelped.Live
open Classical Shared.Games Moulin.Proof Common MeasureTheory
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type}

def makeOf {x : Move G} : MoveOutcome x → Option (World G × PrepRun G × PrepResult G)
  | .pass w' a κ _ => if (∃ I ∈ a.transcript.sid, w'.committed.lookup I = none) ∧ (a.transcript.task matches .keygen _) ∧ w'.Sound Task.plan a.transcript then
      some (w', a, κ) else none
  | _ => none
theorem rest_keys (hG : G.Ok) {g : Oracles} {w : World G} {s : State G} (h : Reached (g := g) (w, s, false)) {x : Move G} {y : MoveOutcome x}
    (hy : y ∈ (w.ahead s.takes x).support) (hb : makeOf y = none) :
    ∀ r ∈ (MoveOutcome.rest w (midMode g) (s, false) y).support, r.2.2.2 = false → keysOf (r.2.1, r.2.2) = keysOf (w, s, false) := by
  intro r hr un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have old (no) (m : no < w.committed.length) : keyAt r.2 no = keyAt (w, s, false) no := keyAt_step hG h rfl (x := x) (by
    have e := step_parts g x w (s, false)
    erw [e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr⟩) un m
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' => cases (PMF.mem_support_pure_iff ..).1 hr; exact keysOf_eq F.2.1.passed old
  | late y f => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact keysOf_eq rfl old
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim] at hr
    obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨v, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h3
    split_ifs at h1 with lk
    · cases (PMF.mem_support_pure_iff ..).1 h1; exact keysOf_eq pw old
    · obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := mid_first_state w' a κ (s, false) e he
      by_cases sd : w'.Sound Task.plan a.transcript
      · have ep : (w'.with I e.1).committed = w.committed ++ [(I, e.1)] := by rw [← pw]; rfl
        refine (keysOf_snoc (z := (w, s, false)) ep old).trans (congrArg (·.toList ++ keysOf (w, s, false)) (keyAt_none fun y hy => ?_))
        cases (List.getElem?_concat_length ..).symm.trans ((congrArg (·[w.committed.length]?) ep).symm.trans hy)
        intro bt
        rw [rid_fst P.run.2.2] at bt
        simp only [makeOf] at hb
        rw [if_pos ⟨⟨I, P.run.2.2, Option.not_isSome_iff_eq_none.1 lk⟩, isMake_iff.2 bt, sd⟩] at hb
        cases hb
      · rw [if_neg sd] at st
        have : e.2.2 = false := un
        rw [st] at this; cases this

def seedLaw : PMF (Key × Pair) := keyLaw.bind fun s => (unif Omega).map fun ω => (rhoOf ω, s)
theorem ideal_seed {w : World G} {a : PrepRun G} {κ : PrepResult G} (h : IsMake a.transcript.task) (F : Key × Pair → ℝ≥0∞) :
    avg (w.idealOn Task.blurred a κ) (fun aim => F (seedOf aim)) = avg seedLaw F := by
  obtain ⟨ρ, ht⟩ := h
  show mean _ _ = mean _ _
  simp only [World.idealOn, ht, seedLaw, mean_bind', mean_bind, mean_map, mean_pure', mean_const]
  refine mean_congr _ fun s hs => (mean_congr _ fun qm _ => mean_congr _ fun ω _ => (mean_congr _ fun u _ => (mean_congr _ fun x _ =>
    congrArg F (show _ = (rhoOf ω, s) from Prod.ext (congrArg rhoOf (funext fun l => ?_)) ?_)).trans (mean_const ..)).trans (mean_const ..)).trans (mean_const ..)
  · simp [ofP, nth, l.2]
  · show centredP (fun i => (cut (2944, 0) (keyAndGram (Task.keygen (G := G) ρ).row s) i).1) = s
    exact centredP_eq (fun n hn => (if_pos (show n < 2944 by omega)).trans (plain_P _ s hn))
      fun n => (flat_small (OneKey.key_range s hs) n).trans (by norm_num)
def nextKeys (z : World G × State G × Bool) (x : Move G) : PMF (List (Key × Pair)) :=
  (z.1.ahead z.2.1.takes x).bind fun y => match makeOf y with
    | none => .pure (keysOf z)
    | some _ => seedLaw.map (· :: keysOf z)
variable (q : List (Key × Pair) → Box.X Bool) (wt : ℕ → ℝ≥0∞)
theorem keys_fixed (hG : G.Ok) {g : Oracles} {z : World G × State G × Bool} (h : Reached (g := g) z) (un : z.2.2 = false) (x : Move G) :
    avg (step Task.plan (midMode g) x z) (fun r => payOf keysOf q wt g r.2) ≤
      avg (nextKeys z x) fun l => wt l.length * fixed g (q l) true := by
  obtain ⟨w, s, b⟩ := z
  obtain rfl : b = false := un
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
  have e := step_parts g x w (s, false)
  have old {r} (hr : r ∈ (step Task.plan (midMode g) x (w, s, false)).support) (ur) (no) (m : no < w.committed.length) :=
    keyAt_step hG h rfl hr ur m
  erw [e]
  rw [nextKeys]
  erw [avg_bind, avg_bind]
  refine avg_mono' _ fun y hy => ?_
  cases hb : makeOf y with
  | none =>
    rw [avg_pure]
    exact rest_same keysOf q wt g w (s, false) y (rest_keys hG h hy hb)
  | some ξ =>
    have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
    cases y with
    | said => cases hb
    | late => cases hb
    | pass w' a κ f =>
      obtain ⟨I, P⟩ := F
      simp only [makeOf] at hb
      split_ifs at hb with c
      obtain ⟨⟨I', hI', lk⟩, bt, sd⟩ := c
      obtain rfl : I = I' := Option.some.inj (P.run.2.2.symm.trans hI')
      have pw : w'.committed = w.committed := P.grows.passed
      have lk' : w.committed.lookup I = none := pw ▸ lk
      rw [avg_map']
      refine (rest_new keysOf q wt g w (s, false) w' a κ f I (fun aim => seedOf aim :: keysOf (w, s, false)) P.run.2.2
        (by rw [lk]; rfl) sd (first_facts firsts_holds hG W P lk').2.2.1 fun aim _ π u r hr ur => ?_).trans_eq
        (ideal_seed (isMake_iff.1 bt) fun b => wt (b :: keysOf (w, s, false)).length * fixed g (q (b :: keysOf (w, s, false))) true)
      have W' := well_new hG W P lk' sd r hr
      exact (keysOf_snoc (z := (w, s, false)) (congrArg (· ++ [(I, _)]) pw) fun no m =>
        keyAt_stays hG W W' (by rw [World.with, pw, List.getElem?_append_left m]) m false r.2.2).trans
        (congrArg (·.toList ++ keysOf (w, s, false)) (keyAt_new hG W pw (isMake_iff.1 bt) W' r.2.2))
theorem keys_step (hG : G.Ok) {z : World G × State G × Bool} {T : Tab Box.Ora.Ans} (h : Reach z T) (un : z.2.2 = false) (x : Move G) :
    ∑' r, lazyT Box.Ora.law (middleHost x z) T r * (if r.1.2.2.2 = true then 0 else wt (keysOf r.1.2).length * lazy Box.Ora.law (q (keysOf r.1.2)) r.2 true) ≤
      avg (nextKeys z x) fun l => wt l.length * lazy Box.Ora.law (q l) T true := by
  have : ∀ o : Box.Ora, Countable o.Ans := fun o => by cases o <;> infer_instance
  let : ∀ o : Box.Ora, MeasurableSpace o.Ans := fun _ => ⊤
  have : ∀ o : Box.Ora, DiscreteMeasurableSpace o.Ans := fun _ => ⟨fun _ => trivial⟩
  have left := lazyT_weighted Box.Ora.law (middleHost x z) (fun r => if r.2.2.2 = true then 0 else wt (keysOf r.2).length) (fun r => q (keysOf r.2)) T
  have right := lazyT_weighted Box.Ora.law (sample (nextKeys z x)) (fun l => wt l.length) q T
  simp only [ite_mul, zero_mul] at left
  have e : ∑' r, lazyT Box.Ora.law (sample (nextKeys z x)) T r * (wt r.1.length * lazy Box.Ora.law (q r.1) r.2 true) =
      avg (nextKeys z x) fun l => wt l.length * lazy Box.Ora.law (q l) T true :=
    avg_map' (nextKeys z x) (·, T) fun r => wt r.1.length * lazy Box.Ora.law (q r.1) r.2 true
  rw [left, ← e, right]
  refine lintegral_mono fun g => ?_
  rw [fixed_midHost, Lifted.fixed_sample']
  exact keys_fixed q wt hG (h _ fun o v e => by simp [cover, e]) un x

theorem length_keysOf (z : World G × State G × Bool) :
    (keysOf z).length ≤ (z.1.committed.map (·.1)).countP fun I => I.1 matches .keygen _ := by
  have e (n) (hn : n ≤ z.1.committed.length) : ((List.range n).reverse.filterMap (keyAt z)).length ≤
      ((z.1.committed.take n).map (·.1)).countP fun I => I.1 matches .keygen _ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hy := List.getElem?_eq_getElem (show n < z.1.committed.length from hn)
      rw [List.range_succ, List.reverse_append, List.filterMap_append, List.length_append, List.take_add_one, hy, List.map_append,
        List.countP_append, add_comm]
      refine add_le_add (ih (by omega)) ?_
      by_cases hb : IsMake z.1.committed[n].1.1
      · refine (List.length_filterMap_le ..).trans ?_
        obtain ⟨ρ, e⟩ := hb
        simp [e]
      · simp [keyAt_none (z := z) fun y h => by cases hy.symm.trans h; exact hb]
  exact (e _ le_rfl).trans_eq (by rw [List.take_length])

variable (Bad : Mat → Pair → Prop)
def badAt (b : Key × Pair) : Box.X Bool := (fun A => decide (Bad A b.2)) <$> call (Box.Ora.a b.1)
def anyBad : List (Key × Pair) → Box.X Bool
  | [] => pure false
  | b :: l => do if ← anyBad l then pure true else badAt Bad b
theorem fixed_anyBad (g : Oracles) : ∀ l, (∃ b ∈ l, Bad (g (.a b.1)) b.2) → fixed g (anyBad Bad l) = .pure true
  | [], ⟨_, h, _⟩ => nomatch h
  | b :: l, h => by
    by_cases hl : ∃ b ∈ l, Bad (g (.a b.1)) b.2
    · rw [anyBad, fixed_bind, fixed_anyBad g l hl, PMF.pure_bind]; rfl
    · have hb : Bad (g (.a b.1)) b.2 := by
        obtain ⟨b', m, h⟩ := h
        rcases List.mem_cons.1 m with rfl | m
        exacts [h, absurd ⟨b', m, h⟩ hl]
      have e (y : Bool) : fixed g (if y = true then pure true else badAt Bad b) = .pure true := by
        split_ifs
        · rfl
        · show PMF.pure (decide (Bad (g (.a b.1)) b.2)) = _
          rw [decide_eq_true hb]
      rw [anyBad, fixed_bind]
      simp only [e, PMF.bind_const]
theorem anyBad_cons (b) (l) (T : Tab Box.Ora.Ans) :
    lazy Box.Ora.law (anyBad Bad (b :: l)) T true ≤ lazy Box.Ora.law (anyBad Bad l) T true + lazy Box.Ora.law (badAt Bad b) T true := by
  rw [anyBad, lazy_bind, PMF.bind_apply, ← tsum_lazyT_lazy Box.Ora.law (anyBad Bad l) (badAt Bad b) true T, lazy_eq_map (anyBad Bad l),
    PMF.map_apply, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun r => ?_
  cases r.1
  · simp
  · simp [lazy_pure]
theorem badAt_le (b : Key × Pair) (T : Tab Box.Ora.Ans) :
    lazy Box.Ora.law (badAt Bad b) T true ≤ ind (T (.a b.1) ≠ none) + mean (unif Mat) fun A => ind (Bad A b.2) := by
  cases e : T (.a b.1) with
  | some v => exact (PMF.coe_le_one ..).trans (by simp [ind])
  | none =>
    refine le_add_left (le_of_eq ?_)
    show lazy Box.Ora.law (.ask (Box.Ora.a b.1) fun A => .ret (decide (Bad A b.2))) T true = _
    rw [lazy_ask_none _ e, PMF.bind_apply]
    refine tsum_congr fun A => congrArg _ ?_
    rw [lazy_ret, PMF.pure_apply]
    by_cases h : Bad A b.2 <;> simp [ind, h]
theorem mean_mem_le {β γ : Type} (p : PMF β) (f : β → γ) (S : Set γ) {n : ℕ} (h : S.encard ≤ n) {ε : ℝ≥0∞}
    (hp : ∀ r, p.toOuterMeasure {b | f b = r} ≤ ε) : mean p (fun b => ind (f b ∈ S)) ≤ n * ε := by
  obtain ⟨S, rfl⟩ := (Set.finite_of_encard_le_coe h).exists_finset_coe
  have card : S.card ≤ n := by rw [Set.encard_coe_eq_coe_finsetCard] at h; exact_mod_cast h
  calc _ ≤ mean p fun b => ∑ r ∈ S, ind (f b = r) := mean_mono _ fun b _ => by
        by_cases m : f b ∈ (S : Set γ)
        · exact (ind_le_one _).trans ((by simp [ind] : (1 : ℝ≥0∞) = ind (f b = f b)).trans_le
            (Finset.single_le_sum (f := fun r => ind (f b = r)) (fun _ _ => zero_le) m))
        · simp only [ind, if_neg m]; exact zero_le
    _ = ∑ r ∈ S, mean p fun b => ind (f b = r) := mean_sum ..
    _ ≤ ∑ _r ∈ S, ε := Finset.sum_le_sum fun r _ => by
        refine le_of_eq_of_le ?_ (hp r)
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun b => by by_cases e : f b = r <;> simp [ind, Set.indicator, e]
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
theorem seed_asked (T : Tab Box.Ora.Ans) {n : ℕ} (h : T.size ≤ n) :
    mean (unif Omega) (fun ω => ind (T (.a (rhoOf ω)) ≠ none)) ≤ n * .ofReal (1 / 2 ^ 251) :=
  mean_mem_le _ rhoOf {r | T (.a r) ≠ none} (((Function.Injective.encard_image (f := Box.Ora.a) (fun _ _ e => Box.Ora.a.inj e) _).symm.trans_le
    (Set.encard_le_encard fun _ ⟨_, hr, e⟩ => e ▸ hr)).trans h) AllKeys.rho_mass
variable {Bad} {δ : ℝ≥0∞}
theorem seed_bad (hδ : mean (unif Mat) (fun A => mean keyLaw fun k => ind (Bad A k)) ≤ δ) (T : Tab Box.Ora.Ans) {n : ℕ} (h : T.size ≤ n) :
    mean seedLaw (fun b => lazy Box.Ora.law (badAt Bad b) T true) ≤ δ + n * .ofReal (1 / 2 ^ 251) := by
  refine (mean_mono _ fun b _ => badAt_le Bad b T).trans ?_
  rw [mean_add, add_comm, seedLaw, mean_bind, mean_bind]
  simp only [mean_map, mean_const]
  exact add_le_add ((mean_comm ..).trans_le hδ) (seed_asked T h)

theorem keys_cut (hG : G.Ok) (r : ℕ) (hδ : mean (unif Mat) (fun A => mean keyLaw fun k => ind (Bad A k)) ≤ δ) {m : ℕ} (A : Adversary G α)
    (moves : Law.Calls (fun _ => true) (A ()) m) (last : α → World G × State G × Bool → Box.X Bool)
    (fin : ∀ g o z, Reached (g := g) z → fixed g (last o z) true ≠ 0 → z.2.2 = false ∧ (keysOf z).length ≤ r ∧ ∃ b ∈ keysOf z, Bad (g (.a b.1)) b.2) :
    lazy Box.Ora.law (middleGame A last) (fun _ => none) true ≤ r * (δ + (1024 * m : ℕ) * .ofReal (1 / 2 ^ 251)) := by
  set ε := δ + (1024 * m : ℕ) * ENNReal.ofReal (1 / 2 ^ 251)
  let Inv (k : ℕ) (z : World G × State G × Bool) (T : Tab Box.Ora.Ans) : Prop := Reach z T ∧ (z.1.Oks ∧ z.2.1.Tame) ∧
    T.size + (1024 * k : ℕ) ≤ (1024 * m : ℕ)
  let q (l : List (Key × Pair)) : Box.X Bool := if l.length ≤ r then anyBad Bad l else pure false
  let Ψ (z : World G × State G × Bool) (T : Tab Box.Ora.Ans) : ℝ≥0∞ :=
    if z.2.2 = true then 0 else 1 * lazy Box.Ora.law (q (keysOf z)) T true
  let left (n : ℕ) : ℝ≥0∞ := (r - n : ℕ) * ε
  let Λ (z : World G × State G × Bool) : ℝ≥0∞ := if z.2.2 = true then 0 else left (keysOf z).length
  have keeps k x z T (h : Inv (k + 1) z T) : ∀ r ∈ (lazyT Box.Ora.law (middleHost x z) T).support, Inv k r.1.2 r.2 := fun r hr => by
    obtain ⟨tame, sz⟩ := size_spends Box.Ora.law _ _ (spends_midHost x z h.2.1) T r hr
    refine ⟨reach_step h.1 x r hr, tame, le_trans ?_ h.2.2⟩
    calc _ ≤ T.size + (1024 : ℕ) + (1024 * k : ℕ) := by gcongr
      _ = _ := by push_cast; ring
  have step k x z T (h : Inv (k + 1) z T) : ∑' r, lazyT Box.Ora.law (middleHost x z) T r * (Ψ r.1.2 r.2 + Λ r.1.2) ≤ Ψ z T + Λ z := by
    by_cases d : z.2.2 = true
    · exact (avg_le_of _ _ 0 fun r hr => by simp only [Ψ, Λ, if_pos (lost_step d x T r hr), add_zero, le_refl]).trans zero_le
    · have un : z.2.2 = false := by simpa using d
      have one (T' : Tab Box.Ora.Ans) : lazy Box.Ora.law (pure true : Box.X Bool) T' true = 1 := by rw [lazy_pure, PMF.pure_apply, if_pos rfl]
      have s1 := keys_step q (fun _ => 1) hG h.1 un x
      have s2 := keys_step (fun _ => pure true) left hG h.1 un x
      simp only [one, mul_one] at s2
      refine (mean_add ..).trans_le ((add_le_add s1 s2).trans ((mean_add ..).symm.trans_le ?_))
      simp only [Ψ, Λ, if_neg d, one_mul, nextKeys]
      rw [mean_bind]
      refine mean_le _ fun y hy => ?_
      cases hb : makeOf y with
      | none => exact (mean_pure ..).le
      | some _ =>
        by_cases room : (keysOf z).length + 1 ≤ r
        swap
        · refine (mean_map ..).trans_le (mean_le _ fun b _ => ?_)
          have none : left ((keysOf z).length + 1) = 0 := by simp only [left]; rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
          simp only [q, List.length_cons, if_neg room, none, add_zero]
          rw [lazy_pure, PMF.pure_apply, if_neg nofun]; exact zero_le
        have q0 : q (keysOf z) = anyBad Bad (keysOf z) := if_pos (by omega)
        have q1 (b) : q (b :: keysOf z) = anyBad Bad (b :: keysOf z) := if_pos room
        have e : left (keysOf z).length = ε + left ((keysOf z).length + 1) := by
          simp only [left]
          rw [show r - (keysOf z).length = r - ((keysOf z).length + 1) + 1 by omega]
          push_cast; ring
        refine (mean_map ..).trans_le ((mean_mono _ fun b _ => add_le_add ((congrArg (lazy Box.Ora.law · T true) (q1 b)).trans_le (anyBad_cons Bad b (keysOf z) T)) le_rfl).trans ?_)
        simp only [List.length_cons, q0]
        rw [mean_add, mean_add, mean_const, mean_const, e, ← add_assoc]
        exact add_le_add (add_le_add le_rfl (seed_bad hδ T (le_self_add.trans h.2.2))) le_rfl
  have start : Inv m (World.empty, GameState.init.2, false) fun _ => none := ⟨reach_init, calm_init, by rw [size_empty, zero_add]⟩
  refine (lazy_serve_moves Box.Ora.law middleHost last (fun k z T => if Inv k z T then Ψ z T + Λ z else ⊤) (fun k o z T => ?_)
    (fun k x z T => ?_) (A ()) m _ _ moves).trans_eq ?_
  · split_ifs with h
    · refine le_add_right ?_
      have : ∀ o : Box.Ora, Countable o.Ans := fun o => by cases o <;> infer_instance
      let : ∀ o : Box.Ora, MeasurableSpace o.Ans := fun _ => ⊤
      have : ∀ o : Box.Ora, DiscreteMeasurableSpace o.Ans := fun _ => ⟨fun _ => trivial⟩
      have int (p : Box.X Bool) : lazy Box.Ora.law p T true = ∫⁻ g, fixed (cover T g) p true ∂whole Box.Ora.law :=
        (one_mul _).symm.trans ((avg_bool _ 1).symm.trans ((lazy_eq_integral ..).trans (lintegral_congr fun g => (avg_bool _ 1).trans (one_mul _))))
      have at' (g) := fin (cover T g) o z (h.1 _ fun o v e => by simp [cover, e])
      by_cases d : z.2.2 = true
      · rw [int]
        refine (lintegral_mono fun g => ?_).trans (lintegral_zero.trans_le zero_le)
        by_contra n
        simpa [d] using (at' g fun e => n e.le).1
      · simp only [Ψ, if_neg d, one_mul, int]
        refine lintegral_mono fun g => ?_
        by_cases e : fixed (cover T g) (last o z) true = 0
        · exact e.trans_le zero_le
        · rw [show q (keysOf z) = anyBad Bad (keysOf z) from if_pos (at' g e).2.1, fixed_anyBad Bad _ _ (at' g e).2.2]
          exact (PMF.coe_le_one ..).trans_eq (by simp)
    · exact le_top
  · by_cases h : Inv (k + 1) z T
    · rw [if_pos h]
      exact (avg_mono' _ (F' := fun r => Ψ r.1.2 r.2 + Λ r.1.2) fun r hr => (if_pos (keeps k x z T h r hr)).le).trans (step k x z T h)
    · rw [if_neg h]; exact le_top
  · rw [if_pos start]
    simp [Ψ, Λ, q, left, keysOf_init, anyBad, lazy_pure]

def badKey (Bad : Mat → Pair → Prop) (z : World G × State G × Bool) : Box.X Bool := do
  let l ← z.2.1.reports.mapM fun x => (x.2, ·) <$> call (Box.Ora.a x.2.rho)
  pure (decide (z.2.2 = false ∧ ¬ z.2.1.Split ∧ ∃ x ∈ l, (G.members x.1.committee).Nonempty ∧ ∃ k, z.2.1.Consistent x.2 x.1 k ∧ Bad x.2 k))
theorem fixed_reports (g : Oracles) : ∀ l : List (Party G × KeyInfo),
    fixed g (l.mapM fun x => (x.2, ·) <$> call (Box.Ora.a x.2.rho) : Box.X (List (KeyInfo × Mat))) = .pure (l.map fun x => (x.2, g (.a x.2.rho)))
  | [] => rfl
  | x :: l => by
    rw [List.mapM_cons, fixed_bind]
    show (PMF.pure (x.2, g (.a x.2.rho))).bind _ = _
    rw [PMF.pure_bind, fixed_bind, fixed_reports g l, PMF.pure_bind]; rfl
theorem badKey_spec (hG : G.Ok) {g : Oracles} {z : World G × State G × Bool} (h : Reached (g := g) z) (ne : fixed g (badKey Bad z) true ≠ 0) :
    z.2.2 = false ∧ ∃ b ∈ keysOf z, Bad (g (.a b.1)) b.2 := by
  change fixed g ((z.2.1.reports.mapM fun x => (x.2, ·) <$> call (Box.Ora.a x.2.rho) : Box.X (List (KeyInfo × Mat))) >>= fun l => pure (decide (z.2.2 = false ∧
    ¬ z.2.1.Split ∧ ∃ x ∈ l, (G.members x.1.committee).Nonempty ∧ ∃ k, z.2.1.Consistent x.2 x.1 k ∧ Bad x.2 k))) true ≠ 0 at ne
  rw [fixed_bind, fixed_reports, PMF.pure_bind, fixed_pure, PMF.pure_apply] at ne
  obtain ⟨un, hs, x, hx, hne, k, wh, bad⟩ := of_decide_eq_true (by_contra fun n => ne (if_neg fun e => n e.symm))
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, s, l⟩ := z
  obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h un
  exact ⟨un, (y.2.rho, k), key_of_whole hG W hs hne wh l, bad⟩
end MoulinHelped.Live
