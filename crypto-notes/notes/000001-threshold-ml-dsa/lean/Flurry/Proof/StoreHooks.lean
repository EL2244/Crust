import Flurry.Proof.StoreAnswer
import Flurry.Proof.StoreTame
import Flurry.Proof.BaseRun
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
import Common.Basic
import Common.Prog
import Common.Laws
/-! # Stores: Open, Reveal and Answer keep the relation -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} (g : Oracle G) (A : Mat) {m : Mem G} {J : Mem G → Prop}
def Rel (m : Mem G) (s t : Mid G) : Prop := ∃ W Y, Match g A m s t W Y
def Bad (_ : Mem G) (s : Mid G) : Prop := ¬ s.Good
theorem turn_le {s1 s2 : ℝ} (r : ZMod 512) {F F' : Pair → ℝ≥0∞} (h : ∀ x, F x ≤ F' (rot₂ r x)) :
    mean (gauss₂ s1 s2) F ≤ mean (gauss₂ s1 s2) F' := (mean_mono _ fun x _ => h x).trans (mean_turn s1 s2 r F').le
theorem own_le (x : Own G) {c : ℝ≥0∞} {F : x.Ans → ℝ≥0∞} (h : c ≤ F (g (.inr x))) : c ≤ mean (Common.fixed g (own x)) F :=
  h.trans (mean_pure _ F).ge
theorem fx_fips (y : Bytes) : Common.fixed g (fipsCall y) = .pure (gF g y) := rfl
theorem up_own (x : Own G) (u : Mid G) : Common.fixed g ((up (own x) : MidAct G _).run u) = .pure (some (g (.inr x)), u) := by
  rw [up_run, fx_map]; exact PMF.pure_map _ _
theorem chal_eq (grp D) (ct : Request G) (W pad : Party G → Cover)
    (h : ∀ j ∈ ct.S, pad j = if j ∈ G.C then gP g (stem grp D ct.kid j) (ct.L j) else W j) :
    G.clip (sampleInBall (gF g (take 48 (gF g (point A (G.row #D) ct (spinAt g ct) pad))))) = chal g A grp D ct W := by
  rw [chal, point_congr A _ ct _ h]
theorem hook_open (I : m.Inv) {o b} {k : Key G} (hb : m.offers o = some b) (hi : k.i ∈ k.D \ G.C) :
    Hook g g J (Rel g A) Bad (Rel g A m) ((left A).open m o k) ((right A).open m o k) m fun _ => m.afterOpen o k := by
  refine ALe.test_bind _ (fun f => ?_) fun _ _ _ h => h
  rintro s t ⟨W, Y, h⟩ F F' - hF
  have pts : t.points = s.points := (congrArg (·.points) h.same).symm
  dsimp only [ahead, gaussian, redrawn]
  split_ifs with fin
  · simp only [act_run_bind, up_run, fx_bind, fx_map, fx_sample, mean_bind, mean_map, modify_run, act_run_pure, pure_bind,
      fx_pure, mean_pure, turnsOf, act_run_map, Option.map_some]
    refine mean_mono _ fun sp _ => own_le g _ (turn_le (turnAt g k.D k.kid k.i) fun x => hF _ _ _ ⟨W, Y, ?_⟩)
    rw [show byPlace k.D (g (.inr (.g (.turn k.kid)))) k.i = turnAt g k.D k.kid k.i from rfl, unturn]
    refine match_open I h hb f hi sp _ x 0 ?_ (pts ▸ rfl) rfl rfl rfl rfl rfl (fun kid e => update_of_ne e _ _)
      (fun n e => update_of_ne e.ne _ _) (Nat.le_succ _)
      (.inr ⟨fin, rfl, _, update_self .., Nat.lt_succ_self _, update_self ..⟩)
    rw [← h.same]; rfl
  · simp only [act_run_bind, up_run, fx_bind, fx_map, fx_sample, mean_bind, mean_map, modify_run, act_run_pure, pure_bind,
      fx_pure, mean_pure]
    refine mean_mono _ fun sp _ => mean_mono _ fun x _ => hF _ _ _ ⟨W, Y, ?_⟩
    refine match_open I h hb f hi sp _ x x ?_ (pts ▸ rfl) rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) le_rfl
      (.inl ⟨fin, rfl, ?_⟩)
    · rw [← h.same]; rfl
    · by_contra n; obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 n
      obtain ⟨-, grp, D, h1, h2, -⟩ := h.lead _ p hp; exact not_full f hi h1 h2
theorem hook_reveal (peak : 0 < G.P) (I : m.Inv) {κ τ} {k : Key G} {pk a msg} {ct : Request G} (hk : m.keys κ = some k)
    (kid : ct.kid = k.kid) (ok : RevealOk κ k a ct.S ct.L) :
    Hook g g J (Rel g A) Bad (Rel g A m) ((left A).reveal m τ k a ct) ((right A).reveal m τ k a ct) m
      fun _ => m.afterReveal κ τ k pk a msg ct := by
  refine ALe.test_bind _ (fun new => ?_) fun _ _ _ h => h
  rintro s t ⟨W, Y, h⟩ F F' hB hF
  obtain ⟨cert, -, -, hi, key, -, cm, room⟩ := ok
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1
    (h.planted _ _ _ (has_key I hk) (I.whole κ k 0 hk cert ((reserve_pos peak _).trans_le (room 0))))
  have hC := (I.keys κ k hk).2.1
  dsimp only [ahead, gaussian, redrawn]
  simp only [act_run_bind, up_run, fx_bind, fx_map, fx_sample, mean_bind, mean_map, modify_run, act_run_pure, pure_bind,
    fx_pure, mean_pure, spinsOf, act_run_map, Option.map_some, get_run]
  refine mean_mono _ fun sd _ => own_le g _ ?_
  rw [show byPlace ct.S (g (.inr (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L)))) = spinAt g ct from rfl]
  by_cases fin : Final ct.S k.i (m.Bound ct)
  · have pads := each_known (g := g) t (v := fun j => if j ∈ ct.S ∩ G.C then gP g (k.token j) (ct.L j) else t.pads ct j)
      (f := fun j => if j ∈ ct.S ∩ G.C then up (own (.pad (k.token j) (ct.L j))) else pure (t.pads ct j)) fun j => by
        split_ifs; exacts [up_own g _ _, rfl]
    by_cases quiet : ∀ j, (j, ct) ∉ m.answered
    swap
    · exact (mean_zero fun x _ => hB _ _ (.inl fun good => quiet (unanswered I h hk kid hi cm sd _ x good))).trans_le zero_le
    simp only [if_pos fin, hp, act_run_bind, test_run, if_pos quiet, need_run, pure_bind, fx_bind, pads, PMF.pure_bind, up_run, fx_map, fx_sample,
      mean_bind, mean_map, Bool.false_eq_true, if_false, fx_fips, mean_pure, set_run, act_run_pure, fx_pure]
    refine turn_le (spinAt g ct k.i) fun x => ?_
    rw [unturn]
    by_cases good : ({ s.write True (k.token k.i) sd (a.cm, a.sw - tokenPad A k x) with x := update s.x τ x } : Mid G).Good
    swap
    · exact (hB _ _ (.inl good)).trans_le zero_le
    refine hF _ _ _ ⟨_, _, match_reveal I h hk kid hi cm key new sd _ x good ?_ rfl rfl rfl rfl rfl
      (fun c e => ⟨rfl, rfl, update_of_ne e _ _, update_of_ne e _ _⟩) (fun n => (n fin).elim) fun _ => ⟨p, hp, ?_⟩⟩
    · rw [← h.same]; rfl
    · rw [← chal_eq g A k.grp k.D ct (update (W ct) k.i (a.sw - tokenPad A k x)) _ fun j hj => ?_]
      · exact ⟨update_self ct _ t.z, update_self ct _ t.chal⟩
      by_cases e : j = k.i
      · subst e; rw [update_self, update_self, if_neg hC, tokenPad]
      · rw [update_of_ne e, update_of_ne e, kid]
        by_cases c : j ∈ G.C
        · rw [if_pos c, if_pos (mem_inter.2 ⟨hj, c⟩)]; rfl
        · rw [if_neg c, if_neg fun x => c (mem_inter.1 x).2]
          exact (h.part ct fun d => new (d _ (mem_sdiff.2 ⟨hi, hC⟩))).1 j (fin j (mem_sdiff.2 ⟨hj, c⟩) e)
  · simp only [if_neg fin, act_run_bind, pure_bind, fx_bind, up_run, fx_map, fx_sample, mean_bind, mean_map, mean_pure,
      set_run, act_run_pure, fx_pure]
    refine turn_le (spinAt g ct k.i) fun x => ?_
    rw [unturn]
    by_cases good : ({ s.write True (k.token k.i) sd (a.cm, a.sw - tokenPad A k x) with x := update s.x τ x } : Mid G).Good
    swap
    · exact (hB _ _ (.inl good)).trans_le zero_le
    refine hF _ _ _ ⟨_, _, match_reveal I h hk kid hi cm key new sd _ x good ?_ rfl rfl rfl rfl rfl
      (fun c e => ⟨update_of_ne e _ _, update_of_ne e _ _, rfl, rfl⟩)
      (fun _ => ⟨update_self ct _ t.pads, update_self ct _ t.sum, rfl⟩)
      fun n => (fin n).elim⟩
    rw [← h.same]; rfl
theorem hook_answer (few : #G.C < G.T ∧ G.T ≤ G.N ∧ G.N < q) (I : m.Inv) {τ} {k : Key G} {a} {ct : Request G}
    (ha : m.tokens τ = some a) (hc : a.bound = some ct) (hk : m.keys a.key = some k) (c β) (m0 e₀) :
    Hook g g J (Rel g A) Bad (fun s t => ∃ W Y, Match g A m s t W Y ∧
        (∀ l ∈ ct.S, ∃ sd, (.inl (.commit (k.token l) sd), ct.L l) ∈ s.log) ∧
        (s.Good → Done m ct → c = chal g A k.grp k.D ct (W ct)))
      ((left A).answer m τ k a ct (spinAt g ct) c β) ((right A).answer m τ k a ct (spinAt g ct) c β) m0
      fun _ => m.afterAnswer τ a.key k ct e₀ := by
  rintro s t ⟨W, Y, h, seen, hch⟩ F F' hB hF
  obtain ⟨-, k₀, h1, h2⟩ := I.tokens τ a ha
  cases hk.symm.trans h1
  obtain ⟨kid, ht, -, hi, -, bound, new, -⟩ := h2 ct hc
  have hC : k.i ∈ ct.S \ G.C := mem_sdiff.2 ⟨hi, (I.keys _ k hk).2.1⟩
  have has : Has m ct.kid k.grp k.D := kid ▸ has_key I hk
  obtain ⟨v, hv⟩ : ∃ v, ∀ u : Mid G, Common.fixed g ((masksBy byPair m k (ct.S ∩ G.C) β).run u) = .pure (some v, u) := by
    refine ⟨fun j => if j ∈ ct.S ∩ G.C then g (.inr (.g (.pair (m.named k.i j) (.mask k.kid β (min k.i j) (max k.i j)))))
      else 0, fun u => each_known u fun j => ?_⟩
    split_ifs with e
    · rw [byPair, if_pos (mem_inter.1 e).2]; exact up_own g _ _
    · rfl
  have tn (u : Mid G) : Common.fixed g ((turnsOf k : MidAct G _).run u) = .pure (some (turnAt g k.D k.kid), u) := by
    rw [turnsOf, act_run_map, up_run, fx_map, fx_map]; exact (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  by_cases good : s.Good
  swap
  · exact (mean_zero fun r hr => hB r.1 r.2 (.inl fun x =>
      good ((((mono_settle _ _ _ _ _ _ _ _).out s).fixed g s (.refl s) r hr).good x))).trans_le zero_le
  have owed (d : Done m ct) (p) (hp : t.plant ct.kid = some p) := h.owed ct _ _ p has hp d ⟨k.i, hC, new⟩
  have pay (p) (hp : t.plant ct.kid = some p) := pay_eq I h ha hc hk (kid ▸ hp) c (signed (ct.S ∩ G.C) k.i v)
  have split (p : ℕ × Vec 6 Fq) := sum_insert_filter (ct.S \ G.C) (fun j => (j, ct) ∈ m.answered)
    (fun j => j = k.i ∨ (j, ct) ∈ m.answered) k.i hC new (fun _ _ => .rfl)
    (fun j => extra c ct (Y ct j) (t.secret p.1) j) _ fun _ _ => rfl
  have pass : ∀ c' ∈ t.chal ct, c' = c := fun c' e =>
    let ⟨_, d, e'⟩ := h.fixed ct c' e; (e' _ _ has).trans (hch good d).symm
  dsimp only [left, right, guard, ahead, gaussian, redrawn, masked, settle]
  simp only [act_run_bind, fx_bind, hv, tn, PMF.pure_bind, get_run, pure_bind, test_run, if_pos pass]
  by_cases fin : Final ct.S k.i fun j => (j, ct) ∈ m.answered
  · have d : Done m ct := fun j hj => if e : j = k.i then e ▸ bound else I.answered.2 j ct (fin j hj e)
    obtain ⟨p, hp, hz⟩ := h.full ct _ _ has ⟨_, bound⟩ d
    have := match_answer I h ha hc hk seen (s.debt ct) (t.debt ct) e₀ fun _ _ _ ⟨j, hj, e, n⟩ => (n (fin j hj e)).elim
    rw [update_eq_self, update_eq_self] at this
    simp only [if_pos fin, act_run_pure, fx_pure, mean_pure]
    refine le_of_le_of_eq (hF _ _ t ⟨W, Y, this⟩) (congrArg (fun z => F' (some z, t)) ?_)
    have all := split p
    rw [filter_true_of_mem fun j hj => (Classical.em (j = k.i)).imp id (fin j hj), extra_sum few c ct ht] at all
    rw [pay p hp, owed d p hp, hz, ← hch good d, all, Pi.zero_apply]; abel
  · simp only [if_neg fin, act_run_bind, fx_bind, up_run, fx_map, fx_sample, mean_bind, mean_map, set_run, pure_bind,
      act_run_pure, fx_pure, mean_pure]
    refine mean_mono _ fun z _ => hF _ _ _ ⟨W, Y, match_answer I h ha hc hk seen _ _ e₀ fun d p hp _ => ?_⟩
    rw [pay p hp, owed d p hp, ← hch good d, split p, Pi.zero_apply]; abel
end Flurry.Store
