import Aggregate.Built.Proof.Inner
import Refine.Aggregate.Proof.Frames
import Refine.Aggregate.Proof.GameSplit
import Refine.Aggregate.Statement
open Aggregate.Built.Proof Aggregate.Iop.KeyLists aggregate_verify

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open Aggregate.Iop
open _root_.Aggregate Aggregate.Form

theorem arr_congr {u v : Val} (h : ∀ w : Fin 110, w.val < 8 → u w = v w) : arr 8#usize u = arr 8#usize v := by
  unfold arr
  congr 2
  funext j
  have hj : j.val < 8 := j.isLt
  rw [dif_pos (by omega), dif_pos (by omega), h _ hj]

theorem run_framed [X : aggregate_verify.Ext] {G : In → Val} (h : Frames X.sha512 G) (s : systems.Systems)
    (com : CompileOuter.Words Nw) (q : Query) :
    run s (framed X.sha512 (none, .keys com)) q = run s (G (none, .keys com)) q := by
  unfold run
  rw [arr_congr (u := framed X.sha512 (none, .keys com)) (v := G (none, .keys com)) fun w hw =>
    (h (none, .keys com) w hw).symm]

theorem pairs_results (y : Play) : (results (read y.query)).flatMap Shown.pairs = y.sub.pairs := by
  unfold results Built.Sub.pairs
  rw [List.flatMap_map]
  show _ = match (read y.query).call with | .each lists => _ | .one M => _
  cases (read y.query).call with
  | each lists => simp [List.flatMap_id']
  | one M => simp only [List.flatMap_singleton]; rfl

theorem pairs_results_sub (o : Built.Sub) : (results ⟨o.shown, o.call, o.bytes⟩).flatMap Shown.pairs = o.pairs := by
  unfold results Built.Sub.pairs
  rw [List.flatMap_map]
  show _ = match o.call with | .each lists => _ | .one M => _
  cases o.call with
  | each lists => simp [List.flatMap_id']
  | one M => simp only [List.flatMap_singleton]; rfl

theorem verdict_eq (loads : Loads) (refined : Refined) {files F} (ht : Tables files F) {h : Sha} {G : In → Val}
    (hG : Frames h G) (T) (y : Play) : ∃ ready, verdict files (F := F) h T y = .ok (if Allowed ready y.query ∧
      Accepts F G (y.sub.claim F T) then some (results (read y.query)) else none) := by
  obtain ⟨file, hs⟩ := ht
  let X : aggregate_verify.Ext := ⟨h, files⟩
  obtain ⟨s, e, ready, fit, -⟩ := WP.spec_imp_exists ((loads F file (hs h)).1 y.wanted)
  refine ⟨ready, ?_⟩
  unfold verdict
  rw [e]
  refine (bind_ok _ _).trans ((run_framed (X := X) hG s _ _).trans ?_)
  exact refined F ready G s fit hG _ _

theorem unif_congr {α : Type} (i j : Fintype α) (k l : Nonempty α) : @unif α i k = @unif α j l := by
  rw [Subsingleton.elim i j]

theorem chance_mean {α : Type} (l : PMF α) {p q : α → _root_.Aggregate.Closed Prop} (h : ∀ a, chance (p a) ≤ chance (q a)) :
    chance (sample l >>= p) ≤ chance (sample l >>= q) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Env.law_sample_seq, Env.law_sample_seq, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right
    ((ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h a)) _

section
variable {F : Mod.Scheme.Fixed Nw} {b : Fips204.Bound} {S : Built.Salting} {U : ℕ}

def misweighs (_ : Fin U → Common.Bytes) (o : Built.Sub) (ok : Prop) (_ : View (Built.form F b S) U) : Prop :=
  ok ∧ ¬ Mod.Scheme.Refuses o.list ∧ ∃ r ∈ results ⟨o.shown, o.call, o.bytes⟩, ¬ ((∀ p ∈ r.pairs, p.1 < o.list.length) ∧
    r.total = (o.list.map Prod.snd).sum ∧ r.weight = ∑ j ∈ (r.pairs.map Prod.fst).toFinset, (o.list.getD j ([], 0)).2)

theorem sum_range_getD (l : Lst) : ∑ j ∈ Finset.range l.length, (l.getD j ([], 0)).2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]; simp [add_comm]

theorem misweighs_le (N : (Built.form F b S).Machine U) :
    chance (ending (F := Built.form F b S) misweighs N) ≤ unextracted N := by
  refine ending_only _ N fun pk T s o ok w v ⟨h1, h2, r, hr, hbad⟩ => ⟨h1, fun hw => hbad ?_⟩
  have hfit : S.fits s (Built.keys o.list) o.salt := by_contra fun a =>
    Built.empty_fails _ _ w (by have := hw; simp only [Built.form, if_neg a] at this; exact this)
  have hw : Outer.Relation F (o.claim F T) w := by have := hw; simp only [Built.form, if_pos hfit] at this; exact this
  have sub : ∀ p ∈ r.pairs, p ∈ o.pairs := fun p hp =>
    pairs_results_sub o ▸ List.mem_flatMap.2 ⟨r, hr, hp⟩
  have lt : ∀ p ∈ r.pairs, p.1 < o.list.length := fun p hp => by
    obtain ⟨a1, -, a2, -, a3⟩ := Built.leaf_spec F T o h2 hw (j := p.1) (m := p.2) (sub p hp)
    exact Built.named_lt a3 (a1 ▸ a2)
  have hs : o.shown = (o.claim F T).com := hw.1
  have wt : ∀ j < o.list.length, weightOf o.shown j = (o.list.getD j ([], 0)).2 := fun j hj =>
    (congrArg (weightOf · j) hs).trans (Built.weight_build F h2 _ _ hj)
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨lt, ?_, (Finset.sum_congr rfl fun j hj => ?_ : ∑ j ∈ Entries.listed l, weightOf o.shown j = _)⟩
  · change totalOf o.shown = _
    rw [totalOf, hs, Built.indices_claim F T o h2, ← hs, ← sum_range_getD]
    exact Finset.sum_congr rfl fun j hj => wt j (Finset.mem_range.1 hj)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact wt _ (lt p hp)

def Gives (bad : (Fin U → Common.Bytes) → View (Built.form F b S) U → Lst → List Shown → Prop)
    (Φ : (Fin U → Common.Bytes) → Built.Sub → Prop → View (Built.form F b S) U → Prop) : Prop :=
  ∀ pk v (y : Play) (ok : Prop), ok → ¬ Mod.Scheme.Refuses y.list → bad pk v y.list (results (read y.query)) → Φ pk y.sub ok v

theorem gives_forged : Gives (F := F) (b := b) (S := S) (U := U) forged (forging (F := Built.form F b S)) :=
  fun _ _ y _ hok _ ⟨u, _, hp, h⟩ => ⟨u, _, hok, List.mem_map_of_mem (pairs_results y ▸ hp), h⟩

theorem gives_misweighs : Gives (F := F) (b := b) (S := S) (U := U) misweighed misweighs :=
  fun _ _ _ _ hok hl ⟨r, hr, h⟩ => ⟨hok, hl, r, hr, h⟩

theorem game_below (loads : Loads) (refined : Refined) {files} (ht : Tables files F) [i : Fintype In] (r : Sha)
    (A : Attacker F b S U In Val) {bad Φ} (h : Gives bad Φ) :
    game files (patch · r) A bad ≤ chance (ending (F := Built.form F b S) Φ (plain A).machine) := by
  suffices ∀ (j : Fintype Val) (k : Nonempty Val), @game files F b S U In Val i j k (patch · r) A bad ≤
    chance (ending (F := Built.form F b S) Φ (plain A).machine) from this _ _
  intro j k
  obtain rfl : j = (Built.form F b S).proof.finite := Subsingleton.elim _ _
  unfold game plain ending
  refine le_trans (le_of_eq ?_) (@played_below _ _ _ _ (Built.form F b S) U i Play (fun y : Play => (y.sub, ())) A
    (fun G pk T s₀ y v => ∀ x, verdict files (F := F) (patch G r) T y = .ok x → ∃ shown ∈ x,
      (Built.form F b S).admitted T v.lists y.sub ∧ S.fits s₀ (Built.keys y.list) y.salt ∧ bad pk v y.list shown) Φ ?_)
  · refine congrArg chance (congrArg₂ (· >>= ·) rfl (funext fun G => ?_))
    refine congrArg _ (funext fun keys => ?_)
    exact congrArg₂ (· >>= ·) (congrArg sample (unif_congr _ _ _ _)) rfl
  intro G pk T s₀ y v hw
  obtain ⟨ready, e⟩ := verdict_eq loads refined ht (apart.2.2 G r) T y
  obtain ⟨shown, hs, h1, h2, h3⟩ := hw _ e
  split_ifs at hs with c
  · obtain rfl : results (read y.query) = shown := Option.some.inj hs
    refine ⟨h1, ?_, fun ok hok => h pk v y _ ⟨hok, h1⟩ h1.2.1 h3⟩
    have : (Built.form F b S).stmt T s₀ y.sub = y.sub.claim F T := if_pos h2
    rw [this]
    exact c.2
  · cases hs
end

theorem carried_of (loads : Loads) (refined : Refined) : Carried := by
  intro files F ht b S U i r A
  exact ⟨(game_below loads refined ht r A gives_forged).trans_eq (ending_forging _),
    (game_below loads refined ht r A gives_misweighs).trans (misweighs_le _)⟩

end Refine.Aggregate
