import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesInv
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryWalk
import Refine.GyreHelpedBatch.Proof.RelayDelivers
/-! # Walks of the plan do not depend on coins -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
section Calm
variable {κ : ℕ} {α : Type}
/-- A value off the nodes of all folds. -/
def offCoin : Ext Fq := fun _ => 1
theorem offCoin_node (lo n : ℕ) : ¬ IsNode lo n offCoin := fun ⟨j, _, e⟩ => by
  have := congrFun e 1
  simp [offCoin, Ext.of] at this
/-- At most `n` steps come before the next broadcast, and a coin either stops the plan or leads where any other coin leads. -/
inductive Calm : ℕ → Plan κ PUnit.{1} α → Prop
  | stop {n} : Calm n .stop
  | pass {n a} : Calm n (.pass a)
  | shows {n v k} : (∀ o, Calm 6 (k o)) → Calm n (.show v k)
  | list {n v k} : (∀ o, Calm 6 (k o)) → Calm n (.list v k)
  | deal {n m a b k} : Calm n k → n < m → Calm m (.deal a b k)
  | take {n m k} : Calm n k → n < m → Calm m (.take k)
  | echo {n m k} : Calm n k → n < m → Calm m (.echo k)
  | coin {n m t k} : (∀ r, k r = .stop ∨ k r = k offCoin) → (∀ r, Calm n (k r)) → n < m → Calm m (.coin t k)
/-- An input with its coin replaced. -/
def dull : Input κ → Input κ | .coin _ => .coin offCoin | i => i
def loud' : Input κ → Bool | .shown _ | .listed _ => true | _ => false
theorem Calm.run {n} {K : Plan κ PUnit.{1} α} (h : Calm n K) (V : List (Input κ)) (ns : K.run V ≠ .stop) :
    K.run (V.map dull) = K.run V ∧ V.length ≤ n + 7 * V.countP loud' := by
  induction V generalizing n K with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons i V ih =>
    have st : K.after i ≠ .stop := fun e => ns (show (K.after i).run V = _ by rw [e, Shape.run_stop])
    have fin {m} (c : Calm m (K.after i)) (e : K.after (dull i) = K.after i) (l : m + 1 ≤ n + 7 * (if loud' i then 1 else 0)) :
        K.run ((i :: V).map dull) = K.run (i :: V) ∧ (i :: V).length ≤ n + 7 * (i :: V).countP loud' := by
      obtain ⟨a, b⟩ := ih c ns
      refine ⟨show (K.after (dull i)).run _ = (K.after i).run V by rw [e, a], ?_⟩
      rw [List.countP_cons, List.length_cons]; omega
    cases h with
    | stop => cases i <;> exact absurd rfl st
    | pass => cases i <;> exact absurd rfl st
    | shows h => cases i <;> first | exact absurd rfl st | exact fin (m := 6) (by simp only [Plan.after]; split_ifs; exacts [h _, .stop]) rfl (by simp [loud'])
    | list h => cases i <;> first | exact absurd rfl st | exact fin (m := 6) (by simp only [Plan.after]; split_ifs; exacts [h _, .stop]) rfl (by simp [loud'])
    | deal h l => cases i <;> first | exact absurd rfl st | exact fin h rfl (by simp [loud']; omega)
    | take h l => cases i <;> first | exact absurd rfl st | exact fin h rfl (by simp [loud']; omega)
    | echo h l => cases i <;> first | exact absurd rfl st | exact fin h rfl (by simp [loud']; omega)
    | coin b h l => cases i <;> first | exact absurd rfl st | exact fin (h _) ((b _).resolve_left st).symm (by simp [loud']; omega)
theorem Calm.node {n} {K : Plan κ PUnit.{1} α} (h : Calm n K) (V : List (Input κ)) : ∃ m, Calm m (K.run V) := by
  induction V generalizing n K with
  | nil => exact ⟨n, h⟩
  | cons i V ih =>
    suffices ∃ m, Calm m (K.after i) from let ⟨_, c⟩ := this; ih c
    cases h <;> cases i <;> first
      | exact ⟨0, .stop⟩
      | exact ⟨_, by assumption⟩
      | (rename_i h _ _; exact ⟨_, h _⟩)
      | (rename_i h _; exact ⟨6, by simp only [Plan.after]; split_ifs; exacts [h _, .stop]⟩)
variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] PUnit.{1})
theorem calm_fold (τ' : ℕ → PUnit.{1}) (f K lo : ℕ) (a b : Ext PUnit.{1}) (i len : ℕ) (u v : ℕ → Ext PUnit.{1}) (z : Ext PUnit.{1})
    (k : ℕ → Ext Fq → (ℕ → Ext PUnit.{1}) → (ℕ → Ext PUnit.{1}) → Ext PUnit.{1} → Plan g.κ PUnit.{1} α) (hk : ∀ i r u v z, Calm 2 (k i r u v z))
    (same : ∀ i r r' u u' v v' z z', k i r u v z = k i r' u' v' z') {n} : Calm n (GyreHelped.Engine.fold g pub τ' f K lo a b i len u v z k) := by
  unfold GyreHelped.Engine.fold coinPlan
  refine .shows fun o => .echo (n := 0) (.list fun _ => .coin (n := 2) (fun r => ?_) (fun r => ?_) (by omega)) (by omega)
  · rw [if_neg (offCoin_node _ _)]
    split_ifs
    · exact .inl rfl
    · exact .inr (same _ _ _ _ _ _ _ _ _)
  · split_ifs; exacts [.stop, hk _ _ _ _ _]
theorem calm_folds (τ' : ℕ → PUnit.{1}) (last : ℕ → Ext PUnit.{1} → Ext PUnit.{1} → Ext PUnit.{1} → Plan g.κ PUnit.{1} α)
    (hl : ∀ i F G H, Calm 2 (last i F G H)) (fuel f i len : ℕ) (u v : ℕ → Ext PUnit.{1}) (z : Ext PUnit.{1}) {n} :
    Calm n (Engine.foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z n with
  | zero => exact .stop
  | succ fuel ih =>
    unfold Engine.foldsTo
    split_ifs
    · exact calm_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ => ih _ _ _ _ _ _) fun _ _ _ u u' v v' z z' => by
        rw [Subsingleton.elim u u', Subsingleton.elim v v', Subsingleton.elim z z']
    · exact calm_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ => hl _ _ _ _) fun _ _ _ u u' v v' z z' => by
        rw [Subsingleton.elim u u', Subsingleton.elim v v', Subsingleton.elim z z']
theorem calm_batch (n nC : ℕ) (τ τ' : ℕ → PUnit.{1}) (x : Circ g.κ PUnit.{1} α) : Calm 6 (batch g pub n nC τ τ' x) := by
  have chk (log) (a : α) {m} (hm : 4 ≤ m) : Calm m (check g pub n τ τ' log (.pass a)) := by
    simp only [check_to]
    unfold checkTo coinPlan
    dsimp only
    split_ifs
    · exact .stop
    refine .deal (n := 3) (.echo (n := 2) (.take (n := 1) (.echo (n := 0) (.list fun _ => .coin (n := 0) (fun r => .inr ?_)
      (fun r => calm_folds g pub _ _ (fun _ _ _ _ => ?_) _ _ _ _ _ _ _) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    · have same (l f i m) (u u' v v' : ℕ → Ext PUnit.{1}) (z z') : Engine.foldsTo (α := α) g pub τ' l 8 f i m u v z = Engine.foldsTo g pub τ' l 8 f i m u' v' z' := by
        rw [Subsingleton.elim u u', Subsingleton.elim v v', Subsingleton.elim z z']
      exact same _ _ _ _ _ _ _ _ _ _
    · unfold lastOpen
      refine .echo (n := 1) (.coin (n := 0) (fun r => .inr ?_) (fun r => .list fun ps => ?_) (by omega)) (by omega)
      · rw [Subsingleton.elim (combine _ τ n r) (combine _ τ n offCoin)]
      · split_ifs; exacts [.echo (n := 0) .pass (by omega), .stop]
  have plan (x : Circ g.κ PUnit.{1} α) (log) {m} (hm : 4 ≤ m) : Calm m (x.plan (fun a log => check g pub n τ τ' log (.pass a)) log) := by
    induction x generalizing log m with
    | ret a => exact chk log a hm
    | ask v x ih => exact .shows fun o => ih o _ (by omega)
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal (n := 5) (.take (n := 4) (plan x [] le_rfl) (by omega)) (by omega)
end Calm

variable {c : Scene}
attribute [local irreducible] batch in
theorem calm_skel (c : Scene) (n : ℕ) : Calm 6 (skel c n) := by unfold skel; exact calm_batch c.g _ _ _ _ _ _
attribute [local irreducible] batch in
theorem always_skel (c : Scene) (n : ℕ) : Always false (skel c n) := by unfold skel; exact always_batch c.g _ _ _ _ _ _
theorem broadcast_dull (V : List (Input c.k)) : (V.map dull).filterMap broadcast = V.filterMap broadcast := by
  rw [List.filterMap_map]; exact List.filterMap_congr fun i _ => by cases i <;> rfl
theorem hashed_dull {κ : ℕ} (V : List (Input κ)) : Input.hashed (V.map dull) = Input.hashed V := by
  induction V with
  | nil => rfl
  | cons i V ih => rw [List.map_cons, ← List.singleton_append, ← List.singleton_append (l := V), hashed_append, hashed_append, ih]; cases i <;> rfl
theorem stg_dull {S β : Type} (V : List (Input c.k)) (K : Plan c.k S β) : stg (g := c.g) (V.map dull) K = stg (g := c.g) V K := by
  have : echoes (g := c.g) (V.map dull) = echoes (g := c.g) V := by
    unfold echoes; rw [List.countP_map]; exact List.countP_congr fun i _ => by cases i <;> simp [dull]
  unfold stg; rw [this]
theorem broadcast_count (V : List (Input c.k)) : (V.filterMap broadcast).length = V.countP loud' := by
  rw [List.length_filterMap_eq_countP]; exact List.countP_congr fun i _ => by cases i <;> simp [broadcast, loud']
theorem wire_same {x y : List Fq} {a b : Bytes} (hl : x.length = y.length) (h : wire x ++ a = wire y ++ b) : x = y ∧ a = b := by
  rw [wire_eq, wire_eq, List.append_assoc, List.append_assoc, hl, List.append_cancel_left_eq] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨packed_inj hl (le_inj (hl ▸ packed_lt' x) (packed_lt' y) h1), h2⟩
theorem read_shown (o : List (Fin c.k → Fq)) : readLanes c.k o.length (wire (o.flatMap ofFn)) = some o := by
  rw [readLanes, read_enc (enc := fun x : {x : List (Fin c.k → Fq) // x.length = o.length} => wire (x.1.flatMap ofFn)) (x := ⟨o, rfl⟩) fun y e => ?_]
  · rfl
  exact Subtype.ext (Relay.flat_same _ _ y.2 (wire_same (a := []) (b := []) (by rw [Relay.flat_len, Relay.flat_len, y.2]) (by simpa using e)).1)
theorem read_listed (n : ℕ) (L : Fin c.M → List Fq) : ∃ b L', broadcast (c := c) (.listed (polysOf c.M n L)) = some b ∧
    readLists c.M n b = some L' ∧ polysOf c.M n L' = polysOf c.M n L := by
  let v (a : Fin c.M) : List Fq := (polysOf c.M n L).map (·.eval (helperPt a))
  have h (a) : (v a).length = n := by simp [v, polysOf]
  refine ⟨_, v, rfl, ?_, ?_⟩
  · rw [readLists, read_enc (enc := fun x : {x : Fin c.M → List Fq // ∀ a, (x a).length = n} => le 4 c.M ++ (ofFn fun a => wire (x.1 a)).flatten)
      (x := ⟨v, h⟩) fun y e => ?_]
    · rfl
    rw [List.append_cancel_left_eq] at e
    have sm (u : Fin c.M → List Fq) (hu : ∀ a, (u a).length = n) (z) (hz : z ∈ ofFn u) : z.length = n := by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact hu a
    have := (GyreHelpedBatch.flat_inj wire (·.length = n) (fun _ _ _ _ hx hy e => wire_same (hx.trans hy.symm) e) _ _ [] [] (sm _ y.2) (sm _ h) (by simp)
      (by simpa only [List.append_nil, List.flatMap_def, List.map_ofFn, Function.comp_def] using e)).1
    rw [List.take_of_length_le (by simp)] at this
    exact Subtype.ext (List.ofFn_injective this)
  · refine List.map_congr_left fun i hi => congrArg throughPts (funext fun a => ?_)
    have hi := List.mem_range.1 hi
    rw [List.getD_eq_getElem _ _ (by rw [h]; exact hi)]
    simp only [v, polysOf, List.getElem_map, List.getElem_range, throughPts_eval (helperPt_inj' c)]
/-- Each list of the view is made of the polynomials through some points. -/
def Through (W : List (Input c.k)) : Prop := ∀ U ps, U ++ [.listed ps] <+: W → ∃ L, ps = polysOf c.M ps.length L
theorem Through.init {W : List (Input c.k)} {i} (h : Through (W ++ [i])) : Through W := fun U ps p => h U ps (p.trans (List.prefix_append _ _))
theorem Through.snoc {W : List (Input c.k)} {i} (h : Through W) (hi : ∀ ps, i = .listed ps → ∃ L, ps = polysOf c.M ps.length L) : Through (W ++ [i]) :=
  fun U ps p => by
    rcases List.prefix_concat_iff.1 p with e | p
    · exact hi ps (List.cons.inj (List.append_inj' e rfl).2.symm).1
    · exact h U ps p
theorem through_polys (n : ℕ) (L : Fin c.M → List Fq) : ∀ ps, (Input.listed (polysOf c.M n L) : Input c.k) = .listed ps → ∃ L, ps = polysOf c.M ps.length L :=
  fun ps e => by cases e; exact ⟨L, by simp [polysOf]⟩
/-- A view at which the plan has not stopped, with such lists, is a walk. -/
theorem leads_of {n : ℕ} {W : List (Input c.k)} {cf} (ns : (skel c n).run W ≠ .stop) (th : Through W)
    (hc : ∀ U r, U ++ [.coin r] <+: W → ∀ t, cf U t = r) : Leads (g := c.g) (skel c n) cf (W.filterMap broadcast) W := by
  induction W using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton W i ih =>
    rw [run_snoc (g := c.g)] at ns
    have ns' : (skel c n).run W ≠ .stop := fun e => ns (by rw [e]; cases i <;> rfl)
    have h := ih ns' th.init fun U r p => hc U r (p.trans (List.prefix_append _ _))
    rw [List.filterMap_append]
    obtain ⟨_, m⟩ := (calm_skel c n).node W
    generalize e : (skel c n).run W = N at ns m
    cases N <;> cases i <;> first | exact absurd rfl ns | skip
    · exact h.snoc (bs' := []) (pace_deal e)
    · rename_i v k o
      have l : o.length = v.length := by_contra fun l => ns (if_neg l)
      exact h.snoc (pace_shown e (l ▸ read_shown o))
    · exact h.snoc (bs' := []) (pace_echo e)
    · exact h.snoc (bs' := []) (pace_take e)
    · rename_i v k ps
      have l : ps.length = v.length := by_contra fun l => ns (if_neg l)
      obtain ⟨L, hL⟩ := th W ps List.prefix_rfl
      obtain ⟨b, L', h1, h2, h3⟩ := read_listed (c := c) v.length L
      rw [l] at hL
      rw [hL, List.filterMap_cons_some h1]
      have := h.snoc (pace_listed e h2)
      rwa [h3] at this
    · rename_i t k r
      have := h.snoc (bs' := []) (pace_coin e)
      rwa [hc W r List.prefix_rfl] at this
    · cases m
theorem walks_of {n : ℕ} {W : List (Input c.k)} (ns : (skel c n).run W ≠ .stop) (th : Through W) : Walks c n W :=
  ⟨fun U _ => match W[U.length]? with | some (.coin r) => r | _ => 0, leads_of ns th fun U r ⟨R, e⟩ _ => by subst e; simp⟩
theorem Walks.through {n : ℕ} {W : List (Input c.k)} (h : Walks c n W) : Through W := by
  obtain ⟨cf, h⟩ := h
  have all (m) (s : List (Input c.k) × List Bytes) (th : Through s.1) : Through ((pace (g := c.g) (skel c n) cf)^[m] s).1 := by
    induction m generalizing s with
    | zero => exact th
    | succ m ih =>
      refine ih _ ?_
      unfold pace
      split <;> (try split) <;> first | exact th | exact th.snoc (through_polys _ _) | exact th.snoc nofun
  have := all W.length ([], W.filterMap broadcast ++ []) fun U ps p => by simp at p
  rwa [h] at this
theorem prefix_dull {κ : ℕ} {W U : List (Input κ)} {i} (p : U ++ [i] <+: W.map dull) : ∃ U' i', U' ++ [i'] <+: W ∧ U = U'.map dull ∧ i = dull i' := by
  obtain ⟨l, p, e⟩ := List.prefix_map_iff.1 p
  rcases List.eq_nil_or_concat l with rfl | ⟨U', i', rfl⟩
  · simp at e
  · rw [List.concat_eq_append] at p e
    rw [List.map_append] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    exact ⟨U', i', p, e1, (List.cons.inj e2).1⟩
/-- A walk at which the plan has not stopped, with its coins replaced. -/
theorem Walks.dull {n : ℕ} {W : List (Input c.k)} (h : Walks c n W) (ns : (skel c n).run W ≠ .stop) :
    (skel c n).run (W.map dull) = (skel c n).run W ∧ Leads (g := c.g) (skel c n) (fun _ _ => offCoin) (W.filterMap broadcast) (W.map dull) := by
  have e := ((calm_skel c n).run W ns).1
  refine ⟨e, broadcast_dull W ▸ leads_of (e ▸ ns) (fun U ps p => ?_) fun U r p _ => ?_⟩ <;> obtain ⟨U', i', p', -, e'⟩ := prefix_dull p
  · cases i' <;> cases e'; exact h.through U' _ p'
  · cases i' <;> cases e'; rfl
/-- Two walks along the same broadcasts. -/
theorem Walks.along {n : ℕ} {W W' : List (Input c.k)} (h : Walks c n W) (h' : Walks c n W') (ns : (skel c n).run W ≠ .stop)
    (ns' : (skel c n).run W' ≠ .stop) (e : W.filterMap broadcast = W'.filterMap broadcast) :
    Silent (g := c.g) (skel c n) (fun _ _ => offCoin) (W.map Hashed.dull) (W'.map Hashed.dull) ∨
      Silent (g := c.g) (skel c n) (fun _ _ => offCoin) (W'.map Hashed.dull) (W.map Hashed.dull) :=
  (le_total _ _).imp ((h.dull ns).2.along (e ▸ (h'.dull ns').2)) ((h'.dull ns').2.along (e ▸ (h.dull ns).2))
theorem Walks.coin_same {n : ℕ} {W W' : List (Input c.k)} (h : Walks c n W) (h' : Walks c n W') {t k t' k'} (e : (skel c n).run W = .coin t k)
    (e' : (skel c n).run W' = .coin t' k') (b : W.filterMap broadcast = W'.filterMap broadcast) (s : t = .degree ↔ t' = .degree) :
    W.map Hashed.dull = W'.map Hashed.dull ∧ t = t' := by
  have ns : (skel c n).run W ≠ .stop := e ▸ nofun
  have ns' : (skel c n).run W' ≠ .stop := e' ▸ nofun
  have d := (h.dull ns).1.trans e
  have d' := (h'.dull ns').1.trans e'
  have v := (h.along h' ns ns' b).elim (fun w => Play.coin_same (always_skel c n) w d d' fun ⟨_, a⟩ x => by rw [s.2 x] at a; cases a)
    fun w => (Play.coin_same (always_skel c n) w d' d fun ⟨_, a⟩ x => by rw [s.1 x] at a; cases a).symm
  exact ⟨v, (Plan.coin.inj (d.symm.trans (v ▸ d'))).1⟩

/-! ## The walk of the reduction -/
abbrev bare (c : Scene) (n : TaskNo c.p) := signOn (p := c.p) (S := Fq) 0 n 0 0 0
theorem bare_skel (n : TaskNo c.p) (V) : ((bare c n).run V).map nil forget = (skel c n).run V := by
  have e : (batch c.g 0 (n.val * Circuit.size c.k) (n.val * Circuit.shows c.k) 0 0 (Circuit.groups (S := Fq) 0 n.val 0 0)).map nil forget = skel c n := by
    rw [Check.natural, Circuit.natural, skel]
    congr 1 <;> first | exact Subsingleton.elim _ _ | (congr 1 <;> exact Subsingleton.elim _ _)
  rw [← e, Plan.run_map]; rfl
theorem trail_keeps {α : Type} {K : Plan c.k Fq α} {last f V bs W t} (e : trail (g := c.g) K last f V bs = some (W, t)) (th : Through V)
    (du : V.map dull = V) : Through W ∧ W.map dull = W := by
  induction f generalizing V bs with
  | zero => cases e
  | succ f ih =>
    unfold trail at e
    split at e
    · split_ifs at e
      · cases e; exact ⟨th, du⟩
      · exact ih e (th.snoc nofun) (by rw [List.map_append, du]; rfl)
    all_goals first
      | exact ih e (th.snoc nofun) (by rw [List.map_append, du]; rfl)
      | (obtain ⟨o, h, e⟩ := Option.bind_eq_some_iff.1 e
         first | exact ih e (th.snoc (through_polys _ _)) (by rw [List.map_append, du]; rfl) | exact ih e (th.snoc nofun) (by rw [List.map_append, du]; rfl))
      | cases e
theorem trail_ends {n : TaskNo c.p} {W : List (Input c.k)} {t k} (e : (skel c n).run W = .coin t k) (th : Through W) (du : W.map dull = W)
    {V R f} (p : V ++ R = W) (hf : R.length < f) : (trail (g := c.g) (bare c n) (t = .degree) f V (R.filterMap broadcast)).isSome := by
  induction R generalizing V f with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [List.append_nil] at p; subst p
    obtain ⟨k₀, e₀, -⟩ := Plan.map_eq_coin ((bare_skel n V).trans e)
    unfold trail
    simp [e₀]
  | cons i R ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have nx := ih (V := V ++ [i]) (f := f) (by simpa using p) (by simpa using hf)
    have ns : ((skel c n).run V).after i ≠ .stop := fun s => by
      rw [← p, show V ++ i :: R = V ++ [i] ++ R by simp, Shape.run_append, run_snoc (g := c.g), s, Shape.run_stop] at e; cases e
    have di : dull i = i := by
      have := congrArg (·[V.length]?) du
      rw [← p] at this; simpa using this
    have pre : V ++ [i] <+: W := ⟨R, by simpa using p⟩
    obtain ⟨_, m⟩ := (calm_skel c n).node V
    rw [← bare_skel] at ns m
    unfold trail
    generalize (bare c n).run V = N at ns m
    cases N <;> cases i <;> first | exact absurd rfl ns | skip
    · exact nx
    · rename_i v k o
      have l : o.length = v.length := by_contra fun l => ns (if_neg (by simpa using l))
      show (Option.bind (readLanes c.k v.length (wire (o.flatMap ofFn))) _).isSome
      rw [← l, read_shown]; exact nx
    · exact nx
    · exact nx
    · rename_i v k ps
      have l : ps.length = v.length := by_contra fun l => ns (if_neg (by simpa using l))
      obtain ⟨L, hL⟩ := th V ps pre
      obtain ⟨b, L', h1, h2, h3⟩ := read_listed (c := c) v.length L
      rw [l] at hL
      rw [hL] at nx ⊢
      rw [List.filterMap_cons_some h1]
      show (Option.bind (readLists c.M v.length b) _).isSome
      rw [h2, Option.bind_some, show polysOf c.g.M v.length L' = _ from h3]; exact nx
    · cases di
      dsimp only
      split_ifs
      · rfl
      · exact nx
    · cases m
/-- **The reduction's walk finds each coin.** -/
theorem trail_finds {n : TaskNo c.p} {W : List (Input c.k)} {t k} (h : Walks c n W) (e : (skel c n).run W = .coin t k) :
    trail (g := c.g) (bare c n) (t = .degree) (8 * (W.filterMap broadcast).length + 8) [] (W.filterMap broadcast) = some (W.map dull, t) := by
  have ns : (skel c n).run W ≠ .stop := e ▸ nofun
  have d := (h.dull ns).1.trans e
  have w : Walks c n (W.map dull) := ⟨_, (broadcast_dull W).symm ▸ (h.dull ns).2⟩
  have len := ((calm_skel c n).run W ns).2
  have dd : (W.map dull).map dull = W.map dull := by rw [List.map_map]; exact List.map_congr_left fun i _ => by cases i <;> rfl
  have := trail_ends d w.through dd (V := []) (f := 8 * (W.filterMap broadcast).length + 8) rfl (by rw [List.length_map, broadcast_count]; omega)
  rw [broadcast_dull] at this
  obtain ⟨⟨Y, t'⟩, hy⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨⟨k', n'⟩, b, cl, -⟩ := query_trail hy
  obtain ⟨th, du⟩ := trail_keeps hy (fun U ps p => by simp at p) rfl
  have e' : (skel c n).run Y = .coin t' fun r => (k' r).map nil forget := by rw [← bare_skel, n']; rfl
  obtain ⟨v, rfl⟩ := (walks_of (e' ▸ nofun) th).coin_same h e' e (by simpa using b) (by simpa using cl)
  rw [hy, ← v, du]
end Refine.GyreHelpedBatch.Play.Hashed
