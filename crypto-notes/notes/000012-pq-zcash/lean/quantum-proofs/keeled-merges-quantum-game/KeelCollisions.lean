import Mathlib
/-! Deterministic core of the keel and log arguments.
Collisions are always between two explicit inputs that the view or the verifier hashes. -/
open Finset
namespace KeeledCovers
section Read
variable {A V : Type} [LinearOrder A] [Fintype A] [DecidableEq V]
/-- least a with D(v,a) = y -/
def hit (D : List Bool → A → Option V) (v : List Bool) (y : V) : Option A := (univ.filter fun a => D v a = some y).min
/-- target at an address (address = path below one cap entry Y, deepest bit first) -/
def tgt (D : List Bool → A → Option V) (parse : A → Bool → V) (Y : V) : List Bool → Option V
  | [] => some Y
  | b :: v => (tgt D parse Y v).bind fun y => (hit D v y).map fun a => parse a b
def rd (D : List Bool → A → Option V) (parse : A → Bool → V) (Y : V) (v : List Bool) : Option A := (tgt D parse Y v).bind (hit D v)
lemma hit_eq {D : List Bool → A → Option V} {v y a} (h : D v a = some y) (u : ∀ a', D v a' = some y → a' = a) : hit D v y = some a := by
  have : (univ.filter fun a => D v a = some y) = {a} := by ext a'; simp; exact ⟨u a', fun e => e ▸ h⟩
  rw [hit, this]; rfl
/-- A public path whose nodes are recorded and unique at their address lies in the read rd D parse Y. -/
theorem path_read (D : List Bool → A → Option V) (parse : A → Bool → V) (Y : V) (a : List Bool → A) (y : List Bool → V) (p : List Bool)
    (y0 : y [] = Y) (ys : ∀ b v, b :: v <:+ p → y (b :: v) = parse (a v) b) (rec : ∀ v, v <:+ p → D v (a v) = some (y v))
    (uq : ∀ v, v <:+ p → ∀ a', D v a' = some (y v) → a' = a v) : rd D parse Y p = some (a p) := by
  have : ∀ v, v <:+ p → tgt D parse Y v = some (y v) := by
    intro v; induction v with
    | nil => intro _; simp [tgt, y0]
    | cons b v ih =>
      intro h; have h' : v <:+ p := (List.suffix_cons b v).trans h
      simp [tgt, ih h', hit_eq (rec v h') (uq v h'), ys b v h]
  simp [rd, this p List.suffix_rfl, hit_eq (rec p List.suffix_rfl) (uq p List.suffix_rfl)]
/-- Locality: the target at v reads only cells at proper ancestors. -/
theorem tgt_local (D D' : List Bool → A → Option V) (parse : A → Bool → V) (Y : V) (v : List Bool)
    (h : ∀ w, w <:+ v → w ≠ v → D w = D' w) : tgt D parse Y v = tgt D' parse Y v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    have e : hit D v = hit D' v := by funext y; unfold hit; congr 1; ext a; simp [h v (List.suffix_cons b v) (List.cons_ne_self b v).symm]
    rw [tgt, tgt, e, ih fun w s n => h w (s.trans (List.suffix_cons b v)) fun c => by
      have := s.length_le; rw [c] at this; simp at this]
/-- Keel step: D = log at the fork, D' = final log; if no cell asked later hits the ONE target of its address,
the read is unchanged. -/
theorem rd_stable (D D' : List Bool → A → Option V) (parse : A → Bool → V) (Y : V)
    (sub : ∀ v a y, D v a = some y → D' v a = some y)
    (late : ∀ v a y, tgt D parse Y v = some y → D v a = none → D' v a ≠ some y) (v : List Bool) :
    rd D' parse Y v = rd D parse Y v := by
  have e : ∀ v y, tgt D parse Y v = some y → hit D' v y = hit D v y := fun v y t => by
    unfold hit; congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, sub v a y⟩
    rcases c : D v a with _ | z
    · exact absurd h (late v a y t c)
    · rw [← h, sub v a z c]
  have : ∀ v, tgt D' parse Y v = tgt D parse Y v := by
    intro v; induction v with
    | nil => rfl
    | cons b v ih => rw [tgt, tgt, ih]; rcases c : tgt D parse Y v with _ | y; rfl; simp [e v y c]
  rw [rd, rd, this]; rcases c : tgt D parse Y v with _ | y; rfl; simp [e v y c]
end Read

/-- Evidence graph (any depth, fan-in, reuse; cycles harmless). -/
structure Sys (N I Rec Agg Body B Hs : Type) where
  h : Rec × Agg → Hs
  hd : Rec → I → Option Hs
  Check : Rec → Body → Prop
  Link : Rec → Agg → Body → Prop
  ent : B → I → (Rec × Agg) × Body
  Lst : Rec → Body → List B      -- list decoded from the tree under the cap
  rc : N → Rec                   -- true record, derived by the verifier
  kid : N → I → Option (N × Agg) -- live edges; none = unused or dropped
  top : N → Agg → Body → Prop    -- posted or seal-extracted
  use : N → Option Body          -- the one body that the extractor reads for a node
namespace Sys
variable {N I Rec Agg Body B Hs : Type} (S : Sys N I Rec Agg Body B Hs)
def Rvis (r : Rec) (w : B) : Prop := ∀ i η, S.hd r i = some η →
  S.h (S.ent w i).1 = η ∧ S.Check (S.ent w i).1.1 (S.ent w i).2 ∧ S.Link (S.ent w i).1.1 (S.ent w i).1.2 (S.ent w i).2
open Classical in
noncomputable def first (r : Rec) (b : Body) : Option B := (S.Lst r b).find? fun w => decide (S.Rvis r w)
inductive Live : N → Agg → Prop
  | top {u a b} : S.top u a b → Live u a
  | kid {u a i c a'} : Live u a → S.kid u i = some (c, a') → Live c a'
/-- The view holds the bodies of the tops, and at most one body for each slot of a live node. -/
inductive View : N → Agg → Body → Prop
  | top {u a b} : S.top u a b → View u a b
  | kid {u a b i c a' w} : S.Live u a → S.use u = some b → S.kid u i = some (c, a') → S.first (S.rc u) b = some w →
      View c a' (S.ent w i).2
/-- If the view has a body that passes Check for the true record, the extractor reads such a body. -/
def Uses : Prop := ∀ u a b, S.View u a b → S.Check (S.rc u) b → ∃ b', S.use u = some b' ∧ S.Check (S.rc u) b'
/-- The verifier accepts: every live edge matches its hash, and every top is valid (Check and Link). -/
def Acc : Prop := (∀ u i c a, S.kid u i = some (c, a) → S.hd (S.rc u) i = some (S.h (S.rc c, a))) ∧
  ∀ u a b, S.top u a b → S.Check (S.rc u) b ∧ S.Link (S.rc u) a b
def Col : Prop := ∃ u a b i c a' w, S.Live u a ∧ S.use u = some b ∧ S.kid u i = some (c, a') ∧ S.first (S.rc u) b = some w ∧
  (S.ent w i).1 ≠ (S.rc c, a') ∧ S.h (S.ent w i).1 = S.h (S.rc c, a')
/-- Pi: a predicate of (rec, body) only, no ancestor. -/
def Pi (r : Rec) (b : Body) : Prop := S.Check r b ∧ ∀ w ∈ S.Lst r b, ¬ S.Rvis r w
/-- A live cover whose body meets Pi. -/
def Stuck : Prop := ∃ u a b i e, S.Live u a ∧ S.use u = some b ∧ S.kid u i = some e ∧ S.Pi (S.rc u) b
lemma first_some {r b w} (h : S.first r b = some w) : w ∈ S.Lst r b ∧ S.Rvis r w :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
lemma first_none {r b} (h : S.first r b = none) : ∀ w ∈ S.Lst r b, ¬ S.Rvis r w := by
  simpa [first] using h
theorem view_ok (acc : S.Acc) (nc : ¬ S.Col) {u a b} (v : S.View u a b) : S.Check (S.rc u) b ∧ S.Link (S.rc u) a b := by
  cases v with
  | top t => exact acc.2 _ _ _ t
  | kid v s k f =>
    obtain ⟨e, c, l⟩ := (S.first_some f).2 _ _ (acc.1 _ _ _ _ k)
    have : _ = _ := by_contra fun n => nc ⟨_, _, _, _, _, _, _, v, s, k, f, n, e⟩
    rw [this] at c l; exact ⟨c, l⟩
/-- **Descent.** Acceptance gives a collision, a live cover meeting Pi, or a valid viewed body for every live edge. -/
theorem descent (acc : S.Acc) (us : S.Uses) : S.Col ∨ S.Stuck ∨
    ∀ c a, S.Live c a → ∃ b, S.View c a b ∧ S.Check (S.rc c) b ∧ S.Link (S.rc c) a b := by
  by_cases nc : S.Col; · exact .inl nc
  refine .inr (or_iff_not_imp_left.2 fun np c a l => ?_)
  induction l with
  | top t => exact ⟨_, .top t, acc.2 _ _ _ t⟩
  | @kid u _ _ _ _ l k ih =>
    obtain ⟨_, v, c, -⟩ := ih
    obtain ⟨b, s, c⟩ := us _ _ _ v c
    rcases f : S.first (S.rc u) b with _ | w
    · exact absurd ⟨_, _, _, _, _, l, s, k, c, S.first_none f⟩ np
    · exact ⟨_, .kid l s k f, S.view_ok acc nc (.kid l s k f)⟩
end Sys
/-- Log of live edges: if the verifier accepts and Uses holds, then unless two handles collide or a live cover meets Pi, the log over any finite family of live edges is the multiset of items of the entries of valid viewed bodies for TRUE records. On each of these edges Link compares multisets; on an edge to a cover both are empty. -/
theorem log_live_edges {N I Rec Body B Hs Tok X E : Type} (S : Sys N I Rec (Multiset Tok) Body B Hs) (held : Rec → Body → Multiset X) (items : X → Multiset Tok)
    (acc : S.Acc) (us : S.Uses) (es : Finset E) (e : E → N × Multiset Tok) (le : ∀ j, S.Live (e j).1 (e j).2)
    (hl : ∀ j b, S.Link (S.rc (e j).1) (e j).2 b → (e j).2 = (held (S.rc (e j).1) b).bind items) : S.Col ∨ S.Stuck ∨
    ∃ b : E → Body, (∀ j, S.View (e j).1 (e j).2 (b j) ∧ S.Check (S.rc (e j).1) (b j)) ∧
      ∑ j ∈ es, (e j).2 = ∑ j ∈ es, (held (S.rc (e j).1) (b j)).bind items := by
  refine (S.descent acc us).imp_right (.imp_right fun h => ?_)
  choose b v c l using fun j => h _ _ (le j)
  exact ⟨b, fun j => ⟨v j, c j⟩, sum_congr rfl fun j _ => hl j _ (l j)⟩
/-- A cover (true) over a base proof (false) with the token 7, under any hash. Link is true at the cover and compares multisets at the base proof. -/
def paid {Hs : Type} (h : Bool × Multiset ℕ → Hs) : Sys Bool Unit Bool (Multiset ℕ) (Multiset ℕ) (Multiset ℕ) Hs where
  h := h
  hd r _ := if r then some (h (false, {7})) else none
  Check _ _ := True
  Link r a b := r = false → a = b
  ent w _ := ((false, w), w)
  Lst _ b := [b]
  rc := id
  kid u _ := if u then some (false, {7}) else none
  top u a b := u = true ∧ a = 0 ∧ b = {7}
  use _ := some {7}
/-- It meets the hypotheses of `log_live_edges` on both of its edges, with neither exception. -/
theorem paid_logs {Hs : Type} (h : Bool × Multiset ℕ → Hs) : (paid h).Acc ∧ (paid h).Uses ∧ ¬ (paid h).Col ∧ ¬ (paid h).Stuck ∧
    (∀ a b, (paid h).Link true a b) ∧ ∀ j : Bool, (paid h).Live j (if j then 0 else {7}) ∧ ∀ b,
      (paid h).Link j (if j then 0 else {7}) b → (if j then 0 else {7}) = (if j then 0 else b).bind fun t => ({t} : Multiset ℕ) := by
  have t : (paid h).Live true 0 := .top (b := {7}) ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun u _ _ _ k => ?_, fun _ _ _ t => ⟨trivial, fun e => by cases t.1.symm.trans e⟩⟩, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩,
    fun ⟨u, _, _, _, _, _, _, _, s, k, f, a, _⟩ => ?_,
    fun ⟨u, _, _, _, _, _, s, _, p⟩ => p.2 _ (List.mem_singleton_self _) fun _ η e => ⟨?_, trivial, fun _ => rfl⟩,
    fun _ _ => nofun, fun j => ?_⟩
  · cases u <;> cases k; rfl
  · cases s; cases List.mem_singleton.1 (Sys.first_some _ f).1; cases u <;> cases k; exact a rfl
  · cases s; cases u <;> cases e; rfl
  · cases j
    · exact ⟨.kid (i := ()) t rfl, fun b l => by cases (show ({7} : Multiset ℕ) = b from l rfl); rfl⟩
    · exact ⟨t, fun _ _ => rfl⟩

/-- A chain of covers of any depth n, under any hash: cover u + 1 has the child u, the top is n, and the body of u is u. -/
def chain {Hs : Type} (h : ℕ × Unit → Hs) (n : ℕ) : Sys ℕ Unit ℕ Unit ℕ ℕ Hs where
  h := h
  hd r _ := r.casesOn none fun c => some (h (c, ()))
  Check r b := b = r
  Link _ _ _ := True
  ent w _ := ((w, ()), w)
  Lst _ b := [b - 1]
  rc := id
  kid u _ := u.casesOn none fun c => some (c, ())
  top u _ b := u = n ∧ b = n
  use := some
/-- On the chain the verifier accepts, neither exception of the descent holds, and every depth is live. -/
theorem chain_descends {Hs : Type} (h : ℕ × Unit → Hs) (n : ℕ) : (chain h n).Acc ∧ (chain h n).Uses ∧ ¬ (chain h n).Col ∧
    ¬ (chain h n).Stuck ∧ ∀ c ≤ n, (chain h n).Live c () := by
  refine ⟨⟨fun u _ c _ k => ?_, fun _ _ _ t => ⟨t.2.trans t.1.symm, trivial⟩⟩, fun _ _ _ _ _ => ⟨_, rfl, rfl⟩,
    fun ⟨u, _, _, _, _, _, _, _, s, k, f, a, _⟩ => ?_,
    fun ⟨u, _, _, _, _, _, s, _, p⟩ => p.2 _ (List.mem_singleton_self _) fun _ η e => ⟨?_, rfl, trivial⟩, fun c hc => ?_⟩
  · cases u <;> cases k; rfl
  · cases s; cases List.mem_singleton.1 (Sys.first_some _ f).1; cases u <;> cases k; exact a rfl
  · cases s; cases u <;> cases e; rfl
  · induction hc using Nat.decreasingInduction with
    | self => exact .top (b := n) ⟨rfl, rfl⟩
    | of_succ k _ ih => exact .kid (i := ()) ih rfl
/-- Under a constant hash, a cover whose child has no valid body opens the handle to a record of its own choice. -/
def forged : Sys Bool Unit Bool Unit Unit Unit Unit where
  h _ := ()
  hd r _ := if r then some () else none
  Check r _ := r = true
  Link _ _ _ := True
  ent _ _ := ((true, ()), ())
  Lst _ _ := [()]
  rc := id
  kid u _ := if u then some (false, ()) else none
  top u _ _ := u = true
  use _ := some ()
/-- The collision cannot be left out of the descent. -/
theorem forged_collides : forged.Acc ∧ forged.Uses ∧ ¬ forged.Stuck ∧ forged.Live false () ∧ ∀ b, ¬ forged.Check (forged.rc false) b :=
  ⟨⟨fun u _ _ _ k => by cases u <;> cases k; rfl, fun _ _ _ t => ⟨t, trivial⟩⟩, fun _ _ _ _ c => ⟨_, rfl, c⟩,
    fun ⟨_, _, _, _, _, _, _, _, p⟩ => p.2 _ (List.mem_singleton_self _) fun _ _ _ => ⟨rfl, rfl, trivial⟩,
    .kid (u := true) (i := ()) (.top (a := ()) (b := ()) rfl) rfl, fun _ => nofun⟩

open Classical in
/-- **Positions from strata.** One position from each of t disjoint strata: at most |Ls|·(m/t)^t tuples match. -/
theorem pos_strata {P Sy W : Type} [Fintype P] (R : W → Prop) (enc : W → P → Sy) (f : P → Option Sy) (m t : ℕ) (ht : 0 < t)
    (Ls : Finset W) (σ : P → Fin t) (nl : ¬ ∃ w, R w ∧ m < (univ.filter fun p => f p = some (enc w p)).card) :
    ((univ.filter fun ω : Fin t → P => (∀ j, σ (ω j) = j) ∧ ∃ w ∈ Ls, R w ∧ ∀ j, f (ω j) = some (enc w (ω j))).card : ℝ)
      ≤ Ls.card * (m / t) ^ t := by
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  refine (Nat.cast_le.2 ((card_le_card (t := (Ls.filter R).biUnion fun w => Fintype.piFinset fun j =>
    (univ.filter fun p => f p = some (enc w p)).filter (σ · = j)) fun ω h => ?_).trans card_biUnion_le)).trans ?_
  · obtain ⟨a, w, b, c, d⟩ := (mem_filter.1 h).2
    exact mem_biUnion.2 ⟨w, mem_filter.2 ⟨b, c⟩, Fintype.mem_piFinset.2 fun j => by simp [a, d]⟩
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (((m:ℝ) / t) ^ t) fun w h => ?_).trans (by
    rw [nsmul_eq_mul]; gcongr; exact filter_subset _ _)
  have s : ∑ j, (((univ.filter fun p => f p = some (enc w p)).filter (σ · = j)).card : ℝ) ≤ m := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
    exact_mod_cast not_lt.1 fun c => nl ⟨w, (mem_filter.1 h).2, c⟩
  rw [Fintype.card_piFinset, Nat.cast_prod]
  set a := fun j => ((univ.filter fun p => f p = some (enc w p)).filter (σ · = j)).card
  show ∏ j, (a j : ℝ) ≤ _
  have g := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin t => (t:ℝ)⁻¹) (fun j => (a j : ℝ))
    (fun _ _ => by positivity) (by simp [t0.ne']) fun _ _ => by positivity
  rw [Real.finset_prod_rpow _ _ fun _ _ => by positivity, ← mul_sum] at g
  rw [← Real.rpow_inv_natCast_pow (x := ∏ j, (a j : ℝ)) (by positivity) ht.ne']
  exact pow_le_pow_left₀ (by positivity) (g.trans (by rw [div_eq_inv_mul]; gcongr)) _
/-! Counterexamples: weaker checks fail (the binding case even with injective hashes). -/
/-- eta = h(rec), one agg linked to all children; a dropped child carries a false x although true records are sound. -/
theorem cex_single_agg : ¬ ∀ (h : Bool → Bool) (_ : Function.Injective h) (True' : Bool → Prop) (Check : Bool → Multiset Bool → Prop)
    (_ : ∀ r b, True' r → Check r b → ∀ x ∈ b, x = true) (hd : Fin 2 → Bool) (live : Fin 2 → Prop) (rc : Fin 2 → Bool)
    (_ : ∀ i, live i → True' (rc i) ∧ hd i = h (rc i)) (r' : Fin 2 → Bool) (b : Fin 2 → Multiset Bool)
    (_ : ∀ i, h (r' i) = hd i ∧ Check (r' i) (b i)), ∀ x ∈ ∑ i, b i, x = true := fun H => by
  have := H id Function.injective_id (· = true) (fun r b => b = {r}) (by simp +contextual) ![true, false] (· = 0) ![true, true]
    (by simp) ![true, false] ![{true}, {false}] (by simp [Fin.forall_fin_two]) false (by simp)
  simp at this
/-- Two weaker forms of our Link. Comparing sets can miss a repeated token; comparing multisets over all slots rejects a proof padded with a copy of a slot. -/
theorem cexSetLink : (∃ (it : Fin 2 → Multiset ℕ) (agg : Multiset ℕ), agg.toFinset = (∑ i, it i).toFinset ∧ agg.Nodup ∧ (∑ i, it i).count 7 = 2) ∧
    ∀ it : Fin 2 → Multiset ℕ, it 1 = it 0 → it 0 ≠ 0 → ¬ (∑ i, it i).Nodup := by
  refine ⟨⟨![{7, 1}, {7, 2}], {7, 1, 2}, by decide, by decide, by decide⟩, fun it e n h => ?_⟩
  obtain ⟨a, m⟩ := Multiset.exists_mem_of_ne_zero n
  rw [Fin.sum_univ_two, e, Multiset.nodup_add] at h
  exact Multiset.disjoint_left.1 h.2.2 m m
end KeeledCovers
#print axioms KeeledCovers.path_read
#print axioms KeeledCovers.tgt_local
#print axioms KeeledCovers.rd_stable
#print axioms KeeledCovers.Sys.descent
#print axioms KeeledCovers.log_live_edges
#print axioms KeeledCovers.paid_logs
#print axioms KeeledCovers.chain_descends
#print axioms KeeledCovers.forged_collides
#print axioms KeeledCovers.pos_strata
#print axioms KeeledCovers.cex_single_agg
#print axioms KeeledCovers.cexSetLink
