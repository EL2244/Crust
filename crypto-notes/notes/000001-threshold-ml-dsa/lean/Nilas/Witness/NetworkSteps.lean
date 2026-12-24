import Nilas.Witness.NetworkParts
import Nilas.Proof.Fits
/-! # The host's answers along one path -/
noncomputable section
namespace Nilas.Network
open Common ShortLived ShortLived.Witness Classical Function FitsProof
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {α β : Type}
variable (O : Oracles I.PK P.b) (a : Rho × Mat) (keys : List (I.PK × I.SK))

/-- Under the fixed functions `O`, the program can end from the state `g` with a result and a state that meet `Φ`. -/
def May (p : Net P I α) (g : State P I) (Φ : α → State P I → Prop) : Prop :=
  ∃ x ∈ (fixed O ((p.serve (host P I a) g).via (signing P I keys))).support, Φ x.1 x.2
variable {O a keys} {g : State P I}
namespace May
theorem ret {x : α} {Φ} (h : Φ x g) : May O a keys (pure x) g Φ := ⟨(x, g), (PMF.mem_support_pure_iff ..).2 rfl, h⟩
theorem bind {p : Net P I α} {f : α → Net P I β} {Φ} (h : May O a keys p g fun x g' => May O a keys (f x) g' Φ) :
    May O a keys (p >>= f) g Φ := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨y, ?_, h⟩
  rw [serve_seq, via_bind, fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, hy⟩
theorem mono {p : Net P I α} {Φ Ψ} (h : May O a keys p g Φ) (i : ∀ x g, Φ x g → Ψ x g) : May O a keys p g Ψ :=
  let ⟨x, hx, h⟩ := h; ⟨x, hx, i _ _ h⟩
theorem draw {q : PMF α} {Φ} (x : α) (hx : x ∈ q.support) (h : Φ x g) : May O a keys (sample q) g Φ :=
  ⟨(x, g), (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩, h⟩
theorem ask {x : Move P I} {Φ} (y) (hy : y ∈ (fixed O ((host P I a x g).via (signing P I keys))).support) (h : Φ y.1 y.2) :
    May O a keys (move x) g Φ := ⟨y, by rwa [move, serve_call], h⟩
end May
theorem lift_signing (c : Code I.PK P.b α) : (lift P I c).via (signing P I keys) = c := by
  unfold lift
  rw [via_via]
  exact (congrArg (fun h => c.via h) (funext fun x => via_call _ _)).trans (via_self c)
/-- After `learn` the table holds the true values at the new points, and keeps those that it held. -/
theorem May.learn {Φ} (l : List (Point I.PK P.b)) (T : Oracles I.PK P.b)
    (h : ∀ T' : Oracles I.PK P.b, (∀ x, x ∈ l ∨ T x = O x → T' x = O x) → Φ T' g) : May O a keys (learn l T) g Φ := by
  induction l generalizing T with
  | nil => exact .ret (h T fun x hx => hx.resolve_left (by simp))
  | cons x l ih =>
    refine .bind (.ask (O x, g) ?_ (ih _ fun T' hT => h T' fun y hy => hT y ?_))
    · simp only [host, via_map, lift_signing]
      exact (PMF.mem_support_pure_iff ..).2 rfl
    · by_cases c : y = x
      · subst c; exact .inr (update_self ..)
      · rw [update_of_ne c]; exact hy.imp_left fun hy => (List.mem_cons.1 hy).resolve_left c

/-! ## Rounds -/
theorem May.mapM (F : ℕ × ℕ → Net P I α) (v : ℕ × ℕ → α) (Inv : ℕ → State P I → Prop) : ∀ (l : List ℕ) (k : ℕ),
    (∀ x ∈ l.zipIdx k, ∀ g, Inv x.2 g → May O a keys (F x) g fun y g' => y = v x ∧ Inv (x.2 + 1) g') → ∀ g, Inv k g →
    May O a keys ((l.zipIdx k).mapM F) g fun ys g' => ys = (l.zipIdx k).map v ∧ Inv (k + l.length) g'
  | [], _, _, _, h => .ret ⟨rfl, h⟩
  | i :: l, k, step, g, h => by
    rw [List.zipIdx_cons, List.mapM_cons] at *
    refine .bind ((step (i, k) (by simp) g h).mono fun y g₁ ⟨e, h₁⟩ => .bind
      ((May.mapM F v Inv l (k + 1) (fun x hx => step x (by simp [hx])) g₁ h₁).mono fun ys g₂ ⟨e', h₂⟩ => .ret ⟨?_, ?_⟩))
    · rw [e, e']; rfl
    · rwa [List.length_cons, ← add_assoc, add_right_comm]
theorem all_ok {ι : Type} (l : List ι) (v : ι → α) : (l.map fun x => (.ok (v x) : Except Abort α)).mapM Except.toOption = some (l.map v) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.mapM_cons, ih]; rfl
theorem May.round {Φ} (S : List ℕ) (f : ℕ × ℕ → Net P I (Except Abort α)) (v : ℕ × ℕ → α) (Inv : ℕ → State P I → Prop)
    (step : ∀ x ∈ S.zipIdx, ∀ g, Inv x.2 g → May O a keys (f x) g fun y g' => y = .ok (v x) ∧ Inv (x.2 + 1) g') (h₀ : Inv 0 g)
    (h : ∀ g', Inv S.length g' → Φ (some (S.zipIdx.map v)) g') : May O a keys (round S f) g Φ :=
  .bind ((May.mapM f (fun x => .ok (v x)) Inv S 0 step g h₀).mono fun ys g' ⟨e, i⟩ => .ret (by
    beta_reduce; rw [e, all_ok]; exact h g' (by simpa using i)))
variable (keys) in
/-- Nobody is corrupt, the run of signer `i` is `r i`, and the log holds `e i`. -/
structure At (S : List ℕ) (r : ℕ → Run I.PK P.b) (e : ℕ → List (ℕ × Vouch × Bytes)) (g : State P I) : Prop where
  keys : g.keys = keys
  clean : g.corrupt = []
  runs : ∀ x ∈ S.zipIdx, g.runs x.2 = some (r x.1) ∧ e x.1 ⊆ g.log
theorem zipIdx_inj {S : List ℕ} {x y : ℕ × ℕ} (hx : x ∈ S.zipIdx) (hy : y ∈ S.zipIdx) (e : x.2 = y.2) : x = y :=
  Prod.ext (Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 hx).symm.trans (e ▸ List.mem_zipIdx_iff_getElem?.1 hy))) e
/-- A round in which each request moves its run on, and may add to the log. -/
theorem May.onRuns {Φ} {S : List ℕ} {f : ℕ × ℕ → Net P I (Except Abort α)} (v : ℕ × ℕ → α) {r : ℕ → Run I.PK P.b}
    (r' : ℕ → Run I.PK P.b) {e} (e' : ℕ → List (ℕ × Vouch × Bytes)) (h₀ : At keys S r e g)
    (step : ∀ x ∈ S.zipIdx, ∀ g : State P I, g.corrupt = [] → g.runs x.2 = some (r x.1) →
      May O a keys (f x) g fun y g' => y = .ok (v x) ∧
        g' = { g with runs := update g.runs x.2 (some (r' x.1)), log := e' x.1 ++ g.log })
    (h : ∀ g', At keys S r' (fun i => e' i ++ e i) g' → Φ (some (S.zipIdx.map v)) g') :
    May O a keys (Network.round S f) g Φ := by
  refine .round S f v (fun n g => g.keys = keys ∧ g.corrupt = [] ∧ ∀ x ∈ S.zipIdx,
    g.runs x.2 = some (if x.2 < n then r' x.1 else r x.1) ∧ e x.1 ⊆ g.log ∧ (x.2 < n → e' x.1 ⊆ g.log))
    (fun x hx g ⟨k, c, i⟩ => (step x hx g c (by simpa using (i x hx).1)).mono fun y g' ⟨e₁, e₂⟩ => ⟨e₁, ?_⟩)
    ⟨h₀.keys, h₀.clean, fun x hx => ⟨by simpa using (h₀.runs x hx).1, (h₀.runs x hx).2, by simp⟩⟩
    fun g' ⟨k, c, i⟩ => h g' ⟨k, c, fun x hx => ?_⟩
  · subst e₂
    refine ⟨k, c, fun y hy => ?_⟩
    obtain ⟨i₁, i₂, i₃⟩ := i y hy
    by_cases d : y.2 = x.2
    · obtain rfl := zipIdx_inj hy hx d
      exact ⟨by simp, List.subset_append_of_subset_right _ i₂, fun _ => List.subset_append_left ..⟩
    · refine ⟨?_, List.subset_append_of_subset_right _ i₂, fun l => List.subset_append_of_subset_right _ (i₃ (by omega))⟩
      simp only [update_of_ne d, i₁, show y.2 < x.2 + 1 ↔ y.2 < x.2 by omega]
  · have l : x.2 < S.length := by simpa using (List.mem_zipIdx hx).2.1
    obtain ⟨i₁, i₂, i₃⟩ := i x hx
    exact ⟨by simpa [l] using i₁, List.append_subset.2 ⟨i₃ l, i₂⟩⟩

/-! ## Each move -/
theorem onRun_fixed {ℓ : ℕ} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} {r y} (hc : g.corrupt = [])
    (hr : g.runs ℓ = some r) (hg : Gives O (f r) y) :
    fixed O ((onRun P I ℓ g f).via (signing P I keys)) = PMF.pure (y.1, { g with runs := update g.runs ℓ (some y.2) }) := by
  simp only [onRun, hr, hc, List.not_mem_nil, if_false, via_bind, fixed_bind, via_pure, fixed_pure]
  rw [lift_signing, show fixed O (f r) = PMF.pure y from hg, PMF.pure_bind]
theorem may_offer {p i : ℕ} {L : Committee I.PK} {k s op x} (hk : g.keys[p]? = some k) (hc : g.corrupt = []) (hL : L.Ok)
    (ht : L.t = P.T) (hi : L.key i = some k.1) (hs : s ∈ P.share.support) (hx : Gives O (offer P a p L i s op) x) :
    May O a keys (move (.offer p L i)) g fun y g' =>
      y = .ok x.2 ∧ g' = { g with runs := update g.runs g.next (some x.1), next := g.next + 1 } := by
  refine .ask (_, _) ?_ ⟨rfl, rfl⟩
  simp only [host, hk]
  rw [if_pos ⟨by simp [hc], hL, ht, hi⟩]
  simp only [via_bind, via_sample, via_pure, fixed_bind, fixed_sample, fixed_pure, lift_signing, PMF.mem_support_bind_iff]
  exact ⟨s, hs, op, mem_unif op, x, by rw [show fixed O _ = PMF.pure x from hx]; simp, (PMF.mem_support_pure_iff ..).2 rfl⟩
variable {ℓ : ℕ} {r r' : Run I.PK P.b} (hc : g.corrupt = []) (hr : g.runs ℓ = some r)
include hc hr
theorem may_open {S ds salt sum terms op} (hg : Gives O («open» P S ds salt sum terms r) (.ok op, r')) :
    May O a keys (move (.open ℓ S ds salt sum terms)) g fun y g' =>
      y = .ok op ∧ g' = { g with runs := update g.runs ℓ (some r'), log := [] ++ g.log } :=
  .ask (_, _) (by rw [host, onRun_fixed hc hr hg]; exact (PMF.mem_support_pure_iff ..).2 rfl) ⟨rfl, rfl⟩
theorem may_answer {n ops z} (hg : Gives O (answer P a n ops r) (.ok z, r')) :
    May O a keys (move (.answer ℓ n ops)) g fun y g' =>
      y = .ok z ∧ g' = { g with runs := update g.runs ℓ (some r'), log := [] ++ g.log } :=
  .ask (_, _) (by rw [host, onRun_fixed hc hr hg]; exact (PMF.mem_support_pure_iff ..).2 rfl) ⟨rfl, rfl⟩
theorem may_commit {y op x} (hy : y ∈ P.nonce.support) (hg : Gives O (commit P a y op r) (.ok x, r')) :
    May O a keys (move (.commit ℓ)) g fun y g' =>
      y = .ok x ∧ g' = { g with runs := update g.runs ℓ (some r'), log := [] ++ g.log } := by
  refine .ask (_, _) ?_ ⟨rfl, rfl⟩
  simp only [host, via_bind, via_sample, fixed_bind, fixed_sample, PMF.mem_support_bind_iff]
  exact ⟨y, hy, op, mem_unif op, by rw [onRun_fixed hc hr hg]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem may_finish {ops m k σ} (hg : Gives O (finish P a ops r) (.ok m, r')) (hk : keys[r.p]? = some k)
    (hσ : some σ ∈ (fixed (hashOf O) (I.sign k.2 m)).support) :
    May O a keys (move (.finish ℓ ops)) g fun y g' =>
      y = .ok σ ∧ g' = { g with runs := update g.runs ℓ (some r'), log := [] ++ g.log } := by
  refine .ask (_, _) ?_ ⟨rfl, rfl⟩
  simp only [host, via_bind, fixed_bind]
  rw [onRun_fixed hc hr hg, PMF.pure_bind]
  simp only [hr, Option.elim, signBy, via_bind, via_call, signing, hk, onH, fixed_bind, fixed_via_hashH]
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, hσ, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem may_reveal {n salt ds sum ctx M op v} (hg : Gives O (reveal P a n salt ds sum ctx M r) (.ok op, r'))
    (hv : r'.vouch a = some v) :
    May O a keys (move (.reveal ℓ n salt ds sum ctx M)) g fun y g' =>
      y = .ok op ∧ g' = { g with runs := update g.runs ℓ (some r'), log := [(r.p, v, formatted ctx M)] ++ g.log } := by
  refine .ask (_, _) ?_ ⟨rfl, rfl⟩
  simp only [host, via_bind, fixed_bind]
  rw [onRun_fixed hc hr hg, PMF.pure_bind]
  simp only [hv, hr, update_self, Option.bind_eq_bind, Option.bind_some, Option.elim]
  exact (PMF.mem_support_pure_iff ..).2 rfl
omit hc hr

/-! ## What the steps keep -/
theorem open_keeps (S ds salt sum τ) : Leaves (fun x => x.2.p = r.p ∧ x.2.h = r.h ∧ x.2.op = r.op ∧
    (x.1.isOk → ∃ o ∈ x.2.opened, o.terms = τ ∧ o.salt = salt)) («open» P S ds salt sum τ r) := by
  unfold «open»
  split_ifs
  all_goals first | exact fun _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨_, rfl, rfl, rfl⟩⟩ | exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
theorem finish_keeps (ops) :
    Leaves (fun x => x.2.p = r.p ∧ x.2.h = r.h ∧ x.2.op = r.op ∧ x.2.opened = r.opened) (finish P a ops r) := by
  unfold finish
  split
  · split_ifs
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact leaves_any _ _ fun _ => by split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
variable (a) in
/-- What the steps of a session keep. -/
def Same (r r' : Run I.PK P.b) : Prop := r'.p = r.p ∧ r'.op = r.op ∧ r'.opened = r.opened ∧ r'.vouch a = r.vouch a
theorem Same.trans {r'' : Run I.PK P.b} (h : Same a r r') (h' : Same a r' r'') : Same a r r'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem commit_keeps (y op) : Leaves (fun x => Same a r x.2 ∧ (x.1.isOk → ∃ cm, x.2.nonces r.made = some ⟨y, op, cm, none⟩))
    (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨_, update_self ..⟩⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
theorem reveal_keeps (n salt ds sum ctx M) : Leaves (fun x => Same a r x.2 ∧ (x.1.isOk → ∀ e ∈ r.nonces n,
    ∃ β : Binding P.b, β.salt = salt ∧ x.2.nonces n = some { e with bound := some β })) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · rename_i he
    split_ifs
    all_goals first
      | exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
      | (refine leaves_any _ _ fun _ => leaves_any _ _ fun _ => ?_
         exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ e h => by
           obtain rfl := Option.some.inj (he.symm.trans h); exact ⟨_, rfl, update_self ..⟩⟩)
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
theorem answer_keeps (n ops) : Leaves (fun x => Same a r x.2 ∧ (x.1.isOk → ∀ e ∈ r.nonces n, e ∈ x.2.spent)) (answer P a n ops r) := by
  unfold answer
  split
  · rename_i he
    split_ifs
    all_goals first
      | exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
      | (refine leaves_any _ _ fun got => ?_
         split_ifs
         all_goals first
           | exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
           | (refine leaves_any _ _ fun x => ?_
              split_ifs <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ e h => by
                obtain rfl := Option.some.inj (he.symm.trans h); exact List.mem_cons_self⟩))
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩

/-! ## The coordinator's steps read the points that it has learned -/
section
variable {T : Oracles I.PK P.b} {L : Committee I.PK} {k : KeyState}
theorem new_congr {S offers salt τ} (h₁ : T (.list L) = O (.list L))
    (h₂ : T (.key (O (.list L)) S (offers.map (·.1)) salt τ) = O (.key (O (.list L)) S (offers.map (·.1)) salt τ))
    (h₃ : T (.turn (O (.key (O (.list L)) S (offers.map (·.1)) salt τ))) = O (.turn (O (.key (O (.list L)) S (offers.map (·.1)) salt τ)))) :
    Opening.new P T L S offers salt τ = Opening.new P O L S offers salt τ := by
  unfold Opening.new
  dsimp only
  rw [h₁, h₂, h₃]
theorem finish_congr {o : Opening} {ops} (h₁ : T (.list L) = O (.list L)) (h₂ : T (.turn o.kid) = O (.turn o.kid))
    (h₃ : ∀ x ∈ o.S.zip ops, T (.share (O (.list L)) x.1 x.2) = O (.share (O (.list L)) x.1 x.2)) :
    o.finish P T L ops = o.finish P O L ops := by
  unfold Opening.finish
  dsimp only
  rw [h₁, h₂, List.map_congr_left h₃]
theorem reveal_congr {cms salt ctx M} (h₁ : hashOf T (PK.of a k.t).encode = hashOf O (PK.of a k.t).encode)
    (h₂ : hashOf T (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M) =
      hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M))
    (h₃ : T (.spin k.kid (take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M))) salt (cms.map (·.1))) =
      O (.spin k.kid (take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M))) salt (cms.map (·.1)))) :
    k.reveal P T a cms salt ctx M = k.reveal P O a cms salt ctx M := by
  unfold KeyState.reveal
  dsimp only
  rw [h₁, h₂, h₃]
theorem answer_congr {e ops q ops'} (h : Session.answer P O a k e ops = .ok (q, ops'))
    (h₁ : ∀ x ∈ k.S.zip ops, T (.nonce k.kid x.1 x.2) = O (.nonce k.kid x.1 x.2)) :
    (∃ q', Session.answer P T a k e ops = .ok (q', ops') ∧ q'.w1 = q.w1) ∧
    (hashOf T (e.mu ++ w1Encode q.w1) = hashOf O (e.mu ++ w1Encode q.w1) →
      hashOf T (take 48 (hashOf O (e.mu ++ w1Encode q.w1))) = hashOf O (take 48 (hashOf O (e.mu ++ w1Encode q.w1))) →
      Session.answer P T a k e ops = .ok (q, ops')) := by
  unfold Session.answer at h ⊢
  dsimp only at h ⊢
  rw [List.map_congr_left h₁]
  split_ifs at h ⊢
  split at h
  · cases h
  · cases h
    exact ⟨⟨_, Eq.refl _, Eq.refl _⟩, fun h₂ h₃ => by dsimp only at h₂ h₃; rw [h₂, h₃]⟩
end
end Nilas.Network
