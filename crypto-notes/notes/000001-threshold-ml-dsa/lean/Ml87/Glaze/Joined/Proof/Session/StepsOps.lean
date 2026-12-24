import Ml87.Glaze.Joined.Proof.Session.StepsLow
-- A copy of `Glaze.Joined.Proof.Session.StepsOps` at the constants of ML-DSA-87.
/-! # Sessions: the operations of a party under the two hosts, and frames for the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- Each value on the right of a coupling has a partner. -/
theorem right_support {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') :
    ∀ b ∈ p'.support, ∃ x, Rel x b := by
  intro b hb
  by_contra hn
  have h1 := c (fun _ => 1) (fun b => ind (∃ x, Rel x b)) (fun _ => le_rfl) fun x y r => (ind_pos ⟨x, r⟩).ge
  rw [mean_const, one_mul, add_zero] at h1
  have h2 := mean_ind_add_not p' fun b => ∃ x, Rel x b
  have h3 : mean p' (fun b => ind ¬ ∃ x, Rel x b) = 0 := by
    by_contra h0
    exact absurd h2 (ne_of_gt ((ENNReal.lt_add_right ENNReal.one_ne_top h0).trans_le (by gcongr)))
  have := ENNReal.tsum_eq_zero.1 h3 b
  simp only [ind_pos hn, mul_one] at this
  exact hb this
/-- The host of the secrets of party `i`: the pools and the table. -/
abbrev linkHost (i : Party Γ.ρ) := under (tabled g) (link (Γ := Γ) i)
theorem left_op (i : Party Γ.ρ) (x : Op Γ) (hx : ∀ id b m e, x ≠ .open id b m e) (L : LeftSt Γ) : leftOp U j g d a i x L =
    (lawWith (linkHost g i) (operate (keyOf d a).pub i x (L.1.1.1.vault i)) (L.1.1.1.pools, L.2)).map fun r =>
      (r.1.1, ((⟨update L.1.1.1.vault i r.1.2, r.2.1⟩,
        L.1.1.2.note U L.1.1.1 ⟨update L.1.1.1.vault i r.1.2, r.2.1⟩ (.act i x) r.1.1), L.1.2), r.2.2) := by
  have : reading U (keyOf d a).pub j (.act i x) L.1 = (fun r => (r.1, r.2, L.1.2)) <$> watched U (keyOf d a).pub (.act i x) L.1.1 := by
    cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
  simp only [leftOp, leftHost, under, this, watched, real, lawWith_map, lawWith_served, PMF.map_comp]; rfl
theorem now_op (i : Party Γ.ρ) (x : Op Γ) (R : NowSt U Z) : nowOp U Z j g N d a K i x R =
    (lawWith (lowHost U Z g N d a) (midOp U Z j ((Γ.test U Z).seen d) K i x R.1.1) R.2).map fun r =>
      (r.1.1, (r.1.2, R.1.2.note R.1.1 r.1.2 (.act i x) r.1.1), r.2) := by
  simp only [nowOp, nowHost, under, mid, midBare, lawWith_map, PMF.map_comp]; rfl
theorem link_ora (i : Party Γ.ρ) (y : Ora Γ) (z : Pools Γ) (T : Table Γ) :
    lawWith (linkHost g i) (ora y) (z, T) = (tabled g (.inr y) T).map fun r => (r.1, z, r.2) := by
  simp only [ora, lawWith_call, under, link, lawWith_map, PMF.map_comp]; rfl
theorem link_ask (i : Party Γ.ρ) (x : Ask Γ) (z : Pools Γ) (T : Table Γ) :
    lawWith (linkHost g i) (ask x) (z, T) = (lawWith (tabled g) (check (some i) x z) T).map fun r => (r.1.1, r.1.2, r.2) := by
  simp only [ask, lawWith_call, under, link]
theorem left_hash (i : Party Γ.ρ) (x) (L : LeftSt Γ) : leftOp U j g d a i (.hash x) L = PMF.pure (g x, L) := by
  simp only [left_op U j g d a i (.hash x) nofun, operate, lawWith_map, lawWith_call, under, link, tabled, PMF.map_comp]
  rw [show (pure (g x, L.2) : PMF _) = PMF.pure (g x, L.2) from rfl, PMF.pure_map]
  simp only [comp_apply, update_eq_self]; rfl
theorem now_hash (i : Party Γ.ρ) (x) (R : NowSt U Z) : nowOp U Z j g N d a K i (.hash x) R = PMF.pure (g x, R) := by
  obtain ⟨⟨s, m⟩, ⟨c, t⟩, st⟩ := R
  simp only [now_op, midOp, lawWith_map, low, lawWith_call, low_hash, PMF.pure_map]; rfl
/-- A typed oracle in the simulator, under any host. -/
theorem sim_ora {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (y : Ora Γ) (s : Sim Γ) (u : σ) :
    lawWith h (Sim.ora y s) u = (tabled g (.inr y) s.table).map fun r => ((r.1, { s with table := r.2 }), u) := by
  simp only [Sim.ora, tabled]
  cases s.table y
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · exact (PMF.pure_map (fun r : y.Ans × Table Γ => ((r.1, { s with table := r.2 }), u)) (_, s.table)).symm
/-- One point of a typed oracle, at which two tables agree. -/
theorem tabled_same {T T' : Table Γ} {y : Ora Γ} (e : T' y = T y) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (T y = none ∨ T y = some r.1) ∧ r.2 = update T y (some r.1) ∧ r'.2 = update T' y (some r.1)) 1 0
      (tabled g (.inr y) T) (tabled g (.inr y) T') := by
  simp only [tabled, e]
  rcases h : T y with _ | v
  · exact Coupled.map ((Coupled.refl y.law).mono (fun v v' e => by subst e; exact ⟨rfl, .inl rfl, rfl, rfl⟩) le_rfl le_rfl)
  · exact Coupled.pure ⟨rfl, .inr rfl, by rw [← h, update_eq_self], by rw [← h, ← e, update_eq_self]⟩

/-! ## Frames -/
variable {U Z d a} {L L' : Real Γ} {s s' : Sim Γ} {c c' : Core U Z} {t t' : Track Γ} {st st' : Stock Γ} {id : Sid} {p p' q q' : Pool Γ}
theorem slotAt_grown (hc : Grown c c') {B n z} (h : z ∈ slotAt c id B n) : ∃ z' ∈ slotAt c' id B n,
    (∀ l y, z.drawn l = some y → z'.drawn l = some y) ∧ ∀ l y, z.scores l = some y → z'.scores l = some y := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨y', hy', k⟩ := hc _ y hy
  exact ⟨_, Option.map_eq_some_iff.2 ⟨y', hy', rfl⟩, k _⟩
theorem ShareTie.frame {n} (h : ShareTie U Z s c t st id p q n) (h1 : p'.set = p.set) (ho : p'.order = p.order) (hj : p'.joined = p.joined)
    (hτ : p'.tossed = p.tossed) (h2 : p'.shares n = p.shares n) (h3 : q'.shares n = q.shares n) (h4 : s'.sent (id, n) = s.sent (id, n)) (hc : Grown c c')
    (h5 : st' (.coin id n) = st (.coin id n)) (h6 : t'.law (.coin id n) = t.law (.coin id n)) (h7 : t'.read (id, n) = t.read (id, n))
    (h8 : t'.dealt (id, n) = t.dealt (id, n)) : ShareTie U Z s' c' t' st' id p' q' n := by
  unfold ShareTie at h ⊢
  rw [h1, ho, hj, hτ, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨h.1, fun u hu u' hu' τ hτ => ⟨(h.2 u hu u' hu' τ hτ).1, fun l x e => ?_, (h.2 u hu u' hu' τ hτ).2.2⟩⟩
  obtain ⟨z, hz, y, hy, e⟩ := (h.2 u hu u' hu' τ hτ).2.1 l x e
  obtain ⟨z', hz', -, k⟩ := slotAt_grown hc hz
  exact ⟨z', hz', y, k l y hy, e⟩
theorem DrawTie.frame {i b n} (h : DrawTie U Z d a L s c t st id p q i b n) (h1 : p'.set = p.set) (ho : p'.order = p.order)
    (h2 : p'.entries i = p.entries i) (h3 : ∀ w, q.spins b = some w → q'.spins b = some w)
    (h4 : (L'.vault i).listed (id, p.order.number b n) = (L.vault i).listed (id, p.order.number b n))
    (h5 : (L'.vault i).drawn (id, p.order.number b n) = (L.vault i).drawn (id, p.order.number b n)) (h6 : s'.made (id, b, i) = s.made (id, b, i))
    (h7 : s'.view (id, b, i) = s.view (id, b, i)) (hc : Grown c c')
    (h8 : st' (.draw id (p.order.number b n) i) = st (.draw id (p.order.number b n) i))
    (h9 : t'.law (.draw id (p.order.number b n) i) = t.law (.draw id (p.order.number b n) i)) : DrawTie U Z d a L' s' c' t' st' id p' q' i b n := by
  unfold DrawTie at h ⊢
  rw [h1, ho, h2, h4, h5, h6, h7, h8, h9]
  obtain ⟨e, he, k1, k2, k3, k4⟩ := h
  refine ⟨e, he, k1, k2, k3, fun hx => ?_⟩
  obtain ⟨ω, hω, r, hr, k5, k6⟩ := k4 hx
  refine ⟨ω, h3 ω hω, r, hr, k5, fun v => ?_⟩
  obtain ⟨z, hz, e⟩ := k6 v
  obtain ⟨z', hz', k, -⟩ := slotAt_grown hc hz
  exact ⟨z', hz', k _ _ e⟩

end Glaze.Game.Joined.Sess
