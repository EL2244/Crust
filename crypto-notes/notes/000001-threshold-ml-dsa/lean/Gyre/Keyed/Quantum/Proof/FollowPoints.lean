import Gyre.Keyed.Quantum.Proof.FollowTestCore
import Gyre.Keyed.Quantum.Proof.FollowLate
import Gyre.Keyed.Quantum.Proof.FollowDeal
import Gyre.Keyed.Quantum.Proof.KeptTest
import Gyre.Engine.Proof.Other
/-! # Follows: the points that a test gives in game 3, on the shadow and in the late game -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem embed_flat' {r : ℕ} (hr : r ≤ p.rows) (v : Rows p Fq) : embed r (flat r v) = trim r v := by
  funext t
  have := t.isLt
  simp only [embed, flat, trim, List.getD_eq_getElem?_getD]
  split_ifs with a b c d e
  · omega
  · rw [List.getElem?_append_left (by simpa using a)]; simp [a, nth]
  · omega
  · rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
    simp [show t.val - p.rows < 16 by omega, nth, show p.rows + (t.val - p.rows) = t.val by omega]
  · rfl
  · omega
theorem trim_sub (r : ℕ) (a b : Rows p Fq) : trim r (a - b) = trim r a - trim r b := by
  funext t; simp only [trim, Pi.sub_apply]; split <;> simp
theorem trim_at' (r : ℕ) (c : Rows p (Engine.Poly p)) (j) : trim r (fun t => (trim r c t).at j) = fun t => (trim r c t).at j := by
  funext t; simp only [trim]; split <;> simp [Poly.at]
theorem trim_filler' (r : ℕ) (o : Fin (p.f + 1) → Ext Fq) (j : Party p) : trim r (filler o j) = filler o j := by
  funext t; simp only [trim, filler]; split
  · next c => rw [if_neg (by omega)]
  · rfl
theorem total_filler' (γ : Ext Fq) (σ : Fin (p.f + 1) → Ext Fq) (j : Party p) : total γ (filler σ j) = ∑ e, point j ^ e.val • σ e := by
  rw [total, sum_eq_zero fun t ht => by
    have := mem_range.1 ht
    simp [nth, filler, show t < p.rows + 16 by omega, show ¬ p.rows ≤ t by omega], add_zero]
  funext c
  simp [Ext.read, nth, filler]
theorem trim_gaps {r M j} {u : Party p → Rows p Fq} (h : gaps r M j u = u) (l) : trim r (u l) = u l := by
  rw [← h]; unfold gaps; split
  · funext t; simp [trim]
  · exact trim_trim ..
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
  {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
theorem rd_stream_bad (ν inl) (m : Mem p π) (k sid) {i : Party p} (hi : i ∈ p.C) (l) : rd T z ν inl m (.stream k sid i l) = T (.inl (.stream k sid i l)) := by
  unfold rd look; simp only [hi, not_true_eq_false, false_and, if_false]; rfl
theorem rd_kappa_bad (ν inl) (m : Mem p π) (k sid) {i : Party p} (hi : i ∈ p.C) (l) : rd T z ν inl m (.kappa k sid i l) = T (.inl (.kappa k sid i l)) := by
  unfold rd look; simp only [hi, not_true_eq_false, false_and, if_false]; rfl
theorem test_logged {ν inl} {m : Mem p π} (bk c) (x : Proc p π) (b D h w s a l) : W T z ν inl m (test enc mat c x b D h w s a) bk l fun _ _ l' =>
    signedV T z enc bk b.sid h s → After T l l' {y | (∃ i, ∃ k ∈ h i, y = .head b.sid i k) ∨ ∃ i, y = .parcel (w i)} := by
  unfold test
  refine W.gives (gives_signed enc _ _ _) fun l₁ a₁ => ?_
  by_cases hs : signedV T z enc bk b.sid h s
  swap; · rw [if_pos hs]; exact W.pure fun e => (hs e).elim
  rw [if_neg (not_not.2 hs)]
  exact W.gives (gives_opened _ _ _ _ _ _) fun l₂ a₂ => (W.after _ _ _).mono fun _ _ l' a₃ _ =>
    (a₁.trans (a₂.trans a₃)).mono fun y hy => hy.elim .inl fun e => .inr (.inl (.inl e))
variable (R : Rel T z ω u v) (S : Sound T z (nth ω.2) True enc u.1 u.2) (hp : p.Ok) (hr : p.rows ≤ 2 ^ 24)
include R S hp hr
/-- The streams and polynomials of an honest dealer in game 3. -/
theorem dealer_rows {k : ℕ} {y b} (hy : u.1.state.procs[k]? = some y) (hb : y.batch = some b) :
    let r := rows y.job b.M; let it := v.1.items (b.sid, y.party)
    gaps r (listed b.M) y.party it = it ∧ p.f + 1 ≤ #{i | (listed b.M i).isSome} ∧
    (∀ l, streamAt T z (nth ω.2) True u.1 r b.sid y.party l = (fun t => (trim r (ω.1.of k) t).at l) - it l) ∧
    polyAt T z (nth ω.2) True u.1 r b.sid b.M y.party = trim r (ω.1.of k) := by
  intro r it
  have F := S.procs k y hy
  obtain ⟨_, _, _, hy'⟩ := R.shadow hy
  have g := (R.filled k y _ hy hy' b hb _ (F.dealt b hb).2.1).1
  have hM : p.f + 1 ≤ #{i | (listed b.M i).isSome} := by
    have := (F.listed b hb).2.2.1; have := hp.2.1; simp only [listed, Option.isSome_map]; omega
  have s (l) : streamAt T z (nth ω.2) True u.1 r b.sid y.party l = (fun t => (trim r (ω.1.of k) t).at l) - it l := by
    unfold streamAt
    rw [rd_own _ _ F.honest.1, R.streams k y hy b hb]
    refine (Alg.spread_inlay (r := r) (min_le_left ..) hr _ _).trans ((trim_sub ..).trans ?_)
    exact congrArg₂ _ (trim_at' ..) (trim_gaps g l)
  refine ⟨g, hM, s, funext fun t => Alg.through_eq hp hM _ fun l hl => ?_⟩
  have : it l = 0 := (congrFun g l).symm.trans (if_pos hl)
  rw [s, this]; simp
variable {n : ℕ} {x : Proc p π} {b : Batch p π} {D : Finset (Party p)} {h : Party p → Option (Head p)} {w : Party p → Option (Parcel π)}
  {t : Sigs p π} {a : Party p → Option (π.kem.CT × Key)} {l' : Log p π} (s₁ : Vec 5 Fq) (mi : Rows p Fq) (pt : Party p → Rows p Fq)
/-- An honest dealer's header passes in game 3 at the dealer's true points, and on the shadow. -/
theorem honest_point (he : Function.Injective enc) (hx : u.1.state.procs[n]? = some x)
    (hx' : v.1.state.procs[n]? = some { x with s1 := s₁, mine := mi, points := pt }) (hb : x.batch = some b)
    (af : After T u.2 l' {y | (∃ i, ∃ k ∈ h i, y = .head b.sid i k) ∨ ∃ i, y = .parcel (w i)}) (hc : ¬ Clash l')
    (hs : signedV T z enc u.1.book b.sid h t) (ho : openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1))
    (ke : keysV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a = keysV T z (nth ω.2) True u.1 x b w a)
    {i k} (hi : i ∉ p.C) (hk : h i = some k) :
    ∃ (m : ℕ) (y : Proc p π), u.1.state.procs[m]? = some y ∧ y.party = i ∧ y.batch = some b ∧ y.own.map (·.1) = some k ∧
      ((keysV T z (nth ω.2) True u.1 x b w a i).isSome ∨ i = x.party) ∧
      pointsV T z (nth ω.2) True u.1 x b w a i = (fun t => (trim (rows x.job b.M) (ω.1.of m) t).at x.party) ∧
      ∑ e, point x.party ^ e.val • coefficients (listed b.M) i k.sums e = total (gammaV T b.sid i k.digests) (pointsV T z (nth ω.2) True u.1 x b w a i) ∧
      ∑ e, point x.party ^ e.val • coefficients (listed b.M) i k.sums e = total (gammaV T b.sid i k.digests)
        (pointsV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a i) := by
  have hxm := List.mem_of_getElem? hx
  have F := S.procs n x hx
  have pass {m y} (hy : u.1.state.procs[m]? = some y) (e₁ : y.party = i) (e₂ : y.batch = some b) (e₃ : y.own.map (·.1) = some k) (e₄ : y.job = x.job) :
      ∑ e, point x.party ^ e.val • coefficients (listed b.M) i k.sums e =
        total (gammaV T b.sid i k.digests) fun t => (trim (rows x.job b.M) (ω.1.of m) t).at x.party := by
    obtain ⟨-, hM, -, q⟩ := dealer_rows R S hp hr hy e₂
    rw [((S.procs m y hy).dealt b e₂).2.1] at e₃
    obtain rfl := Option.some.inj e₃
    subst e₁
    simp only [headAt]
    rw [Alg.coefficients_values hp hM, q, header_passes, trim_trim, e₄]; rfl
  by_cases e : i = x.party
  · subst e
    have hw : w x.party = none := ho.1.2.2.1
    have e₃ : x.own.map (·.1) = some k := ho.2.symm.trans hk
    have pv : pointsV T z (nth ω.2) True u.1 x b w a x.party = fun t => (trim (rows x.job b.M) (ω.1.of n) t).at x.party := by
      simp only [pointsV, keysV, hw, Option.elim, if_true]
      rw [(F.dealt b hb).2.2.1, (dealer_rows R S hp hr hx hb).2.2.2]
    refine ⟨n, x, hx, rfl, hb, e₃, .inr rfl, pv, pv ▸ pass hx rfl hb e₃ rfl, ?_⟩
    obtain ⟨o, h₁, rfl⟩ := Option.map_eq_some_iff.1 e₃
    have := (R.filled n x _ hx hx' b hb o h₁).2.1
    simp only [pointsV, keysV, hw, Option.elim, if_true]
    dsimp only at this
    rw [this, total_filler']
  have sg := hs i
  rw [hk] at sg
  obtain ⟨y, dy, e₃⟩ := S.head he af hc hi (.inl ⟨i, k, hk, rfl⟩) sg
  obtain ⟨e₂, e₄, hw, hw'⟩ := S.parcel af hc hxm hb dy (e₃.trans hk.symm) e (.inr ⟨i, rfl⟩) ho.1
  obtain ⟨m, hy⟩ := List.getElem?_of_mem dy.1
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hw'
  have kv : keysV T z (nth ω.2) True u.1 x b w a i = some ((T.keys (b.sid, i)).1 x.party) := by
    unfold keysV; rw [hc']; exact S.unmask hxm hb hi (hw.symm.trans hc') _
  obtain rfl := dy.2.1
  obtain ⟨g, -, st, q⟩ := dealer_rows R S hp hr hy e₂
  rw [e₄] at g st q
  have item : embed (rows x.job b.M) c.item = v.1.items (b.sid, y.party) x.party := by
    have := hw.symm.trans hc'
    simp only [parcelAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at this
    obtain ⟨_, -, _, -, rfl⟩ := this
    dsimp only
    split
    · rename_i hl; rw [← congrFun g x.party, gaps, if_pos hl]; funext t; simp [embed]
    · rw [embed_flat' (r := rows x.job b.M) (min_le_left ..), q, st]
      refine Eq.trans (congrArg _ ?_) (trim_gaps g _)
      funext t; simp
  have pv : pointsV T z (nth ω.2) True u.1 x b w a y.party = fun t => (trim (rows x.job b.M) (ω.1.of m) t).at x.party := by
    simp only [pointsV, kv, hc', item]
    exact (congrArg (· + _) (st x.party)).trans (sub_add_cancel _ _)
  have ps := pass hy rfl e₂ e₃ e₄
  refine ⟨m, y, hy, rfl, e₂, e₃, .inl (by rw [kv]; rfl), pv, pv ▸ ps, ?_⟩
  simp only [pointsV, ke, kv, hc', item]
  erw [rd_own (T := cut T v.2) _ _ hi]
  by_cases op : (b.sid, y.party) ∈ u.1.opened
  · obtain ⟨h₁, h₂⟩ := R.shown _ x.party (.inr op)
    rw [h₁, h₂, ps, ← pv]
    simp only [pointsV, kv, hc', item]
    rw [rd_own _ _ hi]; rfl
  · obtain ⟨_, _, _, hy'⟩ := R.shadow hy
    obtain ⟨o, h₀, rfl⟩ := Option.map_eq_some_iff.1 e₃
    obtain ⟨h₁, h₂⟩ := (R.filled m y _ hy hy' b e₂ o h₀).2.2 op
    rw [h₁, h₂ _ F.honest.1, e₄, Alg.spread_inlay (r := rows x.job b.M) (min_le_left ..) hr, trim_sub, trim_filler', trim_gaps g, sub_add_cancel, total_filler']
variable (he : Function.Injective enc) (hx : u.1.state.procs[n]? = some x)
  (hx' : v.1.state.procs[n]? = some { x with s1 := s₁, mine := mi, points := pt }) (hb : x.batch = some b)
  (af : After T u.2 l' {y | (∃ i, ∃ k ∈ h i, y = .head b.sid i k) ∨ ∃ i, y = .parcel (w i)}) (hc : ¬ Clash l')
  (hs : signedV T z enc u.1.book b.sid h t) (ho : openedV T x.party (rows x.job b.M) b D h w ∧ h x.party = x.own.map (·.1))
  (ke : keysV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a = keysV T z (nth ω.2) True u.1 x b w a)
include he hx hx' hb af hc hs ho ke
theorem pass_iff : passV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b D h w a ↔ passV T z (nth ω.2) True u.1 x b D h w a := by
  unfold passV; rw [ke]
  refine forall₂_congr fun i _ => and_congr_right fun _ => forall₂_congr fun k hk => ?_
  rw [Option.mem_def.1 hk]
  by_cases hi : i ∈ p.C
  · have ne : i ≠ x.party := fun e => (S.procs n x hx).honest.1 (e ▸ hi)
    have : pointsV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a i = pointsV T z (nth ω.2) True u.1 x b w a i := by
      unfold pointsV; rw [ke]
      split
      · rw [rd_stream_bad _ _ _ _ _ hi, rd_stream_bad _ _ _ _ _ hi]; rfl
      · rw [if_neg ne, if_neg ne]
    rw [this]; rfl
  · obtain ⟨_, _, -, -, -, -, -, -, p₁, p₂⟩ := honest_point R S hp hr s₁ mi pt he hx hx' hb af hc hs ho ke hi hk
    exact iff_of_true p₂ p₁
/-- The late game takes the same points. -/
theorem late_points (hω : Function.Injective ω.2) (hc₀ : ¬ Clash u.2) {yL} (hL : v.2.procs[n]? = some yL) (ps : passV T z (nth ω.2) True u.1 x b D h w a) (i) :
    vL T mat ω.1 v.2 yL b.sid b.M (fun i => (h i).map head') (fun i => (w i).bind fun e => (keysV T z (nth ω.2) True u.1 x b w a i).map (e, ·)) i =
      if i ∈ D then some (pointsV T z (nth ω.2) True u.1 x b w a i) else none := by
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  obtain rfl := Option.some.inj (hL.symm.trans hy')
  have op := ho.1.2.2.2 i
  unfold vL
  dsimp only
  rcases hk : h i with _ | k <;> rw [hk] at op
  · exact (if_neg op.1).symm
  rw [if_pos op.1]
  simp only [Option.map_some, Option.elim, ptsL, tw.job, rows_job, tw.party]
  split
  · rename_i hi
    have ne : i ≠ x.party := fun e => (S.procs n x hx).honest.1 (e ▸ hi)
    obtain ⟨c, hw, -, hd⟩ := op.2.2.resolve_left ne
    obtain ⟨p₁, p₂⟩ := ps i op.1
    obtain ⟨key, kv⟩ := Option.isSome_iff_exists.1 (p₁.resolve_right ne)
    have hw : w i = some c := hw
    have pv : pointsV T z (nth ω.2) True u.1 x b w a i = spread (rows x.job b.M) (T (.inl (.stream key b.sid i x.party))) + embed (rows x.job b.M) c.item := by
      simp only [pointsV, kv, hw]; rw [rd_stream_bad _ _ _ _ _ hi]
    have ka : T (.inl (.kappa key b.sid i x.party)) = c.kappa := by
      simp only [keysV, hw, Option.elim, unmaskV, Option.ite_none_right_eq_some, Option.some.injEq] at kv
      refine (rd_kappa_bad (T := T) (z := z) (nth ω.2) True u.1 key b.sid hi x.party).symm.trans ?_
      rw [← kv.2]; exact kv.1
    have hM := (dealer_rows R S hp hr hx hb).2.1
    simp only [hw, kv, Option.bind_some, Option.map_some]
    rw [pv, tw.party]
    refine if_pos ⟨by rw [hw] at hd; exact hd, ka, ?_⟩
    have := p₂ k hk
    rw [hk, pv] at this
    exact Eq.trans (sum_congr rfl fun e _ => congrArg _ (congrFun (Alg.coeff_eq (π := π) hp hM k.sums) e)) this
  · rename_i hi
    obtain ⟨m, y, hy, rfl, e₂, e₃, -, pv, -⟩ := honest_point R S hp hr s₁ mi pt he hx hx' hb af hc hs ho ke hi hk
    obtain ⟨y₂, hy₂, tw₂⟩ := R.procs m y hy
    rw [R.member (by rwa [eq_self (3 : Stage)]) hω hc₀ hy hy₂ e₂, pv]
    obtain ⟨o, h₀, rfl⟩ := Option.map_eq_some_iff.1 e₃
    simp [Option.filter, tw₂.own, h₀]
end Gyre.Keyed.Typed.Lifted
