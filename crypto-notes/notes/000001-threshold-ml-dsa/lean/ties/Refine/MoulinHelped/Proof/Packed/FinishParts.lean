import Refine.MoulinHelped.Proof.Packed.FinishBase
open Refine.Moulin Moulin MoulinMajority MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # The two parts of the check's claim in a packed batch -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (ClaimIs KsAre MClaim RelationsIs)
open Refine.Helped.Fold (Tab tab_vec tab_slice)
open Refine.Helped.Check (quadAt at_fps kis_fps entry_p entry_q join_bytes d_val dq_val)
variable {G : Setup} {X : Tables} {n : ℕ} {e : prepare.Early} {x : Cut G}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed} {t : MoulinHelped.Task G} {i : Party G}

theorem weigh_k {r : K} {ρ : Kp} (hr : KIs r ρ) {s : Slice U64} {m : ℕ} {f : ℕ → Fp} (hs : Fps s.val m f) {z : Slice U64} (hz : z.val = []) :
    field.weigh field.Fp.Insts.Moulin_coreFieldScalar (extension.Ext.Insts.Moulin_coreFieldElement 8#usize field.Fp.Insts.Moulin_coreFieldScalar) r s z ⦃ y =>
      KIs y (∑ k ∈ range m, f k • ρ ^ (k + 1)) ⦄ := by
  obtain ⟨g, e⟩ := k_iff.1 hr
  obtain ⟨a, b⟩ := (holdsIn_iff (h := false) (L := fpLaws)).1 (holdsIn_p.2 (Fps.holds (x := ofP f) hs))
  refine spec_mono (weigh_spec fpLaws kLaws (by decide) (by decide) r s z g a (by simp [hz])) fun y hy => k_iff.2 ⟨hy.1, ?_⟩
  rw [hy.2, hz, List.append_nil, e]
  exact (congrArg (weighed (B := Fp) ρ) b).trans (weighed_range ρ m f)
local instance : Algebra (ZMod (modulus false)) (Extension.Root (7 : Fp) (8#usize).val) := inferInstanceAs (Algebra Fp Kp)
/-- The sum of fit on the dealt values of a deal, then the given ones, with the blind. -/
theorem fit_spec' {r : K} {ρ : Kp × Kq} (hr : KIs r ρ.1) (b : Bool) {dealt : Slice U64} {given : alloc.vec.Vec U64}
    (hd : Fps dealt.val (Packed.count t b).1 (vals t i o b)) (h8 : 8 ≤ (Packed.count t b).1) (hm : place t b 11 ≤ 2 ^ 30)
    (hg : Fps given.val (place t b 11 - (Packed.count t b).1) fun e => vals t i o b ((Packed.count t b).1 + e)) :
    packed.finish.Packed.fit r dealt given ⦃ v => Fps (alloc.vec.Vec.val v) 8 fun k => (fitOf t i ρ b o k).1 ⦄ := by
  have d8 := d_val; have l := hd.1; have lg := hg.1; have := Rust.usize_big
  obtain ⟨g, e⟩ := (Ext.laws_iff fpLaws (7 : Fp) Check.names_p (by decide)).1 hr
  unfold packed.finish.Packed.fit
  step as ⟨j, hj⟩
  have ej : j.val = (Packed.count t b).1 - 8 := by simp [hj, l, d8]
  refine spec_bind (Pts.slice_from _ j (by omega)) fun s hs => spec_bind (secret_extend _ (fun _ => rfl) given s (by rw [hs]; simp; omega))
    fun (g1 : alloc.vec.Vec U64) (hg1 : g1.val = _) => ?_
  step as ⟨j1, hj1⟩
  have ej1 : j1.val = (Packed.count t b).1 - 8 := by simp [hj1, l, d8]
  refine spec_bind (Pts.slice_to _ j1 (by omega)) fun s1 hs1 => ?_
  simp only [secret_deref, bind_tc_ok]
  set N := (Packed.count t b).1
  set m := place t b 11 - N
  let X := Packed.points t i o b
  let n' : ℕ × ℕ := (N - 8, (Packed.count t b).2 - 32)
  have all : Fps (s1.val ++ g1.deref.val) (N - 8 + m + 8) fun k => (cat n' X (cat (m, 0) (skip (n'.1 + 8, 0) X) (skip n' X)) k).1 := by
    rw [deref_val, hg1, hs1, hs, ej, ej1, add_assoc]
    refine ((hd.take (by omega)).congr fun k hk => (if_pos hk).symm).append (Fps.append (hg.congr fun k hk => ?_) (((hd.drop _).cast (by omega)).congr fun k hk => ?_))
    · simp only [cat, skip, n', if_neg (show ¬ N - 8 + k < N - 8 by omega), Nat.add_sub_cancel_left, if_pos hk, show N - 8 + 8 = N by omega]; rfl
    · simp only [cat, skip, n', if_neg (show ¬ N - 8 + (m + k) < N - 8 by omega), Nat.add_sub_cancel_left, if_neg (show ¬ m + k < m by omega)]; rfl
  refine spec_mono (fit_sum_spec (h := false) (L := fpLaws) (Ext.laws fpLaws (7 : Fp) Check.names_p (by decide)) (by decide) (by decide) r g
    s1 g1.deref (n := N - 8 + m) (by rw [deref_val, hg1, hs]; simp; omega) (holdsIn_p.2 all.holds)) fun v hv => ?_
  refine (holdsIn_p.1 ((holdsIn_iff (h := false)).2 ⟨hv.1, hv.2.trans ?_⟩)).fps
  rw [Ext.laws_coords, e]
  exact List.ext_getElem (by simp) fun k h1 _ => by
    have hk : k < 8 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, fitOf, fitSum, narrow, half, nth, dif_pos hk]; rfl
theorem take_relations (r : relations.Relations) : core.mem.take relations.Relations.Insts.CoreDefaultDefault r ⦃ z =>
    z.1 = r ∧ ∀ v, RelationsIs z.2 v [] [] false ⦄ := by
  unfold core.mem.take
  exact spec_bind Eng.default_spec fun z hz => (spec_ok _).2 ⟨rfl, hz⟩
theorem up_to {β : Type} (φ : ℕ → β) (z : β) (m : ℕ) : Function.update (fun p => if p < m then φ p else z) m (φ m) = fun p => if p < m + 1 then φ p else z := by
  funext p; rw [Function.update_apply]; split_ifs <;> first | rfl | omega | (subst p; rfl)
theorem c_le_k2 (h : Ok t) : polysPerUnit t ≤ (plan t).k2 ∧ (plan t).products ≤ (plan t).k1 * (plan t).k2 := by
  have F := h.facts; have pl := plan_le h; have := F.K4; have := (plan t).k1_pos
  have e : (plan t).products ≤ (plan t).k1 * (plan t).k2 := by
    have := Nat.div_add_mod ((plan t).products + (plan t).k1 - 1) (plan t).k1
    have := Nat.mod_lt ((plan t).products + (plan t).k1 - 1) (plan t).k1_pos
    show _ ≤ _ * (((plan t).products + (plan t).k1 - 1) / (plan t).k1); omega
  refine ⟨by_contra fun a => ?_, e⟩
  have : 82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1 ≤ (plan t).products := le_max_left ..
  have : (plan t).k1 * (plan t).k2 ≤ 3200 * polysPerUnit t := Nat.mul_le_mul (by omega) (by omega)
  have : 11 * polysPerUnit t * 4 ≤ polysPerVector t := Nat.mul_le_mul_left _ F.K4
  omega
/-- The first part, from the relations that have landed and the mixed values. -/
theorem first_spec {ch : channel.Channel} (L : LayoutIs p.l t) (sh : Packed.Shaped t γ) (hg : GroupIs ch.group t) (hi : i ∈ partyList t)
    (me : ch.me.val = placeOf t i) (hrel : RelationsIs p.work.relations (vals t i o) (seenTo t γ 11) [] false)
    (hm : Fps p.mixed.val (polysPerVector t) fun e => eval t i o (mixed t e)) {r : K} (hr : KIs r (course t γ).r₀.1)
    (hσ : KIs p.sigma (course t γ).σ) : packed.finish.Packed.first p ch r ⦃ z =>
      PartIs z.1 (course t γ).r₀.1 (course t γ).r₀.1 (c₁ t (course t γ) (vals t i o) (G.point i)) ((plan t).k1, (plan t).k2) ∧
      ∃ a b, z.2 = { p with work := { p.work with relations := a }, mixed := b } ⦄ := by
  have F := L.facts; have mx := L.max; have := F.B_le; have := F.T_le; have cl := F.c_le; have cp := F.c_pos; have := F.K32; have := F.K4
  obtain ⟨ck, pk⟩ := c_le_k2 L.ok
  have pr : 82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1 ≤ (plan t).products := le_max_left ..
  have rt := L.small.2.2.2.2.2.1; have lc := L.c; have lb := L.b; have lr := L.roots
  set ρ := (course t γ).r₀.1
  set M := c₁ t (course t γ) (vals t i o) (G.point i) with hM
  have eN : ((course t γ).l.map (·.pairs.length)).sum = 82 * polysPerVector t + 3457 * attemptGroups t := sh.products.1
  set N := 82 * polysPerVector t + 3457 * attemptGroups t
  let W := combined (fun x : MoulinHelped.Affine => x (vals t i o)) ρ (seenTo t γ 11)
  have mx' (e) : M.x e = if e < N then W.x e else if e = N then -W.z else if e ≤ N + polysPerUnit t then -∑ u ∈ range (11 * t.attempts),
      eval t i o (mixed t (polysPerUnit t * u + e - N - 1)) • ρ ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) else 0 := by
    rw [← eN]; rfl
  have my (e) : M.y e = if e < N then W.y e else if e = N then 1 else if e ≤ N + polysPerUnit t then
      mixWeight t ρ (course t γ).σ (e - N - 1) (G.point i) else 0 := by rw [← eN]; rfl
  unfold packed.finish.Packed.first packed.finish.Packed.first_loop0
  refine spec_bind (take_relations _) ?_
  rintro ⟨_, r2⟩ ⟨rfl, -⟩
  refine spec_bind (Eng.join_spec hrel hr hr) fun c ⟨hc, _, cy, _⟩ => ?_
  rw [Eng.joined_self] at hc
  have cy : c.y.val.length = N := by rw [cy, seenTo, List.map_map]; exact eN
  step as ⟨j, hj⟩
  refine spec_bind (L.zeroed_spec 4#usize (by simp) (by simp)) fun z4 hz4 => ?_
  have : z4.val = 3 * polysPerVector t + 764 * attemptGroups t := hz4
  step as ⟨j2, hj2⟩
  step as ⟨j3, hj3⟩
  simp only [Std.lift, secret_deref, bind_tc_ok]
  refine spec_bind (k_pow hr _) fun wt hw => spec_bind (k_pow hr _) fun st hs => ?_
  rw [usize_cast_u64, show j3.val = 2 * roots t + zeroed t 4 + 1 by rw [hj3, hj2, hj, lr, hz4]; rfl] at hw
  rw [usize_cast_u64, lc] at hs
  obtain ⟨z0, ez, hz0⟩ := hc.z
  step as ⟨z1, hz1⟩
  have hz1 : KIs z1 W.z := by simp only [hz1, ez, List.getElem_cons_zero]; exact hz0
  refine spec_bind k_zero fun u0 hu0 => spec_bind (k_sub hu0 hz1) fun u1 hu1 =>
    spec_bind (Eng.push_spec hc hu1 _ Circ.one_fp.1 (by omega)) fun c1 ⟨hc1, l1, _⟩ => spec_bind (Eng.entries_spec c1) fun at' hat => ?_
  let I (k : ℕ) : MClaim := ⟨fun e => if e < N + 1 + k then M.x e else 0, fun e => if e < N + 1 then M.y e else 0, W.z⟩
  have h0 : ClaimIs c1 ρ ρ (I 0) := by
    convert hc1 using 2 <;> funext e <;> rw [cy, Function.update_apply]
    · rcases lt_trichotomy e N with a | a | a
      · rw [if_pos (by omega), mx', if_pos a, if_neg a.ne]
      · rw [if_pos (by omega), mx', if_neg a.not_lt, if_pos a, if_pos a, zero_sub]
      · rw [if_neg (by omega), if_neg a.ne']; exact (hc.past e (by omega)).1.symm
    · rcases lt_trichotomy e N with a | a | a
      · rw [if_pos (by omega), my, if_pos a, if_neg a.ne]
      · rw [if_pos (by omega), my, if_neg a.not_lt, if_pos a, if_pos a, show fpOf field.Fp.ONE = 1 from Circ.one_fp.2, map_one]
      · rw [if_neg (by omega), if_neg a.ne']; exact (hc.past e (by omega)).2.symm
  refine spec_bind (index_loop _ (fun k (m : relations.Claim) => m.y.val.length = N + 1 + k ∧ ClaimIs m ρ ρ (I k))
    (fun m : relations.Claim => m.y.val.length = N + 1 + polysPerUnit t ∧ ClaimIs m ρ ρ (I (polysPerUnit t))) 0#usize p.l.c _ (by simp) ⟨by simp; omega, h0⟩ ?_ ?_)
    fun c2 ⟨l2, hc2⟩ => ?_
  · rintro k it it' m hk u ⟨lm, h1⟩
    have bc : polysPerVector t / polysPerUnit t = 11 * t.attempts := by rw [polysPerVector, mul_right_comm, Nat.mul_div_cancel _ (by omega)]
    have bb : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by rw [polysPerVector]; ring
    simp only [packed.finish.Packed.first_loop0.body, u, none_ok, secret_deref, Std.lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨q, hq⟩
    rw [lb, lc, bc] at hq
    unfold packed.finish.Packed.first_loop0_loop0
    refine spec_bind (index_loop _ (fun a (col : alloc.vec.Vec U64) => 1 ≤ a ∧ Fps col.val (a - 1) fun j => eval t i o (mixed t (polysPerUnit t * (j + 1) + k.val)))
      (fun col : alloc.vec.Vec U64 => Fps col.val (11 * t.attempts - 1) fun j => eval t i o (mixed t (polysPerUnit t * (j + 1) + k.val))) 1#usize q _
      (by simp; omega) ⟨le_rfl, Fps.nil _⟩ ?_ ?_) fun col hcol => ?_
    · rintro a it it' col ha u ⟨a1, h2⟩
      have : polysPerUnit t * (a.val + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (by omega)
      have ea : p.l.c.val * a.val = polysPerUnit t * a.val := by rw [lc]
      rw [Nat.mul_succ] at this
      simp only [packed.finish.Packed.first_loop0_loop0.body, u, secret_deref, bind_tc_ok, uncurry_apply_pair]
      step as ⟨b1, hb1⟩
      step as ⟨b2, hb2⟩
      refine spec_bind (fps_vec hm b2 (by omega)) fun f hf => spec_bind (secret_push _ col f (by have := h2.1; omega)) fun col' hc' =>
        (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [hc', show a.val + 1 - 1 = a.val - 1 + 1 by omega]
      exact h2.push (by rw [show a.val - 1 + 1 = a.val by omega, ← ea, ← hb1, ← hb2]; exact hf)
    · rintro it it' col u ⟨-, h2⟩
      simp only [packed.finish.Packed.first_loop0_loop0.body, u, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hq ▸ h2⟩
    have : polysPerUnit t * 1 ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (fps_vec hm k (by omega)) fun f hf => spec_bind (k_of f hf.1) fun e0 he0 =>
      spec_bind (weigh_k hs (s := col.deref) ((deref_val col).symm ▸ hcol : Fps col.deref.val _ _) rfl) fun e1 he1 => spec_bind (k_add he0 he1) fun e2 he2 => spec_bind (k_mul hw he2) fun e3 he3 =>
      spec_bind k_zero fun e4 he4 => spec_bind (k_sub he4 he3) fun e5 he5 =>
      spec_bind (Eng.push_spec h1 he5 _ Circ.zero_fp.1 (by omega)) fun m' ⟨g1, g2, _⟩ => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    have ex : 0 - ρ ^ (2 * roots t + zeroed t 4 + 1) * (algebraMap Fp Kp (fpOf f) + ∑ j ∈ range (11 * t.attempts - 1),
        eval t i o (mixed t (polysPerUnit t * (j + 1) + k.val)) • (ρ ^ polysPerUnit t) ^ (j + 1)) = M.x (N + 1 + k.val) := by
      rw [mx', if_neg (by omega), if_neg (by omega), if_pos (by omega), zero_sub, show 11 * t.attempts = 11 * t.attempts - 1 + 1 by omega, sum_range_succ',
        Nat.add_sub_cancel, mul_add, add_comm, mul_sum, show fpOf f = _ from hf.2, algebra_mul]
      refine congrArg Neg.neg (congrArg₂ _ (sum_congr rfl fun j _ => ?_) ?_)
      · rw [mul_smul_comm, ← pow_mul, ← pow_add, show polysPerUnit t * (j + 1) + (N + 1 + k.val) - N - 1 = polysPerUnit t * (j + 1) + k.val by omega]
        congr 2; omega
      · rw [show polysPerUnit t * 0 + (N + 1 + k.val) - N - 1 = k.val by omega]; rfl
    rw [lm, ex, show fpOf field.Fp.ZERO = 0 from Circ.zero_fp.2, map_zero] at g1
    convert g1 using 2
    · exact (up_to M.x 0 _).symm
    · funext e; rw [Function.update_apply]
      by_cases a : e = N + 1 + k.val
      · rw [if_pos a]; exact if_neg (by omega)
      · rw [if_neg a]
  · rintro it it' m u h1
    simp only [packed.finish.Packed.first_loop0.body, u, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lc ▸ h1⟩
  rw [none_ok, bind_tc_ok]
  refine spec_bind (hg.point_party hi me) fun pt hpt => spec_bind (unmixers_spec L hr hσ pt) fun v hv => (spec_ok _).2 ⟨?_, _, _, rfl⟩
  have ea : at'.val = N + 1 := by omega
  refine ⟨⟨W.z, ?_⟩, ?_, by dsimp only; rw [hv.1]; omega⟩
  · dsimp only
    rw [hv.1, ea]
    convert hc2 using 2 <;> funext e
    · split
      · rfl
      · rw [mx', if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · by_cases a : e < N + 1
      · rw [if_neg (by omega), if_pos a]
      · rw [if_neg a]
        by_cases c : e < N + 1 + polysPerUnit t
        · exact if_pos ⟨by omega, c⟩
        · rw [if_neg (by omega), my, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · dsimp only
    rw [hv.1]
    exact Tab.congr (R := KIs) hv fun e he => by rw [ea, my, if_neg (by omega), if_neg (by omega), if_pos (by omega), hpt]; congr 1; omega

/-- The weighed sum of φ on claims that are numbered from j. -/
def numbered (r : Kp) (φ : SlotRelation → Kp) (l : List SlotRelation) (j : ℕ) : Kp := ((l.zipIdx j).map fun y => r ^ (y.2 + 1) * φ y.1).sum
theorem numbered_append (r φ) (a b : List SlotRelation) (j : ℕ) : numbered r φ (a ++ b) j = numbered r φ a j + numbered r φ b (j + a.length) := by
  simp [numbered, List.zipIdx_append]
theorem numbered_zero {r φ} {l : List SlotRelation} (h : ∀ x ∈ l, φ x = 0) (j : ℕ) : numbered r φ l j = 0 :=
  List.sum_eq_zero fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [h _ (List.mem_zipIdx_iff_le_and_getElem?_sub.1 hz |>.2 |> List.mem_of_getElem?), mul_zero]
theorem numbered_at (r φ) (l : List SlotRelation) (j : ℕ) {ψ : ℕ → Kp} (h : ∀ k (hk : k < l.length), φ l[k] = ψ k) :
    numbered r φ l j = r ^ j * ∑ k ∈ range l.length, r ^ (k + 1) * ψ k := by
  induction l generalizing j ψ with
  | nil => simp [numbered]
  | cons a l ih =>
    rw [show a :: l = [a] ++ l from rfl, numbered_append, ih (ψ := fun k => ψ (k + 1)) _ fun k hk => h (k + 1) (by simpa), List.length_append,
      add_comm [a].length, List.length_singleton, sum_range_succ', ← h 0 (by simp), mul_add, add_comm, mul_sum, mul_sum]
    refine congrArg₂ _ (sum_congr rfl fun k _ => by ring) ?_
    simp [numbered]; ring
/-- Only nx and the results of round 11 have right sides. -/
theorem due_eq (sh : Packed.Shaped t γ) (v : MoulinHelped.Affine → Fp) (r σ : Kp) :
    ((checked t γ).zipIdx.map fun y => ∑ s ∈ range t.slots, v (y.1.z s) • (r ^ (y.2 + 1) * σ ^ (s + 1))).sum = v 0 • 0 + ∑ s ∈ range t.slots, σ ^ (s + 1) *
      (r ^ (2 * roots t + zeroed t 4 + openedIn t 5) * ∑ k ∈ range (polysPerVector t), v (nonceSlot t (γ 3) k s) • r ^ (k + 1) +
        r ^ ((checked t γ).length - openedIn t 11) * ∑ k ∈ range (openedIn t 11), v (got t γ s k).2 • r ^ (k + 1)) ∨ v 0 ≠ 0 := by
  by_cases h0 : v 0 = 0
  swap
  · exact .inr h0
  left
  let φ (x : SlotRelation) : Kp := ∑ s ∈ range t.slots, v (x.z s) • σ ^ (s + 1)
  have z0 {x : SlotRelation} (h : x.z = 0) : φ x = 0 := sum_eq_zero fun s _ => by rw [h, Pi.zero_apply, h0, zero_smul]
  have len (n) (h : n ∈ Icc 4 11) := sh.lengths.2.2.1 n h
  have quiet (n) (h4 : 4 ≤ n) (h11 : n < 11) (h6 : n ≠ 6) (j) : numbered r φ (checkedAt t γ n) j = 0 := by
    refine numbered_zero (fun x hx => z0 ?_) j
    rw [checkedAt, if_neg (by omega), if_pos h11, less, List.mem_append] at hx
    rcases hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    · split
      · rfl
      · rw [Packed.ahead, if_neg (by omega)] at hy; cases hy
    · rfl
  have e3 (j) : numbered r φ (checkedAt t γ 3) j = 0 := numbered_zero (fun x hx => z0 (by
    obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hx
    rcases List.mem_pair.1 hy with rfl | rfl <;> rfl)) j
  have e6 (j) : numbered r φ (checkedAt t γ 6) j = r ^ j * ∑ k ∈ range (polysPerVector t), r ^ (k + 1) * ∑ s ∈ range t.slots, v (nonceSlot t (γ 3) k s) • σ ^ (s + 1) := by
    have l : (leading t (γ 3) 6).length = polysPerVector t := by simp [leading, Packed.ahead]
    rw [show checkedAt t γ 6 = leading t (γ 3) 6 ++ _ from rfl, numbered_append, numbered_zero (l := List.map _ _) fun x hx => z0 (by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl), add_zero, numbered_at r φ _ j (ψ := fun k => ∑ s ∈ range t.slots, v (nonceSlot t (γ 3) k s) • σ ^ (s + 1))
        fun k hk => (by simp only [leading, List.getElem_map, List.getElem_range, φ]; rfl), l]
  have e11 (j) : numbered r φ (checkedAt t γ 11) j =
      r ^ j * ∑ k ∈ range (openedIn t 11), r ^ (k + 1) * ∑ s ∈ range t.slots, v (got t γ s k).2 • σ ^ (s + 1) := by
    rw [numbered_at r φ _ j (ψ := fun k => ∑ s ∈ range t.slots, v (got t γ s k).2 • σ ^ (s + 1)) fun k hk => (by
      simp [checkedAt, φ]), len 11 (by simp)]
  have split : checked t γ = checkedAt t γ 3 ++ checkedAt t γ 4 ++ checkedAt t γ 5 ++ checkedAt t γ 6 ++ checkedAt t γ 7 ++
      checkedAt t γ 8 ++ checkedAt t γ 9 ++ checkedAt t γ 10 ++ checkedAt t γ 11 := by simp [checked, List.range', List.append_assoc]
  have start : ((checked t γ).zipIdx.map fun y => ∑ s ∈ range t.slots, v (y.1.z s) • (r ^ (y.2 + 1) * σ ^ (s + 1))).sum = numbered r φ (checked t γ) 0 :=
    congrArg List.sum (List.map_congr_left fun y _ => by simp only [φ, mul_sum, mul_smul_comm])
  rw [start, smul_zero, zero_add]
  conv_lhs => rw [split]
  simp only [numbered_append, e3, e6, e11, quiet 4 (by omega) (by omega) (by omega), quiet 5 (by omega) (by omega) (by omega),
    quiet 7 (by omega) (by omega) (by omega), quiet 8 (by omega) (by omega) (by omega), quiet 9 (by omega) (by omega) (by omega),
    quiet 10 (by omega) (by omega) (by omega), zero_add, add_zero]
  rw [show (checked t γ).length - openedIn t 11 = (checkedAt t γ 3 ++ checkedAt t γ 4 ++ checkedAt t γ 5 ++ checkedAt t γ 6 ++
      checkedAt t γ 7 ++ checkedAt t γ 8 ++ checkedAt t γ 9 ++ checkedAt t γ 10).length by
    conv_lhs => rw [split, List.length_append, len 11 (by simp), Nat.add_sub_cancel],
    show (checkedAt t γ 3 ++ checkedAt t γ 4 ++ checkedAt t γ 5).length = 2 * roots t + zeroed t 4 + openedIn t 5 by
      rw [List.length_append, List.length_append, sh.lengths.2.1, len 4 (by simp), len 5 (by simp), shown_4, zeroed_4]]
  simp only [mul_add, sum_add_distrib, mul_sum, mul_smul_comm]
  refine congrArg₂ _ ?_ ?_ <;> rw [sum_comm] <;> exact sum_congr rfl fun s _ => sum_congr rfl fun k _ => congrArg _ (by ring)
/-- The second part, from the claims of u, the nonces and the tied values. -/
theorem second_spec (L : LayoutIs p.l t) (sh : Packed.Shaped t γ) (hrel : RelationsIs p.second (vals t i o) (spent t γ) [] false)
    (hn : Fps p.nonces.val (t.slots * polysPerVector t) fun e => eval t i o (nonceSlot t (γ 3) (e % polysPerVector t) (e / polysPerVector t)))
    (ht : Fps p.tied.val (t.slots * openedIn t 11) fun e => eval t i o (got t γ (e / openedIn t 11) (e % openedIn t 11)).2)
    {r : K} (hr : KIs r (course t γ).r₀.1) (hσ : KIs p.sigma (course t γ).σ) (count : Usize) (hc : count.val = (checked t γ).length) :
    packed.finish.Packed.second p r count ⦃ z => PartIs z.1 ((course t γ).r₀.1 ^ ((checked t γ).length + 1)) (course t γ).r₀.1
      (c₁' t (course t γ) (vals t i o)) ((plan t).k1, (plan t).k2) ∧
      KIs (z.1.claim.z.val[0]'(by simp)) (c₁' t (course t γ) (vals t i o)).z ∧
      ∃ a b c, z.2 = { p with nonces := a, tied := b, second := c } ⦄ := by
  have F := L.facts; have mx := L.max; have := F.B_le; have := F.T_le; have := F.k63; have cp := F.c_pos; have := F.K4; have cl := F.claims
  have pk := (c_le_k2 L.ok).2; have pr : 2816 * t.attempts ≤ (plan t).products := le_max_right ..
  have rt := L.small.2.2.2.2.2.1; have lb := L.b; have lr := L.roots; have lk := L.k
  have s11 : openedIn t 11 = 244 * attemptGroups t := shown_11 t
  have ln : (checked t γ).length = 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n := by
    have len (n) (h : n ∈ Icc 4 11) := sh.lengths.2.2.1 n h
    simp only [checked, List.range', List.flatMap_cons, List.flatMap_nil, List.length_append, sh.lengths.2.1, Nat.reduceAdd,
      len 4 (by simp), len 5 (by simp), len 6 (by simp), len 7 (by simp), len 8 (by simp), len 9 (by simp), len 10 (by simp), len 11 (by simp),
      show Icc 4 11 = {4, 5, 6, 7, 8, 9, 10, 11} from rfl]
    simp [add_assoc]
  have l11 : openedIn t 11 ≤ ∑ n ∈ Icc 4 11, openedIn t n := single_le_sum (f := openedIn t) (fun _ _ => Nat.zero_le _) (by simp)
  have b0 : 0 < polysPerVector t := Nat.mul_pos (by omega) (by omega)
  set ρ := (course t γ).r₀.1
  unfold packed.finish.Packed.second packed.finish.Packed.second_loop
  refine spec_bind (L.shown_spec 11#usize (by simp) (by simp)) fun last hl => ?_
  have hl : last.val = openedIn t 11 := hl
  rw [secret_new, bind_tc_ok]
  refine spec_bind (take_relations _) ?_
  rintro ⟨_, r2⟩ ⟨rfl, -⟩
  simp only [uncurry_apply_pair, Std.lift, secret_deref, secret_deref_mut, none_ok, bind_tc_ok]
  have cu := usize_cast_u64 count
  step as ⟨j, hj⟩
  refine spec_bind (k_pow hr j) fun e0 he0 => ?_
  rw [hj, cu, hc] at he0
  refine spec_bind (Eng.join_spec hrel he0 hr) fun c ⟨hc', _, cy, _⟩ => ?_
  step as ⟨j2, hj2⟩
  refine spec_bind (L.zeroed_spec 4#usize (by simp) (by simp)) fun z4 hz4 => ?_
  have : z4.val = 3 * polysPerVector t + 764 * attemptGroups t := hz4
  step as ⟨j4, hj4⟩
  refine spec_bind (L.shown_spec 5#usize (by simp) (by simp)) fun s5 hs5 => ?_
  have : s5.val = polysPerVector t + 320 * attemptGroups t := hs5.trans (shown_5 t)
  step as ⟨j6, hj6⟩
  refine spec_bind (k_pow hr _) fun a ha => ?_
  step as ⟨j8, hj8⟩
  refine spec_bind (k_pow hr _) fun b hb => ?_
  rw [usize_cast_u64, show j6.val = 2 * roots t + zeroed t 4 + openedIn t 5 by rw [hj6, hj4, hj2, lr, hz4, hs5]; rfl] at ha
  rw [usize_cast_u64, hj8, hc, hl] at hb
  let δ (s : ℕ) : Kp := ρ ^ (2 * roots t + zeroed t 4 + openedIn t 5) * ∑ k ∈ range (polysPerVector t), eval t i o (nonceSlot t (γ 3) k s) • ρ ^ (k + 1) +
    ρ ^ ((checked t γ).length - openedIn t 11) * ∑ k ∈ range (openedIn t 11), eval t i o (got t γ s k).2 • ρ ^ (k + 1)
  have cut' {v : alloc.vec.Vec U64} {w s : Usize} {m : ℕ} (hw : w.val = m) (m0 : 0 < m) (m1 : m < 2 ^ 20) (hs : s.val < t.slots) {φ : ℕ → ℕ → Fp}
      (hv : Fps v.val (t.slots * m) fun e => φ (e % m) (e / m)) {β : Type} {k : Slice U64 → Result β} {post : β → Prop}
      (hk : ∀ z : Slice U64, Fps z.val m (φ · s.val) → k z ⦃ post ⦄) : (do
        let i1 ← w * s
        let i2 ← s + 1#usize
        let i3 ← w * i2
        let z ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) v { start := i1, «end» := i3 }
        k z) ⦃ post ⦄ := by
    have : m * (s.val + 1) ≤ m * t.slots := Nat.mul_le_mul_left _ hs
    have : m * t.slots ≤ 2 ^ 20 * 63 := Nat.mul_le_mul (by omega) (by omega)
    have e1 : w.val * s.val = m * s.val := by rw [hw]
    rw [Nat.mul_succ] at *
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e3 : w.val * i2.val = m * s.val + m := by rw [hw, h2]; ring
    step as ⟨i3, h3⟩
    refine spec_bind (fps_vec_range hv i1 i3 m (by omega) (by rw [mul_comm t.slots]; omega)) fun z hz => hk z (hz.congr fun k hk => ?_)
    rw [h1, e1, Nat.mul_add_mod, Nat.mul_add_div m0, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.add_zero]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec K) => KsAre z.val k δ) (fun z : alloc.vec.Vec K => KsAre z.val t.slots δ) 0#usize p.l.k _ (by simp)
    (Tab.nil _) ?_ ?_) fun due hdue => ?_
  · intro s it it' z hs u h1
    simp only [packed.finish.Packed.second_loop.body, u, secret_deref, Std.lift, bind_tc_ok, uncurry_apply_pair]
    refine cut' lb b0 (by omega) (by omega) (φ := fun k s => eval t i o (nonceSlot t (γ 3) k s)) hn fun z1 hz1 =>
      spec_bind (weigh_k hr hz1 rfl) fun w1 hw1 => spec_bind (k_mul ha hw1) fun e1 he1 =>
      cut' hl (by omega) (by omega) (by omega) (φ := fun k s => eval t i o (got t γ s k).2) ht fun z2 hz2 =>
      spec_bind (weigh_k hr hz2 rfl) fun w2 hw2 => spec_bind (k_mul hb hw2) fun e2 he2 => spec_bind (k_add he1 he2) fun e3 he3 =>
      spec_bind (secret_push _ z e3 (by have := h1.1; omega)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, hz' ▸ Tab.push (R := KIs) h1 he3⟩
  · intro it it' z u h1
    simp only [packed.finish.Packed.second_loop.body, u, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lk ▸ h1⟩
  obtain ⟨z0, ez, hz0⟩ := hc'.z
  step as ⟨z1, hz1⟩
  have hz1 : KIs z1 _ := (by simp only [hz1, ez, List.getElem_cons_zero] : z1 = z0) ▸ hz0
  refine spec_bind (over_slots_spec hσ _ (by rwa [deref_val])) fun e2 he2 => spec_bind (k_add hz1 he2) fun e3 he3 => ?_
  step as ⟨a3, ha3⟩
  rw [pow_succ ρ (checked t γ).length, Eng.joined_scaled] at hc' he3
  have due := (due_eq sh (eval t i o) ρ (course t γ).σ).resolve_right (not_not.2 rfl)
  rw [smul_zero, zero_add] at due
  have hz : KIs e3 (c₁' t (course t γ) (vals t i o)).z := by rw [← due] at he3; exact he3
  have e0' : a3.val = [e3] := by rw [ha3, Array.set_val_eq, ez]; rfl
  refine ⟨⟨⟨(c₁' t (course t γ) (vals t i o)).z, ?_⟩, Tab.nil _, by simp, ?_, by simp⟩, by simp only [e0', List.getElem_cons_zero]; exact hz,
    _, _, _, rfl⟩
  · rw [show (fun e => if (0#usize).val ≤ e ∧ e < (0#usize).val + (alloc.vec.Vec.new K).val.length then (0 : Kp) else
      (c₁' t (course t γ) (vals t i o)).y e) = (c₁' t (course t γ) (vals t i o)).y from funext fun e => if_neg (by simp),
      pow_succ ρ (checked t γ).length]
    exact ⟨hc'.first, hc'.ratio, hc'.xs, hc'.ys, hc'.products, hc'.le, hc'.tail, hc'.tailIs, hc'.x, hc'.y, hc'.past, ⟨e3, e0', hz⟩, hc'.size⟩
  · show c.y.val.length ≤ (plan t).k1 * (plan t).k2
    rw [cy, show ((spent t γ).map (·.1.1.length)).sum = 2816 * t.attempts from sh.products.2]; omega
end Refine.Helped.Packed
