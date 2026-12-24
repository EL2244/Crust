import Refine.FrazilRobust.Proof.Coordinator.Voices
import Refine.FrazilRobust.Proof.Story
import Refine.FrazilRobust.Proof.Audit
import Refine.Frazil.Proof.Coordinator.Signature
/-! # What the coordinator reads of a list -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem opened_spec (hr : IsCourse r c) (hv : 0 < c.voices.length) : Run.opened r ⦃ n => n.val = c.opened ⦄ := by
  unfold Run.opened
  have := hr.2.1.length_eq
  step as ⟨s, hs⟩
  rw [Course.opened, ← (rel_at hr.2.1 0 (by omega)).says.terms, hs]; simp
omit X in
theorem torn_spec (hr : IsCourse r c) (hv : c.all.length = c.voices.length) : Run.torn r ⦃ U => U.val = c.torn ⦄ := by
  unfold Run.torn Run.torn_loop Course.torn
  have := hr.2.1.length_eq
  step with members_spec as ⟨all, ha⟩
  rw [hr.reads.signers] at ha
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length ha
  refine over_loop (c.all.zip c.voices) _ (fun l (U : U32) => U.val = setOf ((l.filter (·.2.bundles = [])).map (·.1))) _ _ _ (by simp; omega) rfl ?_ ?_
  · intro i it it' U hi e hU
    simp only [Run.torn_loop.body, e, bind_tc_ok, Std.lift]
    have hi' : i.val < all.val.length := by simp at hi; omega
    obtain ⟨_, e1, -, e2, -⟩ := member_at ha (hr.reads.signers ▸ r.story.signers.hBounds) _ hi'
    step as ⟨s, hs⟩
    step as ⟨b, hb⟩
    step as ⟨j, hj⟩
    step with flag_spec b j (hj ▸ e2) as ⟨f, hf⟩
    have k := (rel_at hr.2.1 i.val (by omega)).says.bundles
    rw [getElem!_pos c.voices _ (by omega), ← hs] at k
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, hU, hf, hb, List.filter_append, List.map_append, setOf_append, List.getElem_zip, List.filter_singleton, ← k, hj, e1]
    cases s.bundles.val <;> simp [nats, setOf, Course.all]
  · intro it it' U e hU
    simp only [Run.torn_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hU⟩
omit X in
/-- The counts of open elements are small. -/
theorem sheaves_small (hg : Robust g.profile) (hc : Ended g c) : ((c.tale.sheaves g.profile c.opened).map (·.count + 1)).sum < 2 ^ 12 := by
  have := robust_sizes hg; have := hc.1.sizes
  have k := small_steps (p := g.profile) (y := c.tale) (h := c.opened) (by omega) c.tale.steps.zipIdx
  have e1 : (c.tale.steps.zipIdx.map (·.1.released)).sum = c.tale.released := by
    rw [Tale.released, Tale.releasedIn, List.take_length]; conv_rhs => rw [← List.zipIdx_map_fst 0 c.tale.steps, List.map_map]
    rfl
  have e2 : (c.tale.steps.zipIdx.map (·.1.masked)).sum = c.tale.masked := by
    rw [Tale.masked, Tale.maskedIn, List.take_length]; conv_rhs => rw [← List.zipIdx_map_fst 0 c.tale.steps, List.map_map]
    rfl
  rw [e1, e2, List.length_zipIdx] at k
  rw [sheaves_eq, List.map_cons, List.sum_cons]
  dsimp only at *
  omega
omit X in
/-- The elements of a group, after a earlier ones of its kind. -/
def bunchOf (v : Voice) (b : Sheaf) (a : ℕ) : Both :=
  if b.kind = 3 then ⟨v.terms[b.position]!.1, []⟩ else ⟨v.sent[b.kind]!.k, (v.sent[b.kind]!.p.drop a).take b.count⟩
theorem open_bunch_spec (W : Words64) {s v f} (h : Says s v) (hf : Counts v f) (b : story.Bunch) (i : Usize) {o y} (ho : IsBoth o y)
    (hy : y.k.length + y.p.length < 2 ^ 20) (hk : b.kind.val < 5) (h3 : b.kind.val = 3 → b.position.val < v.terms.length ∧
      v.terms[b.position.val]!.1.length ≤ b.count.val) (hp : OverP b.kind.val → i.val + b.count.val ≤ f b.kind.val)
    (hn : ¬ OverP b.kind.val → f b.kind.val ≤ b.count.val) (hs : f b.kind.val + b.count.val < 2 ^ 20) :
    Signer.open_bunch s b i o ⦃ r => let z := bunchOf v (sheaf b) i.val; IsBoth r (y ++ z) ∧ z.k.length + z.p.length ≤ b.count.val ⦄ := by
  unfold Signer.open_bunch bunchOf sheaf
  have M := usize_max W
  have := ho.lengths; have kb := kinds_val.2.2.2.2.1
  dsimp only
  split
  · have e : b.kind.val = 3 := by rw [‹b.kind = _›, kb]
    have l : s.terms.val.length = v.terms.length := by simp [← h.terms]
    obtain ⟨p1, p2⟩ := h3 e
    step as ⟨u, d, hu⟩
    have k : elsK u.val = v.terms[b.position.val]!.1 := by rw [← map_at! h.terms _ (by omega), ← hu]
    have : u.val.length ≤ b.count.val := by rw [← k] at p2; simpa [elsK] using p2
    step with extend_k o.k u.deref (by rw [deref_val]; omega) as ⟨w, hw⟩
    rw [if_pos e]
    exact ⟨⟨by rw [← k, ← ho.1, both, hw, deref_val, elsK, List.map_append]; show _ = Both.mk _ (_ ++ []); rw [List.append_nil]; rfl, ho.2⟩, by simpa using p2⟩
  · have e : b.kind.val ≠ 3 := fun c => ‹¬ _› (UScalar.eq_of_val_eq (c.trans kb.symm))
    simp only [Std.lift, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu : IsBoth u v.sent[b.kind.val]! := by simpa [hu] using h.at b.kind.val (by simpa using hk)
    have a1 := hf.k hk; have a2 := hf.p hk
    refine spec_mono ((((opens_holds W).2.2.2.1 o y ho (by omega)).2 u _ hu (by split_ifs at a1 a2 <;> omega)).2 b i fun c => by
      rw [a2, if_pos c]; exact hp c) fun r hr => ?_
    rw [if_neg e]
    by_cases c : OverP b.kind.val <;> simp only [c, if_true, if_false, List.length_eq_zero_iff] at hr a1 a2
    · rw [a1]; exact ⟨hr, by simp⟩
    · rw [a2]; exact ⟨by simpa using hr, by rw [a1]; simpa using hn c⟩
/-- The open elements of a signer at the count of opened positions. -/
theorem open_spec (G : Ground g t) (hr : IsCourse r c) (hc : Ended g c) (z : Slice story.Bunch)
    (hz : z.val.map sheaf = c.tale.sheaves g.profile c.opened) (j : Usize) (hj : j.val < c.voices.length) :
    Run.open r z j ⦃ o => let y := c.elements g c.opened c.voices[j.val]!; IsBoth o y ∧ y.k.length + y.p.length < 2 ^ 12 ⦄ := by
  unfold Run.open Run.open_loop Course.elements
  have M := G.max
  have := hr.2.1.length_eq
  obtain ⟨v1, v2, v3⟩ := hc.1.voice (get_mem hj)
  have hs := (rel_at hr.2.1 j.val (by omega)).says
  have small := sheaves_small G.robust hc
  obtain ⟨f0, f1, -, f3, -⟩ := sentBy_forms (p := g.profile) (y := c.tale) le_rfl
  simp only [if_true] at v3
  have hjr : j.val < r.signers.val.length := by omega
  have kinds := fun b => sheaf_kind (p := g.profile) (y := c.tale) (h := c.opened) (b := b)
  have whole := fun k => sentBy_all (p := g.profile) (y := c.tale) (h := c.opened) (k := k)
  generalize c.voices[j.val]! = v at *
  generalize c.tale.sheaves g.profile c.opened = Z at *
  generalize sentBy g.profile c.tale c.tale.steps.length = f at *
  have lz : z.val.length = Z.length := by simp [← hz]
  have o0 : story.Open.Insts.CoreDefaultDefault.default ⦃ o => IsBoth o ⟨[], []⟩ ⦄ := by
    simp [story.Open.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, IsBoth, both, elsK, elsSix, RedSix]
  step with o0 as ⟨o, ho⟩
  refine index_loop _ (fun k (x : story.Open × Array Usize 5#usize) =>
    let y := ((Z.mapIdx fun i b => bunchOf v b (countIn (Z.take i) b.kind)).take k).foldl (· ++ ·) ⟨[], []⟩
    IsBoth x.1 y ∧ y.k.length + y.p.length ≤ ((Z.take k).map (·.count + 1)).sum ∧ ∀ κ (h : κ < x.2.val.length), x.2.val[κ].val = countIn (Z.take k) κ)
    _ _ _ _ (by simp) ⟨ho, by simp, fun κ h => by
      have : κ < 5 := by simpa using h
      interval_cases κ <;> rfl⟩ ?_ ?_
  · rintro i it it' ⟨o, at'⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < z.val.length := by simpa using hi
    simp only [Run.open_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨b, hb⟩
    have eb : sheaf b = Z[i.val] := hb ▸ map_at hz _ hi
    have ek : Z[i.val].kind = b.kind.val := by rw [← eb]; rfl
    have ec : Z[i.val].count = b.count.val := by rw [← eb]; rfl
    obtain ⟨k1, k2, k3, k4⟩ := kinds _ (eb ▸ List.getElem_mem _ : sheaf b ∈ Z)
    simp only [sheaf] at k1 k2 k3 k4
    have le1 : ((Z.take (i.val + 1)).map (·.count + 1)).sum ≤ (Z.map (·.count + 1)).sum :=
      ((List.take_sublist ..).map _).sum_le_sum (by simp)
    have nx (κ) : countIn (Z.take (i.val + 1)) κ = countIn (Z.take i.val) κ + if b.kind.val = κ then b.count.val else 0 := by
      rw [take_step _ (by omega), countIn_append, countIn_cons, ek, ec]; simp
    have tk := countIn_take (k := b.kind.val) Z (i.val + 1)
    have tl := countIn_le (k := b.kind.val) Z
    have al : b.kind.val ≠ 3 → countIn Z b.kind.val = _ := whole _
    have iz : i.val < Z.length := by omega
    rw [take_step Z iz, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ec] at le1
    have nk : countIn (Z.take (i.val + 1)) b.kind.val = _ + b.count.val := (nx _).trans (congrArg _ (if_pos rfl))
    step as ⟨s, es⟩
    step as ⟨b1, hb1⟩
    obtain rfl : b1 = b := by rw [hb1, hb]
    have kc : (UScalar.cast .Usize b1.kind).val = b1.kind.val := by simp
    have kl : (UScalar.cast .Usize b1.kind).val < at'.length := by rw [kc]; simpa using k1
    step as ⟨a, ha⟩
    have ea : a.val = countIn (Z.take i.val) b1.kind.val := by rw [ha, h3, kc]
    step with open_bunch_spec G.words (es ▸ hs) v3 b1 a h1 (by omega) k1 (fun c => ⟨by rw [v1]; exact k4 c,
      by rw [v2 _ (get_mem (by rw [v1]; exact k4 c)), k3 (.inr c)]⟩) (fun c => by rw [← al (by rcases c with c | c <;> omega)]; omega)
      (fun c => by
        have : b1.kind.val = 0 ∨ b1.kind.val = 1 ∨ b1.kind.val = 3 := by unfold OverP at c; omega
        rcases this with e | e | e <;> rw [e] <;> simp only [f0, f1, f3] <;> [omega; (split <;> omega); omega])
      (by by_cases c : b1.kind.val = 3; · rw [c, f3]; omega
          rw [← al c]; omega) as ⟨o1, g1, g2⟩
    step as ⟨b2, hb2⟩
    obtain rfl : b2 = b1 := by rw [hb2, hb]
    step as ⟨a2, ha2⟩
    obtain rfl : a2 = a := by rw [ha2, ha]
    have : a2.val + b2.count.val ≤ Usize.max := by omega
    step as ⟨a3, ha3⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [take_step _ (by simp; omega), List.foldl_concat, List.getElem_mapIdx, ← eb, take_step Z (by omega), List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ec, ← take_step Z (by omega), show (sheaf b2).kind = b2.kind.val from rfl, ← ea]
    refine ⟨g1, by simp only [both_k, both_p, List.length_append]; omega, fun κ hκ => ?_⟩
    simp only [hw, Array.set_val_eq, List.getElem_set, nx, kc]
    split_ifs with c
    · rw [ha3, ea, c]
    · exact h3 ..
  · rintro it it' ⟨o, at'⟩ e ⟨h1, h2, -⟩
    simp only [Run.open_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp [lz])] at h1 h2
    rw [List.take_of_length_le (by simp [lz])] at h2
    exact ⟨_, rfl, h1, h2.trans_lt small⟩
open Refine.Mldsa (vq vi AllRed) in open Desk.Proof (cell cell_set cell_pair below_at) in
theorem signature_spec (G : Ground g t) (h : IsOffice g t B C O) (hr : IsCourse r c) (hc : HasPassed g c) (v : Slice U32) {z : Vec 5 Fq}
    (hz : Below q v.val z) : coordinator.run.Coordinator.signature C r v ⦃ σ => σ.map (bytes ·.val) = c.signature g z ⦄ := by
  obtain ⟨-, -, -, -, hkey⟩ := h.fixed
  have hset : C.verifier.set = .MlDsa65 := by
    have l := hkey.1
    rw [bytes_length, G.group.pk.1] at l
    revert l; cases C.verifier.set <;> first | exact fun _ => rfl | exact fun l => absurd l (by decide)
  have sz := hc.1.1.sizes; have o1 := hc.1.2; have o2 := hc.2.1; have := G.sizes; have lp := hr.1.length_eq
  obtain ⟨lz, gz⟩ := below_at hz
  have le : r.e.val.length = 1280 := by rw [← hc.2.2.1.1, ← hr.reads.e, nats_length]
  have ge (i) (hi : i < r.e.val.length) : r.e.val[i].val < q ∧ r.e.val[i].val = c.e[i]! :=
    ⟨hc.2.2.1.2 _ (hr.reads.e ▸ List.mem_map_of_mem (List.getElem_mem _)), map_at! hr.reads.e i hi⟩
  unfold coordinator.run.Coordinator.signature Course.signature
  step as ⟨n, hn⟩
  step as ⟨out, ho⟩
  step with opened_spec hr (by omega) as ⟨k, hk⟩
  step as ⟨k1, hk1⟩
  have : k1.val < r.picks.val.length := by omega
  step as ⟨y, ey⟩
  have hy := (List.forall₂_iff_get.1 hr.1).2 k1.val this (lp ▸ this)
  rw [← hk, ← hk1, List.getElem?_eq_getElem (lp ▸ this), Option.bind_some, ← hr.reads.mu]
  simp only [List.get_eq_getElem, ← ey] at hy
  generalize c.picks[k1.val] = Y at hy ⊢
  obtain ⟨ls, gs⟩ := below_at hy.1
  obtain ⟨lw, gw⟩ := below_at hy.2.2.1
  generalize hZ : z + asVec c.e = Z
  clear sz ey this
  step with Frazil.Proof.places_spec 0#usize (by simp) as ⟨i, hi⟩
  have hi : i.val = 1280 := hi
  refine spec_bind (?_ : _ ⦃ (fun x : Std.Array Mldsa.Poly 5#usize × frazil.view.Picked => x.2 = y ∧
    ∀ j (hj : j < 1280), (cell x.1.val j).val = ((Z + Y.shift) ⟨j, hj⟩).val) ⦄) ?_
  · unfold coordinator.run.Coordinator.signature_loop0
    refine index_loop _ (fun k s => ∀ j (hj : j < 1280), j < k → (cell s.val j).val = ((Z + Y.shift) ⟨j, hj⟩).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [coordinator.run.Coordinator.signature_loop0.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨x, hx⟩
      have eu : u.val = (z ⟨k.val, by omega⟩).val := by rw [hu]; exact gz _ _ _
      obtain ⟨xq, ex⟩ := hx ▸ ge k.val (by omega)
      step with Mldsa.add_spec u x (eu ▸ ZMod.val_lt _) xq as ⟨u', hu0, hu'⟩
      step as ⟨v, hv⟩
      have ev : v.val = (Y.shift ⟨k.val, by omega⟩).val := by rw [hv]; exact gs _ _ _
      step with Mldsa.add_spec u' v hu0 (ev ▸ ZMod.val_lt _) as ⟨w, hw0, hw⟩
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c; rw [← ZMod.val_cast_of_lt hw0, hw, hu', eu, ev, ex, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hZ]; rfl
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [coordinator.run.Coordinator.signature_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, fun j hj => hs j hj (by omega)⟩
  rintro ⟨sum, y1⟩ ⟨ey, hsum⟩
  dsimp only at ey hsum ⊢
  subst y1
  step with Frazil.Proof.places_spec 1#usize (by simp) as ⟨i', hi'⟩
  have hi' : i'.val = 1536 := hi'
  refine spec_bind (?_ : _ ⦃ (fun x : Std.Array Mldsa.Poly 6#usize × frazil.view.Picked => x.2 = y ∧
    ∀ j (hj : j < 1536), (cell x.1.val j).val = (Y.w₁ ⟨j, hj⟩).val) ⦄) ?_
  · unfold coordinator.run.Coordinator.signature_loop1
    refine index_loop _ (fun k s => ∀ j (hj : j < 1536), j < k → (cell s.val j).val = (Y.w₁ ⟨j, hj⟩).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' s hk e hs
      simp only [coordinator.run.Coordinator.signature_loop1.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      have eu : u.val = (Y.w₁ ⟨k.val, by omega⟩).val := by rw [hu]; exact gw _ _ _
      step as ⟨r, hr⟩
      step as ⟨t, ht⟩
      step as ⟨a, back, ha, hb⟩
      step as ⟨w, hw⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, fun j hj hjk => ?_⟩
      rw [hb, ha', ha, cell_set s r t w k.val j hr ht]
      split_ifs with c
      · subst c; rw [← eu]; scalar_tac
      · exact hs j hj (by omega)
    · intro it it' s e hs
      simp only [coordinator.run.Coordinator.signature_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, fun j hj => hs j hj (by omega)⟩
  rintro ⟨high, y1⟩ ⟨ey, hhigh⟩
  dsimp only at ey hhigh ⊢
  subst y1
  have e1 : vq sum.val 5 = Fips204.ofVec (Z + Y.shift) := by
    ext i hi k hk
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vq, Mldsa.rq, Fips204.ofVec, Vector.getElem_ofFn, this, ZMod.natCast_zmod_val]
  have e2 : vi high.val 6 = Fips204.ofVec fun i => ((Y.w₁ i).val : ℤ) := by
    ext i hi k hk
    have := hhigh _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 6), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    simp only [vi, Mldsa.ri, Fips204.ofVec, Vector.getElem_ofFn, this]
  have red : AllRed sum.val 5 := ⟨by simp, fun i hi k hk => by
    have := hsum _ (finProdFinEquiv ((⟨i, hi⟩ : Fin 5), (⟨k, hk⟩ : Fin 256))).isLt
    rw [cell_pair] at this
    exact this ▸ ZMod.val_lt _⟩
  have ct : (bytes y.pick.ctilde.val).take 48 = Y.pick.ct := by rw [List.take_of_length_le (by simp [bytes]), hy.2.2.2.1]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have asm := Mldsa.assemble_total C.verifier y.pick.ctilde.to_slice sum.to_slice high.to_slice out.slice hkey
  have ver := fun s => Mldsa.verify_mu_spec C.verifier r.mu s hkey
  revert asm ver
  generalize C.verifier = key at hset
  obtain ⟨set, ka, kt, ktr⟩ := key
  dsimp only at hset
  subst hset
  intro asm ver
  refine spec_bind asm ?_
  rintro ⟨good, s⟩ ⟨g1, -, g3⟩
  simp only [Mldsa.par, Array.val_to_slice] at g1 g3 ver
  change (_ ↔ _ ∧ _ ∧ _ ∧ _ ∧ (Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6)).isSome) at g1
  change (_ → Fips204.assemble Fips204.ml65 _ _ _ ((bytes y.pick.ctilde.val).take 48) (vq sum.val 5) (vi high.val 6) = _) at g3
  rw [ct, e1, e2] at g1 g3
  clear asm
  unfold Desk.signature
  show (if good = true then _ else _ : Result _) ⦃ _ ⦄
  split
  · rw [g3 ‹_›]
    step with ver as ⟨v, hv⟩
    rw [deref_val] at hv
    split <;> rw [spec_ok]
    · rw [Option.filter_some, if_pos (by simpa using hv.1 ‹_›)]; rfl
    · rw [Option.filter_some, if_neg (by simpa using mt hv.2 ‹_›)]; rfl
  · rw [spec_ok]
    have := mt g1.2 ‹_›
    rcases e : Fips204.assemble Fips204.ml65 _ _ _ Y.pick.ct _ _ with _ | x
    · rfl
    · refine absurd ⟨by simp, ?_, red, by simp, by rw [e]; rfl⟩ this
      show out.val.length = _
      rw [ho, List.length_replicate]; exact hn

end Refine.FrazilRobust.Proof.Bureau
