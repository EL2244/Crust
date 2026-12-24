import Refine.Serac.Proof.Answer.Keys
/-! # Open and Answer at the coordinator -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.NunatakCores.Proof.Sign (hold_get hold_length)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem mapM_all {α β : Type} [Inhabited β] (f : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (f x).isSome) → l.mapM f = some (l.map fun x => (f x).getD default)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    simp [List.mapM_cons, e, mapM_all f l fun a ha => h a (by simp [ha])]
theorem mapM_at {α β : Type} [Inhabited β] {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length ∧ ∀ i (h : i < l.length), f l[i] = some r[i]!
  | [], r, e => by cases e; simp
  | x :: l, r, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, e1, r', e2, rfl⟩ := e
    obtain ⟨a, b⟩ := mapM_at e2
    exact ⟨by simp [a], fun i h => by cases i with
      | zero => simpa using e1
      | succ i => simpa using b i (by simpa using h)⟩
theorem sum_places {α M : Type} [Inhabited α] [AddCommMonoid M] (g : α → M) (l : List α) :
    (l.map g).sum = ∑ j ∈ Finset.range l.length, g l[j]! := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_range_succ', ih, add_comm]

theorem drop_spec (v : alloc.vec.Vec U8) (p : Usize) (h : p.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v ⟨p⟩ ⦃ s => s.val = v.val.drop p.val ⦄ := by
  step*

/-- The 1,280 words hold these residues. -/
def HoldQ (v : List U32) (g : ℕ → Fq) : Prop := v.length = 1280 ∧ ∀ i < 1280, IsQ v[i]! (g i)

theorem unlock_spec (W : Words64) {g lock} (z : Slice U32) (vw : Array U8 64#usize) (l : Usize) (ξ : seed_engine.prime.Six × seed_engine.k.K)
    (b : Slice U8) (hz : HoldQ z.val g) (hξ : RedP ξ.1.val) (e : lockOf (bytes vw.val) l.val (twin ξ) = some lock) :
    answer.unlock z vw l ξ b ⦃ r y => r = (if (unpackQ 1280 (bytes b.val)).isSome then .Ok () else .Err .Malformed) ∧
      HoldQ y.val fun i => g i + (unpackQ 1280 (bytes b.val)).elim 0 fun s => ((s[i]! : ℕ) : Fq) - lock[i]! ⦄ := by
  unfold answer.unlock
  refine spec_bind (take_residues_spec W b _ (by rw [nonce_val]; norm_num)) fun r hr => ?_
  rw [nonce_val] at hr
  rcases Take.cases hr with ⟨rfl, c⟩ | ⟨v, s, rfl, c, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, c]
    exact (spec_ok _).2 ⟨rfl, by simpa using hz⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, c]
  have ls := Take.unpackQ_length c
  have qs : ∀ x ∈ s, x < q := by simpa using (Option.filter_eq_some_iff.1 c).2
  have lv : v.val.length = 1280 := by rw [← ls, ← show nats v.val = s from hv, nats_length]
  refine spec_bind (answerLock_spec W vw l ξ hξ e) fun k ⟨lk, hk⟩ => ?_
  have ll : lock.length = 1280 := by rw [← hold_length hk, lk]
  have en : profile.NONCE = z.len := UScalar.eq_of_val_eq (by rw [nonce_val]; simpa using hz.1.symm)
  unfold answer.unlock_loop
  rw [en]
  refine spec_bind (Gaps.slice_loop _ (fun i x => IsQ x (g i + (((s[i]! : ℕ) : Fq) - lock[i]!))) z ?_ ?_) fun y ⟨h1, h2⟩ =>
    (spec_ok _).2 ⟨rfl, h1.trans hz.1, fun i hi => h2 i (hz.1 ▸ hi)⟩
  · intro i it it' y hi e hy hs
    have hi' : i.val < 1280 := hz.1 ▸ hi
    simp only [answer.unlock_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Residue.slice_at_spec y i (by omega)) fun a ea => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec v i (by change i.val < v.val.length; omega)) fun x ex => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec k.val i (by change i.val < k.val.val.length; omega)) fun u eu => ?_
    have hx : IsQ x ((s[i.val]! : ℕ) : Fq) := Residue.isQ_of_val
      (by rw [← show nats v.val = s from hv, Residue.nats_get, ex, getElem!_pos v.val i.val (by omega)])
      (by rw [getElem!_pos s i.val (by omega)]; exact qs _ (List.getElem_mem _))
    have hu : IsQ u lock[i.val]! := by
      have := hold_get hk (i := i.val) (by omega)
      rwa [getElem!_pos k.val.val i.val (by omega), ← eu] at this
    refine spec_bind (subQ_spec x u hx hu) fun d hd => spec_bind (addQ_spec a d (ea ▸ hs ▸ hz.2 _ hi') hd) fun w hw => ?_
    refine spec_bind (Slice.update_spec y i w (by change i.val < y.val.length; omega)) fun o eo => (spec_ok _).2 ⟨w, hw, by rw [eo]⟩
  · intro it it' y e
    simp [answer.unlock_loop.body, e]

theorem answered_spec (W : Words64) {t x} (L : view.Limits) (vw : Array U8 64#usize) (reply : Slice U8) (S : U32) (kit : deposits.Both)
    (all : Slice (alloc.vec.Vec U8)) (hk : Sized kit (1 + t, 63 + t)) (hS : (members S.val).card = t) (hl : all.val.length = t)
    (e : answered (bytes vw.val) (bytes reply.val) S.val (both kit) (strings all.val) = some x) :
    answer.answered L vw reply S kit all ⦃ r => Matches (fun v z => Red v.val ∧ resQ v.val = z) r x ⦄ := by
  have big := usize_big
  have lS : (listed S.val).length = t := (Batch.Proof.listed_length _).trans hS
  have ht : t ≤ 32 := lS ▸ Batch.Proof.listed_le _
  unfold answer.answered
  refine spec_bind (second_spec vw reply) fun vw' ev => spec_bind (Batch.Proof.members_spec S) fun signers es => ?_
  have ls : signers.val.length = t := by rw [← lS, ← es, nats_length]
  have et : signers.len.val = t := by simpa using ls
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl) fun z ⟨ez, lz⟩ => ?_
  simp only [answered, lS, ← ev] at e
  refine spec_bind (first_keys_spec W signers.len kit all (by omega) (et ▸ hk) (by omega)) fun r hr => ?_
  rw [et] at hr
  rcases Take.cases hr with ⟨rfl, c⟩ | ⟨keys, κ, rfl, c, h1, h2⟩
  · rw [c] at e
    cases e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 rfl
  rw [c] at e
  have hm : ∀ m ∈ strings all.val, m.length = answerBytes t := of_decide_eq_true (Option.filter_eq_some_iff.1 c).2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨τ, e1, locks, e2, rfl⟩ := e
  subst h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (second_keys_spec W L vw' signers.deref kit keys all ht (by simpa using ls) hk h1 hl hm) fun r hr => ?_
  rw [deref_val, es, e1] at hr
  rcases Take.cases (o := some τ) hr with ⟨-, c⟩ | ⟨twins, _, rfl, ⟨⟩, h3, h4⟩
  · cases c
  obtain ⟨lo, ho⟩ := mapM_at e2
  rw [List.length_zipIdx, lS] at lo
  clear hr c e1 e2 hk
  simp only [bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by change 6 * signers.len.val ≤ _; omega)) fun a ea => ?_
  have ea : a.val = 6 * t := et ▸ ea
  refine spec_bind (bytes49_spec W a (by omega)) fun n en => ?_
  have en : n.val = bothBytes (t, 0) := by simp [bothBytes, en, ea]
  have b1 : answerBytes t = bothBytes (t, 0) + 32 * t + 3680 := by simp [answerBytes, bothBytes]
  have b2 : bothBytes (t, 0) < 2 ^ 20 := by simp [bothBytes]; omega
  refine spec_bind (Usize.mul_spec (by change 32 * signers.len.val ≤ _; omega)) fun i ei => ?_
  have ei : i.val = 32 * t := et ▸ ei
  refine spec_bind (Usize.add_spec (by omega)) fun p ep => ?_
  have ep : p.val = bothBytes (t, 0) + 32 * t := by omega
  let part (j : ℕ) := unpackQ 1280 ((strings all.val)[j]!.drop (bothBytes (t, 0) + 32 * t))
  let term (j i : ℕ) : Fq := (part j).elim 0 fun s => ((s[i]! : ℕ) : Fq) - (locks[j]!)[i]!
  have la : (strings all.val).length = t := by simp [strings, hl]
  unfold answer.answered_loop
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec U32 × Bool) => HoldQ s.1.val (fun i => ∑ a ∈ Finset.range j, term a i) ∧
    (s.2 = true ↔ ∀ a < j, (part a).isSome)) (fun s => HoldQ s.1.val (fun i => ∑ a ∈ Finset.range t, term a i) ∧
    (s.2 = true ↔ ∀ a < t, (part a).isSome)) _ _ _ (by simp) ⟨⟨lz.trans nonce_val, fun i hi => ?_⟩, by simp⟩ ?_ ?_) ?_
  · have : z.val[i]! = 0#u32 := by rw [ez, nonce_val, getElem!_pos _ i (by rwa [List.length_replicate]), List.getElem_replicate]
    rw [this]
    exact ⟨by decide, by simp [res]⟩
  · rintro j it it' ⟨y, g⟩ hj e ⟨hy, hg⟩
    have hj : j.val < t := by omega
    simp only [answer.answered_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec signers j (by change j.val < signers.val.length; omega)) fun l el => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec keys.p j (by change j.val < keys.p.val.length; have := h1.1; omega)) fun u eu => ?_
    refine spec_bind (alloc.vec.Vec.index_usize_spec twins.k j (by change j.val < twins.k.val.length; have := h3.2.1; omega)) fun w ew => ?_
    refine spec_bind (Slice.index_usize_spec all j (by change j.val < all.val.length; omega)) fun v ev' => ?_
    have sv : (strings all.val)[j.val]! = bytes v.val := by rw [getElem!_pos _ j.val (by omega), ev']; simp [strings]
    have lv : v.val.length = answerBytes t := by
      simpa [bytes] using hm (bytes v.val) (List.mem_map.2 ⟨v, ev' ▸ List.getElem_mem _, rfl⟩)
    refine spec_bind (drop_spec v p (by omega)) fun s es' => ?_
    have hu : IsSix u (both keys).p[j.val]! := by
      have := h1.atP (i := j.val) hj
      rwa [getElem!_pos keys.p.val j.val (by have := h1.1; omega), ← eu] at this
    have hw : elK w = τ.k[j.val]! := by
      have := h3.atK (i := j.val) hj
      rwa [getElem!_pos twins.k.val j.val (by have := h3.2.1; omega), ← ew, h4] at this
    have el : l.val = (listed S.val)[j.val]'(by omega) := by simp only [← es, nats, List.getElem_map, el]
    have lock : lockOf (bytes vw'.val) l.val (twin (u, w)) = some locks[j.val]! := by
      have := ho j.val (by simpa [lS] using hj)
      simp only [List.getElem_zipIdx, Nat.zero_add] at this
      rw [el, twin, hu.2, hw, this]
    refine spec_bind (unlock_spec W y.slice vw' l (u, w) s hy hu.1 lock) fun ⟨r, y'⟩ ⟨er, hy'⟩ => ?_
    have ep' : unpackQ 1280 (bytes s.val) = part j.val := by simp only [part, sv, es', ep, bytes, List.map_drop]
    dsimp only at er hy' hg
    rw [ep'] at er hy'
    refine spec_bind (Pₘ := fun b => b = (part j.val).isSome) (by rw [er]; cases part j.val <;> simp [core.result.Result.is_ok]) fun b eb => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp only [Finset.sum_range_succ]; exact hy', ?_⟩
    simp only [Bool.and_eq_true, hg, eb, Nat.forall_lt_succ_right]
  · rintro it it' ⟨y, g⟩ e h
    simp only [answer.answered_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, et ▸ h⟩
  rintro ⟨y, g⟩ ⟨hy, hg⟩
  simp only [uncurry_apply_pair]
  dsimp only at hy hg
  split <;> rename_i c
  · have good := hg.1 c
    have each : ∀ m ∈ strings all.val, (unpackQ 1280 (m.drop (bothBytes (t, 0) + 32 * t))).isSome := fun m hm => by
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hm
      have := good a (by omega)
      rwa [show part a = unpackQ 1280 _ from by simp only [part]; rw [getElem!_pos _ a ha]] at this
    rw [mapM_all _ _ each]
    refine (spec_ok _).2 ⟨fun a ha => ?_, List.ext_getElem (by simp [resQ, hy.1]) fun a h1 h2 => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem ha
      have := (hy.2 b (hy.1 ▸ hb)).1
      rwa [getElem!_pos y.val b hb] at this
    · have ha : a < 1280 := by simpa using h2
      have := (hy.2 a ha).2
      rw [getElem!_pos y.val a (hy.1 ▸ ha)] at this
      simp only [resQ, List.getElem_map, List.getElem_range, this, List.map_map]
      rw [sum_places, sum_places, la, lo, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 (good j (Finset.mem_range.1 hj))
      simp only [term, es, Option.elim_some, Function.comp, show unpackQ 1280 _ = some s from es, Option.getD_some]
  · have : ¬ ∀ a < t, (part a).isSome := fun h => c (hg.2 h)
    push Not at this
    obtain ⟨a, ha, no⟩ := this
    refine (spec_ok _).2 (Take.refuse ?_)
    rw [Take.mapM_none _ _ (x := (strings all.val)[a]!) (by rw [getElem!_pos _ a (by omega)]; exact List.getElem_mem _)
      (by simpa [part] using no)]
    rfl

theorem opens_holds : Serac.Opens := fun W _ kit all hk =>
  ⟨fun w _ _ D pool nonce hw hD h1 h3 => opened_spec W w D pool kit nonce all hw hD h1 hk h3,
    fun L vw reply S _ hS hl e => answered_spec W L vw reply S kit all hk hS hl e⟩

end Refine.Serac.Proof
