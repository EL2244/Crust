import Refine.FrazilRobust.Proof.Coordinator.Read
/-! # The chains of the signers and their tags -/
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

section
omit X
variable {α γ : Type} {k : ℕ} {f : ℕ → α → γ} {f' : α → γ} {l : List α}
/-- A list whose first k places have changed. -/
def changedTo (k : ℕ) (f : ℕ → α → γ) (f' : α → γ) (l : List α) : List γ := l.mapIdx fun i x => if i < k then f i x else f' x
@[simp] theorem changedTo_length : (changedTo k f f' l).length = l.length := by simp [changedTo]
theorem changedTo_zero : changedTo (0#usize).val f f' l = l.map f' := List.ext_getElem (by simp) (by simp [changedTo])
theorem changedTo_all (h : l.length ≤ k) : changedTo k f f' l = l.mapIdx f :=
  List.ext_getElem (by simp) fun i h1 _ => by simp [changedTo, show i < k by simp at h1; omega]
theorem changedTo_at [Inhabited γ] (h : k < l.length) : (changedTo k f f' l)[k]! = f' l[k] := by simp [changedTo, h]
theorem changedTo_succ (h : k < l.length) : changedTo (k + 1) f f' l = (changedTo k f f' l).set k (f k l[k]) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [changedTo, List.getElem_mapIdx, List.getElem_set]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)
theorem changedTo_map {δ : Type} (e : γ → δ) (h : ∀ i x, e (f i x) = e (f' x)) : (changedTo k f f' l).map e = l.map (e ∘ f') :=
  List.ext_getElem (by simp) fun i _ _ => by simp only [changedTo, List.getElem_map, List.getElem_mapIdx]; split <;> simp [h]
theorem mapIdx_const : l.mapIdx (fun _ => f') = l.map f' := List.ext_getElem (by simp) (by simp)
theorem zip_fst {a : List α} {b : List γ} (h : a.length = b.length) : (a.zip b).map Prod.fst = a := List.map_fst_zip h.le
theorem same_bytes (a b : List U8) : core.cmp.sameList core.cmp.PartialEqU8 a b = ok (decide (bytes a = bytes b)) := by
  unfold core.cmp.sameList
  split
  · rw [core.cmp.listEq_lawful core.cmp.PartialEqU8 (fun x y => by simp)]; simp
  · rw [decide_eq_false fun c => ‹¬ _› (by rw [bytes_inj.1 c])]
theorem unwrap_bytes (o : Option Digest) (d : Digest) : bytes (core.option.Option.unwrap_or o d).val = (o.map (bytes ·.val)).getD (bytes d.val) := by
  cases o <;> rfl
/-- One turn of a sum of elements of K over the signers. -/
def sumBody (kind : U8) (v : alloc.vec.Vec Signer) (l : Usize) (it : Span) (key : seed_engine.k.K) : Result (ControlFlow (Span × seed_engine.k.K) seed_engine.k.K) := do
  let (o, it') ← nextOf it
  match o with
  | none => ok (.done key)
  | some j =>
    let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Signer) v j
    let i ← lift (UScalar.cast .Usize kind)
    let o1 ← Array.index_usize s.sent i
    let k ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K) o1.k l
    let key1 ← seed_engine.k.K.plus key k
    ok (.cont (it', key1))
theorem sum_spec (kind : U8) {n} (hn : (UScalar.cast .Usize kind).val = n) (h5 : n < 5) {v : alloc.vec.Vec Signer} {V} (h : List.Forall₂ IsVoice v.val V)
    (l : Usize) (hl : ∀ w ∈ V, l.val < w.sent[n]!.k.length) : loop (fun (x : Span × seed_engine.k.K) => sumBody kind v l x.1 x.2)
      (⟨0#usize, v.len⟩, seed_engine.k.K.ZERO) ⦃ r => elK r = (V.map (·.sent[n]!.k.getD l.val 0)).sum ⦄ := by
  have lv := h.length_eq
  refine over_loop V _ (fun k x => elK x = (k.map (·.sent[n]!.k.getD l.val 0)).sum) _ _ _ (by simpa using lv) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [sumBody, e, bind_tc_ok, Std.lift]
    have : i.val < v.val.length := by omega
    step as ⟨s, hs⟩
    have : (UScalar.cast .Usize kind).val < s.sent.length := by rw [hn]; simpa using h5
    step as ⟨o, ho⟩
    have k := (rel_at h i.val ‹_›).says.at _ (hs ▸ this)
    simp only [← hs, ← ho] at k
    rw [hn, getElem!_pos V _ hi] at k
    have : l.val < o.k.val.length := k.lengths.1 ▸ hl _ (List.getElem_mem _)
    step as ⟨y, hy⟩
    step with SeedEngine.Proof.plusK_spec as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hz, hx, hy, k.k_at, List.map_append, List.sum_append]; simp⟩
  · intro it it' x e hx
    simp only [sumBody, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hx⟩
theorem coin_key_spec {V} (h : List.Forall₂ IsVoice r.signers.val V) (l : Usize) (hl : ∀ w ∈ V, l.val < w.sent[1]!.k.length) :
    Run.coin_key r l ⦃ x => bytes x.val = kBytes (V.map (·.sent[1]!.k.getD l.val 0)).sum ⦄ := by
  unfold Run.coin_key Run.coin_key_loop
  refine spec_bind (sum_spec story.KEYS kinds_val.2.1 (by omega) h l hl) fun k hk => ?_
  exact spec_mono (SeedEngine.Proof.encodeK_spec k _ (by have := usize_big; simp; omega)) fun x hx => by simpa [hk] using hx
theorem keeper_key_spec (W : Words64) {V} (h : List.Forall₂ IsVoice r.signers.val V) (l n : Usize) (hn : l.val < n.val)
    (hl : ∀ w ∈ V, n.val ≤ w.sent[2]!.p.length) :
    Run.keeper_key r l n ⦃ x => bytes x.val = sixBytes (V.map fun w => w.sent[2]!.p.getD (w.sent[2]!.p.length - n.val + l.val) 0).sum ⦄ := by
  unfold Run.keeper_key Run.keeper_key_loop
  have lv := h.length_eq
  step with Large.defaultSix_spec as ⟨z, hz⟩
  refine spec_bind (over_loop V _ (fun k x => IsSix x (k.map fun w => w.sent[2]!.p.getD (w.sent[2]!.p.length - n.val + l.val) 0).sum)
    (fun x => IsSix x (V.map fun w => w.sent[2]!.p.getD (w.sent[2]!.p.length - n.val + l.val) 0).sum) _ _ (by simpa using lv) hz ?_ ?_) fun x hx => ?_
  · intro i it it' x hi e hx
    simp only [Run.keeper_key_loop.body, e, bind_tc_ok, Std.lift]
    have : i.val < r.signers.val.length := by omega
    step as ⟨s, hs⟩
    have k2 := kinds_val.2.2.1
    have : (UScalar.cast .Usize story.KEEPERS).val < s.sent.length := by rw [k2]; simp
    step as ⟨o, ho⟩
    have k := (rel_at h i.val ‹_›).says.at _ (hs ▸ this)
    simp only [← hs, ← ho] at k
    rw [k2, getElem!_pos V _ hi] at k
    have := hl _ (List.getElem_mem hi); have lp := k.lengths.2; have := o.p.property
    have : n.val ≤ o.p.len.val := by simp; omega
    step as ⟨a, ha⟩
    have ea : a.val = o.p.val.length - n.val := by simpa using ha
    have : a.val + l.val ≤ Usize.max := by omega
    step as ⟨b, hb⟩
    have : b.val < o.p.val.length := by omega
    step as ⟨y, hy⟩
    have ky := hy ▸ k.p_at _ this
    step with Large.plusSix_spec x y hx.1 ky.1 as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [List.map_append, List.sum_append, ← hx.2, List.map_singleton, List.sum_singleton, ← lp, ← ea, ← hb, ← ky.2]; exact hw⟩
  · intro it it' x e hx
    simp only [Run.keeper_key_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hx⟩
  · exact spec_mono (Large.encodeSix_spec W x _ (by simp) hx.1) fun y hy => by simpa [hx.2] using hy
/-- The chain of signer j with rank l after the keys of this message, from what all have sent and its chain before. -/
def chainOf (f : ℕ) (first : Bytes) (S : List (List Both)) (ch : Option Bytes) (l j : ℕ) : Bytes :=
  let a := ch.getD (chainStart first j (kBytes (S.map (·[1]!.k.getD l 0)).sum))
  if l ≤ f then chainKept a (sixBytes (S.map fun v => v[2]!.p.getD (v[2]!.p.length - (f + 1) + l) 0).sum) else a
def chainIn (g : Group) (c : Course) (l j : ℕ) : Bytes := chainOf g.profile.f.val c.tale.first (c.voices.map (·.sent)) c.voices[l]!.chain l j
theorem chains_eq (g : Group) (c : Course) (got : Got) : c.chains g got = { c with
    voices := (c.voices.zip c.all).mapIdx fun l x => { x.1 with chain := some (chainIn g c l x.2) }
    missed := c.missed ||| setOf ((c.all.zipIdx.filter fun x =>
      tagOf c.tale.d c.opened x.1 2 (chainIn g c x.2 x.1) ≠ ((got.at x.1).drop (c.tagAt g)).take 16).map (·.1)) } := by
  simp only [Course.chains, chainIn, chainOf, List.map_map, Function.comp_def]
end
theorem chain_spec (W : Words64) {V} (h : List.Forall₂ IsVoice r.signers.val V) (f l j : Usize) (hl : l.val < V.length) (hf : f.val ≤ 8)
    (hv : ∀ w ∈ V, l.val < w.sent[1]!.k.length ∧ f.val + 1 ≤ w.sent[2]!.p.length) :
    Run.chain r f (l, j) ⦃ x => bytes x.val = chainOf f.val (bytes r.story.first.val) (V.map (·.sent)) V[l.val]!.chain l.val j.val ⦄ := by
  unfold Run.chain chainOf
  have D := (Frazil.Proof.digests_holds W).2.2.2.2.2
  have : l.val < r.signers.val.length := h.length_eq ▸ hl
  simp only [List.map_map, Function.comp_def]
  step as ⟨s, hs⟩
  step with coin_key_spec h l fun w m => (hv w m).1 as ⟨k, hk⟩
  step with (D r.story.first r.story.first j j k.deref k.deref).2.1 as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok]
  have e := unwrap_bytes s.chain a
  rw [ha, deref_val, hk, hs, (rel_at h _ this).says.chain, ← hs] at e
  split
  · step as ⟨n, hn⟩
    step with keeper_key_spec W h l n (by scalar_tac) fun w m => hn ▸ (hv w m).2 as ⟨y, hy⟩
    refine spec_mono (D r.story.first _ j j y.deref y.deref).2.2.1 fun x hx => ?_
    rw [hx, if_pos (by scalar_tac), e, deref_val, hy, hn]
  · rw [spec_ok, if_neg (by scalar_tac), e]
theorem chains_spec (G : Ground g t) (hr : IsCourse r c) {n} (hc : FitCourse g c n True) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) (i : Usize)
    (hi : i.val = c.tagAt g) (hv : ∀ w ∈ c.voices, g.profile.t.val ≤ w.sent[1]!.k.length ∧ g.profile.f.val + 1 ≤ w.sent[2]!.p.length)
    (hl : ∀ j ∈ c.all, c.tagAt g + 16 ≤ ((gotIn got.val).at j).length) :
    Run.chains r g.profile.f got i ⦃ r' => IsCourse r' (c.chains g (gotIn got.val)) ⦄ := by
  unfold Run.chains Run.chains_loop
  have sz := hc.sizes; have lv := hr.2.1.length_eq; have lg : got.val.length = g.profile.n.val := by simpa using hg.1
  have gs := G.sizes; have M := G.max; have ⟨kc, kt⟩ := kinds_val.2.2.2.2.2
  step with members_spec as ⟨all, ha⟩
  rw [hr.reads.signers] at ha
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length ha
  step with ((tales_holds G.words).2.2 r.story).1 as ⟨d, hd⟩
  rw [hr.reads.tale] at hd
  step with opened_spec hr (by omega) as ⟨o, ho⟩
  rw [chains_eq]
  set miss := fun x : ℕ × ℕ => decide (tagOf c.tale.d c.opened x.1 2 (chainIn g c x.2 x.1) ≠ (((gotIn got.val).at x.1).drop (c.tagAt g)).take 16) with hm
  refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec Signer × U32) => List.Forall₂ IsVoice y.1.val
      (changedTo k (fun l x => { x.1 with chain := some (chainIn g c l x.2) }) (·.1) (c.voices.zip c.all)) ∧
      y.2.val = c.missed ||| setOf (((c.all.zipIdx.take k).filter miss).map (·.1)))
    (fun y : alloc.vec.Vec Signer × U32 => List.Forall₂ IsVoice y.1.val ((c.voices.zip c.all).mapIdx fun l x => { x.1 with chain := some (chainIn g c l x.2) }) ∧
      y.2.val = c.missed ||| setOf ((c.all.zipIdx.filter miss).map (·.1))) _ _ _ (by simp)
    ⟨by rw [changedTo_zero, zip_fst (by omega)]; exact hr.2.1, by simp [hr.reads.missed]⟩ ?_ ?_)
    fun y k => (spec_ok _).2 (Reads.course { hr.reads with voices := k.1, missed := k.2 })
  · rintro l it it' ⟨v, U⟩ hl' e ⟨h1, h2⟩
    have hl' : l.val < all.val.length := by simpa using hl'
    obtain ⟨l1, e1, e2, e3, e4⟩ := member_at ha hc.signers_lt _ hl'
    simp only [Run.chains_loop.body, e, bind_tc_ok, Std.lift]
    dsimp only at h1 h2
    have lz : l.val < (c.voices.zip c.all).length := by simp; omega
    have es := changedTo_map (k := l.val) (f := fun l (x : Voice × ℕ) => { x.1 with chain := some (chainIn g c l x.2) }) (f' := (·.1))
      (l := c.voices.zip c.all) Voice.sent fun _ _ => rfl
    rw [← List.map_map, zip_fst (by omega)] at es
    have ev := changedTo_at (f := fun l (x : Voice × ℕ) => { x.1 with chain := some (chainIn g c l x.2) }) (f' := (·.1)) lz
    step as ⟨j, hj⟩
    step with chain_spec (r := { r with signers := v, missed := U }) G.words h1 g.profile.f l j (by simpa using lz) (by omega) (fun w m => by
      obtain ⟨u, mu, eu⟩ := List.mem_map.1 (es ▸ List.mem_map_of_mem (f := Voice.sent) m)
      have := hv u mu
      rw [← eu]; omega) as ⟨ch, hch⟩
    rw [es, ev, List.getElem_zip, show bytes r.story.first.val = c.tale.first from congrArg Tale.first hr.reads.tale,
      ← getElem!_pos c.voices _ (by omega)] at hch
    replace hch : bytes ch.val = chainIn g c l.val j.val := hch
    step as ⟨j2, hj2⟩
    step with (tags_holds G.words d d o j2 j2 j2 story.CHAIN).1 ch.to_slice as ⟨tag, htag⟩
    step as ⟨j3, hj3⟩
    obtain ⟨rfl, rfl⟩ : j2 = j ∧ j3 = j := ⟨by rw [hj2, hj], by rw [hj3, hj]⟩
    step with bytes_spec got.deref j3 (by rw [deref_val, hj]; omega) as ⟨x, hx⟩
    rw [deref_val] at hx
    have lx := hl j3.val (hj ▸ e4)
    have := hg.at j3.val
    rw [← hx, bytes_length] at lx this
    have : i.val + story.TAG.val ≤ Usize.max := by omega
    step as ⟨i6, hi6⟩
    have : i.val ≤ i6.val ∧ i6.val ≤ x.length := by simp only [Slice.length]; omega
    obtain ⟨_, _⟩ := this
    step as ⟨y, hy, _⟩
    rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_bytes, show ∀ b, ((!·) <$> ok b : Result Bool) = ok (!b) from fun _ => bind_tc_ok .., bind_tc_ok]
    step as ⟨j4, hj4⟩
    obtain rfl : j4 = j3 := by rw [hj4, hj]
    step with flag_spec _ j4 (hj ▸ e3) as ⟨b, hb⟩
    have : l.val < v.val.length := by rw [h1.length_eq]; simpa using lz
    step as ⟨s, back, hs, hback⟩
    have ej : j4.val = c.all[l.val]'(by omega) := hj ▸ e1
    have sv := (rel_at h1 _ this).says
    rw [ev, ← hs] at sv
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [changedTo_succ lz, hback, alloc.vec.Vec.set_val_eq]
      exact rel_set h1 _ (Says.voice { sv with chain := by show some (bytes ch.val) = some _; rw [hch, List.getElem_zip, ej] })
    · rw [UScalar.val_or, h2, hb, take_step _ (by simpa [Course.all] using l1), List.filter_append, List.map_append, setOf_append, Nat.lor_assoc, htag, hd, ho, kc,
        SeedEngineFirm.Proof.slice_bytes hy, hx, hi6, kt, hi, Array.val_to_slice, hch, List.getElem_zipIdx, List.filter_singleton, ej, hm]
      simp only [Nat.add_sub_cancel_left, Nat.zero_add, decide_not]
      split <;> rename_i z
      · rw [z]; simp [setOf]
      · rw [Bool.eq_false_iff.2 z]; simp
  · rintro it it' ⟨v, U⟩ e ⟨h1, h2⟩
    simp only [Run.chains_loop.body, e, bind_tc_ok, spec_ok]
    rw [changedTo_all (by simp; omega)] at h1
    rw [List.take_of_length_le (by simp; omega)] at h2
    exact ⟨_, rfl, h1, h2⟩

end Refine.FrazilRobust.Proof.Bureau
