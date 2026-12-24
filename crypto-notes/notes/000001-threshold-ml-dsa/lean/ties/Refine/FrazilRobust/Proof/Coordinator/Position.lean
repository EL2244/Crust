import Refine.FrazilRobust.Proof.Coordinator.Chains
import Refine.SeedEngine.Proof.Wire.Take
/-! # One position opens -/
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
variable (g c) (got : Got) (i a : ℕ)
/-- Tags and body of a signer, its chain, its body without the cover, its terms, and the keys. -/
def partOf (j : ℕ) : Bytes := ((got.at j).drop a).take (Course.each g)
def chOf (v : Voice) : Bytes := v.chain.getD (zeros 64)
def bodyIn (x : Voice × ℕ) : Bytes := wrapped c.tale.d i (chOf x.1) ((partOf g got a x.2).drop 32)
def termsIn (x : Voice × ℕ) : List K := elementsIn ((bodyIn g c got i a x).take (32 * g.profile.t.val))
def keyIn (l : ℕ) : Bytes := kBytes (((c.voices.zip c.all).map (termsIn g c got i a)).map (·.getD l 0)).sum
def fitsAt (kind : ℕ) (x : ℕ × ℕ) : Bool := tagOf c.tale.d i x.1 kind (keyIn g c got i a x.2) = ((partOf g got a x.1).drop (16 * kind)).take 16
def fittingAt (kind : ℕ) : ℕ := setOf ((c.all.zipIdx.filter (fitsAt g c got i a kind)).map (·.1))
/-- A signer after its terms, after its key, and after its points. -/
def termed (x : Voice × ℕ) : Voice := { x.1 with terms := x.1.terms ++ [(termsIn g c got i a x, chOf x.1)] }
def keyed (l : ℕ) (x : Voice × ℕ) : Voice :=
  { termed g c got i a x with accept := keyIn g c got i a l, chain := some (chainRejected (chOf x.1) (keyIn g c got i a l)) }
def pointed (l : ℕ) (x : Voice × ℕ) : Voice := { keyed g c got i a l x with bundles := (unpackQ (bundles g.profile)
  (locked c.tale.d i x.2 (keyIn g c got i a l) ((bodyIn g c got i a x).drop (32 * g.profile.t.val)))).getD [] }
theorem position_eq : c.position g got i a = if fittingAt g c got i a 1 = c.tale.signers then
      ({ c with voices := (c.voices.zip c.all).mapIdx (pointed g c got i a) }, .passed)
    else if fittingAt g c got i a 0 = c.tale.signers then ({ c with voices := (c.voices.zip c.all).mapIdx (keyed g c got i a) }, .refused)
    else ({ c with voices := (c.voices.zip c.all).mapIdx (keyed g c got i a), shown := some (fittingAt g c got i a 0, fittingAt g c got i a 1) }, .missed) := by
  have e : c.position g got i a = ({ c with
      voices := (c.voices.zip c.all).mapIdx fun l x => { keyed g c got i a l x with
        terms := x.1.terms ++ [(((c.voices.zip c.all).map (termsIn g c got i a))[l]!, chOf x.1)]
        bundles := if fittingAt g c got i a 1 = c.tale.signers then (pointed g c got i a l x).bundles else x.1.bundles }
      shown := if ¬ fittingAt g c got i a 1 = c.tale.signers ∧ fittingAt g c got i a 0 ≠ c.tale.signers then some (fittingAt g c got i a 0, fittingAt g c got i a 1)
        else c.shown }, if fittingAt g c got i a 1 = c.tale.signers then .passed else if fittingAt g c got i a 0 = c.tale.signers then .refused else .missed) := rfl
  have v (P : Prop) [Decidable P] : ((c.voices.zip c.all).mapIdx fun l x => { keyed g c got i a l x with
        terms := x.1.terms ++ [(((c.voices.zip c.all).map (termsIn g c got i a))[l]!, chOf x.1)]
        bundles := if P then (pointed g c got i a l x).bundles else x.1.bundles }) =
      (c.voices.zip c.all).mapIdx (if P then pointed g c got i a else keyed g c got i a) := List.ext_getElem (by simp) fun l h _ => by
    rw [List.getElem_mapIdx, List.getElem_mapIdx, getElem!_pos _ l (by simpa using h), List.getElem_map]
    split <;> rfl
  rw [e, v]
  by_cases c1 : fittingAt g c got i a 1 = c.tale.signers
  · rw [if_pos c1, if_pos c1, if_pos c1, if_neg fun k => k.1 c1]
  · rw [if_neg c1, if_neg c1, if_neg c1]
    by_cases c0 : fittingAt g c got i a 0 = c.tale.signers
    · rw [if_pos c0, if_pos c0, if_neg fun k => k.2 c0]
    · rw [if_neg c0, if_neg c0, if_pos ⟨c1, c0⟩]
def outcome : coordinator.run.End → Outcome
  | .Refused => .refused | .Missed => .missed | .Passed => .passed
end
omit X in
theorem under_length (s : Tape) (x : Bytes) : (under s x).length = x.length := by simp [under, xorBytes, Mldsa.read]
omit X in
theorem cut_parts_spec (W : Words64) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (all : Slice Usize) (a n : Usize) (h32 : all.val.length ≤ 32)
    (h : ∀ j ∈ nats all.val, j < got.val.length ∧ a.val + n.val ≤ ((gotIn got.val).at j).length) :
    coordinator.run.cut got all a n ⦃ r => owned r.val = (nats all.val).map fun j => (((gotIn got.val).at j).drop a.val).take n.val ⦄ := by
  unfold coordinator.run.cut coordinator.run.cut_loop
  have M := usize_max W
  refine over_loop (nats all.val) _ (fun k (o : Strings) => owned o.val = k.map fun j => (((gotIn got.val).at j).drop a.val).take n.val) _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e ho
    simp only [coordinator.run.cut_loop.body, e, bind_tc_ok]
    have hi' : i.val < all.val.length := by simpa using hi
    step as ⟨j, hj⟩
    have ej : j.val = (nats all.val)[i.val] := by simp [hj, nats]
    obtain ⟨k1, k2⟩ := ej ▸ h _ (List.getElem_mem hi)
    step with bytes_spec got.deref j (by rwa [deref_val]) as ⟨x, hx⟩
    rw [deref_val] at hx
    rw [← hx, bytes_length] at k2
    have : a.val ≤ x.length := by simp only [Slice.length]; omega
    step as ⟨y, hy, ly⟩
    have : n.val ≤ y.length := by simp only [Slice.length] at *; omega
    step as ⟨z, hz, _⟩
    step as ⟨v, hv⟩
    have : o.val.length < Usize.max := by have := congrArg List.length ho; simp [owned] at this; omega
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by rw [ho', owned, List.map_append, List.map_append, ← ho, ← ej]; simp [owned, hv, hz, hy, List.slice, bytes_take, bytes_drop, hx]⟩
  · intro it it' o e ho
    simp only [coordinator.run.cut_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ho⟩
omit X in
theorem add_keys_spec (keys : Slice seed_engine.k.K) (terms : alloc.vec.Vec seed_engine.k.K) (h : keys.val.length ≤ terms.val.length) :
    Run.unwrap_loop ⟨0#usize, keys.len⟩ keys terms ⦃ r => elsK r.val = (elsK keys.val).mapIdx fun m y => y + (elsK terms.val).getD m 0 ⦄ := by
  unfold Run.unwrap_loop
  refine index_loop _ (fun k (s : Slice seed_engine.k.K) => elsK s.val = changedTo k (fun m y => y + (elsK terms.val).getD m 0) id (elsK keys.val))
    _ _ _ _ (by simp) (by rw [changedTo_zero, List.map_id]) ?_ ?_
  · intro i it it' s hi e hs
    simp only [Run.unwrap_loop.body, e, bind_tc_ok]
    have hi : i.val < keys.val.length := by simpa using hi
    have : i.val < s.val.length := by have := congrArg List.length hs; simp [elsK] at this; omega
    have : i.val < terms.val.length := by omega
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with SeedEngine.Proof.plusK_spec as ⟨z, hz⟩
    step as ⟨w, hw⟩
    have ex := map_at hs i.val ‹_›
    refine ⟨_, rfl, ?_⟩
    rw [changedTo_succ (by simpa [elsK] using hi), ← hs, hw, Slice.set_val_eq, elsK, List.map_set, hz, hx, ex, hy]
    simp [changedTo, elsK, this]
  · intro it it' s e hs
    simp only [Run.unwrap_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [changedTo_all (by simp [elsK])] at hs⟩
theorem unwrap_spec (W : Words64) (d : Digest) (i j : Usize) (part : Slice U8) (keys : Slice seed_engine.k.K) (hj : j.val < r.signers.val.length) {v}
    (hv : Says r.signers.val[j.val] v) (lv : v.terms.length ≤ 16) (lk : keys.val.length ≤ 32) (lp : 32 + 32 * keys.val.length ≤ part.val.length) :
    Run.unwrap r (d, i, j) part keys ⦃ r' part' keys' => let body := wrapped (bytes d.val) i.val (chOf v) ((bytes part.val).drop 32)
      let T := elementsIn (body.take (32 * keys.val.length))
      ∃ s, r' = { r with signers := r.signers.set j s } ∧ Says s { v with terms := v.terms ++ [(T, chOf v)] } ∧
        bytes part'.val = (bytes part.val).take 32 ++ body ∧ elsK keys'.val = (elsK keys.val).mapIdx fun m y => y + T.getD m 0 ⦄ := by
  unfold Run.unwrap
  have M := usize_max W
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs⟩
  have ec := unwrap_bytes s.chain (Array.repeat 64#usize 0#u8)
  rw [hs, hv.chain, ← hs, show bytes (Array.repeat 64#usize 0#u8).val = zeros 64 by decide +kernel, ← chOf] at ec
  generalize core.option.Option.unwrap_or s.chain (Array.repeat 64#usize 0#u8) = ch at ec ⊢
  step with two_tags as ⟨n, hn⟩
  have : n.val ≤ part.length := by simp only [Slice.length]; omega
  step as ⟨x, back, hx, lx, hb⟩
  step with ((Frazil.Proof.digests_holds W).2.2.2.2.2 d ch i i x x).2.2.2.2.2.1 as ⟨y, hy⟩
  rw [hx, hn, bytes_drop, ec] at hy
  have ly : y.val.length = part.val.length - 32 := by rw [← bytes_length, hy, wrapped, under_length]; simp
  have ep : (back y).val = part.val.take 32 ++ y.val := by
    rw [hb, hn, List.setSlice!, ly, Nat.min_self, List.take_of_length_le (l := y.val) ly.le, List.drop_of_length_le (by omega), List.append_nil]
  step with two_tags as ⟨n2, hn2⟩
  step with two_tags as ⟨n3, hn3⟩
  have : (32#usize).val * keys.len.val ≤ Usize.max := by simp; omega
  step as ⟨n5, hn5⟩
  have e5 : n5.val = 32 * keys.val.length := by simpa using hn5
  have : n3.val + n5.val ≤ Usize.max := by omega
  step as ⟨n6, hn6⟩
  have : n2.val ≤ n6.val ∧ n6.val ≤ (back y).length := by simp only [Slice.length, ep, List.length_append, List.length_take]; omega
  obtain ⟨_, _⟩ := this
  step as ⟨z, hz, lz⟩
  step with (((sets_holds W).2 0#usize (by simp)).2.1 z).2 as ⟨T, hT⟩
  rw [SeedEngineFirm.Proof.slice_bytes hz, ep, hn6, hn2, hn3, e5, bytes_append, List.drop_left' (by simp; omega), Nat.add_sub_cancel_left, hy] at hT
  have lT : T.val.length = keys.val.length := by
    have := congrArg List.length hT
    rw [elsK, List.length_map, elementsIn_length, List.length_take, ← hy, bytes_length] at this; omega
  step with add_keys_spec keys T lT.ge as ⟨keys', hk⟩
  step as ⟨s4, back4, hs4, hb4⟩
  have : s4.terms.val.length < Usize.max := by have := congrArg List.length hv.terms; simp at this; rw [hs4]; omega
  step as ⟨w, hw⟩
  exact ⟨{ s4 with terms := w }, by rw [hb4], { hs4 ▸ hv with terms := by simp [hw, hs4, hv.terms, hT, ec] }, by rw [ep, bytes_append, bytes_take, hy], by rw [hk, hT]⟩
theorem key_spec (W : Words64) {s v} (h : Says s v) (d : Digest) (i j : Usize) (key : seed_engine.k.K) (x : Slice U8) (hi : i.val < v.terms.length)
    (lx : 32 ≤ x.val.length) : Signer.key s (d, i, j) key x ⦃ b s' => let k := kBytes (elK key)
      b = (decide (tagOf (bytes d.val) i.val j.val 0 k = (bytes x.val).take 16), decide (tagOf (bytes d.val) i.val j.val 1 k = ((bytes x.val).drop 16).take 16)) ∧
      Says s' { v with accept := k, chain := some (chainRejected v.terms[i.val]!.2 k) } ⦄ := by
  unfold Signer.key
  have kt := kinds_val.2.2.2.2.2.2
  simp only [clear_eq, bind_tc_ok, Array.Insts.CoreCmpPartialEqSlice.eq, same_bytes]
  step with SeedEngine.Proof.encodeK_spec key (.new U8) (by have := usize_big; simp; omega) as ⟨k, hk⟩
  have hk : bytes k.deref.val = kBytes (elK key) := by simpa using hk
  step with (tags_holds W d d i j j j 0#u8).1 k.deref as ⟨a, ha⟩
  have : story.TAG.val ≤ x.length := by simp only [Slice.length]; omega
  step as ⟨y, hy, _⟩
  step with (tags_holds W d d i j j j 1#u8).1 k.deref as ⟨a1, ha1⟩
  step with two_tags as ⟨n, hn⟩
  have : story.TAG.val ≤ n.val ∧ n.val ≤ x.length := by simp only [Slice.length]; omega
  obtain ⟨_, _⟩ := this
  step as ⟨z, hz, _⟩
  have : i.val < s.terms.val.length := by simpa [← h.terms] using hi
  step as ⟨u, c, hc⟩
  step with ((Frazil.Proof.digests_holds W).2.2.2.2.2 d c i i k.deref k.deref).2.2.2.1 as ⟨e, he⟩
  rw [ha, ha1, hk, SeedEngineFirm.Proof.slice_bytes hy, SeedEngineFirm.Proof.slice_bytes hz, hn, kt]
  exact ⟨rfl, rfl, { h with accept := deref_val k ▸ hk, chain := by show some (bytes e.val) = _; rw [he, hk, ← map_at! h.terms _ this, ← hc] }⟩
theorem unlock_spec (G : Ground g t) {s v} (h : Says s v) (d : Digest) (i j : Usize) (z : Slice U8) :
    Signer.unlock s g.profile (d, i, j) z ⦃ s' _ =>
      Says s' { v with bundles := (unpackQ (bundles g.profile) (locked (bytes d.val) i.val j.val v.accept (bytes z.val))).getD [] } ⦄ := by
  unfold Signer.unlock
  have := bodyBytes_le G.served G.robust
  dsimp only
  step with ((Frazil.Proof.digests_holds G.words).2.2.2.2.2 d d i j s.accept.deref z).2.2.2.2.1 as ⟨y, hy⟩
  step with Frazil.Proof.bundles_on G.served.toTabled as ⟨n, hn⟩
  step with SeedEngine.Proof.take_residues_spec G.words y n (by omega) as ⟨o, ho⟩
  rw [hy, hn, deref_val, h.accept] at ho
  revert ho
  rcases unpackQ _ _ with _ | l <;> intro ho
  · rw [matches_err' ho]; exact (spec_ok _).2 { h with bundles := rfl }
  · obtain ⟨u, rfl, hu⟩ := matches_ok' ho
    exact (spec_ok _).2 { h with bundles := hu }

end Refine.FrazilRobust.Proof.Bureau
