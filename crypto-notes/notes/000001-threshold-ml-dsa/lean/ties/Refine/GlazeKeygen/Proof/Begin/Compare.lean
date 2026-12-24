import Refine.GlazeKeygen.Proof.Begin.Start
/-! # Round 2 -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen ControlFlow
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left run_bind run_need run_orElse run_pure run_done branch_ok branch_err residual_err)
open Refine.Pingo.Kg (Hx Has links padded take_at cut_slice nats_get hashed_length finish_spec digest32_spec digest64_spec)
open pingo (Abort)
open List (range)
open Refine.Pingo (take need orElse done_spec reader_new_spec)

/-- A call on a run and a reader computes p. -/
def Taking {α β : Type} (R : α → run.KeyGen → β → Prop) (x : Result (core.result.Result α Abort × run.KeyGen × pingo.wire.Reader)) (p : P β)
    (m : Bytes) : Prop :=
  Runs x (p m).run fun a y => match a.1, y with
    | .Ok u, .ok v => R u a.2.1 v.1 ∧ Left a.2.2 v.2
    | .Err e, .error e' => e = e'
    | _, _ => False
theorem Taking.bind {α β γ δ : Type} {R : α → run.KeyGen → β → Prop} {x p m} (h : Taking R x p m) {f : _ → Result γ}
    {g : Except Abort (β × Bytes) → Option δ} {Q : γ → δ → Prop}
    (ok : ∀ u k r v m', R u k v → Left r m' → Runs (f (.Ok u, k, r)) (g (.ok (v, m'))) Q)
    (err : ∀ e k r, Runs (f (.Err e, k, r)) (g (.error e)) Q) : Runs (x >>= f) ((p m).run >>= g) Q := by
  refine Runs.bind h ?_
  rintro ⟨u | e, k, r⟩ (e' | ⟨v, m'⟩) - q
  · exact q.elim
  · exact ok _ _ _ _ _ q.1 q.2
  · cases (show e = e' from q); exact err ..
  · exact q.elim
def unsealed (C : Crypto) (r : Run) (listed : Bytes) (y : (ℕ → Bytes) × List (Bytes × Bytes)) (j : ℕ) : P ((ℕ → Bytes) × List (Bytes × Bytes)) := do
  let mine := r.k.held.filter (r.k.c.dealer · = j)
  let ct ← take 1568
  let sealed ← take (32 * mine.length)
  let ss ← orElse .Malformed (C.decaps (hashed "glaze/enrol-kem" r.lasting 64) ct)
  let x := Run.keyed r.s.did j r.k.i (slice listed 64 j) (ct, ss)
  need ((← take 32) = hashed "glaze/key-tag" (x ++ sealed) 32) .Test
  let plain := Pingo.xor sealed (hashed "glaze/key-pad" x sealed.length)
  pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else y.1 H, y.2 ++ [(ct, ss)])
def withSeed (r : Run) (f : ℕ → Bytes) : Run := { r with k := { r.k with seed := f } }
theorem places_idx {k : Held} (nd : k.held.Nodup) (j m : ℕ) (hm : m < k.held.length) :
    (k.held[m]! ∈ k.held.filter (k.c.dealer · = j) ↔ m ∈ k.places j) ∧
    (m ∈ k.places j → (k.held.filter (k.c.dealer · = j)).idxOf k.held[m]! = (k.places j).idxOf m) := by
  refine ⟨by simp [-List.getElem!_eq_getElem?_getD, mem_places, hm, Pingo.Sto.bang_mem hm], fun h => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem h
  have n2 := nd.filter (k.c.dealer · = j)
  rw [← places_map] at n2 ⊢
  rw [(places_nodup k j).idxOf_getElem, ← List.getElem_map (k.held[·]!) (h := by simpa using ht), n2.idxOf_getElem]

variable [pingo.Keys] (hw : Words64)
include hw
theorem uncover_spec {k : Held} (L : k.held.length ≤ 2 ^ 20) (nd : k.held.Nodup) (hl : ∀ H ∈ k.held, (k.seed H).length = 32) (j : ℕ) (sealed : Slice U8)
    (places : Slice Usize) (hp : nats places.val = k.places j) (ls : sealed.val.length = 32 * (k.places j).length) (seeds : Slice U8)
    (hs : bytes seeds.val = k.seeds) (pad f) (hg : Gives pad f 0) : run.uncover pad sealed places seeds ⦃ _ v => let mine := k.held.filter (k.c.dealer · = j)
      let g := fun H => if H ∈ mine then slice (padded f (bytes sealed.val)) 32 (mine.idxOf H) else k.seed H
      bytes v.val = k.held.flatMap g ∧ ∀ H ∈ k.held, (g H).length = 32 ⦄ := by
  have := Pingo.Words64.max hw
  have ld : places.val.length = (k.places j).length := by simpa [nats] using congrArg List.length hp
  have lp : (k.places j).length ≤ k.held.length := (List.length_filter_le ..).trans (by simp)
  unfold run.uncover run.uncover_loop
  refine index_loop _ (fun n (y : mldsa.keccak.Stream × Slice U8) => Gives y.1 f (32 * n) ∧ y.2.val.length = 32 * k.held.length ∧ ∀ m < k.held.length,
    slice (bytes y.2.val) 32 m = if m ∈ (k.places j).take n then slice (padded f (bytes sealed.val)) 32 ((k.places j).idxOf m) else k.seed k.held[m]!) _ _ _ _
    (by simp) ⟨hg, by rw [← bytes_length, hs, Held.seeds, Pingo.Kg.flat_length _ _ hl], fun m hm => by
      rw [if_neg (by simp), hs, Held.seeds, seed_at _ _ hl _ hm]⟩ ?_ ?_
  · rintro n it it' ⟨p, z⟩ hn e ⟨q0, q1, q2⟩
    have hn : n.val < places.val.length := by simpa using hn
    dsimp only at q0 q1 q2
    simp only [run.uncover_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, hy⟩
    have ey : y.val = (k.places j)[n.val]! := by rw [hy, nats_get hp]
    have ly := (mem_places.1 (ey ▸ Pingo.Sto.bang_mem (by omega) : y.val ∈ k.places j)).1
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨a'', ha''⟩
    step as ⟨s, es, ls'⟩
    step as ⟨b, hb⟩
    step as ⟨b', hb'⟩
    step as ⟨b'', hb''⟩
    step as ⟨t, back, t1, t2, t3⟩
    step with cover_spec q0 s t (by simp only [Slice.length] at *; omega) (by simp only [Slice.length] at *; omega) as ⟨p', u, u1, u2, u3⟩
    refine ⟨_, rfl, by rw [Nat.mul_succ]; exact u3, by simp [t3, q1], fun m hm => ?_⟩
    simp only [t3, show ∀ l, (z.setSlice! b.val l).val = z.val.setSlice! b.val l from fun _ => by simp [Slice.setSlice!]]
    rw [hb, block_set _ _ _ _ u1 (by omega), take_next _ _ (by omega), ← ey, q2 m hm, u2]
    by_cases g : m = y.val
    · rw [if_pos g, if_pos (by simp [g]), g, ey, getElem!_pos _ n.val (by omega), (places_nodup k j).idxOf_getElem,
        block_padded _ _ _ (by rw [bytes_length]; omega), es, cut_slice _ 32 n.val _ _ ha (by omega)]
    · simp [g]
  · rintro it it' ⟨p, z⟩ e ⟨-, q1, q2⟩
    simp only [run.uncover_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, flat_of_blocks _ _ _ (by rw [bytes_length]; exact q1) fun m hm => ?_⟩
    obtain ⟨a, b⟩ := places_idx nd j m hm
    rw [q2 m hm, List.take_of_length_le (by simp [ld])]
    by_cases g : m ∈ k.places j
    · rw [if_pos g, if_pos (a.2 g), b g]
    · rw [if_neg g, if_neg (mt a.1 g)]
variable {x : run.KeyGen} {r : Run} {C} (hC : Obeys C)
include hC
theorem unseal_takes {f got} (h : Fixed x (withSeed r f)) (hs : text x.seeds.val = (withSeed r f).k.seeds) (ll : x.listed.val.length = 64 * r.k.c.N)
    (j : Usize) (hj : j.val < r.k.c.N) (hk : bytes x.kem.val.val = hashed "glaze/enrol-kem" r.lasting 64) {d m} (hd : Left d m) :
    Taking (fun u x' y => (∃ z, x' = { x with seeds := z }) ∧ Fixed x' (withSeed r y.1) ∧ text x'.seeds.val = (withSeed r y.1).k.seeds ∧ y.2 = got ++ links [u])
      (x.unseal d j) (unsealed C r (bytes x.listed.val) (f, got) j.val) m := by
  have F : Facts r.k.c := (show r.k.c = r.s.c from h.setup.2) ▸ h.setup.1.cls.facts
  have S := F.sizes; have := Pingo.Words64.max hw; have hi : r.k.i < r.k.c.N := h.i.2
  have L := held_few F hi
  unfold Taking run.KeyGen.unseal unsealed pingo.ext.KEM
  refine Runs.step (spec_mono (dealt_by_spec (k := r.k) _ (by rw [deref_val]; exact h.held) j) fun pl ep => ?_)
  have lp : pl.val.length = (r.k.held.filter (r.k.c.dealer · = j.val)).length := by rw [← places_map, List.length_map, ← ep]; simp [nats]
  have := List.length_filter_le (r.k.c.dealer · = j.val) r.k.held
  rw [run_bind]
  refine (take_at hd _ 1568 (by simp)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Pingo.Nm.full_index, alloc.vec.Vec.deref_mut]
  refine Runs.step ?_; step as ⟨ct, hct⟩
  refine Runs.step ?_; step as ⟨n2, e2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by rw [e2, ← lp]; simp)).bind (fun b r2 b' s2 _ hb h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (hC.decaps _ ct.deref) fun o ho => ?_)
  rw [hk, deref_val, hct] at ho
  simp only [run_bind, run_orElse, ← ho, Option.bind_eq_bind, Option.bind_some]
  rcases o with _ | ss
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim]
  refine Runs.step ?_; step as ⟨u, hu⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  refine Runs.step ?_; step as ⟨w, ew⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  refine Runs.step ?_; step as ⟨cm, hcm⟩
  have ek {l y} (hx : Hx y l (Run.keyed (bytes x.s.did.val) j.val r.k.i (bytes cm.deref.val) (bytes ct.deref.val, bytes ss.val.val))) :
      Hx y l (Run.keyed r.s.did j.val r.k.i (slice (bytes x.listed.val) 64 j.val) (bytes a.val, bytes ss.val.val)) := by
    rwa [h.setup.1.did, deref_val, deref_val, hcm, ht, cut_slice _ 64 j.val _ _ hu (by omega), hct] at hx
  have en : nats (Array.make 2#usize [j, x.i]).val = [j.val, r.k.i] := by simp [nats, h.i.1]; rfl
  refine Runs.step (spec_mono (keyed_spec "glaze/key-tag" _ (labels _ (by decide)) _ _ _ _ en ..) fun y hy => ?_)
  refine Runs.step ?_; step with Pingo.Kg.with_spec (ek hy) b as ⟨x1, hx1⟩
  refine Runs.step ?_; step with secret_spec hx1 32#usize as ⟨z, hz⟩
  refine (take_at h2 _ 32 (by simp)).bind (fun c r3 c' s3 _ hc h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lc⟩ := hc
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_some]
  refine Runs.step ?_; step with same_spec z.val.to_slice c (by simpa using lc.symm) as ⟨e, he⟩
  rw [to_slice_val, hz, eq_comm (b := bytes c.val)] at he
  by_cases g : e = true
  swap
  · rw [if_neg g, if_neg (mt he.2 g)]; exact Runs.ok rfl
  rw [if_pos g, if_pos (he.1 g)]
  refine Runs.step (spec_mono (keyed_spec "glaze/key-pad" _ (labels _ (by decide)) _ _ _ _ en ..) fun y hy => ?_)
  refine Runs.step ?_; step with finish_spec (ek hy) as ⟨pad, hp⟩
  refine Runs.step (spec_mono (uncover_spec hw (k := (withSeed r f).k) L (held_nodup S.2.2.1 hi) h.lengths j.val b pl.deref (by rw [deref_val]; exact ep)
    (by rw [← bytes_length, lb, ← places_map, List.length_map]; rfl) _ hs pad _ hp) ?_)
  rintro ⟨_, sd⟩ ⟨q, q'⟩
  exact Runs.ok (And.intro ⟨_, rfl⟩ ⟨⟨h.setup, h.i, h.signer, h.held, q'⟩, q, by simp [links, hct], h3⟩)
theorem unseal_all_takes (h : Fixed x r) (hs : text x.seeds.val = r.k.seeds) (ll : x.listed.val.length = 64 * r.k.c.N)
    (hk : bytes x.kem.val.val = hashed "glaze/enrol-kem" r.lasting 64) {d m} (hd : Left d m) :
    Taking (fun u x' y => (∃ z, x' = { x with seeds := z }) ∧ Fixed x' (withSeed r y.1) ∧ text x'.seeds.val = (withSeed r y.1).k.seeds ∧ y.2 = links u.val ∧
      u.val.length = r.k.c.N - 1) (x.unseal_all d) (r.k.others.foldlM (unsealed C r (bytes x.listed.val)) (r.k.seed, [])) m := by
  have F : Facts r.k.c := h.setup.2 ▸ h.setup.1.cls.facts
  have S := F.sizes; have l := others_count F h.i.2; have := usize_big
  unfold Taking run.KeyGen.unseal_all run.KeyGen.unseal_all_loop
  refine Runs.step (spec_mono h.setup.1.cls.n fun n0 h0 => ?_)
  rw [← h.setup.2] at h0
  refine Runs.step ?_; step as ⟨n1, _⟩
  refine Runs.step (spec_mono h.setup.1.cls.n fun n2 h2 => ?_)
  rw [← h.setup.2] at h2
  refine Runs.step ?_; step as ⟨b, hb⟩
  have key : ∀ n (it : Span) x' d (got : Vec _) f m, it.end = b → it.start.val + n = r.k.c.N - 1 → Left d m →
      (∃ z, x' = { x with seeds := z }) → Fixed x' (withSeed r f) → text x'.seeds.val = (withSeed r f).k.seeds → got.val.length = it.start.val →
      Taking (fun u x' y => (∃ z, x' = { x with seeds := z }) ∧ Fixed x' (withSeed r y.1) ∧ text x'.seeds.val = (withSeed r y.1).k.seeds ∧ y.2 = links u.val ∧
          u.val.length = r.k.c.N - 1)
        (loop (fun (y : Span × run.KeyGen × pingo.wire.Reader × Vec _) => run.KeyGen.unseal_all_loop.body y.1 y.2.1 y.2.2.1 y.2.2.2) (it, x', d, got))
        ((r.k.others.drop it.start.val).foldlM (unsealed C r (bytes x.listed.val)) (f, links got.val)) m := by
    intro n
    induction n with
    | zero =>
      intro it x' d got f m h1 h2 hr hz hf hs lg
      obtain ⟨⟨o, it'⟩, e, e', -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e'
      obtain ⟨rfl, -⟩ := e'
      unfold Taking
      rw [Glaze.loop_turn, List.drop_eq_nil_of_le (by omega), List.foldlM_nil, run_pure]
      simp only [run.KeyGen.unseal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact Runs.ok ⟨⟨hz, hf, hs, rfl, by omega⟩, hr⟩
    | succ n ih =>
      rintro it _ d got f m h1 h2 hr ⟨z, rfl⟩ hf hs lg
      obtain ⟨⟨o, it'⟩, e, e', e2'⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e'
      obtain ⟨rfl, e'⟩ := e'
      unfold Taking
      rw [Glaze.loop_turn, List.drop_eq_getElem_cons (by omega), List.foldlM_cons, run_bind]
      generalize loop (fun (y : Span × run.KeyGen × pingo.wire.Reader × Vec _) => run.KeyGen.unseal_all_loop.body y.1 y.2.1 y.2.2.1 y.2.2.2) = G at ih ⊢
      simp only [run.KeyGen.unseal_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, bind_assoc]
      refine Runs.step (spec_mono (other_spec _ it.start (by omega)) fun j hj => ?_)
      rw [← getElem!_pos r.k.others it.start.val (by omega), other_at F h.i.2 (by omega), ← h.i.1, ← show j.val = other x.i.val it.start.val from hj]
      refine (unseal_takes hw hC (got := links got.val) hf hs ll j (hj ▸ other_below (by omega)) hk hr).bind (fun u k2 r2 y m2 q h2' => ?_) fun e _ _ => by
        simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
      obtain ⟨⟨z2, rfl⟩, q2, q4, q3⟩ := q
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
      refine Runs.step ?_; step as ⟨g1, eg⟩
      have := ih it' _ r2 g1 y.1 m2 (e2'.trans h1) (by omega) h2' ⟨z2, rfl⟩ q2 q4 (by simp [eg]; omega)
      rw [e', show links g1.val = y.2 by rw [q3, eg]; simp [links]] at this
      simpa only [Taking, and_assoc] using this
  have := key _ ⟨0#usize, b⟩ x d (.with_capacity _ n1) r.k.seed m rfl (Nat.zero_add _) hd ⟨_, rfl⟩ h hs rfl
  simp only [Taking, and_assoc] at this
  exact this
omit hC
theorem pair_root_spec (h : Fixed x r) (hs : text x.seeds.val = r.k.seeds) (hd : bytes x.sid.val = r.k.sid) (a : Usize) (ha : a.val < r.k.c.N - 1) :
    x.pair_root a ⦃ y => bytes y.val.val = r.pairRoot (other r.k.i a.val) ⦄ := by
  have F : Facts r.k.c := h.setup.2 ▸ h.setup.1.cls.facts
  have S := F.sizes; have M : r.k.c.m = r.k.c.N - r.k.c.T + 1 := rfl
  unfold run.KeyGen.pair_root
  refine spec_bind h.setup.1.cls.n fun n hn => ?_
  rw [← h.setup.2] at hn
  step as ⟨n1, e1⟩
  refine spec_bind h.setup.1.cls.m fun m hm => ?_
  rw [← h.setup.2] at hm
  step as ⟨m1, e2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨w, ew⟩
  have lt : 2 ^ a.val < 2 ^ (r.k.c.N - 1) := Nat.pow_lt_pow_right (by decide) ha
  have ew : w.val = 2 ^ a.val := by
    rw [ew, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by decide) (show a.val < 32 by omega))
  obtain ⟨g1, -⟩ := grp_pair S.2.2.1 h.i.2 ha
  have g2 := (grp_facts S.2.2.1 h.i.2 lt).2.1
  rw [g1, Finset.card_pair (by unfold other; split <;> omega)] at g2
  refine spec_mono (root_spec hw F h.i.2 x.sid hd x.i n1 m1 h.i.1 (by omega) (by omega) _ ⟨by rw [deref_val]; exact hs, h.lengths⟩ w (ew ▸ lt)
    (by rw [ew]; omega)) fun y hy => ?_
  rw [hy, ew, g1, Run.pairRoot]
include hC
theorem compare_runs {x r} (h : Stands x r) (h1 : r.round = 1) (msg : Slice U8) : Runs (x.compare msg) (r.compare C (bytes msg.val)).run (Stepped x r) := by
  have F : Facts r.k.c := h.setup.2 ▸ h.setup.1.cls.facts
  have S := F.sizes; have := Pingo.Words64.max hw; have lo := others_count F h.i.2
  obtain ⟨hk, hz⟩ := h.first h1
  obtain ⟨hr, e1, e2, e3⟩ := h.early (by omega)
  have hs : text x.seeds.val = r.k.seeds := by rw [h.seeds, if_pos (.inl (by omega))]
  unfold run.KeyGen.compare Run.compare
  refine Runs.step ?_; step with reader_new_spec msg as ⟨d, _, hd⟩
  refine Runs.step (spec_mono h.setup.1.cls.n fun n hn => ?_)
  rw [← h.setup.2] at hn
  rw [run_bind]
  refine Runs.bind (list_spec h.toFixed h.own hd) ?_
  rintro ⟨u | e, x1, d1⟩ (e' | ⟨l, m⟩) - ⟨-, q⟩
  · exact q.elim
  rotate_left
  · cases (show e = e' from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  · exact q.elim
  obtain ⟨hm, v, rfl, rfl, lv⟩ := q
  dsimp only at hm lv
  rw [text, bytes_length] at lv
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Pingo.Nm.full_index]
  have f1 : Fixed { x with listed := v } r := ⟨h.setup, h.i, h.signer, h.held, h.lengths⟩
  rw [run_bind]
  refine (unseal_all_takes hw hC f1 hs lv hk hm).bind (fun got k2 r2 ⟨f, g⟩ m2 q h2 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨⟨z, rfl⟩, q2, q5, rfl, q4⟩ := q
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with done_spec h2 as ⟨e, he⟩
  rw [he]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, run_pure]
  refine Runs.some ?_
  obtain ⟨kem, ek⟩ : ∃ y, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x.kem = ok y := by
    obtain ⟨y, e⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) x.kem.val
    exact ⟨⟨y⟩, by simp only [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, e, bind_tc_ok]⟩
  rw [ek, bind_tc_ok]
  step with view_spec h.setup.1 v.deref as ⟨a, ea⟩
  rw [deref_val] at ea
  let s' : Run := { r with listed := bytes v.val, k := { r.k with seed := f, sid := bytes a.val } }
  step as ⟨b1, _⟩
  step as ⟨b2, _⟩
  step as ⟨b3, _⟩
  step with draw_is 64#usize { x with listed := v, seeds := z, kem, sid := a } s' hr 0#u8 0#usize as ⟨c, hc⟩
  refine spec_bind (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun out eo => ?_
  step as ⟨b4, e4⟩
  have lp : run.KeyGen.compare_loop ⟨0#usize, b4⟩ x.s x.i x.round kem x.run x.signer x.held z x.sent x.roots x.own v a x.salt x.rho x.expected x.entries
      x.opening x.guard x.i got out ⦃ w o => strs w.val.val = r.k.others.map s'.pairRoot ∧
      bytes o.val = bytes out.val ++ (r.k.others.zip (links got.val)).flatMap fun y => s'.same r.k.i y.1 y.1 y.2 ⦄ := by
    unfold run.KeyGen.compare_loop
    refine index_loop _ (fun n (y : Z (Vec Digest) × Vec U8) => strs y.1.val.val = (r.k.others.take n).map s'.pairRoot ∧ y.2.val.length = 64 + 32 * n ∧
      bytes y.2.val = bytes out.val ++ ((r.k.others.zip (links got.val)).take n).flatMap fun y => s'.same r.k.i y.1 y.1 y.2) _ _ _ _ (by simp)
      ⟨by simp [hz, strs], by simp [eo, alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
    · rintro t it it' ⟨w, o⟩ ht e ⟨p0, p1, p2⟩
      dsimp only at p0 p1 p2
      have ht : t.val < r.k.c.N - 1 := by have : t.val < b4.val := ht; omega
      have lw : w.val.val.length = t.val := by have := congrArg List.length p0; simp [strs] at this; omega
      simp only [run.KeyGen.compare_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      have f3 : Fixed { x with listed := v, seeds := z, kem, sid := a, roots := w } s' := ⟨q2.setup, q2.i, q2.signer, q2.held, q2.lengths⟩
      refine spec_bind (pair_root_spec hw f3 q5 rfl t ht) fun root er => ?_
      step as ⟨w', ew⟩
      have p3 : strs w'.val = (r.k.others.take (t.val + 1)).map s'.pairRoot := by
        rw [ew, take_next _ _ (by omega), List.map_append, ← p0, other_at F h.i.2 ht, List.map_singleton, ← show bytes root.val.val = _ from er]
        simp [strs]
      refine spec_bind (other_spec _ t (by omega)) fun j hj => ?_
      have ej : j.val = r.k.others[t.val]! := by rw [other_at F h.i.2 ht, ← h.i.1]; exact hj
      step as ⟨p, hp⟩
      refine spec_bind (same_of_spec (r := s') rfl _ r.k.i j.val j.val (by simp [nats, h.i.1]) t (by
        show (strs w'.val)[t.val]? = _
        rw [p3, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), ej, getElem!_pos _ t.val (by omega)]; rfl) p)
        fun u hu => ?_
      step with digest32_spec hu as ⟨g, hg⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, p3, by simp [ho', p1]; omega, ?_⟩
      rw [ho', bytes_append, p2, to_slice_val, hg, List.take_add_one, List.getElem?_eq_getElem (by simp [links]; omega), List.flatMap_append, ej,
        getElem!_pos _ t.val (by omega)]
      simp [Run.same, links, hp, text]; rfl
    · rintro it it' ⟨w, o⟩ e ⟨p0, -, p⟩
      simp only [run.KeyGen.compare_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at p0, by rwa [List.take_of_length_le (by simp; omega)] at p⟩
  step with lp as ⟨w, o, ew, eo'⟩
  rw [show r.s.view (text v) = bytes a.val from ea.symm]
  refine ⟨o, rfl, by rw [text, eo', eo, bytes_append, to_slice_val, hc]; rfl, rfl, fun n' hn' => ?_⟩
  exact ⟨⟨q2.setup, q2.i, q2.signer, q2.held, q2.lengths⟩, ⟨hn', by show 1 ≤ r.round + 1; omega, by show r.round + 1 ≤ 4; omega⟩, h.own,
    fun c => by have : r.round + 1 = 1 := c; omega, fun _ => ⟨hr, e1, e2, e3⟩, by rw [if_pos (.inl (by show r.round + 1 ≤ 2; omega))]; exact q5,
    fun _ => ⟨rfl, (bytes_length _).trans lv, rfl, ew⟩, fun c => by have : 3 ≤ r.round + 1 := c; omega⟩

end Refine.GlazeKeygen
