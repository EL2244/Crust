import Refine.OwnKeys.Board
import Fips204.Witness.Check
import Fips204.Main
/-! # A board fills, and its tests refuse -/
noncomputable section
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)
open Refine.OwnKeysHash (ascii)

section
variable [Ext] (root : ℕ → Word) (sig : Slice U8)
/-- Party j posts its batch in the block at height h, with the signature sig, and the board takes it. -/
def postDigests (h : U64) (D : board.Digests) (j : Usize) : Result board.Digests := do
  let o ← D.batch j (root j.val)
  let r ← o.elim (fail .panic) fun b => D.take j ⟨h, UScalar.cast .U64 j⟩ b.items.deref sig
  if r.1 then ok r.2 else fail .panic
def postKeys (h : U64) (K : board.Keys) (j : Usize) : Result board.Keys := do
  let o ← K.batch j (root j.val)
  let r ← match o with | .Ok b => K.take j ⟨h, UScalar.cast .U64 j⟩ b.items.deref sig | .Err _ => fail .panic
  if r.1 then ok r.2 else fail .panic
end
def four : List Usize := [0#usize, 1#usize, 2#usize, 3#usize]
/-- **A run.** For each KEM, all five hash functions of the scheme, each rule and all roots that are not zero, some outside calls meet the
premises of the claims, and four parties fill a board for view 1 with a seed. The view has a table, each party's field passes, and party
0 shows its release. **Controls.** The same batch of party 0 is refused just outside its heights, with an empty signature and a second
time, and its keys just outside theirs. Each root on which the hash of announcements differs from that of party 0's root is refused, and bytes to view 2, which the proof does not plan, are refused. With no
digests taken no key is due. With an empty seed there is no salt, and no key is due or taken. In the proof a release is the root, each key
is accepted, the other hashes are constant, and all parties sign under one key whose coefficients of t1 are all 1, which passes the test on
listed keys and needs no secret. No second table, other vote, key, epoch or salt is
played, and no board that closes with a batch missing. -/
def Played : Prop := ∀ k (H : Oracles 4) rule (root : ℕ → Word), (∀ j, root j ≠ 0) → ∃ (X : Ext) (F : Funs), F.Are X ∧ (∀ cx, Runs X cx k H) ∧
  ∃ chain number keys views source seed sig D₀ D K₀ K, ∃ (B : board.Board) (t : board.Planned),
    board.Digests.new chain number rule .MlDsa65 keys views ⟨1#u64, 2#u64, 3#u64, 4#u64⟩ source = ok (some D₀) ∧ source.val ≠ [] ∧
    four.foldlM (postDigests root sig 2#u64) D₀ = ok D ∧ D.close seed = ok K₀ ∧ four.foldlM (postKeys root sig 4#u64) K₀ = ok K ∧
    K.close = ok B ∧ B.table number 1#u64 = ok (some t) ∧
    (∀ j ∈ four, ∃ z, B.field j (root j.val) .Finalize number 1#u64 = ok (some z) ∧ B.check j .Finalize number 1#u64 z = ok true) ∧
    B.field 0#usize (root 0) .Finalize number 1#u64 = ok (some (F.release (root 0) t.table.cx 0)) ∧ F.release (root 0) t.table.cx 0 ≠ 0 ∧
    (∀ r, H.announce (0, r) ≠ H.announce (0, root 0) → K₀.batch 0#usize r = ok (.Err .Root)) ∧
    (∀ label given x reading, B.open number 2#u64 label given x reading = ok (some .Refuse)) ∧
    (∃ K', D₀.close seed = ok K' ∧ K'.salt.isSome ∧ ∀ j r, K'.batch j r = ok (.Err .NotDue)) ∧
    ∃ b, D₀.batch 0#usize (root 0) = ok (some b) ∧ ∀ e : Slice U8, e.val = [] →
      (∀ y ∈ [1#u64, 3#u64], ∃ D', D₀.take 0#usize ⟨y, 0#u64⟩ b.items.deref sig = ok (false, D')) ∧
      (∃ D', D₀.take 0#usize ⟨2#u64, 0#u64⟩ b.items.deref e = ok (false, D')) ∧
      (∃ D', D.take 0#usize ⟨2#u64, 0#u64⟩ b.items.deref sig = ok (false, D')) ∧
      (∀ items, ∀ y ∈ [3#u64, 5#u64], ∃ K', K₀.take 0#usize ⟨y, 0#u64⟩ items sig = ok (false, K')) ∧
      ∃ K', D.close e = ok K' ∧ K'.salt = none ∧ ∀ j r y items σ, K'.batch j r = ok (.Err .NotDue) ∧ K'.take j y items σ = ok (false, K')

/-! ## The proof -/
def onesKey : Bytes := .replicate 32 0 ++ (List.replicate 384 [1, 4, 16, 64, 0]).flatten
def onesSig : Bytes := Fips204.Witness.hex 48
  0xb3e639f24c13cb0e7c6a27de322707fdd091854a81979fa7c95278df2fa2f518dce8aed44159cd55b33764d9378162b1 ++
  (List.replicate 640 [0, 0, 8, 0, 128]).flatten ++ .replicate 61 0
set_option maxRecDepth 100000 in
theorem ones_sign : Fips204.verify Fips204.ml65 Fips204.real Mldsa.used onesKey (.replicate 64 0) onesSig (ascii "own-key-timelock/batch") =
    some (some true) := (Fips204.external_keeps _ _ _ _ []).2.1 _ Mldsa.used (by unfold Fips204.Bound.Le; decide) _
  (Fips204.Witness.verifies_spec (.inr (.inl rfl)) (by decide +kernel))
theorem ones_filled : Mldsa.Filled Fips204.ml65 onesKey := by rw [Mldsa.filled_iff]; decide +kernel
theorem empty_fails {pk M c} : Fips204.verify Fips204.ml65 Fips204.real Mldsa.used pk M [] c ≠ some (some true) := fun h => by
  rw [Fips204.verify, Fips204.verifyInternal, Fips204.verifyMu,
    if_pos (c := _ ∨ ([] : Bytes).length ≠ Fips204.ml65.sigLen) (.inr (by decide +kernel))] at h
  split at h <;> cases h

theorem filled [Ext] {F : Funs} {K : board.Keys} (s : Keyed F K) {j r} (own : bytes K.plan.digests.val[j]!.val = digestsOf F K.plan j r) :
    K.plan.digests.val[j]!.val ≠ [] := fun e => by
  have l := congrArg List.length own
  have := List.length_pos_of_ne_nil s.1.plan.1
  rw [bytes_length, e, digestsOf, flat_length, List.length_nil, show (32#usize).val = 32 from rfl] at l
  omega
section
variable [X : Ext] {F : Funs} (h : F.Are X) {root : ℕ → Word} {sig : Slice U8} {P : board.Plan} (n : P.epoch.n.val = 4)
  (cut : P.cutoffs = ⟨1#u64, 2#u64, 3#u64, 4#u64⟩)
  (good : ∀ j < 4, ∀ salt items, items.length = P.views.val.length * size salt → Valid F P j salt items (bytes sig.val))
include h n cut good
theorem digests_step {D : board.Digests} (s : Begun F D) (e : D.plan = { P with digests := D.plan.digests }) (j : Usize) (hj : j.val < 4)
    (nz : root j.val ≠ 0) (free : D.seen.val[j.val]? = some last) : ∃ D', postDigests root sig 2#u64 D j = ok D' ∧ Begun F D' ∧
      D'.plan = { P with digests := D'.plan.digests } ∧ digestStage D' =
        ((digestStage D).1.set j.val (digestsOf F P j.val (root j.val)), D.seen.val.set j.val ⟨2#u64, UScalar.cast .U64 j⟩) := by
  obtain ⟨p, seen⟩ := D
  obtain ⟨d, rfl⟩ : ∃ d, p = { P with digests := d } := ⟨_, e⟩
  obtain ⟨o, e1, g⟩ := WP.spec_imp_exists ((offers F h).1 _ j (root j.val) s)
  rw [if_pos ⟨n ▸ hj, nz⟩] at g
  obtain ⟨b, rfl, items, len, -⟩ := g
  obtain ⟨⟨c, D'⟩, e2, s', e', t, u⟩ := WP.spec_imp_exists ((takes F h j ⟨2#u64, UScalar.cast .U64 j⟩ b.items.deref sig).1 _ s)
  rw [deref_val, items] at t u
  obtain rfl : c = true := t.2 ⟨⟨n ▸ hj, good _ hj _ _ len, by
    show P.cutoffs.plan.val < 2 ∧ 2 ≤ P.cutoffs.digests.val; rw [cut]; decide⟩, _, free, .inl (show (2#u64).val < last.height.val by decide)⟩
  exact ⟨D', by simp only [postDigests, e1, e2, bind_tc_ok, Option.elim_some, if_true], s', e', u⟩
theorem keys_step {K : board.Keys} (s : Keyed F K) (e : K.plan = P) {y} (ey : K.salt = some y) (j : Usize) (hj : j.val < 4)
    (own : bytes P.digests.val[j.val]!.val = digestsOf F P j.val (root j.val)) (free : K.seen.val[j.val]? = some last) :
    ∃ K', postKeys root sig 4#u64 K j = ok K' ∧ Keyed F K' ∧ K'.plan = P ∧ K'.salt = some y ∧ keyStage K' =
      ((keyStage K).1.set j.val (keysOf F P y j.val (root j.val)), K.seen.val.set j.val ⟨4#u64, UScalar.cast .U64 j⟩) := by
  subst e
  obtain ⟨o, e1, g⟩ := WP.spec_imp_exists ((offers F h).2 _ j (root j.val) s)
  rw [ey] at g
  dsimp only at g
  rw [if_neg (not_or.2 ⟨by omega, filled s own⟩), if_pos own] at g
  obtain ⟨b, rfl, items, len, -⟩ := g
  obtain ⟨⟨c, K'⟩, e2, s', e', ey', t⟩ := WP.spec_imp_exists ((takes F h j ⟨4#u64, UScalar.cast .U64 j⟩ b.items.deref sig).2 _ s)
  rw [ey] at t ey'
  simp only [deref_val, items] at t
  obtain rfl : c = true := t.1.2 ⟨⟨hj.trans_eq n.symm, good _ hj _ _ len, by rw [cut]; exact (if_pos rfl).mpr ⟨show 3 < 4 by decide, show 4 ≤ 4 by decide⟩⟩,
    _, free, .inl (show (4#u64).val < last.height.val by decide)⟩
  exact ⟨K', by simp only [postKeys, e1, e2, bind_tc_ok, if_true], s', e', ey', t.2⟩
end

theorem played : Played := fun k H rule root nz => by
  have big := usize_big
  let a (cx : Long) (i : ℕ) (r : Word) : Word := if h : i < 4 then H.announce (⟨i, h⟩, r) else 0
  let s (y : Word) (i : ℕ) (r : Word) : Long := if h : i < 4 then H.seed (y, ⟨i, h⟩, r) else default
  let z : Long := Array.repeat _ 0#u8
  let X : Ext := { OwnKeys.calls (N := 4) (by decide) k H with
    hash_release := fun r _ _ => ok r, hash_batch := fun _ => ok z
    hash_announce := fun cx i r => ok (a cx i.val r), hash_seed := fun _ y i r => ok (s y i.val r) }
  let F : Funs := ⟨fun _ => true, fun _ _ => default, fun _ => default, fun _ => z, fun r _ _ => r, a, fun _ y i r => (k.keygen (s y i r)).1⟩
  have h : F.Are X := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => ⟨_, rfl, rfl⟩⟩
  have run (cx) : Runs X cx k H := { runs (N := 4) (by decide) k H cx with
    announce := fun i j r e => congrArg ok (by simp only [a, e]; exact dif_pos j.2)
    seed := fun y i j r e => congrArg ok (by simp only [s, e]; exact dif_pos j.2) }
  let key : alloc.vec.Vec U8 := .from (unbytes onesKey) (by rw [unbytes_length, ones_filled.1]; exact le_trans (by decide +kernel) big)
  have ek : bytes key.val = onesKey := by simp [key]
  let sig : Slice U8 := .from (unbytes onesSig) (by rw [unbytes_length, show onesSig.length = 3309 by decide +kernel]; omega)
  let keys : Slice (alloc.vec.Vec U8) := .from (.replicate 4 key) (by simp; omega)
  let views : Slice U64 := .from [1#u64] (by simp; omega)
  let one (m : ℕ) (h : m ≤ 48) : Slice U8 := .from (.replicate m 1#u8) (by simp; omega)
  obtain ⟨o, e0, g⟩ := WP.spec_imp_exists (opens F h (0 : Word) 0#u64 rule .MlDsa65 keys views ⟨1#u64, 2#u64, 3#u64, 4#u64⟩ (one 48 le_rfl)
    fun x m => by
      rw [List.eq_of_mem_replicate (show x ∈ List.replicate 4 key from m), ← bytes_length, ek, ones_filled.1]; decide +kernel)
  obtain _ | D₀ := o
  · exact (g ⟨.inr (by simp [one]), by simp [keys], by simp [keys], by simp [Planned, views, nats], by decide, by decide, by decide, fun _ => by decide⟩).elim
  obtain ⟨s0, -, p0, -, p1, p2, p3, cut, named, b0, -⟩ := g
  have n : D₀.plan.epoch.n.val = 4 := by rw [← s0.1.parties.2.2, p2]; rfl
  have good : ∀ j < 4, ∀ salt items, items.length = D₀.plan.views.val.length * size salt → Valid F D₀.plan j salt items (bytes sig.val) :=
    fun j hj salt items l => ⟨l, by
      rw [p1, p2, show keys.val[j]! = key by interval_cases j <;> rfl, ek, show bytes sig.val = onesSig by simp [sig]]
      exact ⟨ones_filled, ones_sign⟩⟩
  have c0 : D₀.seen.val = .replicate 4 last := congrArg Prod.snd b0
  obtain ⟨D1, e1, s1, q1, b1⟩ := digests_step h n cut good s0 rfl 0#usize (by decide) (nz _) (by rw [c0]; rfl)
  have c1 : D1.seen.val = _ := congrArg Prod.snd b1
  obtain ⟨D2, e2, s2, q2, b2⟩ := digests_step h n cut good s1 q1 1#usize (by decide) (nz _) (by rw [c1, c0]; rfl)
  have c2 : D2.seen.val = _ := congrArg Prod.snd b2
  obtain ⟨D3, e3, s3, q3, b3⟩ := digests_step h n cut good s2 q2 2#usize (by decide) (nz _) (by rw [c2, c1, c0]; rfl)
  have c3 : D3.seen.val = _ := congrArg Prod.snd b3
  obtain ⟨D, e4, s4, q4, b4⟩ := digests_step h n cut good s3 q3 3#usize (by decide) (nz _) (by rw [c3, c2, c1, c0]; rfl)
  have c4 : D.seen.val = _ := congrArg Prod.snd b4
  rw [b3, b2, b1, b0] at b4
  have own (j) (hj : j < 4) : bytes D.plan.digests.val[j]!.val = digestsOf F D.plan j (root j) := owned_get (by
    rw [show owned D.plan.digests.val = _ from congrArg Prod.fst b4, q4]; interval_cases j <;> rfl)
  have n' : D.plan.epoch.n.val = 4 := by rw [q4]; exact n
  have cut' : D.plan.cutoffs = ⟨1#u64, 2#u64, 3#u64, 4#u64⟩ := by rw [q4]; exact cut
  have good' : ∀ j < 4, ∀ salt items, items.length = D.plan.views.val.length * size salt → Valid F D.plan j salt items (bytes sig.val) := by
    rw [q4]; exact good
  have v1 : D.plan.views.val = [1#u64] := by rw [q4]; exact p3
  have sd : D.plan.seeded := by rw [q4]; exact named.1.2 (by simp [one, bytes])
  obtain ⟨K₀, f0, t0, r0, y0, d0⟩ := WP.spec_imp_exists (salts F D (one 24 (by decide)) s4 (by simp [one]))
  rw [saltOf, if_neg (not_not.2 sd), if_pos ⟨by simp [one], 1, by simp [one, bytes]; rfl, by decide⟩] at y0
  obtain ⟨y, y0, -⟩ := Option.map_eq_some_iff.1 y0
  rw [n'] at d0
  have u0 : K₀.seen.val = .replicate 4 last := congrArg Prod.snd d0
  obtain ⟨K1, f1, t1, r1, y1, d1⟩ := keys_step h n' cut' good' t0 r0 y0 0#usize (by decide) (own _ (by decide)) (by rw [u0]; rfl)
  have u1 : K1.seen.val = _ := congrArg Prod.snd d1
  obtain ⟨K2, f2, t2, r2, y2, d2⟩ := keys_step h n' cut' good' t1 r1 y1 1#usize (by decide) (own _ (by decide)) (by rw [u1, u0]; rfl)
  have u2 : K2.seen.val = _ := congrArg Prod.snd d2
  obtain ⟨K3, f3, t3, r3, y3, d3⟩ := keys_step h n' cut' good' t2 r2 y2 2#usize (by decide) (own _ (by decide)) (by rw [u2, u1, u0]; rfl)
  have u3 : K3.seen.val = _ := congrArg Prod.snd d3
  obtain ⟨K, f4, t4, r4, y4, d4⟩ := keys_step h n' cut' good' t3 r3 y3 3#usize (by decide) (own _ (by decide)) (by rw [u3, u2, u1, u0]; rfl)
  rw [d3, d2, d1, d0] at d4
  have ownK (j) (hj : j < 4) : bytes K.keys.val[j]!.val = keysOf F D.plan y j (root j) := owned_get (by
    rw [show owned K.keys.val = _ from congrArg Prod.fst d4]; interval_cases j <;> rfl)
  obtain ⟨B, eB, cl⟩ := WP.spec_imp_exists ((lists F h).1 K t4)
  have view {K B} (cl : Closed K B) (r : K.plan = D.plan) : ∃ o, tableAt B 1#u64 = o ∧ At K 0 1#u64 o := by
    obtain ⟨o, ho, q⟩ := cl.2.2.2.2.2 0 1#u64 (by rw [r, v1]; rfl)
    exact ⟨o, by rw [tableAt, cl.2.2.1, r, v1, List.idxOf_cons_self, show B.tables.val[0]? = some o from ho]; rfl, q⟩
  obtain ⟨o, eo, q⟩ := view cl r4
  rw [At, y4] at q
  obtain ⟨an, han, q, -⟩ := q
  have all (j : Fin 4) : (entries an.val j).isSome := by
    have := han.2 j.val (by rw [han.1, r4, n']; exact j.2)
    have l1 := congrArg List.length (own j.val j.2)
    have l2 := congrArg List.length (ownK j.val j.2)
    rw [bytes_length, digestsOf, flat_length, v1] at l1
    rw [bytes_length, keysOf, flat_length, v1] at l2
    rw [r4, if_neg (not_or.2 ⟨List.ne_nil_of_length_pos (by rw [l1]; decide), List.ne_nil_of_length_pos (by rw [l2]; decide)⟩)] at this
    obtain ⟨e, he, -⟩ := this
    rw [entries, show an.val[j.val]! = some e from he]; rfl
  have g := tables (N := 4) F.valid F.context F.table h.valid h.context h.table K.plan.epoch 1#u64 y an (by rw [han.1, r4, n'])
  dsimp only at g
  rw [q, WP.spec_ok] at g
  have full (d) : @filter (Fin 4) (fun j => ∃ e ∈ entries an.val j, F.valid e.1) d univ = univ :=
    @filter_true_of_mem _ _ d _ fun j _ => let ⟨e, he⟩ := Option.isSome_iff_exists.1 (all j); ⟨e, he, rfl⟩
  simp only [full] at g
  obtain _ | t := o
  · simp [r4, n'] at g
  have slot : ((model 4 t.table).entry 0).isSome := by
    have := g.2.2.2.2.2.2.2.1 0
    rw [if_pos (by split <;> simp [lowest])] at this
    exact this ▸ all 0
  have num : B.number = 0#u64 := by rw [cl.2.2.2.2.1, r4, q4]; exact p0
  have pass (j : Usize) (hj : j.val < 4) := (honest F k H h K B j (root j.val) .Finalize 1#u64 (r4 ▸ n') hj cl fun _ _ => run _).1
    (r4 ▸ own _ hj) fun s m => by cases y4.symm.trans m; exact r4 ▸ ownK _ hj
  obtain ⟨o, eb, gb⟩ := WP.spec_imp_exists ((offers F h).1 D₀ 0#usize (root 0) s0)
  rw [if_pos ⟨by rw [n]; decide, nz 0⟩] at gb
  obtain ⟨b, rfl, -⟩ := gb
  refine ⟨X, F, h, run, _, _, _, _, _, _, sig, D₀, D, K₀, K, B, t, e0, by simp [one], by simp only [four, List.foldlM_cons, e1, e2, e3, e4, bind_tc_ok]; rfl, f0,
    by simp only [four, List.foldlM_cons, f1, f2, f3, f4, bind_tc_ok]; rfl, eB, ((lists F h).2.1 B _ _ cl.2.2.2.1).trans (by rw [if_pos num.symm, eo]),
    fun j m => num ▸ pass j (by revert j; decide), ?_, nz 0, fun r ne => ?_, fun _ _ _ _ => ?_, ?_, b, eb, fun e he => ⟨fun y m => ?_, ?_, ?_, fun items y m => ?_, ?_⟩⟩
  · obtain ⟨x, ex, -⟩ := pass 0#usize (by decide)
    obtain ⟨-, -, o, ⟨c, ec, ho⟩, v⟩ := votes F k H h B 0#usize (root 0) 0 .Finalize 1#u64 cl.2.2.2.1
    obtain rfl : c = some 1#u64 := by
      have c1 := (carries (N := 4) .Finalize 1#u64).1
      have c2 := (carries (N := 4) .Finalize 1#u64).2
      cases r : B.rule <;> rw [r] at ec
      · rwa [ec, WP.spec_ok] at c1
      · rw [ec, WP.spec_ok] at c2
        exact (c2.2 0 0 1#u64 (by decide)).2 ⟨by decide, by simp [Late.Vote.Carries, kind]⟩
    obtain rfl : o = some t := ho.trans eo
    have v := (v g.2.2.2.1 (run _)).1
    rw [show B.field 0#usize (root 0) .Finalize B.number 1#u64 = _ from ex, WP.spec_ok] at v
    obtain ⟨j, ej, v⟩ := (v x).1 rfl
    obtain rfl : j = 0 := Fin.ext ej
    rw [if_pos slot] at v
    exact num ▸ v.2 ▸ ex
  · replace ne : digestsOf F K₀.plan 0 r ≠ digestsOf F K₀.plan 0 (root 0) := fun q => ne (by
      rw [digestsOf, digestsOf, r0, v1] at q
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at q
      have q' := bytes_inj.1 q
      first | exact Subtype.ext q' | exact (Std.Array.eq_iff _ _).2 q' | (ext1; exact q'))
    obtain ⟨o, e, g⟩ := WP.spec_imp_exists ((offers F h).2 K₀ 0#usize r t0)
    have own0 : bytes K₀.plan.digests.val[0]!.val = digestsOf F K₀.plan 0 (root 0) := r0 ▸ own 0 (by decide)
    rw [y0] at g
    dsimp only at g
    erw [if_neg (not_or.2 ⟨by rw [r0, n']; decide, filled t0 own0⟩), if_neg fun q => ne (q.symm.trans own0)] at g
    rw [e, g]
  · have l : B.tables.val.length = 1 := by rw [cl.2.2.2.1, cl.2.2.1, r4, v1]; rfl
    rw [reads B _ _ _ _ _ _ cl.2.2.2.1, if_neg (not_not.2 num.symm), tableAt, cl.2.2.1, r4, v1,
      show List.idxOf 2#u64 [1#u64] = 1 by decide, List.getElem?_eq_none l.le]
    rfl
  · obtain ⟨K', e, t, r, y, -⟩ := WP.spec_imp_exists (salts F D₀ (one 24 (by decide)) s0 (by simp [one]))
    rw [saltOf, if_neg (not_not.2 (named.1.2 (by simp [one, bytes]))), if_pos ⟨by simp [one], 1, by simp [one, bytes]; rfl, by decide⟩] at y
    obtain ⟨y, ey, -⟩ := Option.map_eq_some_iff.1 y
    refine ⟨K', e, by rw [ey]; rfl, fun j root => ?_⟩
    obtain ⟨o, e, g⟩ := WP.spec_imp_exists ((offers F h).2 K' j root t)
    rw [ey] at g
    dsimp only at g
    rw [e, (if_pos ?_).mp g]
    refine (Nat.lt_or_ge j.val 4).symm.imp (fun c => by rw [r, n]; exact c) fun c => ?_
    have := owned_get (l := D₀.plan.digests.val) (j := j.val) (x := []) (by
      rw [show owned D₀.plan.digests.val = _ from congrArg Prod.fst b0]; exact List.getElem?_replicate.trans (if_pos c))
    rw [r]; exact List.eq_nil_of_length_eq_zero (by rw [← bytes_length, this]; rfl)
  · obtain ⟨⟨c, D'⟩, e, -, -, t, -⟩ := WP.spec_imp_exists ((takes F h 0#usize ⟨y, 0#u64⟩ b.items.deref sig).1 _ s0)
    obtain rfl : c = false := Bool.eq_false_iff.2 fun q => by
      have : D₀.plan.cutoffs.plan.val < y.val ∧ y.val ≤ D₀.plan.cutoffs.digests.val := (t.1 q).1.2.2
      rw [cut] at this; exact absurd this (by clear * - m; revert y; decide)
    exact ⟨D', e⟩
  · obtain ⟨⟨c, D'⟩, e', -, -, t, -⟩ := WP.spec_imp_exists ((takes F h 0#usize ⟨2#u64, 0#u64⟩ b.items.deref e).1 _ s0)
    obtain rfl : c = false := Bool.eq_false_iff.2 fun q => by have := (t.1 q).1.2.1.2.2; rw [p1, he] at this; exact empty_fails this
    exact ⟨D', e'⟩
  · obtain ⟨⟨c, D'⟩, e, -, -, t, -⟩ := WP.spec_imp_exists ((takes F h 0#usize ⟨2#u64, 0#u64⟩ b.items.deref sig).1 _ s4)
    suffices c = false from ⟨D', this ▸ e⟩
    refine Bool.eq_false_iff.2 fun q => ?_
    obtain ⟨x, m, q⟩ := (t.1 q).2
    rw [Option.mem_def, show (digestStage D).2 = _ from c4, c3, c2, c1, c0] at m
    cases m
    exact q.elim (lt_irrefl _) fun c => by simpa using c.2
  · obtain ⟨⟨c, K'⟩, e, -, -, -, t⟩ := WP.spec_imp_exists ((takes F h 0#usize ⟨y, 0#u64⟩ items sig).2 _ t0)
    rw [y0] at t
    obtain rfl : c = false := Bool.eq_false_iff.2 fun q => by
      have : K₀.plan.cutoffs.salt.val < y.val ∧ y.val ≤ K₀.plan.cutoffs.keys.val := (t.1.1 q).1.2.2
      rw [r0, cut'] at this; exact absurd this (by clear * - m; revert y; decide)
    exact ⟨K', e⟩
  · obtain ⟨K', e1, t, r, y, -⟩ := WP.spec_imp_exists (salts F D e s4 (by simp [he]))
    rw [saltOf, if_neg (not_not.2 sd), if_neg (by simp [he, bytes]), Option.map_eq_none_iff] at y
    refine ⟨K', e1, y, fun j root p items sig => ⟨?_, ?_⟩⟩
    · obtain ⟨o, e2, g⟩ := WP.spec_imp_exists ((offers F h).2 K' j root t)
      rw [y] at g
      rw [e2, g]
    · obtain ⟨⟨b, K''⟩, e2, -, -, -, g⟩ := WP.spec_imp_exists ((takes F h j p items sig).2 K' t)
      rw [y] at g
      rw [e2, g.1, g.2]
end Refine.OwnKeys.Board
