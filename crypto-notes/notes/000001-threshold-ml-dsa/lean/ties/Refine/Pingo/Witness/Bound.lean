import Refine.Pingo.Proof.BoundKeys
import Refine.Pingo.Proof.Bound.Rules
import Refine.Pingo.Proof.LateSteps.Name
import Refine.Pingo.Witness.Active
import Refine.Pingo.Witness.Keys
/-! # The premises of the bound forms can be met, and some steps reply -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
namespace Witness
open Witness.Keys
open Refine.Pingo.Bound (reveal prove score answer others)

/-- If each queue of the rounding ends within 2^56 turns on all seeds, a key of either form meets the premises of both claims on the steps, with stand-ins for
the calls that are not translated. -/
theorem boundMet (hw : Words64) (hq : Prompt) (form : key.bound.Form) : ∃ (_ : pingo.Keys) (Γ : Family) (key : key.bound.Key) (K : Signer Γ) (O : Outside)
    (D : Late.Draws) (live : _), key.form = form ∧ IsKey key.inner.val K ∧ Meets key.inner.val K O live ∧ Late.Meets key.inner.val O D := by
  let X : pingo.Keys := { calls with toExt := world }
  obtain ⟨k, σ, h', ht⟩ := signer_key hw
  obtain ⟨x, T, ρ, hg, hρ⟩ := exists_fit hw k h'.row.1 k.group.val.public.tr
  have h := key_fit h' x T
  obtain ⟨c, hc⟩ := exists_core hw h
  have t (t) (e : some t ∈ (fitted k x k.group.val.public.tr T).turns.val) : Prompt ∧ IsGroup (fitted k x k.group.val.public.tr T).group.val rows₀ ∧
      IsShape t.shape family.row ⟨1024, 0, 0, 0⟩ := by cases ht _ e; exact ⟨hq, hg, shape_is _⟩
  exact ⟨X, family, ⟨⟨_⟩, form, zeros _⟩, _, _, _, c.live, rfl, h, meets hw _ _ h.row.1 hc hρ _ _ t,
    Late.joined hw _ _ _ _ _ _ h.row.1 (fun _ _ _ _ w e => ⟨(hρ.2.1 _ _ _ _ w e).1, (hρ.2.1 _ _ _ _ w e).2.1⟩) fun _ u e => t u (List.mem_of_getElem? e)⟩

variable {Γ : Family} (K : Signer Γ) (O : Outside) (x : Pool) (tr : Bytes) (m : List Roots) (b : ℕ)
theorem first_attempt (hs : 0 < K.size) : Eats K.attempt (two 0) 0 :=
  (Eats.num (n := 0) (by norm_num)).bind1 (Eats.bind0 (f := fun _ => pure 0) (.need hs) (.pure 0))
theorem Eats.fails {β δ : Type} {p : P β} {f : β → P δ} {u u' v e} (h : Eats p u v) (h' : (f v u').run = some (.error e)) :
    ((p >>= f) (u ++ u')).run = some (.error e) := by rw [run_bind, h]; exact h'
theorem Eats.fails0 {β δ : Type} {p : P β} {f : β → P δ} {u v e} (h : Eats p [] v) (h' : (f v u).run = some (.error e)) :
    ((p >>= f) u).run = some (.error e) := h.fails h'
theorem none_fails {β δ : Type} {o : Option β} {f : β → P δ} {u e} (h : o = none) : ((orElse e o >>= f) u).run = some (.error e) := by
  rw [run_bind, run_orElse, h]; rfl
/-- An idle block replies to Reveal and then to Prove, in both forms, and in form 2 Answer on the passed attempt gives the reply of the plain step, where that replies. -/
theorem boundIdle (hs : 0 < K.size) : ∃ r₁ r₂ y₁ y₂ ct, Ends (reveal K x tr b [] [] .idle) r₁ (y₁, .approved ct) ∧
    Ends (prove K O x tr b (.approved ct)) r₂ (y₂, .passed ct 0) ∧ Ends (Late.prove K O x tr b (.approved ct)) r₂ (y₂, .passed ct 0) ∧
    ∀ s out z, Pingo.blocking (fun y tr r b => K.answer O y tr r b) (two b ++ (two 0 ++ s)) (.ready { x with blocks := x.blocks.set b (.approved ct) } tr m) =
      some (.ok out, z) → Ends (answer K O x tr m b (.passed ct 0)) (two 0 ++ s) (out, .used) := by
  have p (ct) : Ends (prove K O x tr b (.approved ct)) (two 0) (_, .passed ct 0) :=
    (first_attempt K hs).done (.pure _ _)
  refine ⟨replicate (64 * Γ.row.active) 0 ++ replicate 64 0, two 0, _, _, _, (Eats.need (by simp)).then0 ((Eats.take List.length_replicate).then
    ((Eats.take List.length_replicate).done (.pure _ _))), p _, p _, fun s out z e => .get ?_⟩
  refine (Eats.num (by norm_num)).then ((Eats.need rfl).then0 ((Eats.pure _).then0 ?_))
  exact (Eats.ends e).then0 (.pure _ _)

theorem scores_gated {part s} (hp : K.part (b % Γ.turns) = some part) (slot : K.slot b = some s) (ct mu : Bytes) : ∃ cms r y,
    Ends (score K O x tr b (.bound [] [] ct mu cms [])) r (y, .scored [] [] ct [] []) := by
  let sd : Bytes := replicate 48 0
  let cm (a : Slot Γ) : Dig := fix 64 (commitment (Bound.named K x tr b (Γ.seat K.j b a)) sd)
  have l (l : List (Place Γ)) (u : Bytes) (h : u.length = 32) : (l.foldl (fun s p => Bound.xor s (K.gate p ct p K.j)) u).length = 32 := by
    induction l generalizing u with
    | nil => exact h
    | cons a l ih => exact ih _ (by simp [Bound.xor, h, Signer.gate, Mldsa.read])
  refine ⟨(ofFn fun a => ofFn (cm a)).flatten, _, _, (Eats.orElse hp).then0 ((Eats.many _ (fun _ => sd) (fun _ => sd) fun _ => .take List.length_replicate).then
    ((Eats.take (l (others K) _ List.length_replicate)).done ((Eats.need rfl).then0 (Eats.then0 (v := []) ?_ ((Eats.orElse slot).then0
      ((Eats.pure _).then0 (.pure _ _)))))))⟩
  refine (Eats.orElse (v := []) rfl).bind0 ((Eats.need fun a => ?_).bind0 (.pure _))
  rw [Pl.chunk_fn cm a, getElem!_pos _ _ (by simp), List.getElem_map]
  exact (Pl.ofFn_digest ..).symm

theorem seals_zeros {part s w} (hp : K.part (b % Γ.turns) = some part) (slot : K.slot b = some s) (hs : 0 < K.size) (hw : O.twist tr b 0 (K.party K.j) = some w)
    (win : K.Window x b 0 ((range Γ.row.active).map fun _ => 0)) (ct : Bytes) (z : Attempt) (hz : ∀ t, Signer.leafOf z.fixed (.dir t) = 0) (c : Pick × ℤ) :
    ∃ r y p leaf, Ends (prove K O x tr b (.scored [] [z] ct [some c] [0])) r (y, .sealed p none leaf) ∧ p.proof = replicate (K.proofLength - 32) 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = two 0 ++ (range Γ.row.active).flatMap fun _ => two 0 := ⟨_, rfl⟩
  have n : number (r.take 2) = 0 := by rw [hr, List.take_left' (two_length 0), two, number_le]; rfl
  have own : (K.prove O x tr b (.scored [] [z] ct [some c] [0]) r).run = some (.error .Own) := by
    have e2 := Eats.many (p := score') Γ.row.active (fun _ => two 0) (fun _ => 0) fun _ => .score (by norm_num)
    rw [hr]
    refine (Eats.orElse hp).fails0 ((first_attempt K hs).fails ?_)
    rw [← List.append_nil (List.flatMap _ _)]
    refine e2.fails ?_
    rw [run_bind, run_done, if_pos rfl, Option.bind_eq_bind, Option.bind_some]
    dsimp only
    refine (Eats.orElse slot).fails0 ?_
    refine (Eats.orElse (v := c) rfl).fails0 ?_
    refine (Eats.need ⟨by rw [getElem!_pos _ _ (by simp), List.getElem_map]; rfl, win⟩).fails0 ?_
    refine (Eats.ends hw).fails0 ?_
    refine (Eats.orElse (v := z) rfl).fails0 ?_
    refine none_fails (if_neg fun h => ?_)
    have := h.2.1
    rw [Squares.Secrets.slack, Finset.sum_eq_zero fun t _ => by dsimp only; rw [hz t]; rfl] at this
    exact absurd this (by decide)
  have e : (tryCatch ((fun y => (y.1, true)) <$> K.prove O x tr b (.scored [] [z] ct [some c] [0]))
      (fun e => if e = .Own then pure (replicate K.proofLength 0, false) else throw e) r : ExceptT Abort Option _).run = some (.ok ((replicate K.proofLength 0, false), r)) := by
    rw [Bound.run_catch, map_eq_pure_bind, run_bind, own]; simp only [Option.bind_eq_bind, Option.bind_some, if_true]; rfl
  have go : EndsIn (prove K O x tr b (.scored [] [z] ct [some c] [0])) r fun y => ∃ p leaf, y.2 = .sealed p none leaf ∧
      p.proof = replicate (K.proofLength - 32) 0 := by
    refine .get ?_
    unfold EndsIn Ends
    rw [run_bind, e, Option.bind_eq_bind, Option.bind_some]
    exact (Eats.ends (n ▸ hw)).then0In ((Eats.orElse (v := z) (by rw [n]; rfl)).then0In ((Eats.orElse (v := c) (by rw [n]; rfl)).then0In
      (.pure ⟨_, _, rfl, List.drop_replicate⟩)))
  obtain ⟨⟨y, _⟩, g, p, leaf, rfl, h⟩ := go
  exact ⟨r, y, p, leaf, g, h⟩

/-- At some active signer Score passes (B1) on the sum of the gates, from a bound block with no attempt, and Prove seals zeros on a direction of
zero, which fails the test of Entries. Neither state is reached from Name. -/
theorem boundActive : ∃ (Γ : Family) (K : Signer Γ) (O : Outside) (x : Pool) (tr ct mu : Bytes) (b : ℕ), Γ.Active b K.j ∧
    (∃ cms r y, Ends (score K O x tr b (.bound [] [] ct mu cms [])) r (y, .scored [] [] ct [] [])) ∧
    ∃ a picks r y p leaf, Ends (prove K O x tr b (.scored [] a ct picks [0])) r (y, .sealed p none leaf) ∧ p.proof = replicate (K.proofLength - 32) 0 := by
  let K : Signer family := { signer fun _ => [] with blocks := 3, size := 1 }
  obtain ⟨s, slot⟩ := Option.isSome_iff_exists.1 (show (K.slot 2).isSome from List.find?_isSome.2 ⟨(2 : Fin 3), List.mem_finRange _, decide_eq_true rfl⟩)
  let x : Pool := ⟨[], [], [0, 0, family.row.v0], [], []⟩
  have win : K.Window x 2 0 ((range family.row.active).map fun _ => 0) := by
    unfold Signer.Window Coin.total
    rw [Finset.sum_eq_zero fun a _ => by rw [getElem!_pos _ _ (by simp), List.getElem_map]; rfl, add_zero]
    exact (by decide +kernel : Coin.rows[0].v0 ≤ ((Coin.rows[0].v0 : ℕ) : Coin.Score).val ∧ ((Coin.rows[0].v0 : ℕ) : Coin.Score).val < Coin.rows[0].v1)
  refine ⟨family, K, apart ⟨fun _ _ _ => none, fun _ _ => none, fun _ => false, fun _ _ => False⟩, x, [], [], [], 2, ⟨s, by simpa using List.find?_some slot⟩,
    scores_gated K _ x [] 2 rfl slot [] [], _, _, seals_zeros K _ x [] 2 rfl slot Nat.one_pos rfl win [] ⟨fixed₀, [], false, latent₀, 0⟩ (fun t => ?_) (pick₀, 0)⟩
  show ((Array.repeat 257#usize 0#i64).val[t.val]!).val = 0
  rw [Array.repeat_val, rep_get (n := (257#usize).val) _ t.2]; rfl

/-- Echo passes on some bytes in each pool that waits. -/
theorem echoes (h : List Bound.Held) : ∃ sum, Late.echo K sum ((.ended, h), some (.ready x tr m)) = (.ok (), (.ready x tr m, h), none) := by
  have l (l : List (Place Γ)) (u : Bytes) (h : u.length = 32) : (l.foldl (fun s p => Bound.xor s (Late.tag K p tr p K.j)) u).length = 32 := by
    induction l generalizing u with
    | nil => exact h
    | cons a l ih => exact ih _ (by simp [Bound.xor, h, Late.tag, Mldsa.read])
  exact ⟨_, by rw [Late.echo, if_neg (not_not.2 (l (others K) _ List.length_replicate)), if_pos rfl]⟩

theorem loaded_some {C d ρ y} {cert : Bytes} (hv : Eats (BoundKeys.verified C d y.bytes cert) [] (ρ, y)) (hy : Rl.Formed y) (k : Keyed ρ) (hN : ρ.N < 2 ^ 16)
    (hl : ∀ H ∈ k.held, (k.seed H).length = 32) : ∃ v, (BoundKeys.loaded C d (hashed "pingo/key-id" y.bytes 64) k.i cert (two k.i ++ y.bytes ++ k.held.flatMap k.seed ++
      tagOf (hashed "pingo/key-id" y.bytes 64) k.i (k.held.flatMap k.seed))).run = some (.ok v) := by
  have ls : (k.held.flatMap k.seed).length = 32 * k.held.length := Rl.flat_length _ _ _ hl
  generalize k.held.flatMap k.seed = seeds at *
  have lt : (tagOf (hashed "pingo/key-id" y.bytes 64) k.i seeds).length = 32 := Rl.hashed_length ..
  unfold BoundKeys.loaded
  rw [run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show (two k.i ++ y.bytes ++ seeds ++ tagOf (hashed "pingo/key-id" y.bytes 64) k.i seeds).length - 8258 = seeds.length by
    simp only [List.length_append, two_length, hy.length, lt]; omega, List.append_assoc, List.append_assoc, ← List.append_nil (two _ ++ _)]
  refine ⟨(⟨ρ, y, ⟨y.sid, y.salt, hashed "pingo/key-id" y.bytes 64, k.i, fun H => slice seeds 32 (k.held.idxOf H)⟩⟩, []), (Eats.num (k.i.2.trans hN)).bind ((Eats.take hy.length).bind ((Eats.take rfl).bind ((Eats.need rfl).bind0
    ((show Eats (underKid _ _ _) [] _ from (Eats.need rfl).bind0 hv).bind0 ((Eats.take lt).bind1 ((Eats.need rfl).bind0 ?_)))))) []⟩
  rw [dif_pos k.i.2]
  exact (Eats.need ls).bind0 (.pure _)

/-- The laws on the two schemes can be met, and then the bound load gives a store on some bytes, in either form. -/
theorem boundLoads (hw : Words64) (form : key.bound.Form) : ∃ (_ : pingo.Keys) (C : Crypto) (d stored cert : Slice U8) (filed : Digest × Usize), Obeys C ∧
    ∀ bd, ∃ s, keygen.bound.load d filed stored cert bd = ok (.Ok s) ∧ s.form = form := by
  let _ := calls
  let dd := BoundKeys.byte form :: desc.drop 1
  let rc : Record := { record with did := didOf dd }
  have fm : Rl.Formed rc := ⟨Rl.hashed_length .., record_formed.sid, record_formed.lst, record_formed.salt, record_formed.rho, record_formed.steps, record_formed.t⟩
  have e1 : 1 :: dd.drop 1 = desc := rfl
  have su : Eats (BoundKeys.setup crypto dd) [] first := (Eats.need (by cases form <;> simp [dd, BoundKeys.byte])).bind0 (e1 ▸ set_up)
  have vf : Eats (BoundKeys.verified crypto dd rc.bytes cert) [] (first, rc) :=
    su.bind0 ((Eats.need ⟨fm.length, List.length_replicate⟩).bind0 ((Eats.need fun _ _ => rfl).bind0 (fm.read.bind0 ((Eats.need rfl).bind0 (.pure _)))))
  have held : party.held.length = 6 := by decide +kernel
  obtain ⟨v, l⟩ := loaded_some vf fm party (by decide) fun _ _ => List.length_replicate
  obtain ⟨d, hd⟩ := Keys.slice_of dd (by simp only [dd, List.length_cons, List.length_drop, desc_length]; norm_num)
  obtain ⟨c, hc⟩ := Keys.slice_of cert (by rw [cert, List.length_replicate]; decide)
  generalize e : two party.i ++ _ ++ _ ++ _ = u at l
  obtain ⟨s, hs⟩ := Keys.slice_of u (by rw [← e]; simp only [List.length_append, two_length, fm.length, tagOf, Rl.hashed_length,
    Rl.flat_length party.seed 32 _ fun _ _ => List.length_replicate, held]; norm_num)
  obtain ⟨kid, hk⟩ := Keys.digest_of (hashed "pingo/key-id" rc.bytes 64) (Rl.hashed_length ..)
  refine ⟨calls, crypto, d, s, c, (kid, 0#usize), obeys, fun bd => ?_⟩
  have a := ((BoundKeys.loads crypto obeys hw tabulates).1 d s c).2 kid 0#usize bd
  rw [hk, hd, hc, hs, show (0#usize).val = party.i.val from rfl, l] at a
  obtain ⟨y | _, e, h⟩ := spec_imp_exists a
  · refine ⟨y, e, ?_⟩
    have := h.2.1
    revert this
    cases y.form <;> cases form <;> simp [dd, BoundKeys.byte]
  · exact h.elim

theorem bound_begins (form : key.bound.Form) (seed bd fresh : Bytes) : ∃ y,
    Eats (BoundKeys.begin crypto seed (didOf (BoundKeys.byte form :: desc.drop 1)) 0 (BoundKeys.byte form :: desc.drop 1) bd fresh) [] y := by
  have e1 : 1 :: (BoundKeys.byte form :: desc.drop 1).drop 1 = desc := rfl
  have su : Eats (BoundKeys.setup crypto (BoundKeys.byte form :: desc.drop 1)) [] first := (Eats.need (by cases form <;> simp [BoundKeys.byte])).bind0 (e1 ▸ set_up)
  have e : slice ((BoundKeys.byte form :: desc.drop 1).drop 161) 4160 0 = enrolled crypto seed := by
    rw [show (BoundKeys.byte form :: desc.drop 1).drop 161 = desc.drop 161 by rw [List.drop_succ_cons, List.drop_drop]]
    rw [keys_at 0 (by norm_num), keysOf, enrolled]; exact List.replicate_add 2592 1568 _
  refine Eats.some0 su (Eats.some0 (Eats.need rfl) ?_)
  rw [dif_pos ⟨show 0 < first.N by decide, e⟩]
  have many {ι β : Type} (l : List ι) (f : ι → P β) (h : ∀ i, ∃ v, Eats (f i) [] v) : ∃ v, Eats (l.mapM f) [] v :=
    ⟨_, Eats.mapM0 l (fun i => (h i).choose) fun i _ => (h i).choose_spec⟩
  have last {β δ : Type} {p : P β} {f : β → δ} (h : ∃ v, Eats p [] v) : ∃ w, Eats (p >>= fun x => pure (f x)) [] w := ⟨_, h.choose_spec.last⟩
  exact last (many _ _ fun j => last ⟨_, .orElse rfl⟩)
/-- The laws on the two schemes can be met, and then the bound start of the code gives a message, in either form. -/
theorem boundStarts (hw : Words64) (form : key.bound.Form) : ∃ (_ : pingo.Keys) (C : Crypto) (d : Slice U8), Obeys C ∧ (bytes d.val).head? = some (BoundKeys.byte form) ∧
    ∃ served, ∀ seed bd fresh, ∃ y, keygen.bound.KeyGen.start seed served 0#usize d bd fresh = ok (.Ok y) := by
  let _ := calls
  obtain ⟨d, hd⟩ := Keys.slice_of (BoundKeys.byte form :: desc.drop 1) (by simp only [List.length_cons, List.length_drop, desc_length]; norm_num)
  obtain ⟨_, b, -⟩ := BoundKeys.generates crypto obeys hw tabulates
  obtain ⟨served, hv⟩ := Keys.digest_of (didOf (BoundKeys.byte form :: desc.drop 1)) (Rl.hashed_length ..)
  refine ⟨calls, crypto, d, obeys, by rw [hd]; rfl, served, fun seed bd fresh => ?_⟩
  obtain ⟨y, hy⟩ := bound_begins form (bytes seed.val) (bytes bd.val) (bytes fresh.val)
  have b := b seed served 0#usize d bd fresh
  have hy := hy []
  rw [List.append_nil] at hy
  rw [hd, hv, show (0#usize).val = 0 from rfl, hy] at b
  obtain ⟨y | _, e, h⟩ := spec_imp_exists b
  exacts [⟨y, e⟩, h.elim]
/-- Name replies in the text, for each signer. -/
theorem boundNames (bd fresh : Bytes) : ∃ r y, Ends (Bound.opens K (1, 1) bd fresh) r y := by
  let r₀ := request (List.ofFn K.party) 1 1
  have l₀ : ((List.ofFn K.party).flatMap two).length = 2 * Γ.row.T := by
    have := input_length [] (List.ofFn K.party)
    rwa [input, List.nil_append, List.length_nil, Nat.zero_add, List.length_ofFn] at this
  obtain ⟨t, e₀⟩ : Ends (opens K (1, 1) []) r₀ (_, (1, 1), .named r₀ _) := by
    refine .get ?_
    rw [show r₀ = (List.ofFn K.party).flatMap two ++ (two 1 ++ two 1) from List.append_assoc ..]
    refine (Eats.take l₀).then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).done ((Eats.need ?_).then0 (.pure ..))))
    exact ⟨(List.append_assoc ..).symm, by norm_num⟩
  let x₀ := read (stream cshake "pingo/fresh" [[]]) 0 32
  refine ⟨r₀ ++ replicate 32 0, _, .get ((Eats.need (by simp)).then0 (Eats.then0 (v := (x₀, (1, 1), .named r₀ x₀)) (fun s => ?_) (.pure ..)))⟩
  have q : List.take ((r₀ ++ replicate 32 (0 : Fin 256)).length - 32) (r₀ ++ replicate 32 (0 : Fin 256)) = r₀ := by simp
  rw [q]
  show Option.bind (opens K (1, 1) [] r₀).run _ = _
  rw [e₀]; rfl

end Witness
end Refine.Pingo
