import Refine.ChainFields.Main
import Refine.Seed.Witness.Votes
/-! # The premises can be met, and honest votes make a certificate

codec_met gives calls that meet Codec. honest runs the translated calls on the table of an honest session in which all
parties deal, under stand-ins for hashes, ML-KEM and ML-DSA. long_keys arranges and restores one certificate with a party
that missed the dealing. The controls show that premises are needed. None shows a false field refused. -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

/-- The Rust value of a certificate whose parts have their lengths. -/
def ofCert (c : Cert) : votes.Certificate :=
  ⟨c.seed.map fun s => Rust.arr 32#usize fun i => s.getD i.val 0, (vecOf c.tail).slice,
    Rust.arr 16#usize fun i => c.voters.getD i.val 0, (vecOf c.fields).slice⟩
/-- The codec of the specification, beside any calls of Varve. -/
abbrev withCodec (X : varve_keys.Ext) : Ext where
  toVarveKeys := X
  codec_encoded c := ok (vecOf (toCert c).bytes)
  codec_first n b := ok ((first n.val (Rust.bytes b.val)).map fun c => (ofCert c, ⟨BitVec.ofNat _ c.bytes.length⟩))

theorem bytes_arr (N : Usize) (s : Bytes) (h : s.length = N.val) :
    Rust.bytes (Rust.arr N fun i => s.getD i.val 0).val = s := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [Rust.arr, Rust.bytes, Rust.unbytes, h2]

theorem codec_met (w : Words64) (X : varve_keys.Ext) : @Codec (withCodec X) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  refine ⟨fun c h1 h2 => (spec_ok _).2 ?_, fun n b hn => (spec_ok _).2 ?_⟩
  · have := bytes_le (toCert c) fun s hs => by obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hs; simp
    have h1 : c.tail.val.length < 2 ^ 32 := h1
    have h2 : c.fields.val.length < 2 ^ 32 := h2
    simp only [toCert, Rust.bytes_length, Array.length, List.Vector.length_val] at this
    rw [vecOf_val (by have : c.voters.val.length = 16 := by simp
                      simp only [toCert]; omega), Rust.bytes_unbytes]
  · cases e : first n.val (Rust.bytes b.val) with
    | none => rfl
    | some c =>
      obtain ⟨⟨f1, f2, f3, f4⟩, p⟩ := first_fits e
      have lb : c.bytes.length ≤ Usize.max := p.length_le.trans (by simp)
      have mf : maxFields n.val ≤ 32 * 1024 + 341 * (16 + 32 * 341) := by
        have : faults n.val ≤ 341 := by unfold faults; omega
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul this (by omega))
      have back : toCert (ofCert c) = c := by
        obtain ⟨s, t, v, f⟩ := c
        dsimp only at f1 f2 f3 f4
        have sl : ∀ x : Bytes, x.length ≤ Usize.max → Rust.bytes (vecOf x).slice.val = x := fun x h => by
          rw [show (vecOf x).slice.val = (vecOf x).val from rfl, vecOf_val h, Rust.bytes_unbytes]
        simp only [toCert, ofCert, sl t (by omega), sl f (by omega), bytes_arr 16#usize v f3, Option.map_map]
        cases s with
        | none => rfl
        | some s => simp only [Option.map_some, Function.comp, bytes_arr 32#usize s (f1 s rfl)]
      simp only [Option.map_some, back, Rust.usize_mk_val _ lb]

theorem nats_key (k : Refine.Seed.Key) : Rust.nats (Rust.unbytes ((Refine.Seed.Session.keyBytes k).map (Fin.ofNat 256))) =
    Refine.Seed.Session.keyBytes k := by
  rw [Rust.nats, Rust.unbytes, List.map_map, List.map_map, Refine.Seed.Session.keyBytes, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Nat.mod_eq_of_lt (k i).isLt)

attribute [local irreducible] Refine.Seed.Session.rising
open Refine.Seed Refine.Seed.Witness in
/-- For each size of committee and each plan in range there are outside calls that meet Codec, under which all parties
found a session, go through its rounds and finish. The table of party 1 meets the premises of Tables and serves the
committee with fields for f + 1 helpers. On view 1 each member's own voter signs a field of that size, which passes, and
the fields give a certificate with a seed, which passes. -/
theorem honest (w : Words64) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl) (hp : PlanOk pl) :
    ∃ (_ : Ext) (p : votes.Prepared) (id : ℕ → varve.setup.Identity), Codec ∧ p.setup.val.n.val = n ∧
      (∃ caller ls seed secret fresh r bs d z r', Founded caller pl ls p.setup.val seed secret id ∧
        Ran p.setup.val id fresh 8 r bs ∧ varve.log.deliver bs 1#u16 = ok d ∧
        varve.session.Member.finish (r 1) p.setup.val d.slice = ok (.Ok z, r') ∧ z.table = p.table) ∧
      (∃ O, ∃ t : Bridge.Made p.setup.val, Bridge.CallsAre O ∧ SetupOk p.setup.val ∧ Bridge.Formed t ∧
        Session.TableIs O.H t p.table ∧ Bridge.Accepted p.setup.val p.table) ∧
      ∃ (h size : Usize) (l : Slice (U32 × Option bytes.bytes.Bytes)), h.val = p.setup.val.f.val + 1 ∧
        size.val = 24 + 32 * h.val ∧ votes.Prepared.serves p p.setup.val.n h = ok true ∧
        l.val.map (·.1.val) = List.range n ∧ ∃ reads, votes.Reads.table ⟨p⟩ = ok reads ∧
        let s : votes.Side := ⟨0#u64, p.setup.val.n, reads⟩
        (∀ x ∈ l.val, ∃ vt b, varve.table.Voter.new (id (x.1.val + 1)) (u16 (x.1.val + 1)) p.table.head
            p.table.capsules.slice = ok (some vt) ∧ votes.Side.sign s size (some ⟨vt⟩) s.epoch 1#u64 = ok (some b) ∧
          x.2 = some b.slice ∧ votes.Side.passes s s.epoch 1#u64 x.1 b.slice = ok true) ∧
        ∃ c v, votes.Side.assemble s l = ok (.Ok (c, 1#u64)) ∧ votes.Side.verify s s.epoch 1#u64 c = ok (some (some v)) := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨sk, vk, -, hh, hk, hsig, -, caller, ls, st, seed, secret, id, fresh, hn, hF, hl⟩ := stand_in n n4 n128 pl hp
  let X := standIn sk vk
  obtain ⟨K, hK⟩ := kems hh hk
  obtain ⟨hs, signer, vk', h⟩ := smooth (calls_are hh hk hsig) (laws hk hsig) (correct hsig) (by omega) hF hl
  have hH := (calls_are hh hk hsig).1
  generalize (@calls X).toSession = H at h hH
  obtain ⟨r, bs, ran, g⟩ := stages hs h hH
  obtain ⟨root, hd⟩ := g.done hs h hH
  have of1 : Of st 1#u16 := ⟨by simp, by have := hs.1; simp; omega⟩
  obtain ⟨d, z, r', e0, e2, -⟩ := hd 1#u16 of1
  obtain ⟨p1, e1⟩ := of_iff hs hH of1
  have hx := g.table h hH p1 (e1.symm ▸ e2)
  have one : (1 : F) ∈ party st := (Session.Proof.mem_committee hs.2.1).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  have ht := Bridge.Proof.formed_of (g.reached 1 one) rfl
  let O : Bridge.Calls := ⟨H, K, fun a u b => read (varve.hash.seed (da a) (num _ u) (sl b)) key 0⟩
  have hO : Bridge.CallsAre O := ⟨hH, hK, fun a u b => by simp only [O, da_eq, num_eq, sl_eq]; exact reads (hh.seed ..) _ _⟩
  let E := withCodec X
  let p : votes.Prepared := ⟨⟨st⟩, z.table⟩
  obtain ⟨hA, sd, row, made', voters⟩ := tables w E O p (last H st id fresh) hO hs ht hx (Bridge.Proof.accepted hs ht hx)
  obtain ⟨_, er, hh', rfl, hH'⟩ := spec_imp_exists made'
  generalize eA : answers O (last H st id fresh) p.table.head = A at hA sd
  let s : votes.Side := ⟨0#u64, st.n, .Table ⟨p⟩ hh'⟩
  let S : Side := ⟨0, n, .table A⟩
  have An : A.n = n := hA.1.trans hn
  have is : Is s S := ⟨rfl, hn.symm, by show 1 ≤ n; omega, by show n ≤ 1024; omega, A, rfl, hA, An, hH'⟩
  obtain ⟨sg, ps, vf, asm⟩ := sides w s S is
  have tb : S.table 1 = some A := by
    obtain ⟨o, e, ho, -⟩ := spec_imp_exists (hA.2.2.2.2.2 1#u64)
    obtain rfl : o = some 0#usize := by simpa [row] using e.symm
    simp [S, Side.table, show A.seeded 1 = true from ho.symm]
  have f42 : st.f.val ≤ 42 := by have := hs.2.2.1; omega
  let hu : Usize := ⟨BitVec.ofNat _ (st.f.val + 1)⟩
  let size : Usize := ⟨BitVec.ofNat _ (24 + 32 * (st.f.val + 1))⟩
  have hv : hu.val = st.f.val + 1 := Rust.usize_mk_val _ (by omega)
  have sv : size.val = 24 + 32 * (st.f.val + 1) := Rust.usize_mk_val _ (by omega)
  have serves : votes.Prepared.serves p st.n hu = ok true := by
    obtain ⟨b, e, hb⟩ := spec_imp_exists ((admits p).1 st.n hu)
    obtain ⟨rw, hrw, -⟩ := Bridge.Proof.reads O _ _ p.table hO hs ht hx (rowAt st 1)
    rw [e, hb.2 ⟨rfl, by show st.f.val < _; omega, List.ne_nil_of_mem (List.mem_of_getElem? hrw)⟩]
  have each : ∀ i : Fin n, ∃ b : alloc.vec.Vec U8, (∃ vt, varve.table.Voter.new (id (i.val + 1)) (u16 (i.val + 1))
      p.table.head p.table.capsules.slice = ok (some vt) ∧ votes.Side.sign s size (some ⟨vt⟩) s.epoch 1#u64 = ok (some b)) ∧
      b.length = size.val ∧ S.Passes 0 1 i.val (Rust.bytes b.val) := fun i => by
    have jv : (u16 (i.val + 1)).val = i.val + 1 := val_u16 (by omega)
    have of : Of st (u16 (i.val + 1)) := ⟨by omega, by omega⟩
    obtain ⟨pj, ej⟩ := of_iff hs hH of
    obtain ⟨_, made, vt, rfl, own⟩ := spec_imp_exists (voters (id (i.val + 1)) (u16 (i.val + 1)) z.table.capsules.slice 0#u64 st.n
      hh' (by omega) rfl)
    have deals : pt (u16 (i.val + 1)) ∈ (last H st id fresh).dealers :=
      (Honest.dealers_of (q := Session.plan H st st.n.val) (e := es H st id fresh) 0 _ rfl).ge pj
    obtain ⟨l, fl, sh⟩ := (Bridge.Proof.fields O st _ z.table (rowAt st 1) (u16 (i.val + 1))
      (Bridge.keyOf O (id (i.val + 1)) (last H st id fresh) (rowAt st 1) (pt (u16 (i.val + 1)))) hs ht hx (by omega)).2 pj
      ⟨{0}, (own_reads hs pj _ (by rw [ej, jv])).1⟩
    have kl : l = Session.keyBytes (Bridge.keyOf O (id (i.val + 1)) (last H st id fresh) (rowAt st 1)
        (pt (u16 (i.val + 1))) 0) := by
      have := fl; rw [Bridge.fieldOf, if_pos deals] at this; exact (Option.some.inj this).symm
    have len : (l.map (Fin.ofNat 256)).length = 32 := by simp [kl, Session.keyBytes]
    obtain ⟨o, e, ho⟩ := spec_imp_exists (sg size _ _ s.epoch 1#u64 own)
    have fd : ∃ b, field size.val 1 (l.map (Fin.ofNat 256)) = some b := ⟨_, if_pos (by omega)⟩
    obtain ⟨b, fd⟩ := fd
    have : S.sign size.val (fun view => (Bridge.fieldOf O (last H st id fresh) (rowAt st view) (pt (u16 (i.val + 1)))
        (Bridge.keyOf O (id (i.val + 1)) (last H st id fresh) (rowAt st view) (pt (u16 (i.val + 1))))).map
        (·.map (Fin.ofNat 256))) 0 1 = some b := by
      rw [Side.sign, if_pos rfl, tb, Option.bind_some, Option.mem_def.1 fl]; exact fd
    obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 (ho.trans this)
    obtain ⟨l40, -, -, pass⟩ := signed.1 size.val 1 _ b (by omega) fd
    refine ⟨v, ⟨vt, made, e⟩, by simpa [← hv] using l40, hv ▸ (pass S A i.val tb i.isLt ?_).2 ?_⟩
    · rw [len, Table.len, if_pos]
      rw [hA.2.2.2.2.1, show Rust.nats p.table.head.dealers.val = Session.numbers (last H st id fresh).dealers from
        congrArg (·.2.2.1) hx.1]
      exact List.mem_map.2 ⟨pt (u16 (i.val + 1)), Session.Proof.mem_rising.2 deals, by rw [ej, jv]⟩
    · rw [← eA]
      refine sh _ ?_
      rw [kl]; exact nats_key _
  choose b hb using each
  let l : Slice (U32 × Option bytes.bytes.Bytes) :=
    .from (List.ofFn fun i : Fin n => (⟨BitVec.ofNat 32 i.val⟩, some (b i).slice)) (by simp; omega)
  have iv : ∀ i : Fin n, (⟨BitVec.ofNat 32 i.val⟩ : U32).val = i.val := fun i => Nat.mod_eq_of_lt (by have := i.isLt; omega)
  refine ⟨E, p, id, codec_met w X, hn, ⟨caller, ls, seed, secret, fresh, r, bs, d, z, r', hF, ran, e0, e2, rfl⟩,
    ⟨O, _, hO, hs, ht, hx, Bridge.Proof.accepted hs ht hx⟩, hu, size, l, hv, by rw [sv, hv], serves, ?_, _, er, fun x hx => ?_, ?_⟩
  · simp only [l, Slice.from_val, List.map_ofFn, Function.comp_def, iv]
    exact List.ext_getElem (by simp) (by simp)
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (by simpa [l] using hx)
    obtain ⟨⟨vt, made, e⟩, l40, pass⟩ := hb i
    obtain ⟨o, e', ho⟩ := spec_imp_exists (ps s.epoch 1#u64 ⟨BitVec.ofNat 32 i.val⟩ (b i).slice (by show 8 ≤ (b i).length; omega))
    exact ⟨vt, b i, by rw [iv]; exact made, e, rfl, by rw [e', ho.2 (by rw [iv]; exact pass)]⟩
  obtain ⟨c, e1, fits, e2, -⟩ := assembled S 1 (List.ofFn fun i : Fin n => (i.val, Rust.bytes (b i).val))
    (fun A' e => by cases e; exact ⟨sd, An⟩) (by show 1 ≤ n; omega)
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 Fin.val_injective) (by simp [S, quorum])
    fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact (hb i).2.2
  obtain ⟨r, er, hr⟩ := spec_imp_exists (asm l fun x hx y hy => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (by simpa [l] using hx)
    obtain rfl := Option.some.inj hy
    show 8 ≤ (b i).length
    have := (hb i).2.1; omega)
  have el : (l.val.map fun x => (x.1.val, x.2.map (Rust.bytes ·.val))) =
      (List.ofFn fun i : Fin n => (i.val, Rust.bytes (b i).val)).map fun x => (x.1, some x.2) := by
    simp only [l, Slice.from_val, List.map_ofFn, Function.comp_def, iv]; rfl
  rw [el, e1] at hr
  cases r with
  | Err e => cases hr
  | Ok x =>
    obtain ⟨c', view⟩ := x
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (Except.ok.inj hr)
    obtain rfl : view = 1#u64 := UScalar.eq_of_val_eq hv
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (vf s.epoch 1#u64 c')
    have e2' := e2
    obtain ⟨keys, x, hx, -⟩ := (verified S 1 A _ tb sd (by
      have : faults n ≤ 42 := by unfold faults; omega
      have : faults n * (16 + 32 * faults n) ≤ 42 * (16 + 32 * 42) := Nat.mul_le_mul this (by omega)
      have := fits.2.2.2
      unfold maxFields at this
      dsimp only [S] at this ⊢; omega) _).1 e2
    rw [show S.verify s.epoch.val (1#u64 : U64).val (toCert c') = _ from e2', hx] at ho
    obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨v, rfl, -⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨c', v, er, eo⟩

/-! ## Four members, of whom party 2 missed the dealing -/
def keys2 : Bytes := 5 :: (zeros 15 ++ List.replicate 64 200)
def keys3 : Bytes := List.replicate 32 201
def trio : _root_.Consensus.Cert := [(0, zeros 3309), (1, zeros 3309), (2, zeros 3309)]
def cert (keys1 : Bytes) : Cert := ⟨some (zeros 32), [], 7 :: zeros 15, keys1 ++ keys2 ++ keys3⟩
theorem named : parties (7 :: zeros 15) = [1, 2, 3] := by decide +kernel
def body (keys1 : Bytes) : Bytes := (cert keys1).bytes ++ Refine.Chain.encodeList 4 trio
theorem fits4 {keys1 : Bytes} (h1 : keys1.length = 32) : (cert keys1).Fits 4 :=
  ⟨by simp [cert, zeros], by simp [cert], by simp [cert, zeros], by simp [cert, h1, keys2, keys3, zeros, maxFields, faults]⟩
theorem listed4 : Refine.Chain.Listed 4 trio.length (Refine.Chain.encodeList 4 trio) trio :=
  ⟨by decide, rfl, by simp [trio], by simp [trio, zeros, -List.reduceReplicate], rfl⟩
instance (b : Bytes) : Decidable (Helped 4 b) := by unfold Helped; infer_instance
/-- The starts among nine places. -/
theorem starts_nine (b : Bytes) (h : b.length = 144) :
    starts 4 b = ((List.range 9).filter fun i => Helped 4 (b.drop (16 * i))).length := by
  have step : ∀ k, k ≤ 9 → starts 4 (b.drop (16 * (9 - k))) =
      ((List.range' (9 - k) k).filter fun i => Helped 4 (b.drop (16 * i))).length := by
    intro k
    induction k with
    | zero => intro _; rw [starts, if_pos (List.drop_of_length_le (by omega))]; rfl
    | succ k ih =>
      intro hk
      rw [starts, if_neg (by intro z; have := congrArg List.length z; simp at this; omega), List.drop_drop,
        show 16 * (9 - (k + 1)) + 16 = 16 * (9 - k) by omega, ih (by omega), List.range'_succ,
        show 9 - (k + 1) + 1 = 9 - k by omega, List.filter_cons]
      by_cases c : Helped 4 (b.drop (16 * (9 - (k + 1))))
      · rw [if_pos c, if_pos (decide_eq_true c), List.length_cons, Nat.add_comm]
      · rw [if_neg c, if_neg (by simpa using c), Nat.zero_add]
  simpa [List.range_eq_range'] using step 9 le_rfl

/-- The keys of a dealer, of the missing party and of a dealer are arranged and restored, by Undone. -/
theorem long_keys : ∃ a, arrange 3389 4 (body keys3) = some a ∧ restore 3389 4 a = some (body keys3) := by
  have h := (undone 88 4 1 (cert keys3) _ trio [keys3, keys2, keys3] (by decide) (fits4 (by decide +kernel)) listed4 rfl
    (by simp [cert]) (by show ∀ j ∈ parties (7 :: zeros 15), j ≤ 4; rw [named]; decide)
    (by rw [if_pos (by rfl)]; exact ⟨by decide, named, by unfold Shaped; decide +kernel⟩)).2
    fun _ => by rw [Plain, starts_nine _ (by decide +kernel)]; decide +kernel
  exact ⟨_, h.1, h.2.2 (by decide +kernel)⟩

/-- If the first dealer's key begins like a set of two helpers, arrange refuses. -/
theorem look_alike : arrange 3389 4 (body (3 :: (zeros 15 ++ List.replicate 16 9))) = none := by
  have hd : (_root_.Consensus.be 2 4 ++ Refine.Chain.bitmap 4 (trio.map (·.1))).length = head 4 := by
    rw [List.length_append, be_length, Refine.Chain.Coding.bitmap_length]; rfl
  have ones3 : ones ((_root_.Consensus.be 2 4 ++ Refine.Chain.bitmap 4 (trio.map (·.1))).drop 2) = trio.length := by
    rw [List.drop_left' (be_length 2 4), ones_bitmap (by simp [trio]) (by simp [trio]), List.length_map]
  have ex : ∃ c, Refine.Chain.Listed 4 trio.length
      (_root_.Consensus.be 2 4 ++ Refine.Chain.bitmap 4 (trio.map (·.1)) ++ trio.flatMap (·.2)) c := ⟨trio, listed4⟩
  have who : signers 4 trio.length (_root_.Consensus.be 2 4 ++ Refine.Chain.bitmap 4 (trio.map (·.1)) ++ trio.flatMap (·.2)) =
      some (trio.map (·.1)) := by
    rw [signers, dif_pos ex, Refine.Chain.listed_unique ex.choose_spec listed4]
  rw [body, Refine.Chain.encodeList, arrange, ← List.append_assoc, cut_eq (fits4 (by decide +kernel)) hd, Option.bind_some]
  simp only [ones3, who, Option.bind_some]
  refine if_neg fun q => absurd (q.2 rfl).2 ?_
  rw [Plain, starts_nine _ (by decide +kernel)]; decide +kernel

/-- A field of fewer than eight bytes makes the code panic. -/
theorem short_field : ∀ r, votes.view_of (.from [] (by simp)) ≠ ok r := by
  intro r h
  simp [votes.view_of, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h

/-- Long keys that end in zeros are restored as a short key, so Undone needs a byte that is not zero. -/
theorem zeros_lost : kept 4 (1 :: zeros 79) ≠ 1 :: zeros 79 := by
  intro h
  have := congrArg List.length h
  simp [kept, zeros] at this

end Refine.ChainFields
