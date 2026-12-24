import Refine.Frazil.Proof.Party
import Refine.Frazil.Witness.Keys
/-! # A party that takes a batch and answers a List once -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil.Holder Classical
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Holder.Joining (ok_then err_then matches_cases)
open Holder.Committing (zero zeros zero_eq)
set_option maxRecDepth 100000

theorem rep {ty : UScalarTy} {n m : ℕ} {x : UScalar ty} (hx : x.val < m) : Sized n m (List.replicate n x) :=
  ⟨List.length_replicate, fun _ hy => List.eq_of_mem_replicate hy ▸ hx⟩
theorem ifTwo_le (p : Profile) (n : ℕ) : ifTwo p n ≤ n := by unfold ifTwo; split <;> omega

/-- One attempt, one kit and one coin, with zeros in all places but the verdict bits. -/
theorem made_met {p : Profile} (h : Listed p) (j : ℕ) (bit : U8 := 0#u8) (hbit : bit.val < 2 := by decide) : ∃ made : items.Made, FitMade p j made ∧ made.digest = zero ∧
    made.attempts.val.length = 1 ∧ made.kits.val.length = 1 ∧ made.order.coins.val = 1 ∧ made.order.turn.val = 0 ∧
      (made.kits.val[0]?.map (nats ·.bits.val)).getD [] = List.replicate (cells p) bit.val ∧ ∀ x ∈ (made.nonces.val[0]?.map (nats ·.own.val)).getD [] ++ nats made.own_step.val, x = 0 := by
  have hz := h.sizes
  have hd := h.deg_le
  have hb := h.bundles_le
  have hc := Proof.cells_mem p
  have hM := Proof.M₀_le p
  have hm := Proof.m₀_le p
  have t (n : ℕ) (hn : n < 2 ^ 20) : ifTwo p n < 2 ^ 20 := (ifTwo_le p n).trans_lt hn
  have pl (i : ℕ) : deg p * places i < 2 ^ 20 := by have := Proof.places_le i; nlinarith
  let own := if (garblers p 0 0).testBit j then ifTwo p 52 else 0
  have ho : own < 2 ^ 20 := by have := ifTwo_le p 52; simp only [own]; split <;> omega
  refine ⟨⟨⟨1#usize, if Three p then 1#usize else 0#usize, 1#usize, false, 0#usize⟩, zero, zero,
    filled 1 ⟨0#usize, Array.make 2#usize [filled _ 0#u64 (pl 0), filled _ 0#u64 (pl 1)], filled 1280 0#u32 (by omega), filled own 0#u32 ho, none⟩ (by omega),
    filled 1 ⟨filled (bundles p) 0#u32 (by omega), filled 256 0#u64 (by omega), filled _ 0#u64 (t 128 (by omega)),
      filled _ 0#u32 (t (52 * (p.f.val + 1)) (by omega))⟩ (by omega),
    filled 1 ⟨0#usize, 0#u64, filled (cells p) bit (by omega)⟩ (by omega),
    filled _ 0#u32 (t (52 * p.n.val) (by omega)), filled _ 0#u32 (t 52 (by omega))⟩, ⟨?_, ⟨by simp [filled_val], ?_⟩, ⟨by simp [filled_val], ?_⟩,
      ⟨?_, ?_⟩, (by (try simp only [filled_val]); exact rep (by simp; omega)), (by (try simp only [filled_val]); exact rep (by simp; omega))⟩, rfl, by simp [filled_val], by simp [filled_val], rfl, rfl,
      by simp [filled_val, nats], by simp +contextual [filled_val, nats, or_imp]⟩
  · unfold Admits; by_cases c : Three p <;> simp [c] <;> omega
  · intro a ha
    obtain rfl : a = 0 := by simpa [filled_val] using ha
    simp only [filled_val, List.getElem_replicate]
    refine ⟨by simp, fun i hi => ?_, (by (try simp only [filled_val]); exact rep (by decide)), (by (try simp only [filled_val]); exact rep (by simp; omega))⟩
    interval_cases i
    · show Sized _ _ (filled _ 0#u64 (pl 0)).val
      rw [filled_val]; exact rep (Nat.two_pow_pos _)
    · show Sized _ _ (filled _ 0#u64 (pl 1)).val
      rw [filled_val]; exact rep (Nat.two_pow_pos _)
  · intro x hx
    rw [filled_val] at hx
    rw [List.eq_of_mem_replicate hx]
    exact ⟨(by (try simp only [filled_val]); exact rep (by decide)), (by (try simp only [filled_val]); exact rep (by simp; omega)), (by (try simp only [filled_val]); exact rep (by simp; omega)), (by (try simp only [filled_val, h.late]); exact rep (by simp; omega))⟩
  · unfold madeKits; by_cases c : Three p <;> simp [c, filled_val]
  · intro y hy
    obtain rfl : y = 0 := by simpa [filled_val] using hy
    simp only [filled_val, List.getElem_replicate]
    exact ⟨⟨by simp; omega, by simp; omega, (by (try simp only [filled_val]); exact rep (hbit.trans_le (Nat.pow_le_pow_right two_pos (show 1 ≤ deg p by omega))))⟩, by simp⟩

theorem stocked_met (p : Profile) (made : items.Made) (ha : made.attempts.val.length = 1) (hk : made.kits.val.length = 1)
    (hc : made.order.coins.val = 1) : ∃ h, Stocked p made [List.replicate 2 (List.replicate 64 0)] h := by
  obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 ha
  obtain ⟨k, ek⟩ := List.length_eq_one_iff.1 hk
  refine ⟨⟨made.digest, made.rid, made.order.turn, filled 1 (some ⟨a, if Three p then none else some { k with bits := .new U8 }, zeros, .new U16,
    zero, .Sent⟩) (by omega), filled (if Three p then 1 else 0) (some (k, .Free)) (by split <;> omega), filled 1 true (by omega), ⟨made.steps⟩, 0#u32⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [filled_val, ea], fun i y hy => ?_⟩, by by_cases c : Three p <;> simp [filled_val, ek, c], by simp [filled_val, hc]⟩
  rw [ea] at hy
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain rfl : i = 0 := by simpa using hi
  refine ⟨_, by rw [filled_val]; rfl, rfl, rfl, zero_eq, rfl, ?_⟩
  split
  · exact ⟨rfl, Committing.zeros_eq⟩
  · exact ⟨by rw [ek]; rfl, Committing.zeros_eq⟩

/-- The bytes after S name item 0 of one batch in each place. -/
def tail (p : Profile) : Common.Bytes := 1 :: (List.replicate 8 0 ++ 1 :: List.replicate (3 * (1 + Memory.each p)) 0)
theorem names_tail (p : Profile) (m : Memory) : m.names p (tail p) =
    (orElse .Used (m.store.held (List.replicate 8 0))).map fun h => List.replicate (1 + Memory.each p) (bytes h.digest.val, 0) := by
  have z : number [0, 0] = 0 := by decide
  unfold Memory.names tail Memory.each
  by_cases c : Three p <;> rcases e : m.store.held (List.replicate 8 0) with _ | h <;> simp only [List.replicate] at e <;>
    simp [c, need, byteAt, List.range_succ, List.replicate, e, orElse, ok_then, err_then, z, Except.map, pure, Except.pure]
theorem pairs_same (p : Profile) (z : Ident) : Memory.pairs p (List.replicate (1 + Memory.each p) z) = [(z, z)] := by
  unfold Memory.pairs Memory.each
  by_cases c : Three p <;> simp [c, List.range_succ, List.replicate]
theorem signs_first {p : Profile} (h : Listed p) : Signs p 0 (2 ^ p.t.val - 1) := by
  have hz := h.sizes
  refine ⟨?_, ?_, by simp; omega, fun c => absurd c h.loose⟩
  · have : rising (2 ^ p.t.val - 1) = List.range p.t.val := Proof.rising_everyone (p := { p with n := p.t }) (by dsimp only; omega)
    simp [this]
  · have := Nat.pow_le_pow_right two_pos hz.2.2.2.1
    have := Nat.two_pow_pos p.t.val
    omega
theorem sign_list (aes s A) (m : Memory) (b : Common.Bytes) (w) : m.sign aes s (some A) (0 :: b) w = some (match m.start aes s A b w with
    | .ok x => (.ok x.1, x.2)
    | .error e => (.error e, m.closeNamed s.share.group.profile b)) := by
  have : m.settle s.share.group.profile 1024 (0 :: b) = (.ok (0 :: b), m) := settle_last (.inl (by simp [byteAt]))
  simp only [Memory.sign, this, Option.elim]
  rw [if_neg (by decide), if_neg (by simp), if_neg (by decide), decide_eq_false (by decide)]
  cases m.start aes s A b w <;> rfl

theorem both (W : Words64) (p : Profile) (row : Listed p) (aes) : (∃ X : Ext, Real X aes ∧ ∃ sh k P₀ made keys h P A, ∃ w b : Slice U8,
    sh.group.profile = p ∧ party.Party.new sh k = .ok (.Ok P₀) ∧ FitParty P₀ ∧ FitMade p sh.me.val made ∧ Stocked p made keys h ∧ With P₀ P ⟨[h], []⟩ ∧
    party.Party.take P w ⦃ r P₁ => r = .Ok () ∧ party.Party.sign P₁ (some A) b ⦃ r P₂ => (∃ v, r = .Ok v ∧ v.val.length = 64) ∧
      party.Party.sign P₂ (some A) b ⦃ r _ => r = .Err .Used ⦄ ⦄ ⦄) ∧
    (p.late → ∃ X : Ext, Real X aes ∧ ∃ P A, ∃ (b t : Slice U8) (d : Digest),
    FitParty P ∧ P.signer.share.group.profile = p ∧ byteAt (bytes t.val) 0 = 1 ∧ party.Party.announce P A b ⦃ r P₁ => (∃ v, r = .Ok v ∧ v.val.length = 64) ∧
      party.Party.waiting P₁ ⦃ w => w.val.map (·.list) = [d] ⦄ ∧ (¬ Three p → party.Party.sign P₁ none t ⦃ r P' => r = .Err .Order ∧ memory P' = memory P₁ ⦄) ∧
      party.Party.approve P₁ A d ⦃ r P₂ => r = .Ok () ∧ party.Party.approve P₂ A d ⦃ r _ => r = .Err .Order ⦄ ∧
        party.Party.decline P₂ d ⦃ r _ => r = true ⦄ ⦄ ⦄) := by
  obtain ⟨X, hX⟩ := real_met W aes
  have hz := row.sizes
  obtain ⟨sh, k, fit, hk, on, rfl, me⟩ := shares_met W p row 0#usize (by simp; omega)
  obtain ⟨r, e0, h0⟩ := spec_imp_exists (Holder.starts_holds.listed hX sh k fit hk)
  rcases r with P₀ | e
  swap; · exact absurd on h0.2
  obtain ⟨f0, rfl, -, -, -, w0, m0, -⟩ := h0
  set p := P₀.signer.share.group.profile with hp
  obtain ⟨made, fm, dg, la, lk, lc, -⟩ := made_met row P₀.signer.share.me.val
  obtain ⟨h, st, any⟩ : ∃ h, Stocked p made [List.replicate 2 (List.replicate 64 0)] h ∧ h.signers.val = 0 :=
    let ⟨h, s⟩ := stocked_met p made la lk lc; ⟨{ h with signers := 0#u32 }, ⟨s.names, s.attempts, s.kits, s.coins⟩, rfl⟩
  have l0 : P₀.lists.val = [] := by simpa [memory] using congrArg Memory.lists m0
  let P : party.Party := { P₀ with stock := filled 1 h (by omega) }
  have mP : memory P = ⟨[h], []⟩ := by simp [memory, P, filled_val, l0]
  have fP : FitParty P := ⟨f0.signer, mP ▸ ⟨⟨by simp, by simpa using Committing.stocked_fit row.served fm st ((if_neg row.bare.naming).mpr any)⟩, by simp,
    by simp, by simp, by simp⟩, by simp [P, w0], f0.named⟩
  have hd : bytes h.digest.val = List.replicate 64 0 := by rw [st.names.1, dg, zero_eq]
  have S32 : 2 ^ p.t.val - 1 < 2 ^ 32 := (Nat.sub_le ..).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  let S : U32 := ⟨BitVec.ofNat 32 (2 ^ p.t.val - 1)⟩
  have hS : S.val = 2 ^ p.t.val - 1 := u32_mk_val _ S32
  let A : party.Approval := ⟨(P₀.signer.share.group.kid, P₀.signer.share.group.tr), S, zero⟩
  let B : Common.Bytes := le 4 S.val ++ tail p
  have lB : B.length < 100 := by have := each_le p; simp [B, tail]; omega
  let b : Slice U8 := .from (unbytes (0 :: B)) (by have := usize_big; simp; omega)
  have hb : bytes b.val = 0 :: B := by simp [b]
  have order (m : Memory) (few : m.lists.length < 64) (all : ∀ g ∈ m.store, g.signers.val = 0) (u) : m.start aes P₀.signer A B u = (do
      let g ← orElse .Used (m.store.held (List.replicate 8 0))
      let z : Ident := (bytes g.digest.val, 0)
      let h ← orElse .Used (m.store.held z.1)
      need (m.store.FreeCoin z ∧ m.Offers p [(z, z)]) .Used
      let x := starts aes P₀.signer S.val (bytes zero.val) z (bytes h.rid.val) [(z, z)] (digests m.store [(z, z)]) u
      pure (x.2, ⟨([(z, z)].foldl (Memory.listed p) (m.store.change z.1 (coinSpent 0))).sweep, m.lists ++ [x.1]⟩)) := by
    have n4 : number (B.take 4) = S.val := by rw [List.take_left' (by simp), number_le]; exact Nat.mod_eq_of_lt S.hBounds
    have sg : Signs p P₀.signer.share.me.val S.val := by rw [me, hS]; exact signs_first row
    unfold Memory.start
    have yes {c : Prop} {e} (h : c) : need c e = .ok () := if_pos h
    simp only [n4, List.drop_left' (show (le 4 S.val).length = 4 by simp), B, names_tail, ← hp]
    rw [yes (by simp), yes ⟨sg, rfl, rfl, few⟩]
    cases m.store.held (List.replicate 8 0) with
    | none => rfl
    | some g =>
      have : (List.replicate (1 + Memory.each p) ((bytes g.digest.val, 0) : Ident))[0]! = (bytes g.digest.val, 0) := by
        rw [Nat.add_comm, List.replicate_succ]; rfl
      simp only [orElse, Except.map, ok_then, pairs_same, this]
      rw [yes (c := m.store.Serve _ _) fun _ _ g hg => .inl (all g (held_prefix hg).2)]
      rfl
  obtain ⟨w, w8, wl⟩ : ∃ w : Slice U8, (bytes w.val).take 8 = List.replicate 8 0 ∧ w.val.length = 2696 :=
    ⟨(filled 2696 0#u8 (by omega)).deref, by rw [deref_val, filled_val, ← bytes_take, List.take_replicate]; decide,
      by rw [deref_val, filled_val, List.length_replicate]⟩
  obtain ⟨⟨r, P₁⟩, et, h1⟩ := spec_imp_exists (takes_holds W P w fP)
  have pre : (List.replicate 8 0 : Common.Bytes) <+: List.replicate 64 0 := by decide
  have sP : P.stock.val = [h] := congrArg Memory.store mP
  simp only [uncurry'_pair, w8, sP, Store.batch, List.findIdx?_cons, hd, pre, decide_true, if_true, Option.bind_some, List.getElem?_cons_zero,
    Option.map_some, wl] at h1
  rw [if_pos (by rw [st.attempts.1, la])] at h1
  obtain ⟨rfl, h', took, w1⟩ := h1
  have s1 : P₁.signer = P₀.signer := by rw [w1.1]
  have m1 : memory P₁ = ⟨[h'], []⟩ := by rw [w1.2.1, mP]; rfl
  have hd' : bytes h'.digest.val = List.replicate 64 0 := by rw [took.1]; exact hd
  have any' : h'.signers.val = 0 := by rw [took.1]; exact any
  obtain ⟨a, ea⟩ := List.length_eq_one_iff.1 la
  obtain ⟨x0, ex, -, -, -, sent, -⟩ := st.attempts.2 0 a (by simp [ea])
  have free := took.2.2 0 _ ex
  simp only [Option.filter, sent, decide_true, if_true] at free
  obtain ⟨y, ey, hy, -⟩ := free
  have held (g : Common.Bytes) (c : g <+: List.replicate 64 0) : Store.held [h'] g = some h' := by rw [held_cons, hd', if_pos c]
  have opens (u) : ∃ x, (memory P₁).start aes P₀.signer A B u = .ok x ∧ (∀ o ∈ x.2.lists.getLast?, o.coin = (List.replicate 64 0, 0)) ∧ x.1.length = 64 ∧
      ∃ o, x.2.lists = [o] ∧ o.coin = (List.replicate 64 0, 0) ∧ o.positions.length = 1 ∧ o.steps = 0 ∧ o.picks = [] ∧ o.accept = [] ∧ o.waits = u ∧
        o.signers = A.signers.val ∧ o.mu = bytes A.mu.val := by
    have c : Store.FreeCoin [h'] (bytes h'.digest.val, 0) ∧ Memory.Offers p ⟨[h'], []⟩ [((bytes h'.digest.val, 0), (bytes h'.digest.val, 0))] := by
      obtain ⟨k0, ek⟩ := List.length_eq_one_iff.1 lk
      have e1 : h'.coins = h.coins ∧ h'.kits = h.kits := by rw [took.1]; exact ⟨rfl, rfl⟩
      simp only [Store.FreeCoin, Memory.Offers, Store.attemptMark, Store.kitMark, Store.attempt, Store.kit, hd', held _ (List.prefix_refl _),
        List.forall_mem_singleton]
      refine ⟨by simp [e1, st.coins, lc], by simp only [Option.bind_some, ey]; rw [hy]; rfl, by simp, fun t => by simp [t, e1, st.kits, ek]⟩
    rw [order _ (by simp [m1]) (by simp [m1, any']), m1]
    simp only [held _ pre, hd' ▸ held _ (List.prefix_refl _), orElse, ok_then, need, if_pos c]
    exact ⟨_, rfl, by simp [starts, hd'], by simp [starts, paddedK, kBytes], _, rfl, by simp [starts, hd'], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨X, hX, _, k, P₀, made, _, h, P, A, w, b, rfl, e0, f0, fm, st, ⟨rfl, mP, fP⟩, ?_⟩, fun late => ?_⟩
  swap
  · obtain ⟨x, first, -, len, o, eo, o1, o2, o3, o4, o5, o6, o7, o8⟩ := opens true
    have L := late_holds aes hX
    obtain ⟨⟨r, P₂⟩, ea, h2, w2⟩ := spec_imp_exists ((L.2 P₁ w1.2.2).2.1 A b _ _ (by rw [Memory.announce, hb, s1, if_pos late, sign_list, first]))
    rcases matches_cases h2 with ⟨_, -, e⟩ | ⟨v, _, rfl, e, hv⟩ <;> cases e
    have s2 : P₂.signer = P₀.signer := by rw [w2.1, s1]
    have m2 : (memory P₂).lists = [o] := by rw [w2.2.1, eo]
    obtain ⟨l, el⟩ : ∃ l, P₂.lists.val = [l] := List.length_eq_one_iff.1 (by simpa [memory] using congrArg List.length m2)
    have ol : o.first = bytes l.first.val := by
      have : opened l = o := by simpa [memory, el] using m2
      rw [← this]; rfl
    let T : Common.Bytes := List.replicate 10 0 ++ 1 :: List.replicate 64 0
    let t : Slice U8 := .from (unbytes (1 :: T)) (by have := usize_big; simp [T]; omega)
    refine ⟨X, hX, P₁, A, b, t, l.first, w1.2.2, by rw [s1], by simp [t, byteAt], ?_⟩
    rw [ea, spec_ok]
    refine ⟨⟨v, rfl, by rw [← bytes_length, hv, len]⟩, spec_mono (L.2 P₂ w2.2.2).1 fun r hr => ?_, fun two => ?_, ?_⟩
    · rw [m2] at hr
      simp only [List.filter_cons, o6, if_true, List.filter_nil, List.map_cons, List.map_nil] at hr
      obtain ⟨y, ey, hy⟩ := List.map_eq_singleton_iff.1 hr
      rw [ey, List.map_singleton, show y.list = l.first from Shelf.bytes_eq.1 ((congrArg Prod.fst hy).trans ol)]
    · refine spec_mono ((signing_holds aes hX P₂ w2.2.2).2.2 none t (.error .Order) (memory P₂) ?_) fun ⟨r, P'⟩ ⟨a, c⟩ => ⟨?_, c.2.1⟩
      · have st : (memory P₂).settle P₂.signer.share.group.profile 1024 (1 :: T) = (.ok (1 :: T), memory P₂) := by
          exact settle_last (.inl (by simp [byteAt]))
        have fd : (memory P₂).find (shortName T) = some 0 := by
          rw [Memory.find, m2, show shortName T = (List.replicate 8 0, 0) by decide, List.findIdx?_cons, if_pos (by simp [o1, pre])]
        simp only [show bytes t.val = 1 :: T by simp [t], Memory.sign, st, if_true, Memory.advance, fd, m2, Option.bind_some, List.getElem?_cons_zero,
          Option.map_some, show byteAt T 10 = 1 by decide]
        rw [if_neg (by decide), if_neg (by decide), if_pos ⟨⟨o6, by rw [Opened.due, s2, if_neg two]; omega⟩, by simp [Opened.Tested, o2, o3, o4, T]⟩]
      · rcases matches_cases a with ⟨_, rfl, e⟩ | ⟨_, _, -, e, -⟩ <;> cases e
        rfl
    · have e2 : (memory P₂).approve P₂.signer A (bytes l.first.val) = (.ok (), ⟨(memory P₂).store, [{ o with waits := false }]⟩) := by
        rw [Memory.approve, m2, List.findIdx?_cons, if_pos (decide_eq_true ⟨o6, ol, o7, o8⟩)]
        simp only [s2, A, if_true]; rfl
      refine spec_mono (((L.2 P₂ w2.2.2).2.2 l.first).1 A) fun ⟨r, P₃⟩ ⟨a, c⟩ => ?_
      rw [e2] at a c
      refine ⟨?_, spec_mono (((L.2 P₃ c.2.2).2.2 l.first).1 A) fun ⟨r, _⟩ ⟨a, _⟩ => ?_, spec_mono ((L.2 P₃ c.2.2).2.2 l.first).2 fun ⟨r, _⟩ ⟨a, _⟩ => ?_⟩
      · rcases matches_cases a with ⟨_, -, e⟩ | ⟨_, _, rfl, -, -⟩
        · cases e
        · rfl
      · rw [c.2.1, show Memory.approve _ _ _ _ = (.error .Order, _) by simp [Memory.approve, Opened.Lacks]; rfl] at a
        rcases matches_cases a with ⟨_, rfl, e⟩ | ⟨_, _, -, e, -⟩ <;> cases e
        rfl
      · rw [c.2.1] at a
        simpa [Memory.decline, ol, o5] using a
  obtain ⟨x, first⟩ := opens false
  rw [et, spec_ok]
  refine ⟨rfl, ?_⟩
  refine spec_mono ((signing_holds aes hX P₁ w1.2.2).2.2 (some A) b _ _ (by rw [hb, s1, sign_list, first.1])) ?_
  rintro ⟨r, P₂⟩ ⟨h1, w2⟩
  have s2 : P₂.signer = P₀.signer := by rw [w2.1, s1]
  have fm1 := w1.2.2.memory
  rw [s1] at fm1
  rcases matches_cases h1 with ⟨_, -, e⟩ | ⟨v, _, rfl, e, hv⟩ <;> cases e
  refine ⟨⟨v, rfl, by rw [← bytes_length, hv, first.2.2.1]⟩, ?_⟩
  have again : x.2.start aes P₀.signer A B = .error .Used := by
    obtain ⟨_, _, o, -, -, -, -, -, -, -, -, ex⟩ := start_ok first.1
    have last : x.2.lists.getLast? = some o := by simp [ex]
    have gone := ((spends_holds aes P₀.signer _ fm1 (by simp [m1])).2.1 A B _ _ x first.1 o last).2
    rw [first.2.1 o last] at gone
    have sub := sub_mem ((rules_holds aes P₀.signer _ fm1 B).2.2.2.1 A _ _ x first.1).1
    rw [order _ (by simp [ex, m1]) fun g hg => by
      obtain ⟨g', hg', later⟩ := sub g hg
      obtain rfl : g' = h' := by simpa [m1] using hg'
      rw [later.signers, any']]
    cases e : x.2.store.held (List.replicate 8 0) with
    | none => rfl
    | some g =>
      obtain ⟨g', hg', later⟩ := sub g (held_prefix e).2
      obtain rfl : g' = h' := by simpa [m1] using hg'
      simp only [orElse, ok_then, later.names.1, hd']
      cases x.2.store.held (List.replicate 64 0) with
      | none => rfl
      | some _ => simp only [ok_then, need, if_neg fun c : _ ∧ _ => gone c.1, err_then]
  refine spec_mono ((signing_holds aes hX P₂ w2.2.2).2.2 (some A) b _ _ (by rw [hb, s2, w2.2.1, sign_list, again])) ?_
  rintro ⟨r, _⟩ ⟨h2, -⟩
  rcases matches_cases h2 with ⟨_, rfl, e⟩ | ⟨_, _, -, e, -⟩ <;> cases e
  rfl
theorem met_holds : Holder.Met := fun W p row aes => (both W p row aes).1
theorem waited_holds : Waited := fun W p row late aes => (both W p row aes).2 late

end Refine.Frazil.Witness
