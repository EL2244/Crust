import Refine.OutsideTables.Witness.Signer.Steps
import Refine.OutsideTables.Witness.Batch
import Refine.OutsideTables.Proof.Signer
import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # Signers that meet the premises -/
noncomputable section
namespace Refine.OutsideTables.Proof.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.list (Lasting Attempt Step)
open outside_tables.signer (Signer Approval Held)
open Common (Bytes)
open Refine.Frazil (Rich Try must drawn chunk)
open Refine.Frazil.Witness (filled filled_val)
open Refine.OutsideTables.Desk.Witness (vec_bytes noPick zb)

/-- A message that passes Take. -/
theorem take_met (s : Lasting) (rid : Bytes) (o : Order) : ∃ b, takes s rid o b = .ok () := by
  set p := s.record.profile
  obtain ⟨L, hL⟩ : ∃ L, L = count o 0 * 2688 + (count o 0 + count o 2) * (64 * keepers p) := ⟨_, rfl⟩
  have same : ∀ t t' : Bytes, ∀ a, shownBy p o (zeros L ++ t) a = shownBy p o (zeros L ++ t') a := fun t t' a => by
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    have cut : ∀ j (t : Bytes), j + 64 * keepers p ≤ L → piece (zeros L ++ t) j (64 * keepers p) = piece (zeros L) j (64 * keepers p) := fun j t h => by
      rw [piece, piece, List.drop_append_of_le_length (by simp [zeros]; omega), List.take_append_of_le_length (by simp [zeros]; omega)]
    have : (i + 1) * (64 * keepers p) ≤ (count o 0 + count o 2) * (64 * keepers p) := Nat.mul_le_mul_right _ hi
    have : (if i < count o 0 then i * (2688 + 64 * keepers p) + 2688 else count o 0 * 2688 + i * (64 * keepers p)) + 64 * keepers p ≤ L := by
      split
      · have : (i + 1) * 2688 ≤ count o 0 * 2688 := Nat.mul_le_mul_right _ ‹_›
        rw [hL]; nlinarith
      · rw [hL]; nlinarith
    simp only [toldShown, cut _ _ this]
  let mac := xorAll ((everyone p).map fun a => verdictMac (layerAt s)[a]! rid (shownBy p o (zeros L ++ []) a) a s.me.val)
  have lm : mac.length = 32 := xorAll_length fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact mac_length ..
  have lb : (zeros L ++ mac).length = L + 32 := by simp [zeros, lm]
  refine ⟨zeros L ++ mac, ?_⟩
  rw [takes, if_neg (by rw [lb, hL, takeLen, not_not]), if_pos]
  rw [lb, Nat.add_sub_cancel, List.drop_left' (by simp [zeros])]
  exact congrArg xorAll (List.map_congr_left fun a _ => by rw [same mac []])
/-- A List of one position on the first items of the only batch. -/
theorem start_met (R : Rich) (s : Lasting) {h : Held} (A : Approval) (e : A.record = s.record.«name» ∧ h.order.signers = A.signers)
    (f : Free h 0 0 ∧ Free h 1 0 ∧ Free h 2 0) : let x : Bytes := (ridOf h).take 8 ++ le 2 0
    Passes (Memory.start s { stock := [h] } (some A) (0 :: 1 :: (x ++ x ++ x))) := by
  intro x
  have lx : x.length = 10 := by simp [x, ridOf]
  generalize hb : 0 :: 1 :: (x ++ x ++ x) = b
  have b1 : (b.getD 1 0).val = 1 := by rw [← hb]; rfl
  have p0 : piece b (2 + 10 * 0) 10 = x := by rw [← hb, piece]; simp [← lx]
  have p1 : piece b (2 + 10 * 1) 10 = x := by rw [← hb, piece]; simp [← lx]
  have p2 : piece b (2 + 10 * 2) 10 = x := by
    rw [← hb, piece, show 0 :: 1 :: (x ++ x ++ x) = (0 :: 1 :: (x ++ x)) ++ x by simp, List.drop_left' (by simp [lx]), ← lx, List.take_length]
  have find : (Store.find [h] x).bind ([h][·]?) = some h := by simp [Store.find, List.findIdx?_cons, x, ridOf]
  have ix : number (x.drop 8) = 0 := by rw [List.drop_left' (by simp [ridOf])]; rfl
  have all : (Memory.named { stock := [h] } A b 1).run = some (.ok [(⟨ridOf h, 2, 0⟩, h), (⟨ridOf h, 0, 0⟩, h), (⟨ridOf h, 1, 0⟩, h)]) := by
    rw [Sign.named_eq]
    simp [Sign.upto, Sign.more, Except.bind, p0, p1, p2, find, ix, Sign.kindAt, f, e.2]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 f.2.2
  unfold Memory.start
  rw [b1]
  refine pass_need (by rw [← hb]; simp [lx]) (pass_must rfl (pass_need ⟨e.1, by simp⟩ ?_))
  rw [show Memory.named _ A b 1 = some _ from all]
  exact pass_must (a := bytes c.val) (congrArg (Option.map _) hc) (pass_drawn (Wet.keyed R ..) fun _ => pass_drawn (Wet.sends R ..) fun _ => pass_pure _)

theorem start_len {s : Lasting} {m : Memory} {A b y} (h : (m.start s A b).run = some (.ok y)) : y.1 = 12 + 20 * (b.getD 1 0).val := by
  simp only [Memory.start, Sign.run_need, Sign.run_must] at h
  obtain ⟨a, -, h⟩ := Sign.elim_ok (Sign.ite_ok h).2
  obtain ⟨all, -, h⟩ := Sign.bind_ok (Sign.ite_ok h).2
  simp only [Sign.run_must, Sign.run_drawn, Sign.run_pure] at h
  obtain ⟨coin, -, h⟩ := Sign.elim_ok h
  obtain ⟨sealed, -, h⟩ := Sign.elim_ok h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  rfl

variable [X : Ext]
theorem lived_met {aes} (hX : Standard X aes) (R : Rich) {s : Lasting} (f : FitLasting s) {o} (fo : Fits s.record.profile o)
    (c : 0 < count o 0 ∧ 0 < count o 1 ∧ 0 < count o 2) (me : s.me.val ∈ numbers s.record.profile o.signers.val) :
    ∃ G m seen n S μ l, Is G m ∧ G.s = s ∧ Lived s m seen [.listed n S μ l] := by
  have W := hX.words
  have hp := f.record.row
  have z := sizes hp
  have lt : (numbers s.record.profile o.signers.val).idxOf s.me.val < s.record.profile.t.val := fo.2.2.2.2.2.2.2 ▸ List.idxOf_lt_length_iff.2 me
  obtain ⟨body, hbody⟩ := vec_bytes (orderBytes o ++ List.replicate (64 * s.record.profile.t.val) 0) (by simp [orderBytes]; omega)
  obtain ⟨all, -, ha⟩ := spec_imp_exists (Frazil.Proof.all_served hp.base.1.served)
  rw [Desk.Proof.everyone_eq hp] at ha
  let q : seed_engine.name.Request := ⟨s.record.kid, s.record.group.setup, all, 0#u32, body, filled s.record.profile.m.val (Array.repeat 64#usize 0#u8) (by omega)⟩
  have fq : SeedEngine.Formed q := ⟨by show body.val.length < _; rw [← bytes_length, hbody]; simp [orderBytes]; omega, by
    have : members 0 = ∅ := by simp [members]
    simp only [q, targets, filled_val, List.length_replicate, ha, UScalar.ofNatCore_val_eq, this, Finset.union_empty]
    rw [members_setOf fun a h => by have := List.mem_range.1 h; omega, everyone, List.toFinset_range, Finset.card_range]⟩
  obtain ⟨rq, -, ex, one⟩ := Entered.encoded W fq
  let G₀ : Signer := ⟨s, some (Array.repeat 64#usize 0#u8), .new _, none, .new _, .new _⟩
  have i0 : Is G₀ { salt := some (List.replicate 64 0) } := ⟨f, ⟨⟨congrArg some zb, rfl⟩, rfl, rfl, .nil⟩, by simp, by simp, by simp, by simp⟩
  have j : Memory.joins s { salt := some (List.replicate 64 0) } (bytes rq.val) = .ok (rid q [], o) := by
    rw [Sign.joins_eq, Option.elim_some, dif_pos ex, one, show bytes q.body.val = _ from hbody, Entered.ordered W hp fo]
    refine if_pos ⟨rfl, rfl, ha, rfl, me, ?_, by simp⟩
    rw [show bytes q.body.val = _ from hbody, piece, ← List.drop_drop, List.drop_left' (by simp [orderBytes]), List.drop_replicate, List.take_replicate]
    congr 1; omega
  obtain ⟨⟨_, G₁⟩, -, k1⟩ := spec_imp_exists (signerTakes_holds aes hX G₀ _ rq i0).2.1
  simp only [show G₀.s = s from rfl, j] at k1
  obtain ⟨-, s1, i1⟩ := k1
  obtain ⟨b, hb⟩ := take_met s (rid q []) o
  have := fo.1; have := fo.2.2.1
  obtain ⟨v, hv⟩ := vec_bytes b (by
    rw [Sign.takes_length hb, takeLen]
    have : (count o 0 + count o 2) * (64 * keepers s.record.profile) ≤ 256 * 576 := Nat.mul_le_mul (by omega) (by omega)
    omega)
  obtain ⟨⟨_, G₂⟩, -, k2⟩ := spec_imp_exists (signerTakes_holds aes hX G₁ _ v.deref i1).2.2
  have ht : Memory.taking s { live := some (rid q [], o) } (rid q []) o b = .ok () := (if_neg (by simp [Store.find])).trans hb
  simp only [s1, show G₀.s = s from rfl, deref_val, hv, ht] at k2
  obtain ⟨-, h, st, s2, i2⟩ := k2
  replace s2 : G₂.s = s := s2.trans s1
  have i2 : Is G₂ { stock := [h] } := i2
  have l2 : Lived s { stock := [h] } [rid q []] [] := .take b _ o h (.join _ _ (.salt _ [] .new) j) rfl hb st (by simp)
  let A : Approval := ⟨s.record.«name», o.signers, Array.repeat 64#usize 0#u8⟩
  obtain ⟨y, hy⟩ := start_met R s (h := h) A ⟨rfl, by rw [st.names.2]⟩ ⟨let ⟨_, e, _⟩ := st.attempts.2 0 c.1; by simp only [Free]; rw [show _ = some _ from e]; rfl,
    by simp [Free, st.kits, c.2.1], by
      have := congrArg (·[0]?) st.coins
      simp only [List.getElem?_map, List.getElem?_range c.2.2, Option.map_some, Option.map_eq_some_iff] at this
      obtain ⟨_, e, _, rfl, -⟩ := this
      simp [Free, e]⟩
  obtain ⟨m, hm⟩ : ∃ m : Bytes, m = 0 :: 1 :: ((ridOf h).take 8 ++ le 2 0 ++ ((ridOf h).take 8 ++ le 2 0) ++ ((ridOf h).take 8 ++ le 2 0)) := ⟨_, rfl⟩
  rw [← hm] at hy
  have lm : m.length = 32 := by simp [hm, ridOf]
  have m0 : m.getD 0 0 = 0 := by rw [hm]; rfl
  have y1 : y.1 = m.length := by rw [start_len hy, lm, hm]; rfl
  obtain ⟨o', el, -⟩ := Sign.start_approved hy
  obtain ⟨u, hu⟩ := vec_bytes m (by omega)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (Wet.sign R s { stock := [h] } (some A) m)
  obtain ⟨⟨_, G₃⟩, -, -, s3, i3⟩ := spec_imp_exists (signs_holds aes hX G₂ _ (some A) u.deref w i2 (by rw [s2, deref_val, hu]; exact hw))
  have l3 := Lived.sign (some A) m w l2 hw
  have en : Memory.entry s { stock := [h] } (some A) m = some (.ok (y.1, y.2.1), y.2.2) := by rw [Memory.entry, m0, if_pos (Fin.val_zero _), hy]; rfl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (l := m) (by omega)
  rw [events, en] at l3
  · simp only [y1, List.drop_length, events, event, m0, el] at l3
    exact ⟨G₃, _, _, _, _, _, _, i3, s3.trans s2, by simpa using l3⟩
  · nofun

end Refine.OutsideTables.Proof.Listed

namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Listed
open Refine.Frazil (chunk)
open Refine.OutsideTables.Desk.Witness (noPick)

theorem signerMet_holds [outside_tables.Ext] : SignerMet := fun aes hX R p hp => by
  have W := hX.words
  have z := sizes hp
  obtain ⟨shares, -, ⟨o, fo, c⟩, -⟩ := (keysMet_holds W).2.2 p hp
  obtain ⟨sh, -, -, fit, -, -, -, -, rfl, -⟩ := shares 0 (by omega)
  obtain ⟨t, -, ht⟩ := spec_imp_exists (Frazil.Proof.offsets_spec hX sh.record.group (fit.record.group.1.mono fit.record.group.1.row.served))
  obtain ⟨ns, -, hn⟩ := spec_imp_exists (numbers_spec W hp o.signers)
  obtain ⟨me, rest, em⟩ := List.exists_cons_of_length_pos (l := ns.val) (by rw [← nats_length, hn, fo.2.2.2.2.2.2.2]; omega)
  have mem : me.val ∈ numbers (pro sh) o.signers.val := by rw [← hn, em]; simp [nats]
  obtain ⟨s, f, es, em'⟩ : ∃ s : list.Lasting, FitLasting s ∧ s.record.profile = pro sh ∧ s.me = me :=
    ⟨⟨sh.record, t, ⟨Frazil.Witness.filled (parties (pro sh)) (Array.repeat 32#usize 0#u8) (by omega)⟩, me, 0#u64⟩,
      ⟨fit.record, ht, by simp [Frazil.Witness.filled_val], by
        obtain ⟨i, hi, e⟩ := List.mem_map.1 mem
        have := List.mem_range.1 (List.mem_filter.1 hi).1
        show (pro sh).m.val ≤ me.val ∧ me.val < parties (pro sh); omega⟩, rfl, rfl⟩
  rw [← em'] at mem
  generalize pro sh = p at *
  subst es
  have hS := fo.2.2.2.2.2.2
  set n := keepers s.record.profile with hn'
  let tell : Common.Bytes := List.replicate (32 * n) 0
  let sealed := (List.range n).flatMap fun k => commitTo (kidAt s) (it 2 0) (keepersOf s.record.profile 0 0)[k]! (chunk 32 tell k)
  have l64 : ∀ k, (commitTo (kidAt s) (it 2 0) (keepersOf s.record.profile 0 0)[k]! (chunk 32 tell k)).length = 64 := fun _ => by simp [commitTo, Mldsa.read]
  have ls : sealed.length = 64 * keepers s.record.profile := by
    simp only [sealed, List.length_flatMap, l64, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; omega
  let u (j : ℕ) := showing (kidAt s) (it 0 0) (keepersOf s.record.profile 0 0)[j / 2]! (j % 2) (kOf (chunk 32 tell (j / 2)))
  have l32 : ∀ j, (u j).length = 32 := fun _ => by simp [u, showing, Mldsa.read]
  obtain ⟨a, fa, ea⟩ := attempt_met hp ((List.range (2 * n)).flatMap u) (by
    simp only [List.length_flatMap, l32, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; omega)
  have st := fun seeds l step two => state_met W R f hS sealed ls seeds l fa step two
  have one : ∀ (kind : Fin 256) (i : Fin 256) seeds step told, (∀ x ∈ seeds, List.length x < 2 ^ 20) → 1 ≤ kind.val ∧ kind.val ≤ 7 →
      told.length = toldBytes s.record.profile kind.val → Passes (Memory.onList s (opened o.signers.val sealed seeds [place 0 a step, place 1 a .Listed]) kind.val i.val told) →
      ∃ G m b out m', Is G m ∧ G.s.record.profile = s.record.profile ∧ (b.getD 0 0).val = kind.val ∧ (∃ o ∈ m.lists, o.coin.short = piece b 1 10) ∧
        m.sign G.s none b = some (.ok out, m') := fun kind i seeds step told l k t ⟨y, e⟩ => by
    obtain ⟨G, h, rfl, is, -⟩ := st seeds l step true
    exact ⟨G, _, _, _, _, is, rfl, rfl, ⟨_, List.mem_singleton.2 rfl, by rw [piece]; simp [← short_it 2 0, opened]⟩, sign_one rfl (short_it ..) kind i k t e⟩
  have shows : Passes (Memory.onList s (opened o.signers.val sealed none [place 0 a .Answered, place 1 a .Listed]) 6 0 (1 :: tell)) := by
    refine pass_must rfl (pass_map _ (pass_need ⟨rfl, rfl, le_rfl⟩ (pass_need (fun k hk => ?_) (pass_pure _))))
    have := chunk_flatMap u 32 l32 (2 * n) (2 * k + 1) (by have : k < n := hk; omega)
    simp only [u, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega] at this
    exact this.symm.trans (by rw [show bytes (place 0 a .Answered).took.shown.val = _ from ea]; rfl)
  have lt : (1 :: tell).length = toldBytes s.record.profile 6 := by simp [tell, toldBytes, hn', add_comm]
  refine ⟨?_, fun kind hk => ?_, ?_, ?_, ?_⟩
  · obtain ⟨G, m, seen, x, S, μ, l, a, e, b⟩ := lived_met hX R f fo c mem
    exact ⟨G, m, seen, x, S, μ, l, a, by rw [e], e ▸ b⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one 1 0 none .Listed tell nofun (by simp) (by simp [tell, toldBytes, hn']) (pass_must rfl (pass_need rfl (pass_map _ (pass_need rfl
        (pass_need (fun k hk => (chunk_flatMap _ 64 l64 n k hk).symm) (pass_pure _))))))
    · exact one 3 0 none .Masked (pack 49 [0]) nofun (by simp) (by simp [pack, toldBytes]) (pass_must rfl (pass_must
        (Batch.Proof.Codes.unpackLarge_pack (l := [0]) (by simp)) (pass_must (a := noPick) (if_neg nofun) (pass_need rfl (pass_drawn (Wet.keyed R ..) fun _ =>
        pass_drawn (Wet.rounds R ..) fun _ => pass_drawn (Wet.shares R ..) fun _ => pass_drawn (Wet.shares R ..) fun _ => pass_drawn (Wet.sends R ..) fun _ => pass_pure _)))))
    · obtain ⟨w, hw, -⟩ := read_written (4, 1) 0
      exact one 4 0 none .Opened (valBytes (4, 1) 0) nofun (by simp) (valBytes_len ..) (pass_must rfl (pass_must hw (pass_need ⟨rfl, .inl rfl⟩
        (pass_drawn (Wet.shares R ..) fun _ => pass_drawn (Wet.shares R ..) fun _ => pass_drawn (Wet.sum_some fun _ => Frazil.Rich.map_some (Wet.token R ..))
          fun _ => pass_drawn (Wet.sends R ..) fun _ => pass_pure _))))
    · exact one 5 0 none .Answered [] nofun (by simp) rfl (pass_must rfl (pass_map _ (pass_must (a := noPick) (if_neg nofun) (pass_need rfl
        (pass_drawn (Wet.sum_some fun _ => Wet.long R ..) fun _ => pass_drawn (Wet.pads R ..) fun _ => pass_drawn (Wet.keyed R ..) fun _ => pass_pure _)))))
    · exact one 6 0 none .Answered _ nofun (by simp) lt shows
    · exact one 7 0 none .Listed [] nofun (by simp) rfl (pass_must rfl (pass_need rfl (pass_pure _)))
    · obtain ⟨G, h, rfl, is, -⟩ := st none nofun .Listed true
      exact ⟨G, _, 8 :: (it 2 0).short ++ [2], _, _, is, rfl, rfl, ⟨_, List.mem_singleton.2 rfl, by rw [piece]; simp [← short_it 2 0, opened]⟩, by
        rw [Memory.sign, Sign.entries_cons _ _ (by simp), Memory.entry]
        simp only [show ((8 :: (it 2 0).short ++ [2]).getD 0 0 : Fin 256).val = 8 from rfl, show ((8 :: (it 2 0).short ++ [2]).getD 11 0 : Fin 256).val = 2 from rfl,
          show (8 :: (it 2 0).short ++ [2] : Common.Bytes).length = 12 from rfl]
        rfl⟩
  · obtain ⟨G, h, rfl, is, eh, at', c0⟩ := st none nofun .Answered true
    obtain ⟨y, e⟩ := shows
    refine ⟨G, _, _, _, _, is, rfl, rfl, by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, opened, short_it],
      sign_one rfl (short_it ..) 6 0 (by simp) lt e, by simp [Free, at'], ?_⟩
    have ep : y.1.places.drop 1 = [place 1 a .Listed] := by
      simp only [Memory.onList, Opened.shows, Sign.run_must, Sign.run_map, Sign.run_need, Sign.run_pure] at e
      obtain ⟨_, -, e⟩ := Sign.elim_ok e
      obtain ⟨_, e', rfl⟩ := Sign.map_ok e
      cases (Sign.ite_ok (Sign.ite_ok e').2).2
      rfl
    have fr : Free { h with kits := Frazil.alter h.kits 1 fun _ => true, attempts := Frazil.alter h.attempts 1 fun _ => some a } 0 1 := by
      simp [Free, at']
    refine ⟨_, List.mem_filter.2 ⟨?_, by
      simp only [decide_eq_true_eq]; exact Or.inl ⟨0, by omega, 1, by show 1 < count h.order 0; omega, fr⟩⟩, fr⟩
    simp only [ridOf] at eh
    simp [Memory.close, ep, release, Listed.place, Store.at, it, eh, ridOf]
  · obtain ⟨G, h, rfl, is, -⟩ := st (some []) (by simp) .Listed false
    exact ⟨G, _, _, _, [], is, rfl, rfl, rfl, rfl, rfl⟩
  · rintro G m o x seeds c ⟨is, -, e, ep, es, st⟩ pk
    obtain ⟨y, hy⟩ : Passes (Memory.onList G.s o 2 0 []) := pass_must (by rw [ep]; rfl) (pass_must es (pass_need ⟨st, .inl rfl⟩ (by
      rw [pk]; exact pass_drawn (x := keyAt G.s o.S) (Wet.keyed R ..) fun _ => pass_drawn (Wet.rounds R ..) fun _ => pass_drawn (Wet.shares R ..) fun _ =>
        pass_drawn (Wet.sends R ..) fun _ => pass_pure _)))
    obtain ⟨l, hl⟩ := Desk.Proof.forall₂_at is.2.1.lists (i := 0) (y := o) (by rw [e]; rfl)
    exact ⟨_, _, sign_one e (hl.coin.1 ▸ Desk.Proof.short_length _) 2 0 (by simp) rfl hy⟩

end Refine.OutsideTables.Proof
