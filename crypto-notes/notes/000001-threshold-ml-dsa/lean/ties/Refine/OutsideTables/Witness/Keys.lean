import Refine.OutsideTables.Statement.Met
import Refine.OutsideTables.Proof.Pairs
import Refine.OutsideTables.Proof.Keys.Record
import Refine.OutsideTables.Proof.Sums.Base
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.Frazil.Witness.Party
import Refine.Frazil.Proof.Coordinator.Tools
import Refine.SeedEngine.Proof.Setup.Met
/-! # Outside calls, rows, keys and messages that meet the premises -/
noncomputable section
namespace Refine.OutsideTables.Proof.Met
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open Common (Bytes)
open Refine.Frazil (Serves Sized Listed Tabled deg places ringBits heldBits)
open Refine.Frazil.Witness (filled filled_val rep)
open Refine.SeedEngine.Proof.Setup (plainKem cutArray cutTo cutTo_length cutTo_cutTo cutTo_inj cutVec_bytes cutArray_bytes)

/-- An array with the given bytes. -/
theorem array_of (N : Usize) (x : Bytes) (h : x.length = N.val) : ∃ a : Array U8 N, bytes a.val = x := ⟨.from (unbytes x) (by simpa using h), by simp⟩
theorem digest_of (label x) : ∃ a : Digest, bytes a.val = digest label x := array_of 64#usize _ (by simp [digest, Mldsa.read])
def word (n : ℕ) : Usize := ⟨.ofNat _ n⟩
theorem word_val {n : ℕ} (h : n < 2 ^ 31) : (word n).val = n := usize_mk_val n (by have := @usize_big; omega)

attribute [local irreducible] cutTo in
theorem outside_met (W : Words64) : ∃ (X : Ext) (aes : Cipher) (κ : Kem), Joined.Outside aes ∧ Encapsulates κ ∧ ∀ p, Row p → ∃ setup d,
    (∀ j, (d j).length = 64) ∧ ∀ s, ∃ x, honestPairs κ p setup d s = .ok x := by
  obtain ⟨Y, hY⟩ := Frazil.Witness.aligned_met W fun _ _ _ => 0
  have sized : plainKem.Sized := ⟨cutTo_length 1568, fun k c x e => by rw [← Option.some.inj e]; exact cutTo_length 1568 c⟩
  let X : Ext := { toFrazil := Y
                   ext_public_key d := ok ⟨(cutArray 1568#usize d.val).to_slice⟩
                   outside_tables_ext_encapsulate _ c := ok (some (⟨(cutArray 1568#usize c.val).to_slice⟩, ⟨cutArray 32#usize c.val⟩))
                   outside_tables_ext_decapsulate _ c := ok (some ⟨cutArray 32#usize c.val⟩) }
  refine ⟨X, _, plainKem, hY, @Encapsulates.mk _ X sized (fun d => (spec_ok _).2 (cutVec_bytes 1568#usize _))
    (fun k c => (spec_ok _).2 (congrArg some (Prod.ext (cutVec_bytes 1568#usize _) (cutArray_bytes 32#usize _))))
    (fun d c => (spec_ok _).2 (congrArg some (cutArray_bytes 32#usize _))), fun p hp => ?_⟩
  have z := sizes hp
  let d : ℕ → Bytes := fun j => List.replicate 64 (Fin.ofNat 256 j)
  let setup := ((List.range p.m.val).map (parties p + ·)).map fun l => plainKem.key (d l)
  refine ⟨setup, d, fun _ => List.length_replicate, fun s => ?_⟩
  obtain ⟨x, e, -⟩ := agreed_holds plainKem p setup d s sized hp (by simp [setup])
    (fun k hk => let ⟨_, _, e⟩ := List.mem_map.1 hk; e ▸ sized.1 _) (by
      rw [← List.map_append, ← List.range_add]
      refine List.nodup_range.map_on fun a ha b hb e => ?_
      have := congrArg Fin.val (show Fin.ofNat 256 a = Fin.ofNat 256 b from cutTo_inj (n := 1568) (by omega) e)
      have := List.mem_range.1 ha; have := List.mem_range.1 hb
      simp only [Fin.val_ofNat] at *
      omega) fun j _ l _ => ⟨_, rfl, congrArg some (cutTo_cutTo (by omega) _)⟩
  exact ⟨_, e⟩

theorem rows_met (m h : ℕ) (e : table m h ≠ none) (n t : ℕ) (h2 : 2 ≤ t) (ht : t ≤ n) (hn : n ≤ 64) : ∃ p, Row p ∧ nats [p.m, p.h, p.n, p.t] = [m, h, n, t] := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 e
  have mem := Rows.table_mem e
  obtain ⟨κ, a, b, r, lv, rest, ey, sd, small⟩ : ∃ κ a b r lv rest, Frazil.table (2 * h + 1) m h = some (κ, [a, b, r, lv], rest) ∧
      Frazil.seedsOf (2 * h + 1) m h = (.All, h) ∧ κ < 32 ∧ a < 32 ∧ b < 32 ∧ r < 32 ∧ lv < 2 ^ 64 ∧ m < 32 ∧ h < 16 ∧
      ∃ u v w, x = [u, v, w] ∧ u < 32 ∧ v < 32 ∧ w < 32 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with c | c | c | c | c | c | c | c | c | c <;> obtain ⟨rfl, rfl, rfl⟩ := c <;>
      exact ⟨_, _, _, _, _, _, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, _, _, _, rfl, by decide, by decide, by decide⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, u, v, w, rfl, s8, s9, s10⟩ := small
  let q : frazil.profile.Profile := ⟨.Three, word (2 * h + 1), word m, word h, word κ, Array.make 2#usize [word a, word b], word r, .Three, 0#u32,
    ⟨.ofNat _ lv⟩, false, .All, word h, 0#u32, false, .None, 0#u8⟩
  have three : Frazil.Three q := rfl
  have wv : ∀ {k}, k < 128 → (word k).val = k := fun h => word_val (by omega)
  have lvv : (⟨.ofNat _ lv⟩ : U64).val = lv := Nat.mod_eq_of_lt s5
  have s : nats [q.t, q.n, q.f] = [2 * h + 1, m, h] := by simp only [q, nats, List.map, wv (show 2 * h + 1 < _ by omega), wv (show m < _ by omega), wv (show h < _ by omega)]
  have tq : Tabled q := by
    simp only [nats, List.map, List.cons.injEq, and_true] at s
    refine ⟨⟨_, by rw [s.1, s.2.1, s.2.2]; exact ey, wv (k := κ) (by omega), ?_⟩, by rw [if_pos three]; rfl, by rw [s.1, s.2.1, s.2.2, sd, ← s.2.2], .inl rfl, nofun,
      nofun, fun c => (c rfl).elim, fun c => (c rfl).elim⟩
    rw [if_pos three]
    simp only [q, nats, Array.make, Array.from_val, List.map, List.cons_append, List.nil_append, wv (show a < _ by omega), wv (show b < _ by omega),
      wv (show r < _ by omega), lvv]
  refine ⟨⟨word m, word h, word n, word t, q, Array.make 2#usize [word u, word v], word w⟩, ⟨?_, ?_, Rows.listed_of e tq s ⟨rfl, rfl, rfl⟩, three, rfl, ?_⟩, ?_⟩
  all_goals simp only [nats, Array.make, Array.from_val, List.map, List.cons_append, List.nil_append, wv (show m < _ by omega), wv (show h < _ by omega),
    wv (show n < _ by omega), wv (show t < _ by omega), wv (show u < _ by omega), wv (show v < _ by omega), wv (show w < _ by omega)]
  exacts [e, ⟨h2, ht, hn⟩, s]

variable {p : Profile}
/-- A record for each group of the row and each tie. -/
theorem record_of (hp : Row p) {g : frazil.key.Group} (hg : Frazil.FitGroup g) (e : g.profile = p.inner) (t : Digest) :
    ∃ r, FitRecord r ∧ r.profile = p ∧ r.group = g ∧ r.tie = t := by
  obtain ⟨kid, ek⟩ := digest_of "frazil-outside/kid" (bytes g.kid.val ++ bytes t.val)
  obtain ⟨nm, en⟩ := digest_of "frazil-outside/record" (profileBytes p ++ bytes t.val ++ Frazil.groupBytes g)
  exact ⟨⟨p, g, t, kid, nm⟩, ⟨hp, ⟨hg, e⟩, ek, en⟩, rfl, rfl, rfl⟩
def nil : Digest := Array.repeat 64#usize 0#u8
def pairsOf (hp : Row p) (j : Usize) (hd : Digest) : Pairs :=
  ⟨p, j, hd, nil, nil, filled (parties p) (Array.repeat 32#usize 0#u8) (by have := sizes hp; omega)⟩
theorem pairs_fit (hp : Row p) (j : Usize) (hd) (h : j.val < parties p) : FitPairs (pairsOf hp j hd) := ⟨hp, h, by simp [pairsOf, filled_val]⟩
/-- A vector of zeros. -/
def blank (l : Lens) (h : l.1 < 2 ^ 20 ∧ l.2 < 2 ^ 20) : forms.Both := ⟨filled l.1 0#u64 h.1, filled l.2 seed_engine.k.K.ZERO h.2⟩
theorem blank_has (l : Lens) (h) : Has l (blank l h) 0 :=
  has_iff.2 ⟨by rw [blank, filled_val]; exact Each.replicate _ fun _ => isP_small (n := 0) rfl (by norm_num) |> (by simpa using ·),
    by rw [blank, filled_val]; exact Each.replicate _ fun _ => elK_zero⟩
theorem groups_met (W : Words64) (hp : Row p) (a : ℕ) (ha : a < p.m.val) : ∃ (g : frazil.key.Group) (k : seed_engine.keys.Keys),
    Frazil.FitGroup g ∧ g.profile = p.inner ∧ Fit k ∧ Serves k.terms p.inner ∧ k.me = word a := by
  have z := sizes hp
  obtain ⟨X, -⟩ := Frazil.Witness.real_met W fun _ _ _ => 0
  obtain ⟨sh, k, f, hk, on, e, me⟩ := Frazil.Witness.shares_met W p.inner hp.base.1 (word a) (by rw [word_val (by omega), (Rows.inner_eq hp).2.1]; exact ha)
  exact ⟨sh.group, k, f.group, e, hk, e ▸ on.1, on.2.2.2.1.trans me⟩
theorem shares_met (W : Words64) (hp : Row p) (a : ℕ) (ha : a < p.m.val) :
    ∃ sh k x, FitShare sh ∧ Fit k ∧ FitPairs x ∧ MadeOn sh k x ∧ Serves k.terms p.inner ∧ pro sh = p ∧ sh.me.val = a := by
  have z := sizes hp
  have d := (Frazil.Proof.Keys.sizes hp.base.1.toTabled).2.2.2.2.1
  obtain ⟨g, k, hg, e, hk, sv, me⟩ := groups_met W hp a ha
  obtain ⟨r, hr, e1, e2, -⟩ := record_of hp hg e nil
  have wa : (word a).val = a := word_val (by omega)
  let sh : key.Share := ⟨r, word a, Array.repeat 32#usize 0#u8, filled 1280 0#u32 (by omega), filled (slots p) (filled (deg p.inner * 2816) 0#u64 (by omega)) (by omega),
    filled 128 0#u64 (by omega), filled (slots p) (blank (4, 1) (by simp)) (by omega), nil⟩
  obtain ⟨bd, eb⟩ := digest_of "frazil-outside/keys" (bytes r.«name».val ++ storesOf k (pairsOf hp (word a) g.holders) ++ bytes sh.own.val ++ vectorBytes sh)
  refine ⟨{ sh with bound := bd }, k, pairsOf hp (word a) g.holders, ⟨hr, by rw [e1]; exact wa ▸ ha, ⟨?_, ?_⟩, ⟨?_, fun v hv => ?_⟩, ?_, fun v hv => ?_⟩, hk,
    pairs_fit hp _ _ (by omega), ⟨e1, by rw [← e2]; rfl, me, rfl, eb⟩, sv, e1, wa⟩
  all_goals simp only [sh, filled_val, e1] at *
  · exact rep (by decide)
  · exact rep (by decide)
  · exact List.length_replicate
  · rw [List.eq_of_mem_replicate hv, filled_val]; exact rep (Nat.two_pow_pos _)
  · exact List.length_replicate
  · rw [List.eq_of_mem_replicate hv]; exact Has.self (blank_has ..)
theorem xor_length : ∀ (l : List Bytes) (a : Bytes), a.length = 32 → (∀ x ∈ l, x.length = 32) → (l.foldl xorBytes a).length = 32
  | [], _, h, _ => h
  | x :: l, a, h, k => xor_length l _ (by simp [xorBytes, h, k x]) fun y hy => k y (List.mem_cons_of_mem _ hy)
theorem admits_met (W : Words64) (hp : Row p) (j : ℕ) (h1 : p.m.val ≤ j) (h2 : j < parties p) :
    ∃ x b r, FitPairs x ∧ x.profile = p ∧ x.me.val = j ∧ admitted x b = .ok r := by
  have z := sizes hp
  obtain ⟨g, -, hg, e, -⟩ := groups_met W hp 0 (by omega)
  have wj : (word j).val = j := word_val (by omega)
  let x := pairsOf hp (word j) g.holders
  obtain ⟨t, et⟩ := digest_of "frazil-outside/tie" (bytes x.lists.val ++ bytes x.«name».val)
  obtain ⟨r, hr, e1, e2, e3⟩ := record_of hp hg e t
  have lg := Frazil.Proof.groupBytes_length hg
  let macs := xorAll ((everyone p).map fun a => keyMac (layerOf x (bytes r.kid.val))[a]! r a j)
  have lm : macs.length = 32 := xor_length _ _ List.length_replicate fun y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; simp [keyMac, mac, short, Mldsa.read]
  refine ⟨x, Frazil.groupBytes g ++ macs, r, pairs_fit hp _ _ (by omega), rfl, wj, ?_⟩
  rw [admitted, if_neg (by rw [List.length_append, lg, lm]; decide), ← lg, List.take_left, List.drop_left,
    Keys.claimed_of (p := x.profile) (t := tie x) (b := Frazil.groupBytes g) (r := r) ⟨hr, e1, by rw [e3]; exact et, by rw [e2]⟩]
  show (if _ then _ else if _ then _ else _) = _
  rw [if_neg (by rw [e2]; exact not_or.2 ⟨fun c => c rfl, by show ¬ (word j).val < p.m.val; omega⟩), if_pos (by show macs = _; simp only [macs, x, pairsOf, wj])]
theorem first_admitted (hp : Row p) : Admitted p (2 ^ p.t.val - 1) := by
  have z := sizes hp
  refine ⟨(Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  rw [numbers, List.length_map, show p.n.val = p.t.val + (p.n.val - p.t.val) by omega, List.range_add, List.filter_append, List.length_append,
    List.filter_eq_self.2 fun i hi => by simpa [Nat.testBit_two_pow_sub_one] using hi, List.filter_eq_nil_iff.2 fun i hi => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi; simp [Nat.testBit_two_pow_sub_one]]
  simp
/-- One attempt, a bundle of kits and one coin. -/
def one (p : Profile) : order.Order := ⟨Array.make 3#usize [1#usize, word (slots p), 1#usize], true, 0#usize, ⟨.ofNat _ (2 ^ p.t.val - 1)⟩⟩
theorem one_counts (hp : Row p) : count (one p) 0 = 1 ∧ count (one p) 1 = slots p ∧ count (one p) 2 = 1 ∧ (one p).signers.val = 2 ^ p.t.val - 1 := by
  have z := sizes hp
  refine ⟨rfl, word_val (by omega), rfl, Nat.mod_eq_of_lt ?_⟩
  exact (Nat.sub_lt (Nat.two_pow_pos _) one_pos).trans_le (Nat.pow_le_pow_right two_pos (by show _ ≤ 64; omega))
theorem one_fits (hp : Row p) : Fits p (one p) := by
  have z := sizes hp
  obtain ⟨a, b, c, d⟩ := one_counts hp
  exact ⟨by omega, by omega, by omega, by omega, b ▸ dvd_rfl, by show 0 < _; omega, d ▸ first_admitted hp⟩
theorem made_met (hp : Row p) {o} (f : Fits p o) : ∃ m, FitMade p m ∧ m.order = o := by
  have z := sizes hp
  have d := (Frazil.Proof.Keys.sizes hp.base.1.toTabled).2.2.2.2.1
  obtain ⟨f0, f1, -⟩ := id f
  refine ⟨⟨o, nil, nil, filled (count o 0) (Array.make 2#usize [filled (deg p.inner * 1280) 0#u64 (by omega), filled (deg p.inner * 1536) 0#u64 (by omega)]) (by omega),
    filled (count o 0) (filled 256 0#u64 (by omega)) (by omega), filled (count o 1) (blank (wireLens p) (by simp only [wireLens]; omega)) (by omega),
    filled (count o 1) (filled 128 0#u8 (by omega)) (by omega)⟩, ⟨f, by simp [filled_val], fun x hx a ha => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, rfl⟩
  all_goals
    rw [filled_val] at hx
    rw [List.eq_of_mem_replicate hx]
  · interval_cases a <;> simp only [Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, filled_val] <;> exact rep (Nat.two_pow_pos _)
  · rw [filled_val]; exact rep (by decide)
  · exact Has.self (blank_has ..)
  · rw [filled_val]; exact rep (Nat.two_pow_pos _)

/-! ## Messages of zeros -/
theorem number_zero (n : ℕ) : number (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [number, List.replicate_succ, List.map_cons, Nat.ofDigits_cons] at ih ⊢; rw [ih]; rfl
theorem unpack_zero {w c n : ℕ} (h : n = (c * w + 7) / 8) : unpack w c (List.replicate n 0) = some (List.replicate c 0) := by
  rw [unpack, if_pos ⟨by rw [List.length_replicate, h], by rw [number_zero]; exact Nat.two_pow_pos _⟩, number_zero]
  simp [split]
theorem unpackQ_zero : (unpackQ 1280 (List.replicate 3680 0)).isSome := by
  rw [unpackQ, unpack_zero (by norm_num), Option.filter_some, if_pos (decide_eq_true fun x hx => by rw [List.eq_of_mem_replicate hx]; decide)]; rfl
theorem unpackP_zero {c n : ℕ} (h : n = (c * 49 + 7) / 8) : (Large.unpackP c (List.replicate n 0)).isSome := by
  rw [Large.unpackP, unpack_zero h, Option.filter_some, if_pos (decide_eq_true fun x hx => by rw [List.eq_of_mem_replicate hx]; decide)]; rfl
theorem readVals_zero (l : Lens) : (readVals l (List.replicate (valLen l) 0)).isSome := by
  rw [readVals, if_pos List.length_replicate, Option.isSome_map, List.take_replicate]
  exact unpackP_zero (by unfold valLen; omega)
theorem part_zero {lens : List ℕ} {k : ℕ} (hk : k < lens.length) : partOf lens (List.replicate lens.sum 0) k = List.replicate lens[k]! 0 := by
  rw [← part_length (b := List.replicate lens.sum 0) List.length_replicate hk]
  exact List.eq_replicate_of_mem fun x hx => List.eq_of_mem_replicate (List.mem_of_mem_drop (List.mem_of_mem_take hx))
theorem total_isSome {α R : Type} [AddCommMonoid R] {l : List α} {f : α → Option R} (h : ∀ a ∈ l, (f a).isSome) : ∃ y, total l f = some y :=
  ⟨_, total_some.2 ⟨h, rfl⟩⟩
theorem enrol_met (hp : Row p) (S : ℕ) : ∃ l y, enrolSums p S l = .ok y := by
  have at' : ∀ a < p.m.val, ((List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum (0 : Fin 256))[a]! =
    List.replicate (enrolLens p S a).sum 0 := fun a ha => by simp [ha]
  refine ⟨(List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum 0, ?_⟩
  obtain ⟨a, ea⟩ := total_isSome (l := (enrollers p S).take (keepers p)) (f := fun a => (unpackQ 1280 (partOf (enrolLens p S a)
    ((List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum (0 : Fin 256))[a]! 0)).map fun y => cast y *
      fun _ => weight pointQ (-1) (setOf ((enrollers p S).take (keepers p))) a) fun a ha => by
    rw [at' a ((among_first hp S).2 a ha), part_zero (by simp [enrolLens]), Option.isSome_map]
    simpa only [enrolLens, List.getElem!_cons_zero, ifIn, if_pos ha] using unpackQ_zero
  obtain ⟨b, eb⟩ := total_isSome (l := (enrollers p S).take (keepers p)) (f := fun a => (readVals (132, 1) (partOf (enrolLens p S a)
    ((List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum (0 : Fin 256))[a]! 1)).map (· * weightAt p ((enrollers p S).take (keepers p)) a 0)) fun a ha => by
    rw [at' a ((among_first hp S).2 a ha), part_zero (by simp [enrolLens]), Option.isSome_map]
    simpa only [enrolLens, List.getElem!_cons_zero, List.getElem!_cons_succ, ifIn, if_pos ha] using readVals_zero _
  obtain ⟨c, ec⟩ := total_isSome (l := enrollers p S) (f := fun a => (readVals (512, 0) (partOf (enrolLens p S a)
    ((List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum (0 : Fin 256))[a]! 2)).map (· * weightAt p (enrollers p S) a 0)) fun a ha => by
    rw [at' a ((among_enrollers hp S).2 a ha), part_zero (by simp [enrolLens]), Option.isSome_map]
    simpa only [enrolLens, List.getElem!_cons_zero, List.getElem!_cons_succ, ifIn, if_pos ha] using readVals_zero _
  refine ⟨⟨a, b, c⟩, ?_⟩
  rw [enrolSums, if_neg (by simp)]
  have g : ∀ a < p.m.val, ((List.range p.m.val).map fun a => List.replicate (enrolLens p S a).sum (0 : Fin 256))[a]!.length = (enrolLens p S a).sum :=
    fun a ha => by rw [at' a ha, List.length_replicate]
  simp only [guard, if_pos g, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [ea, Option.bind_some, eb, Option.bind_some, ec, Option.bind_some]
  rfl
theorem bind_isSome {α β : Type} {x : Option α} {f : α → Option β} (h : ∃ a, x = some a) (k : ∀ a, (f a).isSome) : (x.bind f).isSome := by
  obtain ⟨a, rfl⟩ := h; exact k a
theorem hand_met (hp : Row p) {o} (f : Fits p o) : ∃ l y, handSums p o l = .ok y := by
  have z := sizes hp
  let m := (List.range p.m.val).map fun a => List.replicate (handLens p o a).sum (0 : Fin 256)
  have at' : ∀ a < p.m.val, m[a]! = List.replicate (handLens p o a).sum 0 := fun a ha => by simp [m, ha]
  have part : ∀ a < p.m.val, ∀ k ≤ macsAt p o, partOf (handLens p o a) m[a]! k = List.replicate (handLens p o a)[k]! 0 := fun a ha k hk => by
    rw [at' a ha, part_zero (by rw [lens_length]; omega)]
  have A : ∀ y < count o 0, (keptOf p o (fun a => partOf (handLens p o a) m[a]!) y).isSome := fun y hy => by
    have one : ∀ a < p.m.val, ∀ i < 5, partOf (handLens p o a) m[a]! (5 * y + i) = List.replicate (attemptLens p o a y)[i]! 0 := fun a ha i hi => by
      rw [part a ha _ (by unfold macsAt; omega), lens_attempt p a hy hi]
    refine bind_isSome (total_isSome fun a ha => ?_) fun _ => bind_isSome (total_isSome fun a ha => ?_) fun _ => bind_isSome (total_isSome fun a ha => ?_)
      fun _ => bind_isSome (total_isSome fun a ha => ?_) fun _ => bind_isSome (total_isSome fun a ha => ?_) fun _ => rfl
    all_goals beta_reduce
    · rw [Option.isSome_map, ← add_zero (5 * y), one a ((among_makers hp ..).2 a ha) 0 (by omega), unpack_zero]
      · rfl
      · simp only [attemptLens, List.getElem!_cons_zero, ifIn, if_pos ha]; omega
    · rw [Option.isSome_map, one a ((among_wide hp ..).2 a ha) 1 (by omega)]
      simpa only [attemptLens, List.getElem!_cons_zero, List.getElem!_cons_succ, ifIn, if_pos ha] using unpackQ_zero
    · rw [Option.isSome_map, one a ((among_senders hp ..).2 a ha) 2 (by omega)]
      exact unpackP_zero (by simp only [attemptLens, List.getElem!_cons_zero, List.getElem!_cons_succ, ifIn, if_pos ha, valLen]; omega)
    · rw [Option.isSome_map, one a (List.mem_range.1 ha) 3 (by omega)]
      exact unpackP_zero (by simp only [attemptLens, List.getElem!_cons_zero, List.getElem!_cons_succ, valLen]; omega)
    · rw [one a ((among_keepers hp ..).2 a ha) 4 (by omega), show (attemptLens p o a y)[4]! = valLen (0, 2 * keepers p) by
        simp only [attemptLens, List.getElem!_cons_zero, List.getElem!_cons_succ, ifIn, if_pos ha, valLen]; omega]
      exact readVals_zero _
  have K : ∀ y < count o 1, (kitOf p o (fun a => partOf (handLens p o a) m[a]!) y).isSome := fun y hy => by
    have lt : y / slots p < bundles p o := by
      obtain ⟨c, e⟩ := f.2.2.2.2.1
      rw [bundles, e, Nat.mul_div_cancel_left _ (by omega)]
      exact Nat.div_lt_of_lt_mul (e ▸ hy)
    have one : ∀ a < p.m.val, ∀ i < 2, partOf (handLens p o a) m[a]! (5 * count o 0 + 2 * (y / slots p) + i) =
        List.replicate (bundleLens p o a (y / slots p))[i]! 0 := fun a ha i hi => by rw [part a ha _ (by unfold macsAt; omega), lens_bundle p a lt hi]
    refine bind_isSome (total_isSome fun a ha => ?_) fun _ => bind_isSome (total_isSome fun a ha => ?_) fun _ => rfl
    all_goals beta_reduce
    · rw [Option.isSome_map, ← add_zero (5 * count o 0 + _), one a ((among_senders hp ..).2 a ha) 0 (by omega)]
      simpa only [bundleLens, List.getElem!_cons_zero, ifIn, if_pos ha] using readVals_zero _
    · rw [Option.isSome_map, one a (List.mem_range.1 ha) 1 (by omega)]
      exact readVals_zero _
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ((Frazil.Desk.Proof.mapM_range_isSome _ _).2 A)
  obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 ((Frazil.Desk.Proof.mapM_range_isSome _ _).2 K)
  refine ⟨m, ?_⟩
  have g : ∀ a < p.m.val, m[a]!.length = (handLens p o a).sum := fun a ha => by rw [at' a ha, List.length_replicate]
  rw [handSums, if_neg (by simp [m])]
  simp only [guard, if_pos g, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [ea, Option.bind_some, ek, Option.bind_some]
  exact ⟨_, rfl⟩

end Refine.OutsideTables.Proof.Met

namespace Refine.OutsideTables.Proof
open Met

theorem keysMet_holds : KeysMet := fun W => ⟨outside_met W, rows_met, fun _ hp => ⟨shares_met W hp, admits_met W hp,
  ⟨_, one_fits hp, by have := one_counts hp; have := sizes hp; omega⟩, fun _ f => ⟨made_met hp f, hand_met hp f, enrol_met hp _⟩⟩⟩

end Refine.OutsideTables.Proof
