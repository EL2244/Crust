import Rime.Counted.Proof.Answers.Eqs
import Rime.Counted.Proof.Answers.ShaLay
import Rime.Proof.Shake.TurnString
open Cost Rime.Counted.Strings Rime.Encoding Rime.Whole
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 7000
namespace Rime.Counted.Answers
open Classical Cost.Val Common Rime.Keygen Cost.Flat
open Rime
open Common (Bytes Out Prog call unif)
open Rime.Shake (moveString Described moveString_off moveString_code described_long described_move)
open Cost.Data (code)
variable {x : Caps} {Q' : Type} [_root_.Cost.Data Q'] {R' : Q' → Type} [∀ z, _root_.Cost.Data (R' z)] {D : Val → PMF ℤ} {π : Prices} {i : ℕ} {θ : Ghost x}

theorem pb_eq {n : ℕ} (b : B n) : pb b = body b.bytes + 2 ^ (8 * n) := by rw [pb, pack_eq, bytes_length]
theorem pb_top {n : ℕ} (b : B n) : pb b / 2 ^ (8 * n) = 1 := by
  have := body_lt b.bytes; rw [bytes_length] at this
  rw [pb_eq, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt this]
theorem bytesAt_mod (n u : ℕ) : bytesAt n (u % 2 ^ (8 * n)) = bytesAt n u := funext fun i => Fin.ext (by
  simp only [bytesAt, Library.Tables.bytesOf, Val.nat, Fin.val_ofNat]
  obtain ⟨k, e⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  rw [← pow8, show 256 ^ n = 256 ^ i.val * (256 * 256 ^ k) by rw [← pow_succ', ← pow_add, ← e], Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod])
theorem pb_bytesAt {n u : ℕ} (h : u / 2 ^ (8 * n) = 1) : pb (bytesAt n u) = u := by
  have := code_bytesAt (Nat.mod_lt u (Nat.two_pow_pos (8 * n)))
  rw [bytesAt_mod, code_pb] at this
  have e := Nat.mod_add_div u (2 ^ (8 * n))
  rw [num.inj this]; rw [h] at e; omega
theorem bytesAt_pb {n : ℕ} (b : B n) : bytesAt n (pb b) = b :=
  List.ofFn_injective (Inj.out (α := Bytes) (by rw [show code (List.ofFn (bytesAt n (pb b))) = _ from code_pb _, pb_bytesAt (pb_top b)]; exact (code_pb b).symm))
theorem join_top {σ x y N} (h : y / 2 ^ N = 1) : ∀ l : List (ℕ × ℕ), (∀ c ∈ l, c.2 ≤ N) → (lowV σ x l + highV σ y l) / 2 ^ N = 1
  | [], _ => by rwa [lowV, highV, Nat.zero_add]
  | c :: l, e => by
    simp only [lowV, highV]; split_ifs
    · exact join_top h l fun c hc => e c (by simp [hc])
    · obtain ⟨k, rfl⟩ : ∃ k, N = c.2 + k := ⟨N - c.2, by have := e c (by simp); omega⟩
      rw [pow_add, ← Nat.div_div_eq_div_mul] at h ⊢
      rwa [hiV, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_add]

variable (x R' D π i θ) in
abbrev port : Port (Q' ⊕ Piece) (Two R' (Piece.Ans x.L)) := Port.low (library x D π i) R' (2 ^ 23) (pieceAt θ) (pieceOf x.L)
def whole (x : Caps) : ℕ := (8 * x.L + 1087) / 1088
theorem ex_str {k : Val} {y : Bytes} (e : pieceAt θ (.str y) = (3, k)) : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) k (strN y)
    (fun o w => w = num (pb o) ∧ (pb o).size ≤ 8 * x.L + 1) (.keep 3) (8 * x.L + 2 * k.size + π.g * ((k.size - 1) / 1088 + whole x)) := by
  refine ⟨.ask (congrArg _ e.symm) fun a w hw => .ret ?_⟩
  obtain ⟨rfl, h⟩ := hw
  rw [e] at h
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have : pieceOf x.L (.str y) (code b) = b := by rw [code_pb]; exact bytesAt_pb b
  have f : (port x R' D π i θ).fee (.inr (.str y)) = π.g * ((k.size - 1) / 1088 + whole x) := (congrArg (fun z => (library x D π i).toll (.inr z)) e).trans rfl
  rw [this, f]; exact ⟨⟨code_pb b, (pb_size b).le⟩, by change 8 * x.L + 2 * k.size + _ ≤ _; omega⟩
theorem ex_long (k : Val) : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (num 0) k) (longP k) (numOf (8 * x.L + 1)) (.keep 3)
    (8 * x.L + 2 * (k.size + 2) + π.g * ((k.size + 1) / 1088 + whole x)) := by
  refine ⟨.ask rfl fun a w hw => .ret ?_⟩
  obtain ⟨rfl, h⟩ := hw
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have : pieceOf x.L (.long k) (code b) = b := by rw [code_pb]; exact bytesAt_pb b
  have f : (port x R' D π i θ).fee (.inr (.long k)) = π.g * ((1 + k.size + 1 - 1) / 1088 + whole x) := rfl
  rw [this, f, show 1 + k.size + 1 - 1 = k.size + 1 by omega]
  exact ⟨⟨code_pb b, (pb_size b).le⟩, by change 8 * x.L + 2 * (1 + k.size + 1) + _ ≤ _; omega⟩
theorem short_still (r : x.ρ ∈ Rime.rows) (τ) {y : Bytes} (h : y.length < 2592) : moveString x.C τ y = y :=
  moveString_off fun c => by have := described_long (wire_fits x) (by have := row_small r; change 0 < x.ρ.n; omega) c; omega
theorem ex_dig (r : x.ρ ∈ Rime.rows) (u) (h : u < 2 ^ 1488) : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (num (u + 2 ^ 1488)) (digP u) (numOf 512) digC
    (16 * x.L + 3020 + π.g * (1 + whole x)) := by
  have e : pieceAt θ (.str (bytesAt 186 u).bytes) = (3, num (u + 2 ^ 1488)) := by
    rw [pieceAt, short_still r _ (by rw [bytes_length]; decide), code_bytes, code_bytesAt (n := 186) h]
  have s : (num (u + 2 ^ 1488)).size = 1490 := by rw [← code_bytesAt (n := 186) h, code_pb, Val.size, pb_size]
  have c := ex_str (R' := R') (D := D) (π := π) (i := i) e
  rw [s, show (1490 - 1) / 1088 = 1 from rfl] at c
  generalize num (u + 2 ^ 1488) = k at *
  refine ⟨?_⟩
  rw [run, run]
  refine (congrArg _ (bind_bind ..)).mpr (c.out.bind ?_)
  rintro o ⟨_, n⟩ g ⟨⟨rfl, q1⟩, q2⟩
  have : Nat.size 512 = 10 := by decide +kernel
  exact .ret ⟨⟨rfl, Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))⟩, by
    change n + (Nat.size 512 + 1) + 1 + ((pb o).size + Nat.size 512 + 1) + 1 + (g + 0) ≤ _; dsimp only at q2; omega⟩
set_option maxRecDepth 20000 in
theorem move_facts (r : x.ρ ∈ Rime.rows) (y : Bytes) : pieceAt θ (.str (moveString x.C θ.τ y)) = (3, code y) ∧
    short (pack (moveString x.C θ.τ y)) 6657 = short (pack y) 6657 ∧ (typed x (moveString x.C θ.τ y) ↔ typed x y) ∧ (¬ typed x y → moveString x.C θ.τ y = y) := by
  have f := wire_fits x
  by_cases c : Described x.C y
  · have l (y) (c : Described x.C y) : short (pack y) 6657 = 0 ∧ typed x y := by
      have := described_long f (by have := row_small r; change 0 < x.ρ.n; omega) c
      refine ⟨if_neg fun e => ?_, ?_⟩
      · have := Nat.size_le.2 ((Nat.div_eq_zero_iff.1 e).resolve_left (Nat.two_pow_pos _).ne'); rw [size_pack] at this; omega
      · obtain ⟨a, b, c⟩ := (heads_iff (by decide)).2 (Shake.described_take c)
        exact ⟨a, b, .inl c⟩
    have c' := (described_move (τ := θ.τ) f).2 c
    refine ⟨?_, (l _ c').1.trans (l _ c).1.symm, iff_of_true (l _ c').2 (l _ c).2, fun n => absurd (l _ c).2 n⟩
    obtain ⟨p, hp, rfl⟩ := (Shake.described_iff f fun _ => of_len (n := 2592)).1 c
    rw [pieceAt, moveString_code f hp, moveString_code f (p := Shake.turn θ.τ p) hp]
    cases p; simp [Shake.turn, ← Function.comp_assoc]
  · rw [moveString_off c, pieceAt, moveString_off c]; exact ⟨rfl, rfl, Iff.rfl, fun _ => rfl⟩

def CellView (s : Seen x) (v : Val) : Prop := (∀ k : Val, ∃ i, v.snd.fst.snd.snd.get k.path = num i ∧ i.size ≤ cmBits x) ∧
  ∀ g ∈ s.gid, ∀ (i : Fin x.ρ.n) (d : Seed), Flags ((s.cells ((g, i), d)).map (packMasked (W := x.W) (.commit g i d))) (v.snd.fst.snd.snd.get (code (i, d)).path)
def goodRun (n : ℕ) (up sis : Bool) : Bool := let l := (prog n up sis .zero).map Line.erase
  fits partsRun (gm n up sis 6657) 0 l && progSteps partsRun (gm n up sis 6657) 0 l ≤ 560000 && keyZ (spec n up .zero) (gm n up sis 6657) ≤ 4700
variable {up sis : Bool} {s : Seen x} {v : Val} {σ av : ℕ → ℕ} {tv : ℕ → ℕ → ℕ}
theorem cell_key (r : x.ρ ∈ Rime.rows) {g y T} (O : Obeys (parted s.d s.gid g y T) tv 0 (prog x.ρ.n true sis (pars x)) σ) (h : σ 42 ≠ 0) :
    ∃ g ∈ s.gid, ∃ j : Fin x.ρ.n, σ 48 = j ∧ σ 49 / 2 ^ (8 * 48) = 1 := by
  obtain ⟨-, h1, h2⟩ := (e42 O).1 h
  obtain ⟨-, h3, -, j, hj, h4⟩ := (e25 O).1 h1
  have h5 := ((e23 O).1 h3).1
  have := (row_small r).1
  rw [body_le16 (by omega)] at h4
  cases q : s.gid with
  | none => rw [parted, q] at h2; exact absurd h2 (Nat.add_pos_right _ (Nat.two_pow_pos _)).ne'
  | some g =>
    refine ⟨g, rfl, ⟨j, hj⟩, by rw [e48 O, if_pos rfl, h4]; rfl, ?_⟩
    have : σ 0 / 2 ^ (8 * 154) / 2 ^ (8 * 48) = 1 := by rwa [Nat.div_div_eq_div_mul, ← pow_add]
    rw [e49 O, if_pos rfl, Nat.mod_eq_of_lt (by omega), this]
theorem cell_get (r : x.ρ ∈ Rime.rows) (hc : CellView s v) {g y T} (O : Obeys (parted s.d s.gid g y T) tv 0 (prog x.ρ.n true sis (pars x)) σ) (h : σ 42 ≠ 0) :
    ∃ i, (v.get [true, false, true, true]).get (pair (num (σ 48)) (num (σ 49))).path = num i ∧ i.size ≤ 8 * x.L + 1 + 2 ∧
      i % 2 = cellOf s (σ 48) (σ 49) % 2 ∧ (i % 2 ≠ 0 → i = cellOf s (σ 48) (σ 49)) := by
  obtain ⟨g, hg, j, e1, e2⟩ := cell_key r O h
  obtain ⟨i, k1, k2⟩ := hc.1 (pair (num (σ 48)) (num (σ 49)))
  have f := hc.2 g hg j (bytesAt 48 (σ 49))
  rw [show code (j, bytesAt 48 (σ 49)) = pair (num j) (code (bytesAt 48 (σ 49))) from rfl, code_pb, pb_bytesAt e2, ← e1, k1] at f
  have c : cellOf s (σ 48) (σ 49) = ((s.cells ((g, j), bytesAt 48 (σ 49))).map (packMasked (W := x.W) (.commit g j (bytesAt 48 (σ 49))))).elim 0 fun y => 2 * pack y + 1 := by
    rw [cellOf, show s.gid = some g from hg, e1, Option.elim, partyOf, dif_pos j.2]; cases s.cells _ <;> rfl
  refine ⟨i, k1, k2.trans (by have := (long_facts r).2.2.1; unfold cmCut at this; unfold cmBits; omega), ?_⟩
  rw [c]; revert f
  cases (s.cells ((g, j), bytesAt 48 (σ 49))).map _ with
  | none => exact fun f => ⟨f, fun q => absurd f q⟩
  | some y => exact fun f => have : i = 2 * pack y + 1 := num.inj f; ⟨by rw [this]; rfl, fun _ => this⟩
theorem ex_sha (r : x.ρ ∈ Rime.rows) (h : View up s.d s.gid s.set v) (hc : up → CellView s v) (G : good x.ρ.n up sis 6657) (G' : goodRun x.ρ.n up sis)
    {below : Bytes → Low x R' Out} {test : Code} {m nc : ℕ} (y : Bytes) (hn : progN (prog x.ρ.n up sis (pars x)) ≤ nc)
    (hT : To (library x D π i) (pair (pair (num 0) (pair (num 1) (code y))) v) test (num (if sis ∧ typed x y then 1 else 0)) m)
    (hB : sis → _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (code y) (pb <$> below y) (numOf 2049) .ask ((code y).size + 100 + π.g * ((code y).size / 1088 + 2))) :
    _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 1) (code y))) v) (thinOf up sis s below (moveString x.C θ.τ y)) (sized (2 ^ 23))
                  (shaC x.ρ.n up sis (pars x) test) (m + 600000 + (104 + 16 * nc) * x.L + 3020 * nc + (4 + sis.toNat) * (code y).size +
                    π.g * (5 + nc + (2 + nc) * whole x + (1 + sis.toNat) * ((code y).size / 1088))) := by
  have l := long_facts r; have o := spec_ok r G; obtain ⟨m1, m2, m3, m4⟩ := move_facts (θ := θ) r y
  simp only [goodRun, Bool.and_eq_true, decide_eq_true_eq] at G'
  have er := prog_erased (K := partsRun) (Γ := gm x.ρ.n up sis 6657) (prog x.ρ.n up sis (pars x)) 0
  rw [prog_erase (pars_ok r).row] at er
  have hy : (short (pack y) 6657).size ≤ 6657 := by unfold short; split_ifs; exacts [Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.zero_le _]
  have len : (spec x.ρ.n up (pars x)).cuts.length ≤ 10 := by have := (row_small r).1; cases up <;> simp [spec]; omega
  have w1 : 1 ≤ whole x := by unfold whole; omega
  rw [show code y = num (pack y) from rfl] at *
  unfold thinOf partsOf
  rw [m2, if_congr (and_congr_right' m3) rfl rfl]
  refine (ex_top (by decide) hT (ex_str m1) (fun b => prog_run' (view_reads h (Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _))) hy (by split_ifs <;> decide))
    (ex_dig r) _ 0 _ (prog_ok (pars_ok r)) (er.1 ▸ G'.1.1) fun _ h => nomatch h)
    (n := 88 * x.L + 20000 + sis.toNat * (num (pack y)).size + π.g * (4 + whole x + sis.toNat * ((num (pack y)).size / 1088))) ?_).mono (fun _ _ => id) ?_
  · rintro b σ _ hb ⟨⟨rfl, hσ⟩, -, O⟩
    rw [prog_length, Nat.zero_add] at *
    generalize ht : tailV _ _ _ _ _ v = tail
    have t2 {c w k} (h : To (library x D π i) _ c w k) : To (library x D π i) tail c w k := ht ▸ h
    have tl := to_down (E := library x D π i) (σ := σ) (tail := tail) 51 0
    rw [Nat.zero_add, stack] at tl
    have kz : (keyV (spec x.ρ.n up (pars x)) σ).size ≤ 4700 := by
      have := hσ 44 (by decide); have := hσ 45 (by decide); have := hσ 46 (by decide); have := hσ 47 (by decide); have := G'.2
      simp only [keyV, keyZ, spec, Val.size] at *; omega
    have rest := ex_rest (E := library x D π i) (J := port x R' D π i θ) (tail := tail) (below := if sis then askC else .num 0) (m := 140) (p := pb <$> below (moveString x.C θ.τ y))
      (τ := 32 * x.L + 11000 + sis.toNat * (num (pack y)).size + π.g * (4 + whole x + sis.toNat * ((num (pack y)).size / 1088))) o hσ
      (fun _ => ⟨(tl.comp (ht ▸ (image_get r h).1 ▸ to_at _)).le (by cases up <;> decide), (image_get r h).2⟩) (fun c => by
        obtain ⟨rfl, c1, -⟩ := (e36 O).1 c
        rw [m4 fun t => by rw [parted, if_pos ⟨rfl, t⟩] at c1; cases c1]
        refine (ex_from (tl.comp (t2 (c := .comp strC (.comp .snd (.comp .snd .snd))) (To.now (j := 11) rfl))) (hB rfl)).mono (fun _ _ q => ⟨q.1, q.2.trans (by omega)⟩) ?_
        have := Nat.mul_le_mul_left π.g (show (num (pack y)).size / 1088 + 2 ≤ 4 + whole x + 1 * ((num (pack y)).size / 1088) by omega)
        simp only [Bool.toNat_true]; omega)
      fun _ => (ex_cell o hσ (ex_long _)).mono (fun _ _ => id) (by
        have := Nat.mul_le_mul_left π.g (show ((keyV (spec x.ρ.n up (pars x)) σ).size + 1) / 1088 + whole x ≤ 4 + whole x + sis.toNat * ((num (pack y)).size / 1088) by omega)
        omega)
    have alt : _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (stack σ tail 51) (altOn up s (pb <$> below (moveString x.C θ.τ y)) σ) (numOf (8 * x.L + 1 + 1))
        (altOf x.ρ.n up sis (pars x)) (48 * x.L + 15100 + sis.toNat * (num (pack y)).size + π.g * (4 + whole x + sis.toNat * ((num (pack y)).size / 1088))) := by
      unfold altOn altOf; cases up
      · exact rest.mono (fun _ _ => id) (by omega)
      · exact (ex_alt (m := 130) o hσ rest ((tl.comp (t2 to_fst)).le (by omega)) (Nat.size_le.2 (Nat.mod_lt _ (Nat.two_pow_pos _)))
          ((tl.comp (ht ▸ to_at _)).le (by decide)) (cell_get r (hc rfl) O)).mono (fun _ _ => id) (by omega)
    refine ⟨(ex_main o hb alt).out.left _ ?_⟩
    rintro _ ⟨_, k⟩ g ⟨⟨rfl, a, rfl⟩, q⟩
    have top := join_top (σ := σ) (x := a) (pb_top b) _ fun c hc => Nat.le_of_lt_succ (o.cut c hc).2.2
    have := Nat.mul_le_mul_right (4 * 51 + 8) len
    refine ⟨⟨by rw [code_pb, pb_bytesAt top], ?_⟩, by omega⟩
    rw [← pb_bytesAt top, Val.size, pb_size]; omega
  · have := G'.1.2; rw [er.2.2.2.1] at this
    have := Nat.mul_le_mul_left (16 * x.L + 3020 + π.g * (1 + whole x)) hn
    have := Nat.mul_le_mul_left π.g (show ((num (pack y)).size - 1) / 1088 ≤ (num (pack y)).size / 1088 by omega)
    simp only [Val.size] at *
    ring_nf at *; omega
end Rime.Counted.Answers
