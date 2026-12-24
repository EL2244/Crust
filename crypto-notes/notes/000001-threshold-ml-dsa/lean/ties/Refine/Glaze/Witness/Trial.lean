import Refine.Glaze.Witness.Trial.Ball
import Refine.Glaze.Witness.Picked
import Refine.Glaze.Witness.Named
import Refine.Glaze.Proof.Nonce.Mass
/-! # SteerC picks on the zero file, and one trial passes -/
noncomputable section
namespace Refine.Glaze
open Rust Fips204 Fips204.Twin Steering Classical Finset glaze
open Common (Bytes Fq q)
open Mldsa (par read intProduct)
namespace Witness.Trial
open Witness.Pick (zero intt_zero admits_of signed)

abbrev A0 : Vector (Vector Rq (par .MlDsa65).l) (par .MlDsa65).k := .replicate _ (.replicate _ zero)
/-- The key with a zero matrix. -/
abbrev bare (dev : ℤ) (t0 : List R) (F : File) : Steering.Key := ⟨par .MlDsa65, 4476, 4092, dev, fun _ _ _ => 0, t0, some F⟩
theorem bare_eq (dev F) : Steering.keyOf .MlDsa65 A0 [] dev 4092 (some F) = bare dev [] F := by
  have d (n : ℕ) {α : Type} [Inhabited α] (x : α) (e : x = default) (j : ℕ) : (Vector.replicate n x)[j]! = x := by
    by_cases j < n <;> simp [*]
  refine congrArg (Steering.Key.mk _ _ _ _ · _ _) (funext fun s => funext fun r => funext fun i => ?_)
  have : (A0[r]!)[s]! = zero := (congrArg (·[s]!) (d _ (Vector.replicate _ zero) rfl r)).trans (d _ zero rfl s)
  show (((intt (A0[r]!)[s]!)[i]!).val : ℤ) = 0
  rw [this, intt_zero, d _ (0 : Fq) rfl]; rfl
def Empty (F : File) : Prop := (∀ j p, F.y j p = 0) ∧ ∀ p, F.v0 p = 0
theorem empty (n : ℕ) : Empty (Centred.decode (.replicate n 0)) := by
  have z (m : ℕ) : number (List.replicate m 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, number_cons, ih]; rfl
  have sg (i : ℕ) : Centred.signed (.replicate n 0) i 3 = 0 := by rw [Centred.signed, List.drop_replicate, List.take_replicate, z]; rfl
  exact ⟨fun _ _ => sg _, fun _ => sg _⟩
theorem placed_zero {F} (h : Empty F) (dev t0 W) : ∃ o, placed (bare dev t0 F) W = (o, fun k i => W k i % q, some (.ofFn fun _ => 0)) := by
  simp only [placed, centring, File.centre, h.1, h.2, product, Steering.turn, mul_zero, sum_const_zero, neg_zero, ite_self, add_zero, Int.zero_emod]
  exact ⟨_, rfl⟩
theorem dec_eq (v : ℤ) : decompose (par .MlDsa65) (v : Fq) = dec (v % 8380417) := by
  rw [decompose, ZMod.val_intCast]; rfl
theorem first_pick {S : Steering.Key} {V mu o c} (h : challenge S (commitment S mu (w1 S (fun k i => (decompose S.P (V k i : Fq)).1)
    (fun k i => (decompose S.P (V k i : Fq)).2) 0)) = c) (a : Admits S c) : Steer.chosen S mu V o true =
      some (Steer.pickAt S (fun k i => (decompose S.P (V k i : Fq)).1) (fun k i => (decompose S.P (V k i : Fq)).2) mu o 0) := by
  rw [Steer.chosen, if_pos rfl, Steer.passing, List.range_succ_eq_map, List.filter_cons_of_pos (by rw [h]; exact decide_eq_true a)]; rfl

section
variable {flow : Flow} {all : ℕ} (read_flow : ∀ i n, i + n ≤ 20672 → read flow i n = le n (all / 256 ^ i))
include read_flow
theorem number_flow (i n : ℕ) (h : i + n ≤ 20672) : number (read flow i n) = all / 256 ^ i % 256 ^ n := by rw [read_flow i n h, number_le]
theorem pairs_eq (i : ℕ) (n : ℕ) (hn : i + 16 * n ≤ 20672) (h : ∀ j < n, 2 ^ 28 ≤ all / 256 ^ (i + 16 * j) % 256 ^ 8) :
    draws (Rotation.pair flow) n i = some ((List.range n).map fun j => box all (i + 16 * j), i + 16 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : (read flow (i + 16 * n) 16).take 8 = read flow (i + 16 * n) 8 := by simp [Mldsa.read, List.ofFn_succ]
    have b : (read flow (i + 16 * n) 16).drop 8 = read flow (i + 16 * n + 8) 8 := by simp [Mldsa.read, List.ofFn_succ, add_assoc]
    have e : Rotation.pair flow (i + 16 * n) = some (box all (i + 16 * n), i + 16 * n + 16) := firstKept_first (by
      rw [a, b, number_flow read_flow _ _ (by omega), number_flow read_flow _ _ (by omega), if_pos (h n (by omega)), box])
    simp only [draws, ih (by omega) fun j hj => h j (by omega), Option.bind_eq_bind, Option.bind_some, e, List.range_succ, List.map_append]
    rfl
theorem noise_eq (k : ∀ j < 896, 2 ^ 28 ≤ all / 256 ^ (6208 + 16 * j) % 256 ^ 8) (dev : ℤ) (a : ℕ) (ha : a < 7) : Centred.noise dev flow (6208 + 2048 * a) =
    some ((List.range 256).map fun j => Rotation.mul dev (normal all (6208 + 2048 * a) j), 6208 + 2048 * (a + 1)) := by
  have flat (i n : ℕ) : ((List.range n).map fun j => box all (i + 16 * j)).flatMap (fun g => [g.1, g.2]) =
      (List.range (2 * n)).map (normal all i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]
      simp [normal, Nat.add_mod, show (2 * n + 1) / 2 = n by omega]
  rw [Centred.noise, pairs_eq read_flow _ 128 (by omega) fun j hj => by
    have := k (128 * a + j) (by omega)
    rwa [show 6208 + 16 * (128 * a + j) = 6208 + 2048 * a + 16 * j by omega] at this]
  rw [Option.map_some, flat, List.map_map, show 6208 + 2048 * a + 16 * 128 = 6208 + 2048 * (a + 1) by omega]
  rfl
end
theorem cost_ok (v w : ℤ) (h : cost (v % 8380417).toNat w < 1000) : let hint : Bool := highBits (par .MlDsa65) (v : Fq) ≠ w
    useHint (par .MlDsa65) hint (v : Fq) = w ∧ cost (v % 8380417).toNat w = if hint then 1 else 0 := by
  rw [cost, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))] at h ⊢
  simp only [highBits, useHint, dec_eq, show (q - 1) / (2 * (par .MlDsa65).gamma2) = 16 by decide]
  generalize dec (v % 8380417) = p at h ⊢
  by_cases c : p.1 = w
  · simp [c]
  · by_cases d : 0 < p.2 <;> simp only [c, d, if_true, if_false] at h ⊢ <;> split at h <;> simp_all
theorem sum_support (F : ℕ → ℤ) : ∑ e ∈ range 256, F e * digit e = (support.map fun e => F e * digit e).sum := by
  have (l : List ℕ) : ((l.filter (digit · ≠ 0)).map fun e => F e * digit e).sum = (l.map fun e => F e * digit e).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases c : digit a = 0 <;> simp [c] <;> simpa using ih
  rw [support_eq, this, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem window (N c i w n : ℕ) (h : i + w ≤ n) : N / 256 ^ c % 256 ^ n / 256 ^ i % 256 ^ w = N / 256 ^ (c + i) % 256 ^ w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← pow_add]
theorem passes_of {F} (hF : Empty F) (r : params.Row) {bd t flow all} (hn : Glaze.stream cshake "glaze/rate" [bd, Centred.rowName r, two t] = flow)
    (read_flow : ∀ i n, i + n ≤ 20672 → read flow i n = le n (all / 256 ^ i)) (k0 : all / 256 ^ 64 % 256 ^ 2 % 2 ^ 11 % 16 = 0)
    (k1 : ∀ j < 896, 2 ^ 28 ≤ all / 256 ^ (6208 + 16 * j) % 256 ^ 8) (k2 : ∀ j < 256, |Rotation.mul 112500 (normal all 6208 j)| < 524092)
    (p : le 64 all ++ w1Encode (par .MlDsa65) (.ofFn fun a => .ofFn fun j => high all a j) = le 832 input)
    (rows : ∑ a ∈ range 6, row all a ≤ 55) (h1 : r.cell_bits.val = 11) (h2 : r.signers.val = 5)
    (h3 : r.dev1.val = 112500) (h4 : r.dev2.val = 24000) (h5 : r.dev0.val = 45000) :
    ∃ c, Centred.trial (bare r.dev2.val [] F) r bd t = some (true, c) := by
  unfold Centred.trial
  simp only [hn, h1, h2, h3, h4, h5, show (par .MlDsa65).k = 6 from rfl]
  generalize ex : (List.range (6 * 256)).map _ = x
  generalize et : (List.range 6).map _ = t0
  have xs (i) (hi : i < 1536) : x[i]! = all / 256 ^ (64 + 2 * i) % 256 ^ 2 % 2 ^ 11 := by
    rw [← ex, getElem!_pos _ i (by rw [List.length_map, List.length_range]; exact hi), List.getElem_map, List.getElem_range,
      number_flow read_flow _ _ (by omega)]
  have im (t a j) (ha : a < 6) (hj : j < 256) : Steering.image (bare 24000 t F) x 5 a j % q = image all a j := by
    rw [Steering.image, xs _ (by omega)]; rfl
  obtain ⟨o, eo⟩ := placed_zero hF 24000 t0 (Steering.image (bare 24000 t0 F) x 5)
  obtain ⟨o', eo'⟩ := placed_zero hF 24000 [] (Steering.image (bare 24000 [] F) x 5)
  have w : w1 (bare 24000 t0 F) (fun k i => (decompose (par .MlDsa65) ((Steering.image (bare 24000 t0 F) x 5 k i % q : ℤ) : Fq)).1)
      (fun k i => (decompose (par .MlDsa65) ((Steering.image (bare 24000 t0 F) x 5 k i % q : ℤ) : Fq)).2) 0 =
      .ofFn fun a => .ofFn fun j => high all a j := by
    unfold w1
    refine congrArg Vector.ofFn (funext fun a => congrArg Vector.ofFn (funext fun j => ?_))
    beta_reduce
    rw [im t0 a j a.isLt j.isLt, move, if_neg (by simp), add_zero, dec_eq, high]
  have ch : challenge (bare 24000 t0 F) (commitment (bare 24000 t0 F) (read flow 0 64) (.ofFn fun a => .ofFn fun j => high all a j)) =
      .ofFn fun i => digit i := by
    rw [challenge, commitment, List.take_left' (h_length _ _), read_flow 0 64 (by omega), pow_zero, Nat.div_one, p,
      show (par .MlDsa65).lambda / 4 = 48 from rfl, hashed]
    exact ball
  have ad : Admits (bare 24000 t0 F) (.ofFn fun i => digit i) := by
    refine admits_of _ digit ?_
    rw [show ((bare 24000 t0 F).P.tau : ℤ) = 49 from rfl, show (bare 24000 t0 F).spread = 4476 from rfl]
    exact spread
  rw [Steer.steer_placed (bare 24000 t0 F) _ x 5 (by rw [← ex, List.length_map, List.length_range]; rfl), eo, eo']
  dsimp only
  rw [decide_eq_true (show x[0]! % 16 = 0 by rw [xs 0 (by omega), Nat.mul_zero, Nat.add_zero]; exact k0), first_pick ((congrArg (fun v => challenge _ (commitment _ _ v)) w).trans ch) ad]
  have fold (m) (hm : m ≤ 6) : (List.range m).foldlM (fun (x : List (List ℤ) × ℕ) a => (Centred.noise (if a = 0 then 45000 else 24000) flow x.2).map
      fun y => (x.1 ++ [y.1], y.2)) ([], 6208 + 2048 * 1) = some ((List.range m).map fun a => (List.range 256).map fun j =>
        Rotation.mul (if a = 0 then 45000 else 24000) (normal all (8256 + 2048 * a) j), 6208 + 2048 * (m + 1)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldlM_append, ih (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, noise_eq read_flow k1 _ (m + 1) (by omega), Option.map_some,
        List.map_append]
      rw [show 6208 + 2048 * (m + 1) = 8256 + 2048 * m by omega]
      rfl
  simp only [Option.map_some, Steer.pickAt, w, ch, show 64 + 1024 * 6 = 6208 + 2048 * 0 from rfl, noise_eq read_flow k1 _ 0 (by omega),
    Option.bind_eq_bind, Option.bind_some, zero_add, fold 6 le_rfl, Option.pure_def]
  have at' {α : Type} [Inhabited α] (g : ℕ → α) (n i : ℕ) (h : i < n) : ((List.range n).map g)[i]! = g i := by
    rw [getElem!_pos _ i (by rw [List.length_map, List.length_range]; exact h), List.getElem_map, List.getElem_range]
  have wa (a j) (ha : a < 6) (hj : j < 256) : ((Vector.ofFn fun a : Fin (par .MlDsa65).k => (Vector.ofFn fun j : Fin 256 =>
      high all a j : R)).toList[a]!)[j]! = high all a j := by
    rw [getElem!_pos _ a (by rw [Vector.length_toList]; exact ha), Vector.getElem_toList, Vector.getElem_ofFn, Nonce.ofFn_get _ j hj]
  have sn (a j) (ha : a < 6) (hj : j < 256) : Steering.image (bare 24000 [] F) x 5 a j % q - (((List.range 6).map fun a => (List.range 256).map
      fun j => Rotation.mul (if a = 0 then 45000 else 24000) (normal all (8256 + 2048 * a) j))[a]!)[j]! +
      (intProduct t0[a]! (.ofFn fun i => digit i))[j]! = seen all (all / 256 ^ (64 + 512 * (6 + a)) % 256 ^ 512) a j := by
    have lo (i) (hi : i < 256) : (t0[a]!)[i]! = low (all / 256 ^ (64 + 512 * (6 + a)) % 256 ^ 512) i := by
      rw [← et, at' _ _ _ ha, Nonce.ofFn_get _ i hi, number_flow read_flow _ _ (by omega), low, window _ _ (2 * i) 2 512 (by omega),
        show 64 + 512 * (6 + a) + 2 * i = 64 + 2 * ((6 + a) * 256 + i) by omega]
    rw [im [] a j ha hj, at' _ _ _ ha, at' _ _ _ hj, Nonce.product_get _ _ j hj, seen, ← sum_support]
    refine congrArg _ (sum_congr rfl fun e he => ?_)
    have he := mem_range.1 he
    rw [Nonce.ofFn_get _ e he, Mldsa.shifted]
    split
    · rw [lo _ (by omega)]
    · rw [lo _ (by omega)]
  have each (a j) (ha : a < 6) (hj : j < 256) := cost_ok (seen all (all / 256 ^ (64 + 512 * (6 + a)) % 256 ^ 512) a j) (high all a j) (by
    have one := (single_le_sum (f := row all) (fun _ _ => Nat.zero_le _) (mem_range.2 ha)).trans rows
    simp only [row, now_eq] at one
    exact ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 hj))).trans one).trans_lt (by norm_num))
  simp only [Option.some.injEq, Prod.mk.injEq, exists_eq_right', decide_eq_true_iff]
  refine ⟨fun j hj => ?_, fun a ha j hj => ?_, le_trans (le_of_eq ?_) rows⟩
  · simp only [at' _ _ _ hj, Pick.shift, Nonce.ofFn_get _ j hj, add_zero, Nat.mul_zero]
    exact k2 j hj
  · rw [sn a j ha hj, wa a j ha hj]
    exact (each a j ha hj).1
  · refine sum_congr rfl fun a ha => ?_
    simp only [row, now_eq]
    rw [show ∀ (p : ℕ → Bool) (l : List ℕ), l.countP p = (l.map fun j => if p j then 1 else 0).sum from fun p l => by
      induction l <;> simp [List.countP_cons, add_comm, *]]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    rw [(each a j (mem_range.1 ha) (List.mem_range.1 hj)).2, sn a j (mem_range.1 ha) (List.mem_range.1 hj), wa a j (mem_range.1 ha) (List.mem_range.1 hj)]
theorem picks_zero {F} (hF : Empty F) : ∃ pk mu x, ∃ y : List Bytes, y.length = 5 ∧
    ∃ pick ∈ steer (bare 24000 [] F) mu x 5, (combine (par .MlDsa65) A0 pk none pick y).isSome := by
  let P := par .MlDsa65
  refine ⟨pkEncode P (.replicate 32 0) (.replicate _ (.replicate _ 0)), .replicate 64 0, .replicate (P.k * 256) 0,
    .replicate 5 (pack 23 (.replicate (P.l * 256) 0)), List.length_replicate, ?_⟩
  obtain ⟨o, eo⟩ := placed_zero hF 24000 [] (Steering.image (bare 24000 [] F) (.replicate (P.k * 256) 0) 5)
  rw [Steer.steer_placed _ _ _ _ List.length_replicate, eo]
  obtain ⟨v, hv⟩ : ∃ v : ℤ, 10230 = v := ⟨_, rfl⟩
  have im (k i) : Steering.image (bare 24000 [] F) (.replicate (P.k * 256) 0) 5 k i % q = v := by
    rw [Steering.image, Pick.zeros, ← hv]; rfl
  simp only [im]
  rw [Pick.zeros]
  generalize hmu : List.replicate 64 (0 : Fin 256) = mu
  have w : w1 (bare 24000 [] F) (fun _ _ => (decompose P (v : Fq)).1) (fun _ _ => (decompose P (v : Fq)).2) 0 =
      .replicate _ (.replicate _ 0) := by
    have : (decompose P (v : Fq)).1 = 0 := by rw [← hv]; decide +kernel
    ext k hk i hi; simp [w1, move, this]
  have c : challenge (bare 24000 [] F) (commitment (bare 24000 [] F) mu (.replicate _ (.replicate _ 0))) = .ofFn fun i => Pick.digit i := by
    rw [challenge, commitment, List.take_left' (h_length _ _), ← hmu, show (par .MlDsa65).lambda / 4 = 48 from rfl, Pick.hashed]
    exact Pick.ball
  have ad : Admits (bare 24000 [] F) (.ofFn fun i => Pick.digit i) := by
    refine admits_of _ Pick.digit ?_
    rw [show ((bare 24000 [] F).P.tau : ℤ) = 49 from rfl, show (bare 24000 [] F).spread = 4476 from rfl]
    exact Pick.spread
  rw [decide_eq_true (show 0 % 16 = 0 from rfl), first_pick (V := fun _ _ => v) ((congrArg (fun v => challenge _ (commitment _ _ v)) w).trans c) ad]
  refine ⟨_, rfl, signed P _ (by rw [(Steer.pk_back P _ List.length_replicate _ (by simp)).1]) (by decide +kernel) (by decide) _
    (fun u hu i => ?_) fun r hr => ?_⟩
  · rw [← Option.some.inj (Option.mem_def.1 hu)]
    by_cases hi : i < 256
    · exact Nonce.ofFn_get _ i hi
    · exact getElem!_neg _ _ hi
  · simp only [Steer.pickAt]
    rw [w, getElem!_pos _ _ (Vector.length_toList.symm ▸ hr)]; simp
end Witness.Trial
open Witness.Trial in
theorem Centred.met : Centred.Met := by
  obtain ⟨n, hn⟩ : ∃ n, n = 619072 := ⟨_, rfl⟩
  obtain ⟨r, hr, p⟩ := Witness.Named.row1
  simp only [Wide.shown, Wide.c65, Prod.mk.injEq, List.cons.injEq, and_true] at p
  obtain ⟨⟨f65, -⟩, p1, -, -, p4, p5, p6, p7, p8, -⟩ := p
  refine ⟨.replicate n 0, List.length_replicate.trans hn, A0, ?_, r, .replicate 64 0, hr, by omega, 2458, by omega, ?_⟩ <;> (beta_reduce; rw [bare_eq])
  · exact picks_zero (empty n)
  have k := first
  rw [now_eq, Bool.and_eq_true, Bool.and_eq_true, allN_iff, allN_iff, decide_eq_true_iff] at k
  have e : Centred.rowName r = Witness.Trial.rowName := by
    rw [Centred.rowName, f65, p6, p7, p8, show r.cell_bits.val = 11 by omega, show r.signers.val = 5 by omega]; decide +kernel
  refine passes_of (all := all) (empty n) r rfl (fun i m h => ?_) k.1.1 (fun j hj => Nat.le_of_ble_eq_true (k.1.2 j hj))
    (fun j hj => of_decide_eq_true (k.2 j hj)) (of_decide_eq_true ((now_eq ..).symm.trans packed)) ?_ (by omega) (by omega) p6 p7 p8
  · rw [e, Glaze.stream, all]; exact Witness.read_eq _ (by decide +kernel) _ 152 i m h
  · have sum (f : ℕ → ℕ) {a b c d e g} (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) (h3 : f 3 = d) (h4 : f 4 = e) (h5 : f 5 = g) :
        ∑ i ∈ range 6, f i = a + b + c + d + e + g := by simp only [sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3, h4, h5]
    exact (sum (row all) ((now_eq all (row · 0)).symm.trans row0) ((now_eq all (row · 1)).symm.trans row1) ((now_eq all (row · 2)).symm.trans row2)
      ((now_eq all (row · 3)).symm.trans row3) ((now_eq all (row · 4)).symm.trans row4) ((now_eq all (row · 5)).symm.trans row5)).trans_le (by decide)

end Refine.Glaze
