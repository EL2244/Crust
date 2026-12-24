import NistP.Small.Aeneas.Extra.WeighRuns
import NistP.Small.Aeneas.Hex
import NistP.Spec.ExecThm
/-! # The spare claims -/
namespace NistP.Small.Aeneas.Weigh
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Batch
variable {L : Usize}

theorem to_bytes (x : Nine) (h : L.val ≤ 72) : curve.public.to_bytes L x ⦃ y => beNat (bl y.val) = num x.val % 256 ^ L.val ⦄ := by
  unfold curve.public.to_bytes curve.public.to_bytes_loop
  apply range_loop (fun i (b : Std.Array U8 L) => ∀ j < i, (b.val[L.val - 1 - j]!).val = num x.val / 256 ^ j % 256) (by simp) (by simp)
  · intro i r b _ hi e inv
    simp only [curve.public.to_bytes_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨w, hw⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨v, hv, _⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨u, hu⟩; step as ⟨a, ha⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    have lb := b.property
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [← inv j c, ha, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem!_eq_getElem?_getD]
    · have d := congrArg (·[i.val / 8]?) (Param.nl_nine x)
      have l9 : i.val / 8 < 9 := by omega
      simp only [nl, Param.nine, List.getElem?_map, List.getElem?_range l9, List.getElem?_eq_getElem (show i.val / 8 < x.val.length by simpa using l9), Option.map_some, Option.some.injEq] at d
      rw [ha, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, h7, h6, List.getElem?_set_self (by omega), Option.getD_some, hu, UScalar.cast_val_eq, hv, h4, h3, show w.val = _ from Eq.trans (by simp [hw, h1]) d,
        Nat.shiftRight_eq_div_pow, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
      refine Nat.eq_of_testBit_eq fun k => ?_
      simp only [UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases c : k < 8
      · simp only [c, show k + i.val % 8 * 8 < 64 by omega, decide_true, Bool.true_and]; congr 1; omega
      · simp [c]
  · intro r b e inv
    simp only [curve.public.to_bytes_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have lb : b.val.length = L.val := b.property
    rw [← beNat_beBytes_mod]
    refine congrArg _ (List.ext_getElem (by simp [bl]) fun j h1 h2 => UInt8.toNat_inj.1 ?_)
    have lt : j < L.val := by simpa using h2
    have := byte_at (n := L.val) (a := num x.val) (b := L.val - 1 - j) (by omega) []
    rw [show L.val - 1 - (L.val - 1 - j) = j by omega, shown, List.getD_eq_getElem _ _ (by simpa), List.getElem_map] at this
    have i := inv (L.val - 1 - j) (by omega)
    rw [show L.val - 1 - (L.val - 1 - j) = j by omega, getElem!_pos _ _ (by omega)] at i
    rw [(List.cons.inj this).1, ← i]; simp [bl]

def table : List (List ℕ) := [[0x6f44b85f8cea70bd24d1f005553a465c0b3ccf02d47a1044b6ad34d66ac75da695a624cd1072534d0f5dcfcc46fb3d63,
  0x98aa85b54c254ec3abe969010ac087d625cea93dd3971d8ec19b2b31d382eccc2ef7fe8715b257759ed48d41969ed02c,
  0x470df2a08d564334f48cc136892db5a3a5224bc9f1ae0df729c526cd0b05c74b4d95d9c0ccbab7337a99761f3a9d8caf,
  0xe36389ce96fcbb8d4655716c9942d777c7790f33271bf94454723439d6ba3734656b622f82c88f214f1f6a9e6c143072,
  0xa068909f7c3f582957cc340b8b5cf0604cef534f395542c19212c4aee9ce4617e739b7afc66ddad317ef0288c00ea431,
  0xbea3c1351abdfcef6f1bdec1e56f1fd6015d6d9b9f9bf24f9a10b64658d2ea8f0c412e87331ef7616fbfaedd5cbf427a,
  0x137d087286fea1b0356556fe9d07fdddb56aa4a4f2ddd3e9a02d41138172145c59bbaa8709dd1ca27aa293664ec91657,
  0x9586a28c7820e29e732f05a054041a11b603544f6e41c6861283110d41df85f80db3df0ec2472c1542e9a2862f711ecf,
  0x522aa0f6a47ab3cd3fb65042eccea1db1632adfa550d64219055df0f99eef87dbc7dc221f5e4f836939adac418ae2aa1,
  0x61b26784b039dac956b4d70c88c2f85b466c77a3ffc3ac60e320ede66498df674078d9f414ef8a1b44fa6cbce073d866,
  0xb3c3ae918c5dd74237a84668871050ff30ae97483e05d22d7c888fac0f4d33601189e71c092a356642e9d4e4dc0bd11c,
  0x70447208859990b481ff2a308886ee6d690bcac2f95c081f65f5caa865610c6ac00ebd7c744cc26ee31c626a7097a773,
  0xfdb21f05c0fc08d9d28d47e53592506b6c697751fe1edbbe98e4bdeb8b61b0f060aa7b7d9f82d61a1855da7c6f9e9275,
  0xb91c9e3249ddf46a8fd4d490f22d40d52dad6c1795686842d01ae8cc7df51ad44882cd220d9995c856c11bbce5713d3e],
  [0x02d4afedcffd395d1d1384543c64c388edb697d5cef82322b00142644cc66f3bbe03d44ea3eb32b2e16436d0d6a696e3e7efae0515c63176a50a6149ac821a91383,
  0x185a5969ec77e8fae93de73e95b6af2e2693e6f6876de680d87b1f54568f00346be8dca1315d98790d2c7c5f3d3dfc8263d003daaa65d827e5ca7b35fac84cec5f9,
  0x1133b94b3ebf41158f16147d39bfe11c289860263daeead8f82af97df129ed107a2f34cdc49b9513257576c89c847e189340bb42c882f02748ec9d22d532c51ab39,
  0x16af5d4e58ee9b3c11d863fc87abb498d81f0c76bb60eac5025567a1293f695397933dd5df87893855db4a79290daf5817f9a54f1a2f71f1726c4c84d7cf747d887,
  0x01bf21b5d1d2a79f133433dd2d7c57c66fb1d202d44a6b461ae18d4fc46a291bffe1b97c831168af442a930bd6a8c208b86b542445a99bb8ab7a549238eb310bea8,
  0x1706181d1c0c3f593726cbbd15fb9c12355f4d713a358e5f39859ccfea158910f9af8111ac33af62c904e1b01fa9711ab88904b8dcd7eff1bd499343aa32ee37543,
  0x0b3bcff66acd4a20677417619c6173c7f4f001c2c965b608fa35bf7b3a784298947aa71c57f06aa6c21213f80e023f375fe32f47dd21bc66a3f7b9409bb42df612f,
  0x12c954bc056a10dc7881e1af5cbda76d272265226c5ff10fa6de40163d89e4c1eb37eace6f96b0dac71f6a508fddfd32c0d8f39155ef875e59181b9b5640603bc79,
  0x0daa82fd7fbd31a6f2fa131ea2135ae7bebc2fd66e44db635786300a32fc5d6363d6be70c098cecec62b469884dd7e7b5d55568005c7ba3a1a6e3169760d3a4d912,
  0x00b3c220ab3a81354f606d1a845b3059f588e9436e30d958521139e88760ffc8eb05733cc11a70dd871c87881678934a09b72865157a4ea0abe1280d69100deb4b3,
  0x056e2d943f5c7ca562dcdf7237b0200ddb12214296a41a8ec10f6e99141ad41ce70cd83121b93217c7f07228775f6753eec7cdf9c24e192a20d21e292cb67355505,
  0x15dd5a98fdcd51b962f1c54fe695ba3f7a9ea9c160b84162e6bb131c000970be1e59cbc405a6136b3f73c9e84d12a07248a33ff2e7e31099d8a9f743d7c9627a12e,
  0x10532d4dfa067275e49244d471a4eee58a73335377b329a995ed0286777ee9404233e1ad9a070544b4a8a66701d724bded85aab37984ea30f41758be5677ed6ead3,
  0x1a91ad6d24c49ec18e60f1f7a194328f21ca5110c6f5531a41dbef9d961da5bd561d9d7cefcd353231a45c515d48523334151c22e8bba0c7d577ef7dd10f91eeef2]]

theorem spare_table : curve.public.SPARE ⦃ a => a.val.map (·.val.map (num ·.val)) = table ⦄ := by
  unfold curve.public.SPARE
  simp only [lift, bind_tc_ok]
  iterate 28 (apply spec_bind (Param.hex_spec _ (by simp)); intro _ _)
  simp only [spec_ok, Std.Array.make_val, List.map_cons, List.map_nil, Std.Array.val_to_slice, Slice.length, *]
  decide +kernel

/-- x and y of [2^(41v)]G on curve k -/
def point (k v : ℕ) : ℕ × ℕ := if v = 0 then let q := [params384, params521].getD k params384; (q.gx, q.gy) else ((table.getD k []).getD (2 * v - 2) 0, (table.getD k []).getD (2 * v - 1) 0)
def numbers (k v q : ℕ) : ℕ := [0, 0, (point k v).1, (point k v).2, 2 ^ (41 * v), 0].getD q 0

theorem zero_bytes : beNat (bl (Array.repeat L 0#u8).val) = 0 := by
  rw [Array.repeat_val]; induction L.val <;> simp_all [bl, List.replicate_succ', beNat_append, beNat]

theorem spare_spec {k} (hL : L.val = 48 ∧ k = 0 ∨ L.val = 66 ∧ k = 1) (small : ∀ v < 8, (point k v).1 < 256 ^ L.val ∧ (point k v).2 < 256 ^ L.val) (v : Usize) (hv : v.val < 8) :
    curve.public.spare L v ⦃ a => ∀ q < 6, beNat (strings a q) = numbers k v.val q ⦄ := by
  have k2 : L.val / 66 = k ∧ k < 2 ∧ L.val ≤ 72 ∧ 48 ≤ L.val := by omega
  unfold curve.public.spare
  refine spec_bind (Pₘ := fun a : Std.Array Nine 2#usize => a.val.map (num ·.val) = [(point k v.val).1, (point k v.val).2]) ?_ fun a ha => ?_
  · split <;> rename_i c
    · unfold curve.public.generator
      refine spec_bind PARAMETERS_spec fun a ea => ?_
      step as ⟨i, hi⟩; step as ⟨r, hr⟩; step as ⟨y, hy⟩; step as ⟨x, hx⟩
      have l5 := r.property
      have l2 := a.property
      have e : r.val.map (num ·.val) = ([params384, params521].map fun q => [q.p, q.n, q.b, q.gx, q.gy]).getD k [] := by rw [← ea, hr]; simp [hi, k2.1, k2.2.1]
      have e3 := congrArg (·.getD 3 0) e
      have e4 := congrArg (·.getD 4 0) e
      subst c
      simp only [Std.Array.make_val, List.map_cons, List.map_nil, hx, hy]
      rcases hL with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact congrArg₂ _ (Eq.trans (by simp) e3) (congrArg₂ _ (Eq.trans (by simp) e4) rfl)
    · have : v.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
      refine spec_bind spare_table fun a ea => ?_
      step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨r, hr⟩; step as ⟨x, hx⟩; step as ⟨i3, h3⟩; step as ⟨r', hr'⟩; step as ⟨y, hy⟩
      have l2 := a.property
      have l5 := r.property
      have e : r.val.map (num ·.val) = table.getD k [] := by rw [← ea, hr]; simp [hi, k2.1, k2.2.1]
      obtain rfl : r' = r := hr'.trans hr.symm
      simp only [point, if_neg this, ← e, Std.Array.make_val, List.map_cons, List.map_nil, hx, hy]
      simp [h2, h3, h1, show 2 * v.val - 2 < 14 by omega, show 2 * v.val - 1 < 14 by omega]
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 a.property
  step as ⟨x', hx⟩; step as ⟨y', hy⟩
  simp only [e, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
  refine spec_bind (to_bytes _ k2.2.2.1) fun a3 h3 => spec_bind (to_bytes _ k2.2.2.1) fun a4 h4 => ?_
  step as ⟨i, hi⟩
  refine spec_bind (power_val _ (by omega)) fun a5 h5 => spec_bind (to_bytes _ k2.2.2.1) fun a6 h6 => (spec_ok _).2 fun q hq => ?_
  have p : 2 ^ (41 * v.val) < 256 ^ L.val := by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  rw [show x' = x by simp [hx, e], ha.1, Nat.mod_eq_of_lt (small _ hv).1] at h3
  rw [show y' = y by simp [hy, e], ha.2, Nat.mod_eq_of_lt (small _ hv).2] at h4
  rw [h5, hi, Nat.mod_eq_of_lt p] at h6
  interval_cases q
  exacts [zero_bytes, zero_bytes, h3, h4, h6, zero_bytes]

theorem spared (C : Curve) {k} (hL : L.val = 48 ∧ k = 0 ∨ L.val = 66 ∧ k = 1) (s : L.val = C.bytes) (n : 2 ^ 287 < C.n) (g : some (point k 0) = C.g) (h : ∀ v < 7, C.mul (2 ^ 41) (some (point k v)) = some (point k (v + 1))) :
    Spared C L (numbers k) := by
  have all : ∀ v < 8, C.toExec (2 ^ (41 * v) • C.G) = some (point k v) := fun v => by
    induction v with
    | zero => exact fun _ => by rw [mul_zero, pow_zero, one_smul, C.toExec_G, g]
    | succ v ih => exact fun hv => by rw [← h v (by omega), ← ih (by omega), Curve.toExec_mul, smul_smul, ← pow_add, Nat.mul_succ, add_comm]
  have at' (v) (hv : v < 8) : Batch.At (numbers k v) 2 (2 ^ (41 * v) • C.G) := Curve.toExec_eq_some_iff.1 (all v hv)
  refine ⟨spare_spec hL fun v hv => s ▸ ⟨(at' v hv).1.trans C.p_lt_bytes, (at' v hv).2.1.trans C.p_lt_bytes⟩, by simpa using at' 0 (by decide), fun v hv _ =>
    ⟨(Nat.pow_le_pow_right two_pos (show 41 * v ≤ 287 by omega)).trans_lt n, rfl, ?_⟩⟩
  rw [Nat.cast_smul_eq_nsmul]; exact at' v hv

theorem spared384 : Spared P384 48#usize (numbers 0) := spared P384 (.inl ⟨rfl, rfl⟩) rfl (by decide +kernel) rfl (by decide +kernel)
theorem spared521 : Spared P521 66#usize (numbers 1) := spared P521 (.inr ⟨rfl, rfl⟩) rfl (by decide +kernel) rfl (by decide +kernel)

end NistP.Small.Aeneas.Weigh
