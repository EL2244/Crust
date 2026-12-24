import Moulin.Proof.Renyi.NumTabKron
/-! # Two low offsets: tables and their checks -/
namespace MoulinMajority.Live.Hints.Corr

def sumTo (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc + f k) n
def allTo (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun k acc => acc && p k) n
theorem sumTo_eq (f : ℕ → ℕ) : ∀ n, sumTo f n = ∑ k ∈ Finset.range n, f k
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sumTo_eq f n]; rfl
theorem allTo_sound {p : ℕ → Bool} : ∀ {n}, allTo p n = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    have h' : (allTo p n && p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | rfl
    exacts [allTo_sound h'.1 k l, h'.2]
/-- Upper bounds on 2^32 (1349/1350)^⌊a²/16⌋ for a up to 122, in fields of 40 bits. -/
def powers : ℕ := 0x80836f150081f32895008366fe470084defbee00865b2d6f0087db9ecf0089464f42008acf1a75008c41abc2008db81a56008f3270810090b0b8b1009232fd6d0093b9495900952759280096b5884600982afde40099a410f3009b20ca68009ca1334d009e2554c5009fad380800a11a53d500a2a98af100a41d7a6900a594bc5300a70f584800a88d55f400aa0ebd1000ab93956a00acfb134600ae869abc00aff4468800b164f07e00b2d89ee400b44f580b00b5c9225300b746042a00b8a2fa2c00ba25d53300bb88443c00bced562100be550fe700bfbf769c00c12c8f5700c29c5f3c00c3e9bdc600c55ec4c000c6b0dd5a00c805391c00c95bdbe800cab4c9a400cc10063d00cd6d95a700cea6449800d008426f00d144e82000d2836fc900d3c3dc4900d506308000d64a6f5600d7909bb500d8af99b100d9f96b5e00db1b9e8b00dc3f541400dd648dfa00de8b4e4400dfb396f800e0dd6a2100e1ddecec00e30aa21900e40da08600e511c66600e617150800e71d8dbe00e82531de00e92e02bc00ea0b977e00eb16933600ebf5f83b00ecd6318900edb73fe900ee99242500ef7bdf0900f05f716100f1161bb800f1fb33e500f2b3172300f36b861f00f424814400f4de08fa00f5981dae00f652bfca00f6df166c00f79ab10100f827c27a00f8b5245200f942d6b700f9d0d9d700fa5f2ddf00faedd2fe00fb4d18e100fbdc458d00fc3be5f800fc9baab300fcfb93c900fd5ba14b00fdbbd34400fe1c29c300fe4c62ba00feacf01c00fedd448c00ff0da22700ff3e08f000ff6e78e900ff9ef21300ffcf746f00ffcf746f0100000000010000000001000000000100000000
/-- Upper bounds on 2^40 times the correlation at the distances up to 243, in fields of 40 bits. -/
def heights : ℕ := 0xe8f15ecefee8f15ecefee8f15ecefee8f15ecefee8f15ecefee8f15ecefee8f15ecefee8f15ed14be8f15ed398e8f15eda7fe8f15ee5fee8f15ef861e8f15f13f3e8f15f3afde8f15f6fc8e8f15fb92fe8f16014e5e8f1608e54e8f16127bde8f161e7efe8f162d5b6e8f163f7dbe8f165551fe8f166fb0de8f168e993e8f16b34f5e8f16de3dbe8f17103aee8f174a1c7e8f178cb79e8f17d8e05e8f182ff94e8f189245de8f1901b54e8f197f179e8f1a0bca6e8f1aa929ae8f1b588fde8f1c1b55be8f1cf3824e8f1de1bb2e8f1ee8b26e8f2009b8fe8f2146cc7e8f22a1e7ae8f241d02be8f25ba12ce8f277bd89e8f296374de8f2b746f2e8f2db0af0e8f301ae5de8f32b5c04e8f3583e6ce8f3887fcee8f3bc58cae8f3f3e455e8f42f68ffe8f46f0fb3e8f4b30f96e8f4fb9f63e8f548f569e8f59b478be8f5f2db88e8f64fd617e8f6b28c37e8f71b31e0e8f78a0ab9e8f7ff59cee8f87b6197e8f8fe63f6e8f988b3eae8fa1a8060e8fab42ca9e8fb55f803e8fc003294e8fcb32bb8e8fd6f3201e8fe349337e8ff03af51e8ffdcbf7ce900c034cfe901ae599be902a78a1fe903ac2191e904bc7a25e905d8ed0fe90701e683e90837a992e9097ab427e90acb5b0be90c2a05c2e90d971a88e90f12fe57e9109e14e8e91238d592e913e38c90e9159ec343e9176ad7f8e919483c45e91b376037e91d38b253e91f4c9f98e92173a90be923ae22f9e925fca08fe9285f8846e92ad75447e92d647ce4e9300778a0e932c0bc33e93590d08ce9387810a6e93b77177ce93e8e5220e941be417ce94507645ae9486a376ce94be7354ee94f7eecd7e95331be0be957004982e95aeb010de95ef26a53e963170892e967595ca3e96bb99fabe9703861f1e974d5c3a6e979921ee0e97e6da303e983689361e988832bbee98dbdacaee993180a56e998928fcee99e2d1ca6e9a3e7c3eae9a9c27218e9afbd2818e9b5d7d9e2e9bc128832e9c26ce2bce9c8e6effde9cf804fe3e9d638cfc7e9dd101a9ae9e405f09ce9eb19ff7fe9f24c0a5ee9f99b7ee3ea0108215aea089154d1ea1036a41aea17f77bbcea1fd35ed4ea27c9b822ea2fda1119ea3803997fea4045d794ea489ff606ea511141fcea5998ee6aea6236467bea6ae87706ea73aed56dea7c885952ea857450baea8e71b3f8ea977f9903eaa09cff97eaa9c901a5eab30294aaeabc48e106eac59aad70eacef716ecead85ceae1eae1cb0ff0eaeb405a55eaf4bbbacaeafe3bf75feb07c013bceb1146ae21eb1acebb0deb2456e58eeb2dddedefeb376285c5eb40e37dadeb4a5f754eeb53d554e0eb5d439b9feb66a91efaeb70047121eb795435f4eb8297060feb8bcb9bd7eb94f07a6beb9e047894eba70600b2ebaff3d34eebb8cc73d6ebc18e743febca385e75ebd2c8e110ebdb3e6d0eebe397d23cebebd370b5ebf3effeaaebfbebfb3bec03c5f145ec0b7c668eec130e0886ec1a7940b9ec21bce288ec28d74e7fec2fc73b26ec368b2dc9ec3d21b501ec43895cfcec49c0dc8dec4fc6a074ec55998a0eec5b3804e2ec60a0d24dec65d28805ec6acbc2ecec6f8b1fceec740f6918ec7857190dec7c6128fbec802c1981ec83b6c0d2ec86ffcec7ec8a05f884ec8cc7f521ec8f44ac30ec917aaf36ec936918acec950e87adec9669f092ec977a2641ec983dff52ec98b455fdec98dc37a8
def field (T a : ℕ) : ℕ := (T >>> (40 * a)) % 1099511627776
def depth (r : ℕ) : ℕ := (r - 512 + (512 - r)) - 390
def vAt (r : ℕ) : ℕ := field powers (depth r)
def hAt (D : ℕ) : ℕ := field heights (min 243 (min D (1024 - D)))
theorem powers_ok : allTo (fun a => Nat.ble (2 ^ 32 * 1349 ^ (a ^ 2 / 16)) (field powers a * 1350 ^ (a ^ 2 / 16)) &&
    Nat.ble ((field powers a - 1) * 1350 ^ (a ^ 2 / 16)) (2 ^ 32 * 1349 ^ (a ^ 2 / 16))) 123 = true := by decide +kernel
section
open Moulin.Proof.Renyi.Tab Finset
def once (i : ℕ) : ℕ := if i < 1024 then vAt i else 0
def back (t : ℕ) : ℕ := vAt ((2047 - t) % 1024)
def test (j x : ℕ) : Bool := Nat.blt j 1024 || Nat.ble ((8184 * x + 2 ^ 64) * 2 ^ 40) (hAt (2047 - j) * (8380417 * 2 ^ 64))
def product : ℕ := low (packT 80 once 11 0 * packT 80 back 11 0) (80 * 2 ^ 11)
theorem product_ok : chk 80 (fun j x _ => test j x) 11 0 product product = true := by decide +kernel
theorem small_ok : allTo (fun i => Nat.blt (once i) (2 ^ 33) && Nat.blt (back i) (2 ^ 33)) 2048 = true := by decide +kernel
theorem heights_ok {D : ℕ} (hD : D < 1024) :
    (8184 * ∑ r ∈ range 1024, vAt r * vAt ((r + D) % 1024) + 2 ^ 64) * 2 ^ 40 ≤ hAt D * (8380417 * 2 ^ 64) := by
  have sm (k : ℕ) (hk : k < 2 ^ 11) : once k < 2 ^ 33 ∧ back k < 2 ^ 33 := by
    have := allTo_sound small_ok k hk
    rwa [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at this
  have lt := conv_lt (W := 80) (d := 11) (hb := 33) (by norm_num) (fun k hk => (sm k hk).1) fun k hk => (sm k hk).2
  have lt' (k : ℕ) (hk : k < 2 ^ 11) : conv once back (0 + k) < 2 ^ 80 := by rw [zero_add]; exact lt k hk
  have e : product = S 80 (conv once back) 0 (2 ^ 11) := by
    obtain ⟨R, hR⟩ := S_mul 80 once back (2 ^ 11)
    rw [product, packT_eq, packT_eq, hR, split_low _ _ _ _ _ lt']
  have h := chk_sound 80 (fun j x _ => test j x) _ _ 11 0 lt' lt' (e ▸ product_ok) (2047 - D) (by omega)
  rw [zero_add, test, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, show 2047 - (2047 - D) = D by omega] at h
  have c : conv once back (2047 - D) = ∑ r ∈ range 1024, vAt r * vAt ((r + D) % 1024) := by
    rw [conv, ← sum_subset (range_subset_range.2 (show 1024 ≤ 2047 - D + 1 by omega)) fun r _ hr => by
      rw [once, if_neg fun l => hr (mem_range.2 l), zero_mul]]
    refine sum_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    rw [once, if_pos this, back, show 2047 - (2047 - D - r) = r + D by omega]
  rw [← c]
  exact h.resolve_left (by omega)
end
theorem top_ok : allTo (fun D => Nat.ble (hAt D) 1016176850856) 1024 = true := by decide +kernel
theorem low_ok : 51 * 1016176850856 * 8380417 * 2 ^ 64 ≤ 100 * 2 ^ 40 * 8184 * (field powers 122 - 1) * sumTo (fun r => vAt r - 1) 1024 := by
  decide +kernel
theorem all_ok : (8184 * sumTo (fun D => hAt D ^ 40) 1024 + 2 ^ 1600) * 10 ^ 10 ≤ 15972 ^ 2 * 8380417 * 2 ^ 1600 := by decide +kernel
theorem even_ok : (8184 * sumTo (fun r => hAt ((2 * r + 0) % 1024) ^ 20) 1024 + 2 ^ 800) * 10 ^ 5 ≤ 15972 * 8380417 * 2 ^ 800 := by decide +kernel
theorem odd_ok : (8184 * sumTo (fun r => hAt ((2 * r + 1) % 1024) ^ 20) 1024 + 2 ^ 800) * 10 ^ 5 ≤ 15972 * 8380417 * 2 ^ 800 := by decide +kernel
end MoulinMajority.Live.Hints.Corr
