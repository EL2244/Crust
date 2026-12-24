import QuantumLedger.CallRanges
import QuantumLedger.ToeplitzBinding
/-! An instance at real widths for ANY function H from bit strings to bit streams: pins over GF(2^64), a fixed-width
layout of calls, signer, delivery and transparent side arbitrary. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 600
namespace BindingLedger.RealWidths
open Par
abbrev Str := List Bool
abbrev G := GaloisField 2 64
noncomputable instance : Fintype G := Fintype.ofFinite _
instance (n) : Fintype (BitVec n) := Fintype.ofEquiv _ BitVec.equivFin.toEquiv.symm
def bl {n : ℕ} (x : BitVec n) : Str := List.ofFn fun i : Fin n => x[i]
def nb (n a : ℕ) : Str := bl (BitVec.ofNat n a)
/-- Bits o .. o + n - 1 of a stream (sealed against unfolding; see win_def). -/
irreducible_def win (n o : ℕ) (s : ℕ → Bool) : BitVec n := BitVec.ofNat n (Nat.ofBits fun i : Fin n => s (o + i))
/-- 32 bytes as an integer, bit 255 cleared, bit 0 set (sealed; see nmf_def). -/
irreducible_def nmf (k : BitVec 256) : ℕ := 2 * (k.toNat % 2 ^ 255 / 2) + 1
def lf (c : BitVec 456) (β : ℕ) : BitVec 512 := BitVec.ofNat 512 (c.toNat + 2 ^ 456 * (β % 2 ^ 16) + 2 ^ 504)
abbrev Id := {x : BitVec 512 // x ≠ 0}
/-- Strings of at most m bits: keys vk, the rest of the signed data, DEM parts. Entries have m bits. -/
abbrev Up (m : ℕ) := {s : Str // s.length ≤ m}
abbrev Cl (m : ℕ) := Call (BitVec 512) (BitVec 256) (BitVec 576) (BitVec 192) (BitVec 456) (Up m) Id (Up m) (BitVec m) (Up m)
def ow (o : Ow (BitVec 512) (BitVec 576)) (l : Str) : Str := bl o.1 ++ (bl o.2.1 ++ (bl o.2.2 ++ l))
/-- Tags 1 to 25 follow the flat ledger, of which this ledger uses a part; na has the tag of the call B, both kinds of node have 23 and a flag bit. The stream st has 22, the mask streams 26 and 27, the pins 28 to 31. -/
def tnum : Tg → ℕ | .nk => 28 | .ow => 29 | .cv => 30 | .pl => 31
variable {m : ℕ} (pid : BitVec 248)
def body : Cl m → ℕ × Str
  | .pin t r => (tnum t, bl r ++ bl pid) | .vk v => (1, v.1) | .kd x r => (2, bl x ++ bl r) | .ak b k => (3, bl b ++ bl k)
  | .cm o t a j x => (7, ow o (bl t ++ (nb 256 a ++ (nb 8 j ++ (bl pid ++ nb 56 x)))))
  | .k1 k c => (8, bl k ++ bl c) | .k2 k c => (9, bl k ++ bl c)
  | .nf k c f => (10, bl k ++ (bl pid ++ (bl c ++ nb 56 f))) | .dm s f => (11, bl s ++ (bl pid ++ nb 56 f)) | .nm y => (12, bl y)
  | .na B o t i n => (13, nb 8 n ++ (bl B.1 ++ (bl B.2.1 ++ ow o (bl t ++ (bl (i.elim 0 (·.1)) ++ (B.2.2.flatMap bl ++ []))))))
  | .tx s => (16, bl pid ++ (nb 8 s.n ++ (nb 56 (s.vbal + 2 ^ 51).toNat ++ (nb 56 s.chg ++ (nb 256 s.a ++
      (s.outs.flatMap bl ++ (s.ents.flatMap bl ++ s.rest.1)))))))
  | .en d => (17, d.1) | .ch k e => (18, bl k ++ bl e) | .pd k a => (19, bl k ++ nb 256 a)
  | .w1 k n i => (20, bl k ++ (bl n ++ nb 8 i)) | .w2 k n i => (21, bl k ++ (bl n ++ nb 8 i))
  | .nd f t l r => (23, bl l ++ (bl r ++ (nb 8 t ++ [f]))) | .fl a b c d => (24, nb 256 a ++ (nb 256 b ++ (nb 256 c ++ nb 256 d)))
/-- The input of a call: fields, then the tag. -/
def enc (c : Cl m) : Str := (body pid c).2 ++ nb 8 (body pid c).1

/-- What stays arbitrary. e9, e8 read bytes as field elements. -/
structure Free (m : ℕ) where
  H : Str → ℕ → Bool
  pid : BitVec 248
  e9 : BitVec 576 ≃ (Fin 9 → G)
  e8 : BitVec 256 × BitVec 256 ≃ (Fin 8 → G)
  (DK EK Text Coin : Type)
  (sig J : ℕ)
  Ver : Up m → BitVec 256 → BitVec sig → Prop
  Enc : EK → ℕ × BitVec 256 × Text → Coin → BitVec m
  Dec : DK → BitVec m → Option (ℕ × BitVec 256 × Text)
  dem : BitVec m → Up m
  tins : Up m → List Id
  cap : Up m → ℕ → ℕ → Option ℕ
  ok : ℕ → Signed (BitVec 456) (Up m) (BitVec m) → Bool
variable (D : Free m)
def Free.long (t : ℕ) (r : BitVec 256) : ℕ → Bool := D.H (bl r ++ bl D.pid ++ nb 8 t)
def Free.key (t : Tg) (r : BitVec 256) : BitVec 256 × BitVec 256 := (win 256 576 (D.long (tnum t) r), win 256 832 (D.long (tnum t) r))
theorem xx {n} (a b : BitVec n) : a ^^^ b ^^^ b = a := by simp [BitVec.xor_assoc]
theorem win_cut (s : ℕ → Bool) : win 512 0 s = (win 576 0 s).setWidth 512 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [win_def, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, Nat.testBit_ofBits, hi, show i < 576 by omega,
    decide_true, Bool.true_and, dif_pos]
noncomputable abbrev Free.par (α : Fin 16 → G) : Par (BitVec 512) where
  K := BitVec 256
  Cm := BitVec 456
  VK := Up m
  Sig := BitVec D.sig
  Id := Id
  Rest := Up m
  Ent := BitVec m
  Dem := Up m
  DK := D.DK
  EK := D.EK
  Text := D.Text
  Coin := D.Coin
  S := BitVec 576
  Hd := BitVec 192
  h c := win 512 0 (D.H (enc D.pid c))
  cut x := x.setWidth 456
  c32 x := x.setWidth 256
  c7 x := x.toNat % 2 ^ 56
  c7_lt _ := Nat.mod_lt _ (by norm_num)
  fmt := nmf
  top := 2 ^ 256 - 1
  fmt_pos _ := by rw [nmf_def]; omega
  fmt_lt _ := by rw [nmf_def]; omega
  xor a b := a ^^^ b
  xor_cancel := xx
  sxor a b := a ^^^ b
  sxor_cancel := xx
  st k := win D.sig 0 (D.long 22 k)
  tg t r := D.e9.symm (D.e9 (win 576 0 (D.long (tnum t) r)) + toep 9 α (D.e8 (D.key t r)))
  ky := D.key
  pin_h t r r' e k := by
    have := D.e9.symm.injective e
    rw [k] at this
    exact (win_cut _).trans ((congrArg _ (D.e9.injective (add_right_cancel this))).trans (win_cut _).symm)
  num k := k.toNat
  pa k := (win 512 0 (D.long 26 k), win 576 512 (D.long 26 k))
  sb k i := win 512 (512 * i) (D.long 27 k)
  wxor a b := a ^^^ b
  wxor_cancel := xx
  nxor a b := a ^^^ b
  nxor_cancel := xx
  c24 k := k.setWidth 192
  hxor a b := a ^^^ b
  hxor_cancel := xx
  hd z := BitVec.ofNat 192 (z.1 + 2 ^ 64 * z.2.1 + 2 ^ 128 * z.2.2)
  unh k := (k.toNat % 2 ^ 64, k.toNat / 2 ^ 64 % 2 ^ 64, k.toNat / 2 ^ 128)
  unh_hd w c l _ _ _ := by simp only [BitVec.toNat_ofNat, Prod.mk.injEq]; omega
  Ver := D.Ver
  Enc := D.Enc
  Dec := D.Dec
  dem := D.dem
  J := D.J
  E := 2 ^ 15
  γ := 512
  Λ := 4096
  dE := 10
  dN := 29
  dF := 28
  room := 2 ^ 14
  E_pos := by norm_num
  lag := by norm_num
  fitN := by norm_num
  fitF := by norm_num
  zero := 0
  leaf := lf
  X := 2 ^ 12
  X_ge := by norm_num
  leaf_inj c c' β β' h h' e := by
    have := congrArg BitVec.toNat e
    have := c.isLt; have := c'.isLt
    simp only [lf, BitVec.toNat_ofNat] at *
    exact ⟨BitVec.eq_of_toNat_eq (by omega), by omega⟩
  leaf_ne c β e := by
    have := congrArg BitVec.toNat e
    have := c.isLt
    simp only [lf, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] at *
    omega
  tins := D.tins
  cap := D.cap
  ok := D.ok

/-- BIND fails for a share 2^-63 of the strings at most, whatever H is. -/
theorem bind_share : share (fun α => ¬ (D.par α).Bind) ≤ 1 / 2 ^ 63 := by
  let E := fun t (α : Fin 16 → G) => ¬ TagBinds (fun r => D.e9 (win 576 0 (D.long (tnum t) r))) (fun r => D.e8 (D.key t r)) α
  have one : ∀ t, share (E t) ≤ 1 / 2 ^ 65 := fun t => tag_65
    (by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 64 (by norm_num))
    ((Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)) _ _
  refine (share_mono (E' := fun α => (E .nk α ∨ E .ow α) ∨ E .cv α ∨ E .pl α) fun α h => ?_).trans
    ((share_or _ _).trans ((add_le_add (share_or _ _) (share_or _ _)).trans ?_))
  · by_contra c
    refine h fun t r r' e => D.e8.injective ((not_not.mp (?_ : ¬ E t α)) r r' (D.e9.symm.injective e))
    simp only [not_or] at c
    cases t
    exacts [c.1.1, c.1.2, c.2.1, c.2.2]
  · linarith [one .nk, one .ow, one .cv, one .pl]

theorem bl_len {n} (x : BitVec n) : (bl x).length = n := List.length_ofFn
theorem bl_inj {n} (x y : BitVec n) : bl x = bl y ↔ x = y :=
  ⟨fun e => BitVec.eq_of_getElem_eq fun i hi => congrFun (List.ofFn_injective e) ⟨i, hi⟩, congrArg _⟩
theorem bl_app {n} (x y : BitVec n) (l l') : bl x ++ l = bl y ++ l' ↔ x = y ∧ l = l' :=
  ⟨fun e => (List.append_inj e (by rw [bl_len, bl_len])).imp_left (bl_inj _ _).1, fun e => by rw [e.1, e.2]⟩
theorem on_inj (n a b) : BitVec.ofNat n a = BitVec.ofNat n b ↔ a % 2 ^ n = b % 2 ^ n := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
theorem fm_app {n} : ∀ (x y : List (BitVec n)) {l l'}, x.length = y.length → x.flatMap bl ++ l = y.flatMap bl ++ l' → x = y ∧ l = l'
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | a :: x, b :: y, _, _, h, e => by
    simp only [List.flatMap_cons, List.append_assoc, bl_app] at e
    exact (fm_app x y (Nat.succ.inj h) e.2).imp_left fun z => by rw [e.1, z]
set_option maxHeartbeats 2000000 in
/-- Calls in range have distinct inputs. -/
theorem enc_inj (α) (c c' : (D.par α).Cl) (r : Rng c) (r' : Rng c') (e : enc D.pid c = enc D.pid c') : c = c' := by
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp only [nb, bl_len])
  rw [nb, nb, bl_inj, on_inj] at e2
  have tn : ∀ t, 28 ≤ tnum t ∧ tnum t ≤ 31 := fun t => by cases t <;> decide
  cases c <;> cases c' <;> simp only [body] at e2 <;> (try first | omega | (have := tn ‹Tg›; omega)) <;>
    simp only [body, ow, nb, bl_app, bl_inj, on_inj, true_and, List.cons.injEq, and_true, Subtype.val_inj] at e1 <;> simp only [Rng] at r r'
  case na.na B o _ i _ B' o' _ i' _ =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := e1
    have := (fm_app _ _ (by omega) a9).1
    congr 1
    · exact Prod.ext a2 (Prod.ext a3 this)
    · exact Prod.ext a4 (Prod.ext a5 a6)
    · rcases i with _ | i <;> rcases i' with _ | i'
      exacts [rfl, absurd a8.symm i'.2, absurd a8 i.2, congrArg _ (Subtype.ext a8)]
    · omega
  case tx.tx s s' =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := e1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := r
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := r'
    obtain ⟨d1, d2⟩ := fm_app _ _ (by omega) a5
    obtain ⟨d2, d3⟩ := fm_app _ _ (by omega) d2
    replace d3 := Subtype.ext d3
    cases s; cases s'
    simp only at *
    congr 2 <;> omega
  case pin.pin t _ t' _ => rw [e1, show t = t' by cases t <;> cases t' <;> first | rfl | cases e2]
  case cm.cm =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := e1
    rw [Call.cm.injEq]
    exact ⟨Prod.ext a1 (Prod.ext a2 a3), a4, by omega⟩
  all_goals simp only [Call.vk.injEq, Call.kd.injEq, Call.ak.injEq, Call.k1.injEq, Call.k2.injEq, Call.nf.injEq, Call.dm.injEq, Call.nm.injEq, Call.en.injEq, Call.ch.injEq, Call.pd.injEq, Call.w1.injEq, Call.w2.injEq, Call.nd.injEq, Call.fl.injEq,
    e1, true_and, and_true, and_self] <;> omega
theorem fm_len {n} (x : List (BitVec n)) : (x.flatMap bl).length = x.length * n := by
  induction x with
  | nil => simp
  | cons a x ih => rw [List.flatMap_cons, List.length_append, bl_len, ih, List.length_cons]; ring
/-- Calls in range have inputs of bounded length, so they fit a finite set of strings. -/
theorem enc_len (α) (c : (D.par α).Cl) (r : Rng c) : (enc D.pid c).length ≤ 12000 + 16 * m := by
  cases c <;> simp only [enc, body, ow, nb, List.length_append, bl_len, fm_len, List.length_cons, List.length_nil] <;>
    simp only [Rng] at r
  case tx s =>
    have := s.rest.2; have := r.few; have := r.shape; have := r.ents
    have := Nat.mul_le_mul_right m (show s.ents.length ≤ 15 by omega)
    omega
  case vk v => have := v.2; omega
  case en v => have := v.2; omega
  all_goals omega
/-- Col is a collision of H on two listed inputs. -/
theorem col_real (α) {B : Type} (g : BitVec 512 → B) {C : List (D.par α).Cl} (h : Col g C) :
    ∃ s ∈ C.map (enc D.pid), ∃ s' ∈ C.map (enc D.pid), s ≠ s' ∧ g (win 512 0 (D.H s)) = g (win 512 0 (D.H s')) :=
  let ⟨a, ha, b, hb, ra, rb, ne, e⟩ := h
  ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, fun z => ne (enc_inj D α a b ra rb z), e⟩
end BindingLedger.RealWidths
