import Lang.CSoundB
import Lang.WfExpr
/-! The operators of the language, as printed. -/
namespace Threshold.Lang.C
variable {s : St} {a b c e : E} {t u : Ty} {x y z v : Nat} {w w' : W}

/-- e has the value v, which fits w, and the type int, uint32_t or, at width 64 only, uint64_t. -/
structure Rep (s : St) (e : E) (v : Nat) (w : W) : Prop where
  u : U s e e.ty.up v
  lt : v < w.lim
  ty : e.ty.up = .int ∨ e.ty.up = .u32 ∨ e.ty.up = .u64 ∧ w = .u64
def Plain (w : W) (t : Ty) : Prop := t = .int ∨ t = .u32 ∨ t = .u64 ∧ w = .u64
theorem U.rep (h : U s e t v) (hv : v < w.lim) (ht : Plain w t) : Rep s e v w := ⟨h.ty ▸ h, hv, h.ty ▸ ht⟩
theorem plain_of (w : W) : Plain w (Ty.of w).up := by cases w <;> simp [Plain, Ty.of, Ty.up]
theorem Plain.join (h : Plain w t) (k : Plain w u) : Plain w (t.join u) := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩ <;> rcases k with rfl | rfl | ⟨rfl, k⟩ <;> simp [Plain, Ty.join, *]
theorem Rep.mono (h : Rep s e v w) (k : w.bits ≤ w'.bits) : Rep s e v w' :=
  ⟨h.u, Nat.lt_of_lt_of_le h.lt (lim_mono k), h.ty.imp id (.imp id fun ⟨p, q⟩ => ⟨p, by subst q; cases w' <;> first | rfl | exact absurd k (by decide)⟩)⟩
theorem Rep.cast (h : Rep s e v w') : Rep s (.cast (.of w) e) (v % w.lim) w :=
  ((h.u.cast (of_ne w)).cast' rfl (by rw [of_lim])).rep (Nat.mod_lt _ (lim_pos w)) (plain_of w)
theorem Rep.keep (h : Rep s e v w') (k : v < w.lim) : Rep s (.cast (.of w) e) v w := Nat.mod_eq_of_lt k ▸ h.cast

/-- The types at which an operation of width w is carried out. -/
def Wide (w : W) (t : Ty) : Prop := if w.bits ≤ 16 then t = .int ∨ t = .u32 else t = .of w
theorem Rep.upTo (h : Rep s e v w) : Rep s (e.upTo w) v w ∧ Wide w (e.upTo w).ty.up := by
  unfold E.upTo
  split
  · rename_i k
    refine ⟨h, ?_⟩
    rcases h.ty with p | p | ⟨p, rfl⟩ <;> rw [p] at k ⊢ <;> (try cases w) <;> simp_all [Wide, W.bits, Ty.of, Ty.up, Ty.join]
  · exact ⟨h.keep h.lt, by cases w <;> simp [Wide, W.bits, Ty.of, Ty.up, E.ty]⟩
theorem Rep.ring (ha : Rep s a x w) (hb : Rep s b y w) (o : B) : ∃ a', ring o w a b = .bin o a' b ∧ Rep s a' x w ∧ Wide w (a'.ty.up.join b.ty.up) := by
  unfold C.ring
  split
  · rename_i k
    refine ⟨_, rfl, ha, ?_⟩
    rcases (Plain.join ha.ty hb.ty) with p | p | ⟨p, rfl⟩ <;> rw [p] at k ⊢ <;> (try cases w) <;> simp_all [Wide, W.bits, Ty.of, Ty.up, Ty.join]
  · refine ⟨_, rfl, ha.keep ha.lt, ?_⟩
    rcases hb.ty with p | p | ⟨p, rfl⟩ <;> rw [p] <;> (try cases w) <;> simp [Wide, W.bits, Ty.of, Ty.up, E.ty, Ty.join]
/-- The result r of an operation at a wide type, cut to the width. -/
theorem Rep.cut {r : Int} (he : e.eval s = t.conv r) (ht : e.ty.up = t) (hw : Wide w t) (hr : w.bits ≤ 16 → -2 ^ 31 ≤ r ∧ r < 2 ^ 31)
    (hv : r % (w.lim : Nat) = v) : Rep s (cut w e) v w := by
  have lt : v < w.lim := by have := Int.emod_lt_of_pos r (b := w.lim) (Int.natCast_pos.2 (lim_pos w)); omega
  unfold C.cut; unfold Wide at hw
  split
  · rename_i k
    rw [if_pos k] at hw
    rcases hw with rfl | rfl
    · exact (U.cut (r := r) (of_ne w) (by rw [he, Ty.conv, if_pos rfl, if_pos (hr k)]) (of_lim w ▸ hv)).rep lt (plain_of w)
    · refine (U.cut (r := r % 2 ^ 32) (of_ne w) he ?_).rep lt (plain_of w)
      cases w <;> simp only [W.lim, W.bits, Ty.of, Ty.bits] at * <;> omega
  · rename_i k
    rw [if_neg k] at hw
    subst hw
    have up : (Ty.of w).up = .of w := ht ▸ up_up _
    exact (⟨he.trans (conv_mod (of_ne w) (of_lim w ▸ hv)), ht, by rw [top_bits (of_ne w), of_lim]; exact lt⟩ : U s e (.of w) v).rep lt (up ▸ plain_of w)
theorem small_lim (h : w.bits ≤ 16) : w.lim ≤ 2 ^ 16 := lim_mono (w' := .u16) h
theorem wide_bits (h : Wide w t) : w.bits ≤ t.bits := by
  unfold Wide at h; split at h
  · rcases h with rfl | rfl <;> simp only [Ty.bits] <;> omega
  · rw [h, of_bits]; exact Nat.le_refl _

section
variable (ha : Rep s a x w) (hb : Rep s b y w)
include ha hb
theorem Rep.add (h : (x + y) % w.lim = v) : Rep s (C.cut w (C.ring .add w a b)) v w := by
  obtain ⟨a', e, ha, k⟩ := ha.ring hb .add
  have := ha.lt; have := hb.lt
  rw [e]; exact .cut (add_eval ha.u hb.u) (join_ty ha.u hb.u rfl) k (fun k => by have := small_lim k; omega) (by rw [← h]; rfl)
theorem Rep.sub (h : (x + w.lim - y) % w.lim = v) : Rep s (C.cut w (C.ring .sub w a b)) v w := by
  obtain ⟨a', e, ha, k⟩ := ha.ring hb .sub
  have := ha.lt; have := hb.lt
  rw [e]; refine .cut (sub_eval ha.u hb.u) (join_ty ha.u hb.u rfl) k (fun k => by have := small_lim k; omega) ?_
  rw [← h, Int.natCast_emod, Int.natCast_sub (by omega), Int.natCast_add, show (x : Int) + _ - y = x - y + w.lim by omega, Int.add_emod_right]
theorem Rep.mul (h : x * y % w.lim = v) : Rep s (if w.bits ≤ 16 then .cast (.of w) (.bin .mul (a.upTo .u32) b) else C.ring .mul w a b) v w := by
  split
  · rename_i k
    obtain ⟨ha', p⟩ := (ha.mono (w' := .u32) (Nat.le_trans k (by decide))).upTo
    have p : (a.upTo .u32).ty.up = .u32 := p
    have j : (a.upTo .u32).ty.up.join b.ty.up = .u32 := by
      rcases hb.ty with q | q | ⟨_, rfl⟩ <;> first | (rw [p, q]; rfl) | exact absurd k (by decide)
    refine (((ha'.u.mul hb.u (by rw [j]; decide)).cast (of_ne w)).cast' rfl ?_).rep (h ▸ Nat.mod_lt _ (lim_pos w)) (plain_of w)
    rw [j, of_lim, ← h]; exact Nat.mod_mod_of_dvd _ (by cases w <;> first | decide | exact absurd k (by decide))
  · rename_i k
    obtain ⟨a', e, ha, p⟩ := ha.ring hb .mul
    have := Rep.cut (mul_eval ha.u hb.u) (join_ty ha.u hb.u rfl) p (fun q => absurd q k) (v := v) (by rw [← h]; rfl)
    rwa [C.cut, if_neg k, ← e] at this
end
theorem Rep.shl (ha : Rep s a x w) (hb : Rep s b y w') (hy : y < w.bits) (h : x * 2 ^ y % w.lim = v) :
    Rep s (C.cut w (.bin .shl (a.upTo w) b)) v w := by
  obtain ⟨ha, p⟩ := ha.upTo
  refine .cut (shl_eval ha.u hb.u (Nat.lt_of_lt_of_le hy (wide_bits p))) (up_up _) p (fun k => ?_) (by rw [← h]; rfl)
  have h1 := Nat.lt_of_lt_of_le ha.lt (small_lim k)
  have h2 : 2 ^ y ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have : x * 2 ^ y ≤ (2 ^ 16 - 1) * 2 ^ 15 := Nat.mul_le_mul (by omega) h2
  omega
theorem Rep.shr (ha : Rep s a x w) (hb : Rep s b y w') (hy : y < w.bits) : Rep s (.bin .shr (if w == .u64 then a.upTo w else a) b) (x / 2 ^ y) w := by
  have lt := Nat.lt_of_le_of_lt (Nat.div_le_self x (2 ^ y)) ha.lt
  split
  · exact (ha.upTo.1.u.shr hb.u (Nat.lt_of_lt_of_le hy (wide_bits ha.upTo.2))).rep lt ha.upTo.1.ty
  · rename_i k
    refine (ha.u.shr hb.u ?_).rep lt ha.ty
    rcases ha.ty with p | p | ⟨_, rfl⟩ <;> (try rw [p]) <;> (try cases w) <;> simp_all [W.bits, Ty.bits] <;> omega
theorem Rep.not (ha : Rep s a x w) : Rep s (C.cut w (.not (a.upTo w))) (x ^^^ (w.lim - 1)) w := by
  obtain ⟨ha, p⟩ := ha.upTo
  have := ha.lt
  refine .cut (not_eval ha.u) (up_up _) p (fun k => by have := small_lim k; omega) ?_
  rw [xor_ones (k := w.bits) (by rw [lim_eq]) (lim_eq w ▸ this), show -(x : Int) - 1 = (w.lim - 1 - x : Nat) - (w.lim : Nat) by omega,
    Int.sub_emod_right, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega)]
theorem lim_32 (h : ¬(w == .u64) = true) : w.lim ≤ 2 ^ 32 := by cases w <;> first | decide | exact absurd rfl h
theorem Rep.cmp {p : Prop} [Decidable p] {plain : Bool} {o : B} {f g : Fn} (ha : Rep s a x w) (hb : Rep s b y w) (h0 : U s (.bin o a b) .int (bit p))
    (hf : x < 2 ^ 32 → y < 2 ^ 32 → U s (f.app [a, b]) .u32 (bit p)) (hg : x < 2 ^ 64 → y < 2 ^ 64 → U s (g.app [a, b]) .u32 (bit p)) :
    Rep s (if plain then .bin o a b else (if w == .u64 then g else f).app [a, b]) (bit p) .u8 := by
  have lt : bit p < W.u8.lim := Nat.lt_of_le_of_lt bit_le (by decide)
  split
  · exact h0.rep lt (.inl rfl)
  · split
    · exact (hg (Nat.lt_of_lt_of_le ha.lt (lim_le_64 w)) (Nat.lt_of_lt_of_le hb.lt (lim_le_64 w))).rep lt (.inr (.inl rfl))
    · rename_i k; exact (hf (Nat.lt_of_lt_of_le ha.lt (lim_32 k)) (Nat.lt_of_lt_of_le hb.lt (lim_32 k))).rep lt (.inr (.inl rfl))

theorem Rep.op {o : Op} {plain : Bool} (ha : Rep s a x w) (hb : Rep s b y (if o.isShift then .u64 else w)) (h : o.eval w x y = some v) :
    Rep s (op plain o w a b) v (if o.isCmp then .u8 else w) := by
  have lt := Op.eval_lt h ha.lt fun k => by have := hb.lt; rwa [k] at this
  cases o <;> simp only [Op.eval, Option.some.injEq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h <;>
    simp only [Op.isShift, Op.isCmp, if_true, Bool.false_eq_true, if_false] at hb lt ⊢
  case add => exact ha.add hb (by rw [(given_eq h).2, Nat.mod_eq_of_lt (given_eq h).1])
  case wadd => exact ha.add hb h
  case sub => exact ha.sub hb (by have := given_eq h; rw [Nat.sub_add_comm this.1, Nat.add_mod_right, ← this.2, Nat.mod_eq_of_lt lt])
  case wsub => exact ha.sub hb h
  case mul => exact ha.mul hb (by rw [(given_eq h).2, Nat.mod_eq_of_lt (given_eq h).1])
  case wmul => exact ha.mul hb h
  case shl => exact ha.shl hb (given_eq h).1.1 (by rw [(given_eq h).2, Nat.mod_eq_of_lt (given_eq h).1.2])
  case wshl => exact ha.shl hb (given_eq h).1 (given_eq h).2.symm
  case shr => exact (given_eq h).2 ▸ ha.shr hb (given_eq h).1
  case mulhi => exact (h ▸ ha.u.mulhi hb.u ha.lt hb.lt).rep lt (plain_of w)
  case rotl =>
    refine ((ha.u.rotl hb.u ha.lt (given_eq h).1).cast' rfl ?_).rep lt (plain_of w)
    rw [(given_eq h).2, Lang.rotl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  case and => exact (h ▸ ha.u.and hb.u).rep lt (.join ha.ty hb.ty)
  case xor => exact (h ▸ ha.u.xor hb.u).rep lt (.join ha.ty hb.ty)
  case or => exact (h ▸ ha.u.or hb.u).rep lt (.join ha.ty hb.ty)
  case div => exact ((given_eq h).2 ▸ ha.u.div hb.u (given_eq h).1).rep lt (.join ha.ty hb.ty)
  case mod => exact ((given_eq h).2 ▸ ha.u.mod hb.u (given_eq h).1).rep lt (.join ha.ty hb.ty)
  case lt => exact h ▸ ha.cmp hb (ha.u.cmp hb.u (.inl ⟨rfl, .rfl⟩)) (ha.u.lt32 hb.u) (ha.u.lt64 hb.u)
  case le => exact h ▸ ha.cmp hb (ha.u.cmp hb.u (.inr (.inl ⟨rfl, .rfl⟩))) (ha.u.le32 hb.u) (ha.u.le64 hb.u)
  case eq => exact h ▸ ha.cmp hb (ha.u.cmp hb.u (.inr (.inr (.inl ⟨rfl, .rfl⟩)))) (ha.u.eq32 hb.u) (ha.u.eq64 hb.u)
  case ne => exact h ▸ ha.cmp hb (ha.u.cmp hb.u (.inr (.inr (.inr ⟨rfl, .rfl⟩)))) (ha.u.ne32 hb.u) (ha.u.ne64 hb.u)

end Threshold.Lang.C
