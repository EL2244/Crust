import Faest.Proof.SepDefs
/-! One signature from a cache in which its message is new. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem enc0_inj (x y : Block) (h : enc0 x = enc0 y) : x = y := toBits_injective (congrArg Query.inp h)

noncomputable abbrev val (c : Cache C.P.M) (f : (Block → C.Ans) → Rat) : Rat := avgFun enc0 c f

theorem val_junk {t : Tag} (h : t ≠ .H0) (inp a) (c : Cache C.P.M) (f) : val ((⟨t, inp⟩, a) :: c) f = val c f :=
  avgFun_cons_junk (fun _ e => h (congrArg Query.tag e).symm) a f

theorem val_expect {α : Type} (c : Cache C.P.M) (p : Prog Sig.empty α) (f : α → (Block → C.Ans) → Rat) :
    val c (fun H => p.expect (f · H)) = p.expect fun a => val c (f a) := (expect_avg_comm p _).symm

/-- The `n`-bit strings at position `o` of the inputs with tag `t`. -/
def seen (t : Tag) (o n : Nat) (c : Cache C.P.M) : List (BitVec n) :=
  (c.filter fun e => e.1.tag = t).map fun e => ofBits n (e.1.inp.drop o)

theorem seen_length (t o n) (c : Cache C.P.M) : (seen t o n c).length = count t c := by
  simp [seen, count, List.countP_eq_length_filter]

theorem fresh_of {t o n} {c : Cache C.P.M} {x : BitVec n} (h : x ∉ seen t o n c) {inp pre post : Bits}
    (e : inp = pre ++ (toBits x ++ post)) (ho : pre.length = o) : c.lookup ⟨t, inp⟩ = none := by
  refine lookup_eq_none_iff'.2 fun a ha => h (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ha, by simp⟩, ?_⟩)
  simp only [e, ← ho, List.drop_left, ofBits_toBits_append]

theorem wp_hash {t inp n} {c : Cache C.P.M} (h : c.lookup ⟨t, inp⟩ = none) {β} (k : BitVec n → Prog C.O β) (f) :
    wp ((C.hash t inp n).bind k) c f = avg fun a : C.Ans => wp (k (a.setWidth n)) ((⟨t, inp⟩, a) :: c) f := by
  rw [Ctx.hash, bind_assoc', wp_bind, wp_ask_miss h]; rfl

/-- A new hash value is outside a short list. -/
theorem avg_guard {m n : Nat} (hn : n ≤ m) (s : List (BitVec n)) {f : BitVec m → Rat} {x : Rat} (h0 : 0 ≤ x)
    (h1 : ∀ a, f a ≤ 1) (h : ∀ a, a.setWidth n ∉ s → f a ≤ x) : avg f ≤ x + s.length / 2 ^ n := by
  refine Rat.le_trans (avg_mono (g := fun a => x + ind (a.setWidth n ∈ s)) fun a => ?_) ?_
  · by_cases c : a.setWidth n ∈ s
    · have := h1 a; rw [ind_true c]; grind
    · have := h a c; rw [ind_false c]; grind
  · rw [avg_add, avg_const]; exact Rat.add_le_add_left.2 (avg_ind_setWidth_mem hn s)

theorem grind_pick (ch2 : C.Ch2) (a : List C.K) (fuel ctr : Nat) (hf : ctr + fuel ≤ 2 ^ 32) (c : Cache C.P.M)
    (hc : ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup ⟨.H23, C.z3 ch2 a (BitVec.ofNat 32 j)⟩ = none)
    (Ψ : C.Chal → (Block → C.Ans) → Rat) :
    wp (C.grind ch2 a fuel ctr) c (fun r => val r.2 (Ψ ((r.1.map (·.1.setWidth _)).getD 0))) =
      (pick C fuel).expect fun δ => val c (Ψ δ) := by
  induction fuel generalizing ctr c with
  | zero => rfl
  | succ fuel ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    rw [grind, wp_hash (hc ctr (Nat.le_refl _) (by omega)), pick, expect_bind, expect_bits, ← hreg]
    refine avg_congr fun x => ?_
    split
    · exact val_junk (by decide) ..
    · rw [ih (ctr + 1) (by omega)]
      · simp only [val_junk (t := .H23) (by decide)]
      · intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have := ofNat32_inj h2 (by omega) (z3_inj rfl (congrArg Query.inp e)).2.2
        omega

def chal (σ : Option (Signature C.P)) : C.Chal := (σ.map (·.ch3.setWidth _)).getD 0

/-- The entries for the three challenges are those of `c`. -/
def Same (c c' : Cache C.P.M) : Prop :=
  ∀ q : Query, q.tag = .H21 ∨ q.tag = .H22 ∨ q.tag = .H23 → c'.lookup q = c.lookup q

theorem skip {α β : Type} {p : Prog C.O α} {g : α → Prog C.O β} {c c' f} {F : (Block → C.Ans) → Rat} {ε : Rat}
    (h1 : AtMost (S := C.O) (hasTag .H21) p 0) (h2 : AtMost (S := C.O) (hasTag .H22) p 0)
    (h3 : AtMost (S := C.O) (hasTag .H23) p 0) (hc : Same c c')
    (h : ∀ a c'', Same c c'' → wp (g a) c'' f ≤ val c'' F + ε) : wp (p.bind g) c' f ≤ val c' F + ε := by
  rw [wp_bind, val, ← wp_avgFun_const enc0_inj p c' F, ← wp_const p c' ε, ← wp_add]
  refine wp_mono_on (((run_lookup_of_atMost_zero h1 c').and (run_lookup_of_atMost_zero h2 c')).and
    (run_lookup_of_atMost_zero h3 c')) fun r hr => h _ _ fun q hq => Eq.trans ?_ (hc q hq)
  rcases hq with e | e | e
  · exact hr.1.1 q (by simpa using e)
  · exact hr.1.2 q (by simpa using e)
  · exact hr.2 q (by simpa using e)

theorem z1_pre (mu com c cm p) : C.z1 mu com c cm p =
    [] ++ (toBits mu ++ (toBits com ++ bitsL c.toList ++ bitsL cm.toList ++ toBits p)) := by simp [z1]
theorem z2_pre (a u v d) : C.z2 a u v d = [] ++ (toBits a ++ (bitsK u.toList ++ bitsK v.toList ++ toBits d)) := by simp [z2]
theorem z3_pre (a l x) : C.z3 a l x = [] ++ (toBits a ++ (bitsK l ++ toBits x)) := by simp [z3]

theorem tail_le (k pk mu ivpre iv o) {c c' : Cache C.P.M} (hc : Same c c') (hmu : mu ∉ seen .H21 0 (2 * C.P.lam) c)
    {Φ : Option (Signature C.P) × Cache C.P.M → Rat} {Ψ : C.Chal → (Block → C.Ans) → Rat}
    (h0 : ∀ δ H, 0 ≤ Ψ δ H) (h1 : ∀ r, Φ r ≤ 1) (h : ∀ r, Φ r ≤ val r.2 (Ψ (chal r.1))) :
    wp (Faest.Ideal.Sane.signTail C k pk mu ivpre iv o) c' Φ ≤ val c' (fun H => (pick C (2 ^ 32)).expect (Ψ · H)) +
      (count .H22 c / 2 ^ (8 * C.P.lam + 64) + count .H23 c / 2 ^ (3 * C.P.lam + 64)) := by
  have gp := fun ch2 a c hc => grind_pick (C := C) ch2 a (2 ^ 32) 0 (by omega) c hc Ψ
  unfold Faest.Ideal.Sane.signTail
  generalize 2 ^ 32 = fuel at gp ⊢
  simp only [bind_eq, pure_eq]
  have mid (t) (ht : tg .H5 t = 0) (l : List (C.Key × Nat)) (u : C.Key) : AtMost (S := C.O) (hasTag t)
      (mapList (fun le : C.Key × Nat => (C.h5 iv le.2 le.1).bind fun h0 =>
        (C.h5 iv le.2 (le.1 ^^^ u)).bind fun h1 => .pure (h0, h1)) l) 0 :=
    atMost_mapList (n := 0) fun _ _ => AtMost.bind0 (ht ▸ atMost_hash ..) fun _ => AtMost.map (ht ▸ atMost_hash ..) _
  refine skip (atMost_hashComs _) (atMost_hashComs _) (atMost_hashComs _) hc fun com c1 hc1 =>
    skip (mid _ rfl _ _) (mid _ rfl _ _) (mid _ rfl _ _) hc1 fun hs c2 hc2 => ?_
  have v0 : 0 ≤ val c2 fun H => (pick C fuel).expect (Ψ · H) :=
    le_avgFun fun H _ => expect_nonneg _ fun δ => h0 δ H
  have e0 (x n : Nat) : (0 : Rat) ≤ x / 2 ^ n := by
    have := div_le_div_right' (c := 2 ^ n) (Rat.pow_nonneg (by decide)) (Rat.natCast_nonneg (a := x))
    rwa [Rat.div_def 0, Rat.zero_mul] at this
  rw [wp_hash ((hc2 _ (.inl rfl)).trans (fresh_of (pre := []) hmu (z1_pre ..) rfl)),
    Rat.add_comm (_ / _), ← Rat.add_assoc, ← seen_length .H22 0 (8 * C.P.lam + 64)]
  refine avg_guard (n := 8 * C.P.lam + 64) (by unfold Params.M; omega) _ (Rat.add_nonneg v0 (e0 ..)) (fun _ => wp_le _ _ h1) fun a1 ha1 => ?_
  rw [wp_hash ((lookup_cons_ne (by simp) ..).trans ((hc2 _ (.inr (.inl rfl))).trans
    (fresh_of (pre := []) ha1 (z2_pre ..) rfl))), ← seen_length .H23 0 (3 * C.P.lam + 64)]
  refine avg_guard (by unfold Params.M; omega) _ v0 (fun _ => wp_le _ _ h1) fun a2 ha2 => ?_
  rw [wp_bind, val_expect]
  refine Rat.le_trans (wp_mono _ _ fun r => ?_) (Rat.le_trans (Ideal.Tree.Hid.le_of_eq' (gp _ _ _ fun j _ _ => ?_)) ?_)
  · match r with
    | (none, _) => exact h _
    | (some (_, _), _) => exact h _
  · rw [lookup_cons_ne (by simp), lookup_cons_ne (by simp), hc2 _ (.inr (.inr rfl))]
    exact fresh_of (pre := []) ha2 (z3_pre ..) rfl
  · simp only [val_junk (t := .H22) (by decide), val_junk (t := .H21) (by decide)]; exact Rat.le_refl

end Faest.Sep
