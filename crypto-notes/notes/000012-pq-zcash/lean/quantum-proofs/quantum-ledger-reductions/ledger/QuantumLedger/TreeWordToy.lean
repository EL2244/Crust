import QuantumLedger.MainLemmas
/-! Non-vacuity. Words are trees, h is injective, the 32-byte cut is a small hash, masks are trivial. E = 4, lag 1, life 3.
Q true binds; in Q false the pin of rv is constant. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BindingLedger.Toy
open Par

inductive Tm where
  | z (n : ℕ)
  | c (a b : Tm)
  deriving DecidableEq
open Tm
def num : Tm → ℕ
  | z n => (n * 7919 + 13) % 2305843009213693951
  | c a b => ((num a + 3) ^ 3 + 31337 * (num b + 5) ^ 5) % 2305843009213693951
def tl : List Tm → Tm
  | [] => z 0
  | a :: l => c a (tl l)
theorem tl_inj : ∀ a b, tl a = tl b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: a, _ :: b, h => by rw [(Tm.c.inj h).1, tl_inj a b (Tm.c.inj h).2]
abbrev Ent := ℕ × ℕ × ℕ
def te (e : Ent) : Tm := c (z e.1) (c (z e.2.1) (z e.2.2))
def tn : Tg → ℕ | .nk => 0 | .ow => 1 | .cv => 2 | .pl => 3
/-- Calls shared with the toy of the flat ledger keep its numbers. -/
def fields : Call Tm ℕ ℕ Ent Tm ℕ ℕ (List ℕ) Ent ℕ → ℕ × List Tm
  | .vk v => (0, [z v]) | .kd x y => (1, [x, y]) | .ak b k => (2, [z b, k]) | .pin t r => (3, [z (tn t), z r])
  | .cm o t a j v => (6, [z o.1, o.2.1, z o.2.2, z t, z a, z j, z v]) | .k1 k x => (7, [z k, x]) | .k2 k x => (8, [z k, x])
  | .nf k x f => (9, [z k, x, z f]) | .dm s f => (10, [z s, z f]) | .nm y => (11, [y])
  | .na B o t i n => (12, z B.1 :: te B.2.1 :: tl B.2.2 :: z o.1 :: o.2.1 :: z o.2.2 :: z t :: z n :: (i.map z).toList)
  | .tx s => (16, [z s.n, z s.vbal.toNat, z (-s.vbal).toNat, tl (s.rest.map z), tl s.outs, tl (s.ents.map te), z s.chg, z s.a])
  | .en d => (17, [z d]) | .ch k e => (18, [z k, e]) | .pd k a => (19, [z k, z a]) | .w1 k n i => (20, [z k, z n, z i])
  | .w2 k n i => (21, [z k, z n, z i]) | .nd f t l r => (22, [z f.toNat, z t, l, r]) | .fl a b d e => (23, [z a, z b, z d, z e])
theorem fields_inj : Function.Injective fields := by
  intro a b h
  cases a <;> cases b <;> simp only [fields, Prod.mk.injEq, List.cons.injEq, Tm.z.injEq, Nat.reduceEqDiff, false_and, true_and,
    and_true] at h
  case pin.pin x _ y _ => cases x <;> cases y <;> simp_all [tn]
  case cm.cm => simp_all [Prod.ext_iff]
  case na.na _ _ _ x _ _ _ _ y _ => have := tl_inj _ _ h.2.2.1; cases x <;> cases y <;> simp_all [Prod.ext_iff, te]
  case nd.nd x _ _ _ y _ _ _ => cases x <;> cases y <;> simp_all
  case tx.tx s t =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have e4 := List.map_injective_iff.mpr (fun _ _ => Tm.z.inj) (tl_inj _ _ h4)
    have e5 := tl_inj _ _ h5
    have e6 := (List.map_injective_iff (f := te)).mpr (fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simp_all [te]) (tl_inj _ _ h6)
    have e2 : s.vbal = t.vbal := by omega
    cases s; cases t; simp_all
  all_goals simp_all
def hh (x : Call Tm ℕ ℕ Ent Tm ℕ ℕ (List ℕ) Ent ℕ) : Tm := c (z (fields x).1) (tl (fields x).2)
theorem hh_inj : Function.Injective hh := fun _ _ h =>
  fields_inj (Prod.ext (Tm.z.inj (Tm.c.inj h).1) (tl_inj _ _ (Tm.c.inj h).2))

@[irreducible] def sgn (vk m : ℕ) : ℕ := vk + m
abbrev Q (bnd : Bool) : Par Tm where
  K := ℕ
  Cm := Tm
  VK := ℕ
  Sig := ℕ
  Id := ℕ
  Rest := List ℕ
  Ent := Ent
  Dem := ℕ
  DK := ℕ
  EK := ℕ
  Text := Unit
  Coin := Unit
  S := ℕ
  Hd := Ent
  h := hh
  cut := id
  c32 := num
  c7 x := num x % 2 ^ 56
  c7_lt _ := Nat.mod_lt _ (by norm_num)
  fmt k := 2 * (k % 2 ^ 61) + 1
  top := 2 ^ 63 - 1
  fmt_pos _ := by omega
  fmt_lt _ := by omega
  xor a b := a ^^^ b
  xor_cancel := by simp
  sxor a b := a ^^^ b
  sxor_cancel := by simp
  st k := k + 1
  tg t r := if bnd = false ∧ t = .cv then 0 else 2 * r
  ky _ r := (r + 1, r + 2)
  pin_h _ _ _ _ e := by rw [Nat.succ.inj (Prod.mk.inj e).1]
  num k := k
  pa _ := (z 0, 0)
  sb _ _ := z 0
  wxor a _ := a
  wxor_cancel _ _ := rfl
  nxor a _ := a
  nxor_cancel _ _ := rfl
  c24 _ := (0, 0, 0)
  hxor a _ := a
  hxor_cancel _ _ := rfl
  hd := id
  unh := id
  unh_hd _ _ _ _ _ _ := rfl
  Ver vk m σ := σ = sgn vk m
  Enc ek m _ := (ek, m.1, m.2.1)
  Dec dk e := if e.1 = dk then some (e.2.1, e.2.2, ()) else none
  dem e := e.2.2
  J := 2
  E := 4
  γ := 1
  Λ := 3
  dE := 2
  dN := 3
  dF := 2
  room := 2
  E_pos := by decide
  lag := by decide
  fitN := by decide
  fitF := by decide
  zero := z 0
  leaf x β := c x (z β)
  X := 4
  X_ge := by decide
  leaf_inj := by simp
  leaf_ne := by simp
  tins := id
  cap _ _ _ := some 2
  ok _ _ := true

abbrev P := Q true
theorem ver (a b : ℕ) : P.Ver a b (sgn a b) := rfl
theorem bind : P.Bind := fun _ _ _ e => by simp at e; rw [e]
theorem nc {b} (C : List (Q b).Cl) : ¬ Col (Q b).cut C := fun ⟨_, _, _, _, _, _, ne, e⟩ => ne (hh_inj e)
theorem s1 {b} {C : List (Q b).Cl} (h : ∀ x ∈ C.map hh, ∀ y ∈ C.map hh, P.bits x = P.bits y → x = y) : ¬ Col (Q b).bits C :=
  fun ⟨_, ha, _, hb, _, _, ne, e⟩ => ne (hh_inj (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e))
instance {b} (x y : Slot) : Decidable ((Q b).Passes x y) := by unfold Passes; infer_instance
instance (f : P.Form) (i : ℕ) (o : P.Opening) : Decidable (Shows f i o) := by unfold Shows; infer_instance
theorem valid {b len} {ch : List (Q b).Mined} (e : ∀ x ∈ ch, x.Ok) (h : ch.Pairwise (·.t ≤ ·.t) ∧ (∀ x ∈ ch, x.t < len) ∧
    (slots ch).Pairwise (Q b).Passes ∧ ∀ t < len, load ch t ≤ 2) : Valid len ch :=
  ⟨h.1, h.2.1, e, h.2.2.1, fun t => if c : t < len then h.2.2.2 t c else by
    rw [load, List.filter_eq_nil_iff.mpr fun x hx => by have := h.2.1 x hx; simp; omega]; exact Nat.zero_le _⟩
macro "okay" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨2, rfl, ?_⟩, rfl⟩ <;> decide +kernel))

def A : P.Acct := ⟨11, z 12, fun u => 20 + u, fun u => 30 + u, fun u => 40 + u, fun u => 40 + u, 50⟩
def r0 : P.Req := ⟨2, -10, [7], 60, 10, 1, 5, fun _ => none, fun _ => .fill (61, z 61, 61) 65 (0, 0, 62)⟩
def f0 : P.Form := r0.form A (70 + ·) 0 1
def q0 : P.Ports := r0.ports A (70 + ·) 0 1 (sgn 11 (P.tid (r0.sd A))) 80 81 (82 + ·)
def n0 : P.InR := r0.change A 1
def r1 : P.Req := ⟨2, 0, [], 63, 4, 2, 9, fun i => if i = 1 then some n0 else none, fun _ => .pay (A.ak 1) (A.N 1) (A.ek 1) 5 64 () ()⟩
def f1 : P.Form := r1.form A (90 + ·) 6 1
def q1 : P.Ports := r1.ports A (90 + ·) 6 1 (sgn 11 (P.tid (r1.sd A))) 85 86 (87 + ·)
def V : View P := ⟨9, [(⟨0, f0⟩, q0), (⟨8, f1⟩, q1)], 1, fun _ => A, [(0, r0), (0, r1)], [A.op n0, A.op (r1.change A 1)]⟩

theorem in1 {i y} (h : r1.ins i = some y) : i = 1 ∧ y = n0 := by
  simp only [r1] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
theorem ok0 : r0.Ok := ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ _ h => (by cases h), by decide, by decide⟩
theorem ok1 : r1.Ok := ⟨by decide, by decide, by decide, by decide, by decide, by decide,
  fun _ _ _ h => by rw [(in1 h).2]; decide +kernel, by decide, by decide⟩
theorem m0 : (⟨0, f0⟩ : P.Mined).Ok := by okay
theorem m1 : (⟨8, f1⟩ : P.Mined).Ok := by okay
theorem v0 : Valid (P := P) 0 [] := valid (by simp) (by decide)
theorem v1 : Valid (P := P) 8 [⟨0, f0⟩] := valid (by simpa using m0) (by decide +kernel)
theorem v2 : Valid V.len V.ch := valid (List.forall_mem_cons.mpr ⟨m0, by simpa using m1⟩) (by decide +kernel)
/-- The second label with another ct, and a charge on it. -/
def thief : P.Label := { V.label (⟨8, f1⟩, q1) with q := { q1 with ct := 0 } }
def χ : P.Charge := ⟨1, 0, 1, A.op n0, none, some (11, z 12)⟩

/-- A note made in block 0, spent in block 8 at anchor 6 (index 1, one read, two names), meets all hypotheses of no_equal_cm_no_sup and no_double_spend;
Ref can hold. -/
theorem toyA : P.Bind ∧ V.Clean ∧ ¬ V.Clr [] [] ∧ ¬ V.Fls ∧ (∀ s, ¬ V.Flagged s) ∧ Shows f1 1 (A.op n0) ∧ P.ix f1.l = 1 ∧
    P.pb f1.l = true ∧ pool V.ch = 8 ∧ (A.scan V.ch).map (·.v) = [9, 5, 3] ∧ Ref false thief χ := by
  obtain ⟨⟨w0, h0⟩, t0⟩ := witness_exists v0 (A := A) (r := r0) (l := 0) (fee := 1)
    ⟨ok0, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide, fun _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ h => by cases h⟩ (by decide) (by simp) 11 (z 12) (sgn 11 (P.tid (r0.sd A))) (fun _ _ _ _ => rfl) (ver 11 (P.tid (r0.sd A))) (70 + ·) 80 81 (82 + ·)
    (by simp [F, slots])
  rw [← f0, ← q0] at h0 t0
  obtain ⟨⟨w1, h1⟩, t1⟩ := witness_exists v1 (A := A) (r := r1) (l := 6) (fee := 1)
    ⟨ok1, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide,
      fun _ _ _ h => ⟨0, by rw [(in1 h).2]; decide +kernel⟩, fun _ _ _ _ _ _ h h' _ => (in1 h).1.trans (in1 h').1.symm⟩ (by decide)
    (fun _ _ _ h x hx j sh => by
      rw [(in1 h).2, List.mem_singleton.mp hx] at sh
      exact (by decide +kernel : ∀ j < 2, ¬ Shows f0 j (A.op n0)) j sh.1 sh)
    11 (z 12) (sgn 11 (P.tid (r1.sd A))) (fun _ _ _ _ => rfl) (ver 11 (P.tid (r1.sd A))) (90 + ·) 85 86 (87 + ·)
    (F_top (Z := [(⟨0, f0⟩, q0)]) (by simpa using m0) (by simpa using t0))
  rw [← f1, ← q1] at h1 t1
  have cl : V.Clean := ⟨v2, ⟨by decide, by decide⟩, by simpa [V] using ⟨t0, t1⟩, by simpa [V] using ⟨ok0, ok1⟩,
    by unfold Opening.Fits; decide +kernel⟩
  have w := View.witnessed (V := V) bind (fun u => if u.1.t = 0 then w0 else w1) (by
    simp only [V, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exacts [h0, h1]) fun _ _ => nc _
  have sd := cl.sound (u := (⟨8, f1⟩, q1)) (by simp [V])
  exact ⟨bind, cl, fun c => c.elim (nc _) (s1 (by decide +kernel)), (w true).1, fun s => (w s).2, by decide +kernel, by decide,
    by decide, by decide, by decide +kernel, ⟨trivial, sd.fmt, sd.eras, sd.tie, sd.roots, sd.wide⟩, by decide, by decide, by decide,
    by unfold Opening.Fits; decide +kernel, rfl, .inr (.inr (.inr ⟨_, rfl, rfl, by
      show ¬ _ = sgn _ _
      unfold sgn; decide +kernel, nofun⟩))⟩

/-! A form that takes 2, pays a fee of 1 and makes a note that opens to 5. -/
def op5 (b) : (Q b).Op := (⟨z 1, 2, 3, 4, 5, 0, 0⟩ : (Q b).Opening).op
def qB (b) : (Q b).Ports := ⟨fun i => z (10 + i), fun _ => z 0, (20, (2, 1, 0), [z 0, z 0]),
  fun j => if j = 0 then op5 b else ⟨(0, z 0, 0), 0, 1⟩, 0, fun _ => 0, 0⟩
def aB (b : Bool) : ℕ := (Q b).bits (hh (.na (qB b).B (op5 b).ow (op5 b).tv (some 7) 2))
def o5 (b) : (Q b).Opening := ⟨z 1, 2, 3, 4, 5, aB b, 0⟩
def fB (b) : (Q b).Form := ⟨⟨2, -2, [7], [(Q b).com ((qB b).out 1) (aB b) 1], [(0, 0, 0)], 0, aB b⟩, 0, 1, (o5 b).cm,
  fun i => (Q b).name (z (10 + i)), fun _ => 0⟩
def VB (b) : View (Q b) := ⟨1, [(⟨0, fB b⟩, qB b)], 0, fun _ => ⟨0, z 0, id, id, id, id, 0⟩, [], [o5 b]⟩
theorem both (b) : (VB b).Clean ∧ ¬ (VB b).Clr [] [] ∧ Sup (VB b).ch [o5 b] := by
  have m : (⟨0, fB b⟩ : (Q b).Mined).Ok := by cases b <;> okay
  have t : Tie (fB b) (qB b) := ⟨fun _ _ => rfl, fun hp => absurd hp (by cases b <;> decide), rfl, rfl, by cases b <;> decide +kernel, rfl⟩
  refine ⟨⟨valid (by simpa [VB] using m) ?_, ⟨?_, ?_⟩, by simpa [VB] using t, nofun, ?_⟩, fun c => c.elim (nc _) (s1 ?_),
    by simp, fun o ho => List.mem_singleton.mp ho ▸ ⟨0, ?_, fun f _ hf =>
      (?_ : ∀ f < 4, (o5 b).nf f ∉ F (VB b).ch f) f hf⟩, ?_⟩ <;> (try unfold Opening.Fits) <;> cases b <;> decide +kernel
/-- With binding the label lies in Theta; without, a valid word exists and Sup holds. -/
theorem toyB : (VB true).Fls ∧ (VB false).Clean ∧ ¬ (VB false).Clr [] [] ∧ ¬ (VB false).Fls ∧ Sup (VB false).ch [o5 false] := by
  refine ⟨by_contra fun c => ?_, (both _).1, (both _).2.1, ?_, (both _).2.2⟩
  · obtain ⟨_, X⟩ := View.ex bind (both _).1 (both _).2.1 c
    exact X.no_sup (List.Subset.refl _) (both _).2.2
  · rintro ⟨u, hu, c⟩
    obtain rfl := List.mem_singleton.mp hu
    refine c ⟨⟨10, id, id, fun j => if j = 0 then 10 else 0⟩, .inr ⟨rfl, ?_, nofun, nofun, nofun, nofun, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
end BindingLedger.Toy
