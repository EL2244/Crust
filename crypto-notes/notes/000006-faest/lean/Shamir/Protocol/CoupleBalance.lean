import Shamir.Protocol.CoupleBasic
import Shamir.Protocol.CoupleShape
import Shamir.Protocol.Basic
import Shamir.Protocol.Paths
import Shamir.Protocol.CertPoly
import Rep3.Protocol.Check
/-! With these offsets, the shares of e and of u, v are the same in both runs. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {F E : Full G} {C : Choice n} {P : Program} {D : Nat} {hw : Wire → K} {θ : Offsets n}

theorem honest_of_reach {a r j} (h : E.reach a r j) : E.Honest j := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih h.1

theorem passes_of_reach (o : OrderFacts E P E.sent) {r s j} (h : E.reach E.sent r j) (l : s < r) : E.passes s j = true :=
  (o.mono r (s + 1) j l h).2.2.1

theorem combination_congr {s mo γ} {fresh : Items} {x y : Item → K} (h : ∀ e ∈ fresh, x e.1 = y e.1) :
    combination s mo γ fresh x = combination s mo γ fresh y := by
  unfold combination
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left (g := fun e => e.2.encode (y e.1)) fun e he => by rw [h e he]]

theorem combination_shift (s mo γ fresh) (x h : Item → K) (c : Bool) :
    combination s mo γ fresh (fun it => x it + times c (h it)) = combination s mo γ fresh x + times c (combination s mo γ fresh h) := by
  cases c
  · simp [times]
  · exact Cert.combination_add s mo γ fresh x h

theorem state_next (r i) : E.state (r + 1) i = (E.me r i).update (E.op r) (E.inbox r i) := rfl

theorem gamma_succ {r q s} (e : E.op r = .gamma q s) (i) :
    (E.state (r + 1) i).gamma q = ((G.values i (E.op r) (E.inbox r i)).getD · 0) := by
  rw [state_next, e]; simp [Me.update]; rfl

theorem tosses_succ {r q p s b} (e : E.op r = .toss q p s b) (i) :
    (E.state (r + 1) i).tosses q s = ((G.values i (E.op r) (E.inbox r i)).getD · 0) := by
  rw [state_next, e]; simp [Me.update]; rfl

theorem tosses_other {r q s} (e : ∀ p b, E.op r ≠ .toss q p s b) (i) : (E.state (r + 1) i).tosses q s = (E.state r i).tosses q s := by
  rw [state_next]
  generalize E.op r = op at e
  cases op with
  | toss q' p s' b => simp only [Me.update]; rw [ite_eq_right fun ⟨x, y⟩ => e p b (by rw [x, y])]; rfl
  | _ => rfl

theorem tosses_agree (v : ValueFacts E P) {q i j} (hi : E.Honest i) (hj : E.Honest j) (r)
    (ok : ∀ t p s b, t < r → E.op t = .toss q p s b → E.passes t i = true ∧ E.passes t j = true) :
    (E.state r i).tosses q = (E.state r j).tosses q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext s
    by_cases x : ∃ p b, E.op r = .toss q p s b
    · obtain ⟨p, b, x⟩ := x
      have := ok r p s b (Nat.lt_succ_self _) x
      rw [tosses_succ x, tosses_succ x, v.sameValues _ i j hi hj (by rw [x]; nofun) (by rw [x]; nofun) this.1 this.2]
    · rw [tosses_other fun p b y => x ⟨p, b, y⟩, tosses_other fun p b y => x ⟨p, b, y⟩,
        ih fun t p s b l => ok t p s b (Nat.lt_succ_of_lt l)]

theorem gammaAt_eq (v : ValueFacts E P) {b q s j} (e : E.op b = .gamma q s) (hj : E.Honest j) (ok : E.passes b j = true) :
    gammaAt E b q = (E.state (b + 1) j).gamma q := by
  unfold gammaAt
  cases x : (finRange n).find? fun i => !E.corrupt i && E.passes b i with
  | none =>
    have := List.find?_eq_none.1 x j (List.mem_finRange j)
    simp [show E.corrupt j = false from hj, ok] at this
  | some i =>
    have := List.find?_some x
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    simp only [Option.elim]
    rw [gamma_succ e, gamma_succ e, v.sameValues _ i j this.1 hj (by rw [e]; nofun) (by rw [e]; nofun) this.2 ok]

theorem certify_calm (v : ValueFacts E P) (o : OrderFacts E P E.sent) (g : E.Good C P D) (hf : HidFacts E hw θ C P) (sh : Shifted F E θ)
    (tw : ∀ r, Twin F E θ r) {r q s mo fresh j} (e : E.op r = .certify q s mo fresh) (rj : E.reach E.sent r j) : Calm F E θ r j := by
  have hj := honest_of_reach rj
  have t := tw r j hj
  have S := shapeStep n G E C P D g
  obtain ⟨b, l, u, rfl, dr, ga, pd, fr⟩ := S.certify r q s mo fresh e
  have hg := gammaAt_eq v ga hj (passes_of_reach o rj (by omega))
  have pad : θ.hid E.path (b + 3) (.pad q) = combination s mo ((E.state (b + 3) j).gamma q) fresh (θ.hid E.path (b + 3)) := by
    rw [hf.drawn _ _ _ (.pad q, .big) _ dr pd (by omega)]
    have st : someStep (IsCertify E.path q) = some (b + 2) := someStep_eq ⟨s, mo, fresh, e⟩ (S.certifyUnique q)
    have e' : E.op (b + 2 + 1) = _ := e
    simp only [hall, hpad, st, Option.elim, hpadAt, e', hg]
    refine combination_congr fun x hx => ?_
    rcases fr x hx with ⟨m, id, y⟩ | ⟨w, a, a', y, br, le, d⟩
    · rw [hf.drawn _ _ _ x _ dr m (by omega), y]; rfl
    · rw [y, hf.wire a a' _ w br le d]; rfl
  refine .inr ?_
  rw [e]
  intro to
  have oF := Tw.op_eq sh (b + 3)
  have hF : F.Honest j := by simpa [Full.Honest, sh.corrupt] using hj
  rw [Full.message_honest hF (Full.forces_of_not_opening (by rw [oF, e]; rfl) _),
    Full.message_honest hj (Full.forces_of_not_opening (by rw [e]; rfl) _), oF, e]
  refine List.map_congr_left fun key hk => ?_
  simp only [Committee.keys, List.mem_map] at hk
  obtain ⟨p, -, rfl⟩ := hk
  show (F.state _ j).share _ p + combination _ _ ((F.state _ j).gamma _) _ ((F.state _ j).share · p) =
    (E.state _ j).share _ p + combination _ _ ((E.state _ j).gamma _) _ ((E.state _ j).share · p)
  simp only [t.share, t.gamma, Table.scale]
  rw [combination_shift, pad]
  grind

/-- The operand of a member moves by its hidden value. -/
theorem get_shift {r j} (t : TwinAt F E θ r j) {l : Lin} {inputs a} (av : l.Available inputs a)
    (h : ∀ w, Defined inputs a w → θ.hid E.path r (.wire w) = hw w) (k) :
    (F.me r j).get l k = (E.me r j).get l k + times (G.scheme.one E.H j k)
      (l ⟨hw, (E.state r j).pub⟩ + l ⟨fun _ => 0, (E.state r j).pub⟩) := by
  show l ⟨fun w => (F.state r j).share (.wire w) k, (F.state r j).pub⟩ + times (!G.scheme.unit j k) (l ⟨_, (F.state r j).pub⟩) =
    l ⟨fun w => (E.state r j).share (.wire w) k, (E.state r j).pub⟩ + times (!G.scheme.unit j k) (l ⟨_, (E.state r j).pub⟩) + _
  rw [t.pub]
  have e : l ⟨fun w => (F.state r j).share (.wire w) k, (E.state r j).pub⟩ =
      l ⟨fun w => (E.state r j).share (.wire w) k + times (G.scheme.one E.H j k) (hw w), (E.state r j).pub⟩ :=
    av.2 _ _ (fun w d => by simp only [t.share, Table.scale, h w d]) fun _ _ => rfl
  rw [e, av.1]
  cases G.scheme.one E.H j k
  · simp only [times_false]; grind
  · simp only [times_true]; grind

theorem cancel_part {c d : K} (h : c * d = 1) (x y z : K) : c * (x + d * z) + (y + z) = c * x + y := by grind

theorem pub_agree (v : ValueFacts E P) (o : OrderFacts E P E.sent) {r i j} (cmp : E.op r = .compare) (nc : ¬ E.Coll E.sent)
    (rj : E.reach E.sent (r + 1) j) (hi : E.Honest i) : (E.state (r + 1) i).pub = (E.state (r + 1) j).pub := by
  have hj := honest_of_reach rj
  have ok : E.passes r j = true := rj.2.2.1
  have nf : E.forces r j = false := Full.forces_of_not_opening (by rw [cmp]; rfl) _
  have hash : G.hash (E.state r i).published = G.hash (E.state r j).published := by
    simp only [Full.passes, Me.accepts, cmp, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    have := ok.2.2 i (List.mem_finRange i)
    simp only [Full.me_i, Full.inbox_honest hi nf, Full.inbox_honest hj nf, cmp, Committee.keys, Me.content] at this
    exact Prod.ext (by simpa using this.1) (by simpa using this.2)
  have pb : (E.state r i).published = (E.state r j).published :=
    Classical.byContradiction fun ne => nc ⟨_, i, j, cmp, o.barrier _ j i cmp rj hi, rj.1, ne, hash⟩
  have keep (x) : (E.state (r + 1) x).pub = (E.state r x).pub := by
    rw [state_next, cmp]; rfl
  rw [keep i, keep j]
  exact (v.published _ i j hi hj pb).1

theorem not_stops {r q p b j} (x : E.op r = .toss q p 0 b) (ok : E.passes r j = true) :
    p.stops ((E.state (r + 1) j).tosses q 0) = false := by
  rw [tosses_succ x]
  simp only [Full.passes, Me.accepts, Bool.and_eq_true] at ok
  have := ok.2.2
  rw [x] at this ⊢
  exact (Bool.not_eq_true' _).mp this

theorem one_ne : (1 : K) ≠ 0 := by decide +kernel

theorem secrets_core (me : Me G) (to) (op : Op n) {q p ps b} (e : op.core = .verify q p ps b) :
    me.secrets to op = (p.revealed (me.tosses q)).map fun f k => f (me.memory q ps k) := by
  cases op <;> simp only [Op.core] at e <;> first | (subst e; rfl) | (cases e; rfl) | cases e

theorem witness_some {q j} (hj : E.Honest j) (ok : ∀ t p s b, E.op t = .toss q p s b → E.passes t j = true) :
    ∃ i, witness E q = some i ∧ E.Honest i ∧ ∀ t p s b, E.op t = .toss q p s b → E.passes t i = true := by
  classical
  cases x : witness E q with
  | none => exact absurd (decide_eq_true ⟨hj, ok⟩) (List.find?_eq_none.1 x j (List.mem_finRange j))
  | some i => have y := List.find?_some x; exact ⟨i, rfl, of_decide_eq_true y⟩

theorem spread_keep {r y} (e : E.op r = .spread y) (j) :
    (E.state r j).tosses = (E.state (r + 1) j).tosses ∧ (E.state r j).pub = (E.state (r + 1) j).pub := by
  rw [state_next, e]; exact ⟨rfl, rfl⟩

theorem verify_same (v : ValueFacts E P) (o : OrderFacts E P E.sent) (g : E.Good C P D) (hf : HidFacts E hw θ C P) (sh : Shifted F E θ)
    (tw : ∀ r, Twin F E θ r) {r q p ps b j} (e : (E.op r).core = .verify q p ps b) (nc : ¬ E.Coll E.sent) (rj : E.reach E.sent r j)
    (to l) (hl : l < 2 * p.length) : F.secret r to l j = E.secret r to l j := by
  have hj := honest_of_reach rj
  have t := tw r j hj
  have S := shapeStep n G E C P D g
  obtain ⟨⟨a, ⟨a', br⟩, le, pv, rfl⟩, tk, m, cmp, e1, pos, early, t0, b0, x0⟩ := S.verify r q p _ b e
  have cf := Three.checkStep _ _ pv
  have lm : m + 1 ≤ r := by omega
  have okj : ∀ t p s b, E.op t = .toss q p s b → E.passes t j = true := fun t p s b x =>
    passes_of_reach o rj (by have := early t p s b x; omega)
  obtain ⟨i, wi, hi, oki⟩ := witness_some hj okj
  have back : (E.state (m + 1) j).tosses = (E.state r j).tosses ∧ (E.state (m + 1) j).pub = (E.state r j).pub := by
    rcases pos with z | ⟨z, y, sp⟩
    · rw [z]; exact ⟨rfl, rfl⟩
    · rw [show r = m + 1 + 1 from z]; exact spread_keep sp j
  have eT : (E.state (m + 1) i).tosses q = (E.state r j).tosses q := by
    rw [← back.1]; exact tosses_agree v hi hj _ fun t p s b _ x => ⟨oki t p s b x, okj t p s b x⟩
  have eP : (E.state (m + 1) i).pub = (E.state r j).pub := (pub_agree v o cmp nc (o.mono r _ j lm rj) hi).trans back.2
  have st : p.stops ((E.state r j).tosses q 0) = false := by
    rw [g.tosses_stable x0 (by have := early _ _ _ _ x0; omega)]
    exact not_stops x0 (okj _ _ _ _ x0)
  generalize hT : (E.state r j).tosses q = T at *
  obtain ⟨f, fo, hf'⟩ := cf.hides T l hl
  generalize hc : (if l < p.length then p.scale (T 0) l else 1) = co at hf'
  have cne : co ≠ 0 := by
    rw [← hc]; split
    · exact pv.scale _ _ st ‹_›
    · exact one_ne
  have part : θ.hid E.path r (.part q l) = co.inverse * f (hiddenMemory hw (E.state r j).pub (unchecked a)) := by
    obtain ⟨t', l', id, lt, x, y⟩ := tk l hl
    rw [hf.taken t' l' _ id r x y lt]
    have sv : someStep (IsVerify E.path q) = some m := someStep_eq ⟨cmp, _, _, _, e1⟩ (S.verifyUnique q)
    simp only [hrole, withParts, hpart, sv, wi, e1, partOf]
    rw [eT, eP, hc, List.getD, hf', Option.getD_some]
    exact congrArg (co.inverse * ·) (by show co * 0 + _ = _; rw [K.mul_zero, K.zero_add])
  have oF := Tw.op_eq sh r
  funext k
  simp only [Full.secret, oF, secrets_core _ to _ e, List.getD, List.getElem?_map]
  have tF : (F.me r j).tosses q = T := by rw [← hT, ← t.tosses]; rfl
  have tE : (E.me r j).tosses q = T := hT
  rw [tF, tE, hf']
  simp only [Option.map_some, Option.getD_some]
  have wires : ∀ w, Defined P.inputs a w → θ.hid E.path r (.wire w) = hw w :=
    fun w d => hf.wire a (.check :: a') _ w br le d
  have av : ∀ x ∈ unchecked a, ∀ y ∈ x.operands, y.Available P.inputs a := fun x hx y hy => by
    obtain ⟨ins, hi', hx'⟩ := List.mem_flatMap.1 (Three.Val.unchecked_sub hx)
    obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hi'
    have := Three.Priv.available_at (g.valid.listing.wellFormed _ (Three.Paths.follow_branch C.listing E.out.opened)) (a := a₁) (i := ins)
      (b := a₂ ++ .check :: a') (by rw [br]; simp) hx' y hy
    exact Three.Val.available_mono this
  have mem : f ((F.me r j).memory q (unchecked a) k) =
      f fun c => (E.me r j).memory q (unchecked a) k c +
        times (G.scheme.one E.H j k) (hiddenMemory hw (E.state r j).pub (unchecked a) c) := by
    refine fo.2 _ _ fun u => ?_
    simp only [Me.memory, hiddenMemory, Memory.load]
    cases x : (unchecked a)[u]? with
    | none => simp
    | some y =>
      have m := av y (List.mem_of_getElem? x)
      simp only [Option.elim]
      rw [get_shift t (m y.x (by simp [Product.operands])) wires, get_shift t (m y.y (by simp [Product.operands])) wires]
      simp only [Subfield.proj_add, map_times (additive_proj _), and_self]
  have pt : (F.me r j).memory q (unchecked a) k (.part l) =
      (E.me r j).memory q (unchecked a) k (.part l) +
        times (G.scheme.one E.H j k) (θ.hid E.path r (.part q l)) := t.share _ k
  rw [mem, fo.1, pt, part]
  have inv := GF.mul_inverse cne
  cases G.scheme.one E.H j k
  · have z : f (fun _ => 0) = 0 := by have := fo.1 (fun _ => 0) (fun _ => 0); simp only [K.add_zero] at this; grind
    simp only [times_false, z, K.add_zero]
  · simp only [times_true]; exact cancel_part inv ..

theorem balanceStep (hv : ValueStep) (ho : OrderStep) : BalanceStep := fun n G F E C P D _ _ _ g _ hf sh q =>
  have tw := fun r => twinStep n G F E _ C P D g sh r fun s _ => q s
  have v := hv n G E C P D g
  have o := ho n G E C P D E.sent g
  ⟨q, fun _ _ _ _ _ _ e rj => certify_calm v o g hf sh tw e rj, fun _ _ _ _ _ _ e nc rj to l hl => verify_same v o g hf sh tw e nc rj to l hl⟩

end Faest.Shamir.Cpl
