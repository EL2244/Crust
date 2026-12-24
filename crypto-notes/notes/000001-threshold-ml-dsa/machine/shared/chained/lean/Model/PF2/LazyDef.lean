import Model.PF2.LazyMix
/-! The completion of a lazy state. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.U E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def own (phs : List LPh) (P : LPh → Prop) : Option LPh := phs.find? fun φ => decide (P φ)
theorem own_some {phs P φ} (h : own phs P = some φ) : φ ∈ phs ∧ P φ :=
  ⟨List.mem_of_find?_eq_some h, _root_.of_decide_eq_true (List.find?_some (p := fun φ => decide (P φ)) h)⟩
theorem own_none {phs : List LPh} {P} (h : ∀ φ ∈ phs, ¬ P φ) : own phs P = none :=
  List.find?_eq_none.2 fun φ hφ e => h φ hφ (_root_.of_decide_eq_true e)
theorem own_one {phs : List LPh} {P φ} (m : φ ∈ phs) (p : P φ) (h : ∀ ψ ∈ phs, P ψ → ψ = φ) : own phs P = some φ := by
  cases e : own phs P with
  | none => exact absurd (decide_eq_true p) (List.find?_eq_none.1 e φ m)
  | some ψ => rw [h ψ (own_some e).1 (own_some e).2]
theorem own_snoc (phs : List LPh) (P) (φ : LPh) : own (phs ++ [φ]) P = (own phs P).or (if P φ then some φ else none) := by
  unfold own; rw [List.find?_append]; by_cases h : P φ <;> simp [h]
theorem own_set {phs : List LPh} {P : LPh → Prop} {u φ φ'} (e : phs[u]? = some φ) (h : ¬ P φ) (h' : ¬ P φ') :
    own (phs.set u φ') P = own phs P := by
  unfold own
  induction phs generalizing u with
  | nil => rfl
  | cons a l ih =>
    cases u with
    | zero => cases e; simp [h, h']
    | succ u => simp only [List.set_cons_succ, List.find?_cons]; rw [ih e]

def slice (x : Ix) : Nat := x.2.2.2.2.val % 262144 / 8192
/-- The batch b with the values that its phases have drawn. -/
noncomputable def lay (phs : List LPh) (b : Nat) (B : HBat) : HBat :=
  { B with
    d := { B.d with
      nonceKit := fun t => (((own phs fun φ => φ.b = b ∧ t ∈ φ.ts).map (·.over B)).getD B).d.nonceKit t
      ex := fun m => (((own phs fun φ => φ.b = b ∧ phNo φ.I = m / 8192).map (·.over B)).getD B).d.ex m }
    lt := fun x => (((own phs fun φ => φ.b = b ∧ phNo φ.I = slice x).map (·.over B)).getD B).lt x }
noncomputable def comp (s : StL) (β : Nat → Base) : St2 :=
  ⟨s.kr, s.bats.mapIdx fun b B => lay s.phs b (glue B (β b)), s.phs.map LPh.hph, s.ret, s.msgs⟩

theorem hb_ext {B C : HBat} (f : B.f = C.f) (K : B.K = C.K) (H : B.H = C.H) (xk : B.xk = C.xk) (sh : B.d.sh = C.d.sh)
    (x : B.d.x = C.d.x) (dt : B.d.dt = C.d.dt) (att : ∀ t, B.d.nonceKit t = C.d.nonceKit t) (ex : ∀ m, B.d.ex m = C.d.ex m) (lt : ∀ y, B.lt y = C.lt y) : B = C := by
  obtain ⟨_, _, _, _, ⟨_, _, _, a, e⟩, l⟩ := B
  obtain ⟨_, _, _, _, ⟨_, _, _, a', e'⟩, l'⟩ := C
  obtain rfl : a = a' := funext att
  obtain rfl : e = e' := funext ex
  obtain rfl : l = l' := funext lt
  dsimp only at f K H xk sh x dt
  subst f K H xk sh x dt; rfl

def Apart (phs : List LPh) : Prop := ∀ (u v : Nat) φ ψ, phs[u]? = some φ → phs[v]? = some ψ → φ.b = ψ.b →
  (phNo φ.I = phNo ψ.I ∨ ∃ t ∈ φ.ts, t ∈ ψ.ts) → u = v
theorem Apart.eq {phs} (h : Apart phs) {φ ψ} (a : φ ∈ phs) (c : ψ ∈ phs) (e : φ.b = ψ.b)
    (x : phNo φ.I = phNo ψ.I ∨ ∃ t ∈ φ.ts, t ∈ ψ.ts) : φ = ψ := by
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 a
  obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 c
  have := h u v φ ψ hu hv e x
  subst this; rw [hu] at hv; exact Option.some.inj hv
theorem Apart.set {phs} (h : Apart phs) {u φ} (e : phs[u]? = some φ) (g) : Apart (phs.set u { φ with g := g }) := by
  have key : ∀ (v : Nat) ψ, (phs.set u { φ with g := g })[v]? = some ψ → ∃ χ, phs[v]? = some χ ∧ χ.b = ψ.b ∧ χ.I = ψ.I ∧ χ.ts = ψ.ts :=
    fun v ψ hv => by
      rw [List.getElem?_set] at hv
      split at hv
      · next c => subst c; split at hv
                  · cases hv; exact ⟨φ, e, rfl, rfl, rfl⟩
                  · cases hv
      · exact ⟨ψ, hv, rfl, rfl, rfl⟩
  intro v w a c hv hw hb hx
  obtain ⟨a', h1, h2, h3, h4⟩ := key v a hv
  obtain ⟨c', k1, k2, k3, k4⟩ := key w c hw
  exact h v w a' c' h1 k1 (by rw [h2, k2, hb]) (by rw [h3, k3, h4, k4]; exact hx)

theorem over_att {φ : LPh} {B C : HBat} {t} (h : t ∈ φ.ts) : (φ.over B).d.nonceKit t = (φ.over C).d.nonceKit t := by
  simp only [LPh.over, setKit, if_pos h]
theorem over_att' {φ : LPh} {B : HBat} {t} (h : t ∉ φ.ts) : (φ.over B).d.nonceKit t = B.d.nonceKit t := by simp only [LPh.over, setKit, if_neg h]
theorem over_ex (φ : LPh) {B C : HBat} {m} (e : B.d.ex m = C.d.ex m) : (φ.over B).d.ex m = (φ.over C).d.ex m := by
  simp only [LPh.over, e]
theorem over_lt (φ : LPh) {B C : HBat} {x} (e : B.lt x = C.lt x) : (φ.over B).lt x = (φ.over C).lt x := by
  simp only [LPh.over, e]
theorem lay_none {phs : List LPh} {b} (h : ∀ φ ∈ phs, φ.b ≠ b) (B : HBat) : lay phs b B = B :=
  hb_ext rfl rfl rfl rfl rfl rfl rfl
    (fun t => by simp only [lay]; rw [own_none fun φ m e => h φ m e.1]; rfl)
    (fun t => by simp only [lay]; rw [own_none fun φ m e => h φ m e.1]; rfl)
    (fun t => by simp only [lay]; rw [own_none fun φ m e => h φ m e.1]; rfl)
theorem lay_other (phs : List LPh) {b} {φ : LPh} (h : φ.b ≠ b) (B : HBat) : lay (phs ++ [φ]) b B = lay phs b B :=
  hb_ext rfl rfl rfl rfl rfl rfl rfl
    (fun t => by simp only [lay, own_snoc, h, false_and, if_false, Option.or_none])
    (fun t => by simp only [lay, own_snoc, h, false_and, if_false, Option.or_none])
    (fun t => by simp only [lay, own_snoc, h, false_and, if_false, Option.or_none])
theorem lay_psi {phs : List LPh} {φ : LPh} (hg : φ.g = none) (B : HBat) (x : Base)
    (hp : ∀ ψ ∈ phs, ψ.b = φ.b → phNo ψ.I ≠ phNo φ.I) (ht : ∀ t ∈ φ.ts, t < nKit B.K) :
    lay phs φ.b (glue B (mixP (phNo φ.I) φ.ts φ.ψ φ.er x)) = lay (phs ++ [φ]) φ.b (glue B x) := by
  refine hb_ext rfl rfl rfl rfl rfl rfl rfl (fun t => ?_) (fun m => ?_) (fun y => ?_)
  · simp only [lay, own_snoc]
    cases e : own phs fun ψ => ψ.b = φ.b ∧ t ∈ ψ.ts with
    | some ψ => exact over_att (own_some e).2.2
    | none =>
      by_cases c : t ∈ φ.ts
      · simp only [c, and_self, if_true, Option.none_or, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
          LPh.over, setKit, glue, mixP, ht t c]
      · simp only [c, and_false, if_false, Option.none_or, Option.map_none, Option.getD_none, glue, mixP]
  · simp only [lay, own_snoc]
    cases e : own phs fun ψ => ψ.b = φ.b ∧ phNo ψ.I = m / 8192 with
    | some ψ =>
      have := hp ψ (own_some e).1 (own_some e).2.1
      rw [(own_some e).2.2] at this
      exact over_ex ψ (by simp only [glue, mixP, this, false_and, if_false])
    | none =>
      by_cases c : phNo φ.I = m / 8192
      · simp only [c, and_self, if_true, Option.none_or, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
          LPh.over, glue, mixP, hg, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
      · simp only [c, and_false, if_false, Option.none_or, Option.map_none, Option.getD_none, glue, mixP, Ne.symm c, false_and]
  · simp only [lay, own_snoc]
    cases e : own phs fun ψ => ψ.b = φ.b ∧ phNo ψ.I = slice y with
    | some ψ => exact over_lt ψ rfl
    | none =>
      by_cases c : phNo φ.I = slice y
      · simp only [c, and_self, if_true, Option.none_or, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
          LPh.over, glue, mixP, hg]
      · simp only [c, and_false, if_false, Option.none_or, Option.map_none, Option.getD_none, glue, mixP]

theorem own_both {phs : List LPh} (h : Apart phs) {u φ} (e : phs[u]? = some φ) (g) {P : LPh → Prop}
    (p : P φ) (p' : P { φ with g := g }) (hP : ∀ ψ χ, P ψ → P χ → ψ.b = χ.b ∧ (phNo ψ.I = phNo χ.I ∨ ∃ t ∈ ψ.ts, t ∈ χ.ts)) :
    own phs P = some φ ∧ own (phs.set u { φ with g := g }) P = some { φ with g := g } := by
  have m := List.mem_of_getElem? e
  have m' : { φ with g := g } ∈ phs.set u { φ with g := g } :=
    List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1)
  exact ⟨own_one m p fun ψ a c => h.eq a m (hP _ _ c p).1 (hP _ _ c p).2,
    own_one m' p' fun ψ a c => (h.set e g).eq a m' (hP _ _ c p').1 (hP _ _ c p').2⟩
theorem lay_set_other {phs : List LPh} {u φ} (e : phs[u]? = some φ) (g) {b} (h : φ.b ≠ b) (B : HBat) :
    lay (phs.set u { φ with g := g }) b B = lay phs b B :=
  hb_ext rfl rfl rfl rfl rfl rfl rfl
    (fun t => by simp only [lay]; rw [own_set e (fun x => h x.1) fun x => h x.1])
    (fun t => by simp only [lay]; rw [own_set e (fun x => h x.1) fun x => h x.1])
    (fun t => by simp only [lay]; rw [own_set e (fun x => h x.1) fun x => h x.1])
theorem lay_chalIx {phs : List LPh} (h : Apart phs) {u φ} (e : phs[u]? = some φ) (hg : φ.g = none) (g al lt) (B : HBat) (x : Base) :
    lay phs φ.b (glue B (mixG (phNo φ.I) al lt x)) = lay (phs.set u { φ with g := some (g, al, lt) }) φ.b (glue B x) := by
  refine hb_ext rfl rfl rfl rfl rfl rfl rfl (fun t => ?_) (fun m => ?_) (fun y => ?_)
  · simp only [lay]
    by_cases c : t ∈ φ.ts
    · obtain ⟨a, a'⟩ := own_both h e (some (g, al, lt)) (P := fun ψ => ψ.b = φ.b ∧ t ∈ ψ.ts) ⟨rfl, c⟩ ⟨rfl, c⟩
        fun ψ χ p q => ⟨p.1.trans q.1.symm, .inr ⟨t, p.2, q.2⟩⟩
      rw [a, a']; rfl
    · rw [own_set e (fun x => c x.2) fun x => c x.2]
      cases own phs fun ψ => ψ.b = φ.b ∧ t ∈ ψ.ts <;> rfl
  · simp only [lay]
    by_cases c : phNo φ.I = m / 8192
    · obtain ⟨a, a'⟩ := own_both h e (some (g, al, lt)) (P := fun ψ => ψ.b = φ.b ∧ phNo ψ.I = m / 8192) ⟨rfl, c⟩ ⟨rfl, c⟩
        fun ψ χ p q => ⟨p.1.trans q.1.symm, .inl (p.2.trans q.2.symm)⟩
      rw [a, a']
      simp only [Option.map_some, Option.getD_some, LPh.over, glue, mixG, hg, c, if_true, true_and]
      by_cases c1 : m % 8192 < 10
      · simp only [c1, if_true]
      · by_cases c2 : m % 8192 < 7690
        · have c3 : 10 ≤ m % 8192 ∧ m % 8192 < 10 + 7680 := by omega
          simp only [c1, c2, c3, and_self, if_false, if_true]
        · have c3 : ¬ (10 ≤ m % 8192 ∧ m % 8192 < 10 + 7680) := by omega
          simp only [c1, if_neg c2, if_neg c3, if_false]
    · rw [own_set e (fun x => c x.2) fun x => c x.2]
      have q : (glue B (mixG (phNo φ.I) al lt x)).d.ex m = (glue B x).d.ex m := by
        simp only [glue, mixG, Ne.symm c, false_and, if_false]
      cases own phs fun ψ => ψ.b = φ.b ∧ phNo ψ.I = m / 8192 with
      | none => exact q
      | some ψ => exact over_ex ψ q
  · simp only [lay]
    by_cases c : phNo φ.I = slice y
    · obtain ⟨a, a'⟩ := own_both h e (some (g, al, lt)) (P := fun ψ => ψ.b = φ.b ∧ phNo ψ.I = slice y) ⟨rfl, c⟩ ⟨rfl, c⟩
        fun ψ χ p q => ⟨p.1.trans q.1.symm, .inl (p.2.trans q.2.symm)⟩
      rw [a, a']
      simp only [Option.map_some, Option.getD_some, LPh.over, glue, mixG, hg]
    · rw [own_set e (fun x => c x.2) fun x => c x.2]
      have q : (glue B (mixG (phNo φ.I) al lt x)).lt y = (glue B x).lt y := by
        simp only [glue, mixG]; exact if_neg fun z => c (Eq.symm z)
      cases own phs fun ψ => ψ.b = φ.b ∧ phNo ψ.I = slice y with
      | none => exact q
      | some ψ => exact over_lt ψ q

end E2E.PF2
