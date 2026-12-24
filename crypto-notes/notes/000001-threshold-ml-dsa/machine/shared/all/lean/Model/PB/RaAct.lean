import Model.PB.RaAlg
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def bOf (k : FKey) (g : G2) (n : Nat) : Sec := if n ∈ g.s.lin then g.hid k n else .zero
noncomputable def lOf (g : G2) (R : Par) (n : Nat) : Option (Ix → FP) :=
  if n ∈ g.s.lin ∧ R.kind = .batch then some (g.lt n) else none
structure LinkS (k : FKey) (Jp Pp : Nat → Id → Prop) (s : SSt) (g : G2) : Prop where
  nk : s.nk = g.s.nk
  kinds : s.v.kinds = g.s.v.kinds
  len : s.runs.length = g.s.runs.length
  run : ∀ (n : Nat) R ω t fx, s.runs[n]? = some (R, ω, t, fx) → ∃ t' fx', g.s.runs[n]? = some (R, ω, t', fx') ∧
    strip t = strip t' ∧ (∀ i J, t.join i = some J → J.key = s.v.key n i) ∧ FixBy (bOf k g n) (lOf g R n) fx fx' ∧
    (∀ i, s.v.key n i = if n ∈ g.s.lin ∧ Jp n i then (g.s.v.key n i).plus (hk k).vec R.cOld i else g.s.v.key n i) ∧
    ∀ i, s.v.out n i = if Pp n i then ((g.s.v.out n i).add ((bOf k g n).at R.cStore i)).add (dOf R ω t (lOf g R n) i)
      else g.s.v.out n i
  rest : ∀ n, s.runs.length ≤ n → s.v.key n = g.s.v.key n ∧ s.v.out n = g.s.v.out n
  disk : ∀ p, s.v.disk p = g.disk k p
theorem LinkS.congr {k : FKey} {Jp Pp Jp' Pp' : Nat → Id → Prop} {s g} (L : LinkS k Jp Pp s g)
    (hJ : ∀ n i, Jp' n i ↔ Jp n i) (hP : ∀ n i, Pp' n i ↔ Pp n i) : LinkS k Jp' Pp' s g := by
  rw [show Jp' = Jp from funext fun n => funext fun i => propext (hJ n i),
    show Pp' = Pp from funext fun n => funext fun i => propext (hP n i)]; exact L

theorem add_zero' (a : Sec) : a.add .zero = a :=
  Sec.ext' (fun n => by simp only [Sec.add, Sec.zero]; grind) fun n => by simp only [Sec.add, Sec.zero]; grind
theorem add_at_zero (a : Sec) (C i) : a.add (Sec.zero.at C i) = a :=
  Sec.ext' (fun n => by simp only [Sec.add, Sec.zero, Sec.at]; grind) fun n => by simp only [Sec.add, Sec.zero, Sec.at]; grind

noncomputable def hidOf (k : FKey) (g : G2) (R : Par) (fx : Option Fix) (n : Nat) : Sec :=
  match R.kind, fx with
  | .keygen, _ => hidK k g.w
  | .batch, some x => hidB k R.f R.K (liveOf R x.cs) R.inX (g.xk n) (g.d n)
  | .batch, none => .zero
  | .reshare, _ => hk k
theorem hid_eq {k : FKey} {g : G2} {n : Nat} {R ω t fx} (h : g.s.runs[n]? = some (R, ω, t, fx)) :
    g.hid k n = hidOf k g R fx n := by unfold G2.hid; rw [h]; rfl
def passA : VA → Prop | .out o => isPass o = true | _ => False
theorem keep_fields (s : SSt) (n i R ω y) : (keep s n i R ω y).2.runs = s.runs.set n (R, ω, y.2) ∧
    (keep s n i R ω y).2.nk = s.nk ∧ (keep s n i R ω y).2.lin = s.lin ∧ (keep s n i R ω y).2.disks = s.disks ∧
    (keep s n i R ω y).2.own = s.own ∧ (keep s n i R ω y).2.v.kinds = s.v.kinds ∧ (keep s n i R ω y).2.v.key = s.v.key ∧
    (keep s n i R ω y).2.v.disk = s.v.disk ∧ (passA (keep s n i R ω y).1 ↔ isPass y.1 = true) := by
  unfold keep; cases y.1 <;> simp [passA, isPass]
abbrev kept (g : G2) (n : Nat) (i : Id) (R : Par) (ω : Om) (y : RunOut × RunSt × Option Fix) : G2 := { g with s := (keep g.s n i R ω y).2 }
theorem bOf_ne (k : FKey) (g : G2) {n m : Nat} (h : m ≠ n) (i R ω y) : bOf k (kept g n i R ω y) m = bOf k g m := by
  obtain ⟨a, _, b, _⟩ := keep_fields g.s n i R ω y
  unfold bOf G2.hid
  simp only [a, b, List.getElem?_set_ne (Ne.symm h)]
theorem bOf_self (k : FKey) (g : G2) {n : Nat} (h : n < g.s.runs.length) (i R ω y) :
    bOf k (kept g n i R ω y) n = if n ∈ g.s.lin then hidOf k g R y.2.2 n else .zero := by
  obtain ⟨a, _, b, _⟩ := keep_fields g.s n i R ω y
  unfold bOf
  rw [hid_eq (R := R) (ω := ω) (t := y.2.1) (fx := y.2.2) (by simp only [a, List.getElem?_set_self h])]
  simp only [b]; rfl

theorem lOf_kept (g : G2) (n i R ω y R' m) : lOf (kept g n i R ω y) R' m = lOf g R' m := by
  obtain ⟨_, _, b, _⟩ := keep_fields g.s n i R ω y
  unfold lOf; simp only [b]
theorem keep_link {k : FKey} {Jp Pp : Nat → Id → Prop} {s s0 : SSt} {g g0 : G2} (L : LinkS k Jp Pp s g) {n : Nat} {R ω t fx}
    (hr : s.runs[n]? = some (R, ω, t, fx)) (hs : s0.v = s.v ∧ s0.runs = s.runs)
    (hg : g0.s.v = g.s.v ∧ g0.s.runs = g.s.runs ∧ g0.s.disks = g.s.disks ∧ g0.s.own = g.s.own) (hn : s0.nk = g0.s.nk)
    {i : Id} {y y' : RunOut × RunSt × Option Fix} {b : Sec} {l : Option (Ix → FP)}
    (h1 : OutRel b R.cStore i (dOf R ω y.2.1 l i) y.1 y'.1) (h2 : strip y.2.1 = strip y'.2.1)
    (h3 : ∀ i J, y.2.1.join i = some J → J.key = s.v.key n i) (h4 : FixBy b l y.2.2 y'.2.2)
    (hb : (if n ∈ g0.s.lin then hidOf k g0 R y'.2.2 n else .zero) = b) (hl : lOf g0 R n = l)
    (ho : ∀ m, m ≠ n → bOf k g0 m = bOf k g m ∧ (m ∈ g0.s.lin ↔ m ∈ g.s.lin) ∧ (m ∈ g.s.lin → g0.lt m = g.lt m))
    (hj : ∀ i, (n ∈ g0.s.lin ∧ Jp n i) ↔ (n ∈ g.s.lin ∧ Jp n i)) 
    (hp : ∀ i, Pp n i → b = bOf k g n ∧ dOf R ω y.2.1 l i = dOf R ω t (lOf g R n) i) :
    (keep s0 n i R ω y).1 = (keep g0.s n i R ω y').1 ∧ (passA (keep g0.s n i R ω y').1 ↔ isPass y'.1 = true) ∧
    LinkS k Jp (fun m i' => Pp m i' ∨ (m = n ∧ i' = i ∧ passA (keep g0.s n i R ω y').1)) (keep s0 n i R ω y).2
      (kept g0 n i R ω y') := by
  obtain ⟨a1, a2, _, _, _, a6, a7, a8, _⟩ := keep_fields s0 n i R ω y
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := keep_fields g0.s n i R ω y'
  have lt : n < s.runs.length := (List.getElem?_eq_some_iff.1 hr).1
  have lt' : n < g0.s.runs.length := by rw [hg.2.1, ← L.len]; exact lt
  have hb' : bOf k (kept g0 n i R ω y') n = b := (bOf_self k g0 lt' i R ω y').trans hb
  have hl' : lOf (kept g0 n i R ω y') R n = l := (lOf_kept g0 n i R ω y' R n).trans hl
  obtain ⟨t', fx', _, _, _, _, k5, k6⟩ := L.run n R ω t fx hr
  have out : (keep s0 n i R ω y).1 = (keep g0.s n i R ω y').1 ∧
      (∀ m, m ≠ n → (keep s0 n i R ω y).2.v.out m = s.v.out m ∧ (keep g0.s n i R ω y').2.v.out m = g.s.v.out m) ∧
      ∀ i', (keep s0 n i R ω y).2.v.out n i' = if Pp n i' ∨ (n = n ∧ i' = i ∧ isPass y'.1 = true) then
        (((keep g0.s n i R ω y').2.v.out n i').add (b.at R.cStore i')).add (dOf R ω y.2.1 l i') else (keep g0.s n i R ω y').2.v.out n i' := by
    obtain ⟨o, u⟩ := y; obtain ⟨o', u'⟩ := y'
    have old : ∀ i', s.v.out n i' = if Pp n i' then ((g.s.v.out n i').add (b.at R.cStore i')).add (dOf R ω u.1 l i')
        else g.s.v.out n i' := fun i' => by
      rw [k6 i']; split
      · rename_i c; rw [← (hp i' c).1, ← (hp i' c).2]
      · rfl
    cases o with
    | pass o cs f =>
      cases o' with
      | pass o' cs' f' =>
        dsimp only at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        refine ⟨rfl, fun m hm => ?_, fun i' => ?_⟩
        · simp only [keep, upd2, upd, hm, if_false, hs.1, hg.1, and_self]
        · simp only [keep, upd2, upd, if_true, isPass, and_true, true_and, hs.1, hg.1]
          by_cases c : i' = i
          · simp only [c, if_true, or_true]
          · simp only [c, if_false, or_false]; exact old i'
      | _ => exact h1.elim
    | _ =>
      cases h1
      exact ⟨rfl, fun m _ => by simp only [keep, hs.1, hg.1, and_self],
        fun i' => by simpa only [keep, hs.1, hg.1, isPass, Bool.false_eq_true, and_false, or_false] using old i'⟩
  refine ⟨out.1, c9, by rw [a2, c2, hn], by rw [a6, c6, hs.1, hg.1, L.kinds], ?_, fun m R' ω' u fy hm => ?_, fun m hm => ?_,
    fun p => ?_⟩
  · rw [a1, c1, List.length_set, List.length_set, hs.2, hg.2.1, L.len]
  · rw [a1, hs.2] at hm
    by_cases e : m = n
    · subst e
      rw [List.getElem?_set_self lt] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, hm⟩ := hm
      obtain rfl : u = y.2.1 := by rw [hm]
      obtain rfl : fy = y.2.2 := by rw [hm]
      refine ⟨y'.2.1, y'.2.2, by rw [c1, List.getElem?_set_self lt'], h2, by rw [a7, hs.1]; exact h3, by rw [hb', hl']; exact h4, fun i' => ?_,
        fun i' => ?_⟩
      · rw [a7, c7, c3, hs.1, hg.1, k5 i']; simp only [hj i']
      · rw [hb', hl', out.2.2 i']; simp only [c9]
    · rw [List.getElem?_set_ne (Ne.symm e)] at hm
      obtain ⟨u', fy', l1, l2, l3, l4, l5, l6⟩ := L.run m R' ω' u fy hm
      have be : bOf k (kept g0 n i R ω y') m = bOf k g m := (bOf_ne k g0 e i R ω y').trans (ho m e).1
      have le : lOf (kept g0 n i R ω y') R' m = lOf g R' m := by
        rw [lOf_kept]; unfold lOf; simp only [(ho m e).2.1]
        split
        · rename_i c; rw [(ho m e).2.2 c.1]
        · rfl
      refine ⟨u', fy', by rw [c1, List.getElem?_set_ne (Ne.symm e), hg.2.1, l1], l2, by rw [a7, hs.1]; exact l3, by rw [be, le]; exact l4,
        fun i' => ?_, fun i' => ?_⟩
      · rw [a7, c7, c3, hs.1, hg.1, l5 i']; simp only [(ho m e).2.1]
      · rw [be, le, (out.2.1 m e).1, (out.2.1 m e).2, l6 i']; simp only [e, false_and, or_false]
  · rw [a1, List.length_set, hs.2] at hm
    have e : m ≠ n := by omega
    rw [a7, c7, hs.1, hg.1, (out.2.1 m e).1, (out.2.1 m e).2]; exact L.rest m hm
  · rw [a8, hs.1, L.disk p]; unfold G2.disk; simp only [c4, c5, c8, hg.1, hg.2.2.1, hg.2.2.2]

end E2E.PB.Ra
