import Model.AW.Hit
import Model.PW.Base
import Model.PB.AlgKey
/-! Hits are rare. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2 PW PW.Al PW.Fm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab key10
set_option exponentiation.threshold 600
variable {N : Nat} (s : SE)

def bumpAt (b : Nat) (a : Aim) (d : List FP) (lt : Lt N) : Lt N := fun x => if x.val = b then bump a.l (a.g d) (lt x) else lt x
theorem lt_at {b : Nat} (hb : b < N) (a d) (lt : Lt N) (c : Nat) :
    ltAt (bumpAt b a d lt) c = if c = b then bump a.l (a.g d) (ltAt lt c) else ltAt lt c := by
  unfold ltAt ofFin bumpAt; split
  · rfl
  · rw [if_neg (by omega)]
theorem pres_bump (b a d) : Pres (unifT (Lt N)) (bumpAt b a d) := fun G => PF.unifT_inj _ (fun x y e => funext fun c => by
  have := congrFun e c
  unfold bumpAt at this; split at this
  · exact funext fun z => by have := congrFun this z; unfold bump at this; grind
  · exact this) G
/-- All that eta may have revealed is the same on both tables. -/
def Same (t t' : Lt N) : Prop := ∀ b r, s.rd b = some r → (∀ c ∈ s.C r.m, slice c (ltAt t' b) = slice c (ltAt t b)) ∧
  ∀ I y, look s.dat (b, I) = some y → ∀ i ∈ r.B.H,
    (∀ j, j < 3 → partAt (r.V.partySlot r.B i) (s.prv t' b i) (phNo I) j (y.x j i) = partAt (r.V.partySlot r.B i) (s.prv t b i) (phNo I) j (y.x j i)) ∧
    (∀ u, u < 8 → y.Open u → s.key t' (b, I, i, u) = s.key t (b, I, i, u)) ∧
    ∀ j, j < 3 → ∀ k ∈ (r.V.partySlot r.B i).peers, ∀ z : List FP, k ∈ s.C r.m ∨ sOf y.js j / 3 ≠ j ∨ z.headD 0 = y.x j k →
      (TermOk (s.prv t' b i) (phNo I) j k z ↔ TermOk (s.prv t b i) (phNo I) j k z)
/-- What funL grants. -/
structure Good (N : Nat) (s : SE) : Prop where
  rd : ∀ b r, s.rd b = some r → b < N ∧ r.V.Ok r.B ∧ r.B.H.Nodup ∧ 1 ≤ r.B.f ∧ r.V.C ⊆ s.C r.m ∧ (s.C r.m).length ≤ r.B.f
  dat : ∀ b r I y, s.rd b = some r → look s.dat (b, I) = some y → phNo I < 24 ∧ (∀ I' y', look s.dat (b, I') = some y' → phNo I' = phNo I → I' = I) ∧
    ∀ j, j < 3 → sOf y.js j / 3 = j → Fit ptP r.B.f r.B.H (y.x j) (cOf (sOf y.js j))
structure At (a : Aim) (b : Nat) (r : Bat) (I : List Nat) (y : Data) : Prop where
  rd : s.rd b = some r
  dat : look s.dat (b, I) = some y
  ok : a.Ok r.B r.V
  c : a.C = s.C r.m ∧ a.l ∉ a.C ∧ a.k0 ∉ a.C ∧ a.p = phNo I
  j : sOf y.js a.j / 3 = a.j ∧ (∀ k ∈ r.B.H, y.x a.j k = a.X (ptP k)) ∧ a.X 0 = cOf (sOf y.js a.j)
variable {s}
theorem spare {W C : List Id} (hW : W.Nodup) (h : C.length < W.length) : ∃ k ∈ W, k ∉ C := Classical.byContradiction fun z =>
  Nat.not_le.2 h (hW.length_le_of_subset fun k m => Classical.byContradiction fun c => z ⟨k, m, c⟩)
theorem aim_of (g : Good N s) {b r I y} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y) {l : Id} (hl : l ∈ r.B.H ∧ l ∉ s.C r.m) {j : Nat}
    (hj : j < 3) (ho : sOf y.js j / 3 = j) : ∃ a, At s a b r I y ∧ a.l = l ∧ a.j = j := by
  obtain ⟨-, v, n, f1, c1, c2⟩ := g.rd b r h1
  obtain ⟨X, x1, x2, x3⟩ := (g.dat b r I y h1 h2).2.2 j hj ho
  obtain ⟨k, k1, k2⟩ := spare (C := l :: s.C r.m) v.sets.1 (by have := v.sets.2.2.2.1; simp only [List.length_cons]; omega)
  have k3 : k ∉ s.C r.m := fun z => k2 (List.mem_cons_of_mem _ z)
  exact ⟨⟨l, k, phNo I, j, X, s.C r.m⟩, ⟨h1, h2, ⟨v, ⟨n, hl.1, by rw [v.sets.2.2.2.2.2]; exact List.mem_filter.2 ⟨k1, decide_eq_true fun z => k3 (c1 z)⟩,
    fun z : k = l => k2 (z ▸ List.mem_cons_self)⟩, c1, c2, x1⟩, ⟨rfl, hl.2, k3, rfl⟩, ho, x2, x3⟩, rfl, rfl⟩
theorem moved0 (o p j c d) : moved (keyO o p j c) d 0 = keyO o p j c := by
  unfold moved keyO; exact tabE fun e he => by rw [getT _ _ _ he]; grind
theorem pos_lt (u : Nat) (h : u < 8) : pos u < 3 := by unfold pos; split <;> omega
theorem cOf0 {x : Nat} (h : x % 3 = 0) : cOf x = 0 := if_pos h
section
variable (g : Good N s) {a b r I y} (h : At s a b r I y) (d : List FP) (t : Lt N)
include g h
theorem prv_at (c i) : s.prv (bumpAt b a d t) c i = if c = b then prv r.V r.B.H (bump a.l (a.g d) (ltAt t b)) i else s.prv t c i := by
  unfold SE.prv; rw [lt_at (g.rd b r h.rd).1]; split
  · next e => rw [e, h.rd]; rfl
  · rfl
/-- The keys of tested phases. -/
theorem key_at {c I' y'} (e : look s.dat (c, I') = some y') (i : Id) {u : Nat} (hu : u < 8) : s.key (bumpAt b a d t) (c, I', i, u) =
    moved (s.key t (c, I', i, u)) d (if c = b ∧ I' = I ∧ i = a.l ∧ a.j ≤ pos u then (if pos u = a.j then PW.sgn u else 0) - cOf (sOf y.js a.j) else 0) := by
  unfold SE.key; rw [prv_at g h]; dsimp only; split
  · next q =>
    subst q
    have p := g.dat c r I' y' h.rd e
    rw [key_bump h.ok d _ i p.1 (pos_lt u hu), h.j.2.2, SE.prv, h.rd, h.c.2.2.2]
    exact congrArg _ (ite_congr (propext ⟨fun z => ⟨rfl, (g.dat c r I y h.rd h.dat).2.1 I' y' e z.2.1, z.1, z.2.2⟩,
      fun z => ⟨z.2.2.1, z.2.1 ▸ rfl, z.2.2.2⟩⟩) (fun _ => rfl) fun _ => rfl)
  · next q => rw [if_neg fun z => q z.1, moved0]
theorem ar_t (u v w x X h : FP) : (u + w * h) * x + (v + - (X * w * h)) = u * x + v + w * (x - X) * h := by grind
theorem term_at {i k : Id} (hk : k ∈ (r.V.partySlot r.B i).peers) {p j : Nat} (hp : p < 24) (hj : j < 3) (z : List FP) :
    TermOk (s.prv (bumpAt b a d t) b i) p j k z ↔ z.tail = tab 10 fun e => ownAt (s.prv t b i) p k (20 * j + e) * z.headD 0 +
      ownAt (s.prv t b i) p k (20 * j + 10 + e) + ell ptP a.C (ptP k) * (z.headD 0 - a.X (ptP k)) * a.w d i p j e := by
  have hc : k ∉ r.B.H → k ∈ a.C := fun c => h.ok.c.1 (Classical.byContradiction fun q => c (by
    rw [h.ok.v.sets.2.2.2.2.2]; exact List.mem_filter.2 ⟨(List.mem_filter.1 hk).1, decide_eq_true q⟩))
  unfold TermOk
  rw [prv_at g h, if_pos rfl, SE.prv, h.rd, tabE fun e he => by
    rw [own_bump _ _ a d i hp (by omega) (peer_of h.ok.v hk) hc, own_bump _ _ a d i hp (by omega) (peer_of h.ok.v hk) hc,
      (by_at a d i p _ he).1, (by_at a d i p _ he).2, ar_t g h]]
  rfl
theorem same_at : Same s t (bumpAt b a d t) := fun c r' e => by
  by_cases q : c = b
  · subst q
    obtain rfl : r = r' := Option.some.inj (h.rd.symm.trans e)
    refine ⟨fun z hz => ?_, fun I' y' e' i hi => ⟨fun j hj => ?_, fun u hu o => ?_, fun j hj k hk z o => ?_⟩⟩
    · rw [lt_at (g.rd c r e).1, if_pos rfl]
      exact slice_bump (fun w : z = a.l => h.c.2.1 (by rw [h.c.1, ← w]; exact hz)) (g_old a d (h.c.1 ▸ hz) h.c.2.2.1) _
    · rw [prv_at g h, if_pos rfl, SE.prv, e]
      refine part_bump h.ok d _ hi (g.dat c r I' y' e e').1 hj _ fun w1 w2 => ?_
      obtain rfl := (g.dat c r I y e h.dat).2.1 I' y' e' (w1.trans h.c.2.2.2)
      obtain rfl : y = y' := Option.some.inj (h.dat.symm.trans e')
      exact w2 ▸ h.j.2.1 i hi
    · rw [key_at g h d t e' i hu]; split
      · next w =>
        obtain ⟨-, rfl, -, w⟩ := w
        obtain rfl : y = y' := Option.some.inj (h.dat.symm.trans e')
        have z : (if pos u = a.j then PW.sgn u else 0) - cOf (sOf y.js a.j) = 0 := by
          by_cases v : a.j = sOf y.js (pos u) / 3
          · rw [v, (s_one y.js (pos u)).2]; exact o
          · rw [if_neg fun x => v (by rw [x]; exact h.j.1.symm), cOf0 (s_two y.js w v h.j.1)]; grind
        rw [z]; exact moved0 ..
      · exact moved0 ..
    · rw [term_at g h d t hk (g.dat c r I' y' e e').1 hj]
      unfold TermOk
      rw [tabE fun n hn => ?_]
      have : ell ptP a.C (ptP k) = 0 ∨ z.headD 0 = a.X (ptP k) ∨ a.w d i (phNo I') j n = 0 := by
        by_cases m : k ∈ a.C
        · exact .inl (ell_pt ptP m)
        by_cases w : i = a.l ∧ phNo I' = a.p ∧ j = a.j
        · obtain rfl := (g.dat c r I y e h.dat).2.1 I' y' e' (w.2.1.trans h.c.2.2.2)
          obtain rfl : y = y' := Option.some.inj (h.dat.symm.trans e')
          rw [w.2.2] at o
          refine .inr (.inl (((o.resolve_left (h.c.1 ▸ m)).resolve_left fun x => x h.j.1).trans (h.j.2.1 k ?_)))
          rw [h.ok.v.sets.2.2.2.2.2]; exact List.mem_filter.2 ⟨(List.mem_filter.1 hk).1, decide_eq_true fun x => m (h.ok.c.1 x)⟩
        · exact .inr (.inr (if_neg w))
      grind
  · simp only [SE.key, prv_at g h, lt_at (g.rd b r h.rd).1, if_neg q, implies_true, and_self]
end
/-- An event that at most one d of a target makes true. -/
theorem rare_at (g : Good N s) {a b r I y} (h : At s a b r I y) {L : List (Lt N → Ob2)} (hL : ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t)
    (q : Lt N → Prop) [DecidablePred q] (hq : ∀ t d d', d.length = 10 → d'.length = 10 → q (bumpAt b a d t) → q (bumpAt b a d' t) → d = d') :
    Rare (unifT (Lt N)) L (fun t => decide (q t)) (1 / 2 ^ 339) :=
  Rare.orbit _ key10 key10_mass (bumpAt b a) (fun d => ⟨pres_bump b a d, fun o ho t => hL o ho _ _ (same_at g h d t)⟩) fun t =>
    Rat.le_trans (key10_once (fun d => q (bumpAt b a d t)) (hq t)) num2
/-- **A closed key of a party that is not corrupted meets a given string of bytes, or one that its shift leaves alone, with chance 2^-339.** -/
theorem rare_key (g : Good N s) {b r I y l u} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y) (hl : l ∈ r.B.H ∧ l ∉ s.C r.m) (hu : u < 8)
    (c : ¬ y.Open u) {L : List (Lt N → Ob2)} (hL : ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t) (q : Lt N → Prop) [DecidablePred q] (x : Lt N → Bytes)
    (hq : ∀ t, q t → six (s.key t (b, I, l, u)) = x t) (hx : ∀ a, At s a b r I y → a.l = l → ∀ d t, x (bumpAt b a d t) = x t) :
    Rare (unifT (Lt N)) L (fun t => decide (q t)) (1 / 2 ^ 339) := by
  have o := s_one y.js (pos u)
  obtain ⟨a, h, e1, e2⟩ := aim_of g h1 h2 hl (j := sOf y.js (pos u) / 3) (by have := pos_lt u hu; omega) (by rw [o.2])
  refine rare_at g h hL q fun t d d' l1 l2 q1 q2 => moved_six (x := s.key t (b, I, l, u)) (c := cf (sOf y.js (pos u)) u) l1 l2 ?_
  have k := fun d => key_at g h d t h2 l hu
  simp only [true_and, if_pos (show l = a.l ∧ a.j ≤ pos u from ⟨e1.symm, e2 ▸ o.1⟩)] at k
  rw [e2, o.2] at k
  rw [if_neg (show ¬ cf _ u = 0 from c)]; unfold cf
  rw [← k, ← k, hq _ q1, hq _ q2, hx a h e1, hx a h e1]
theorem rare_hit (g : Good N s) {b r I y l u} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y) (hl : l ∈ r.B.H ∧ l ∉ s.C r.m) (hu : u < 8)
    (c : ¬ y.Open u) {L : List (Lt N → Ob2)} (hL : ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t) (x : Bytes) :
    Rare (unifT (Lt N)) L (fun t => decide (Hit s t x (b, I, l, u))) (1 / 2 ^ 339) :=
  rare_key g h1 h2 hl hu c hL _ (fun _ => x.tail.dropLast) (fun _ q => (use_core hu q).2.symm) fun _ _ _ _ _ => rfl
theorem rare_meet (g : Good N s) {b r I y l u} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y) (hl : l ∈ r.B.H ∧ l ∉ s.C r.m) (hu : u < 8)
    (c : ¬ y.Open u) {L : List (Lt N → Ob2)} (hL : ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t) {b' I' y' l'} (h3 : look s.dat (b', I') = some y')
    (ne : (b', I', l') ≠ (b, I, l)) : Rare (unifT (Lt N)) L (fun t => decide (s.key t (b', I', l', u) = s.key t (b, I, l, u))) (1 / 2 ^ 339) :=
  rare_key g h1 h2 hl hu c hL (fun t => s.key t (b', I', l', u) = s.key t (b, I, l, u)) (fun t => six (s.key t (b', I', l', u))) (fun _ q => congrArg six q.symm) fun a h e d t => congrArg six (by
    rw [key_at g h d t h3 l' hu, if_neg fun z => ne (by rw [z.1, z.2.1, z.2.2.1, e])]; exact moved0 ..)
/-- A term on a false share of a peer that is not corrupted. -/
theorem rare_chk (g : Good N s) {b r I y l j k} (h1 : s.rd b = some r) (h2 : look s.dat (b, I) = some y) (hl : l ∈ r.B.H ∧ l ∉ s.C r.m) (hj : j < 3)
    (hk : k ∈ (r.V.partySlot r.B l).peers) (lt : ∀ c ∈ s.C r.m, c.val < 128) {z : List FP} (o : k ∉ s.C r.m ∧ sOf y.js j / 3 = j ∧ z.headD 0 ≠ y.x j k)
    {L : List (Lt N → Ob2)} (hL : ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t) :
    Rare (unifT (Lt N)) L (fun t => decide (TermOk (s.prv t b l) (phNo I) j k z)) (1 / 2 ^ 339) := by
  obtain ⟨a, h, e1, e2⟩ := aim_of g h1 h2 hl hj o.2.1
  have p := (g.dat b r I y h1 h2).1
  refine rare_at g h hL _ fun t d d' l1 l2 q1 q2 => List.ext_getElem (l1.trans l2.symm) fun e m1 m2 => ?_
  have n1 : ell ptP a.C (ptP k) ≠ 0 := PB.Alg.ell_half (by decide) _ k fun c hc =>
    ⟨fun w => o.1 (by rw [← h.c.1, ← w]; exact hc), iff_of_true (lt c (h.c.1 ▸ hc)) (peer_of h.ok.v hk).1⟩
  have n2 : z.headD 0 ≠ a.X (ptP k) := fun w => o.2.2 (w.trans (e2 ▸ (h.j.2.1 k (by
    rw [h.ok.v.sets.2.2.2.2.2]
    exact List.mem_filter.2 ⟨(List.mem_filter.1 hk).1, decide_eq_true fun x => o.1 (h.c.1 ▸ h.ok.c.1 x)⟩)).symm))
  have w := congrArg (·.getD e 0) (((term_at g h d t hk p hj z).1 q1).symm.trans ((term_at g h d' t hk p hj z).1 q2))
  simp only [getT _ _ _ (l1 ▸ m1), Aim.w, if_pos (show l = a.l ∧ phNo I = a.p ∧ j = a.j from ⟨e1.symm, h.c.2.2.2.symm, e2.symm⟩)] at w
  rw [List.getD_eq_getElem?_getD (l := d), List.getD_eq_getElem?_getD (l := d'), List.getElem?_eq_getElem m1, List.getElem?_eq_getElem m2] at w
  exact cancel_c (c := ell ptP a.C (ptP k) * (z.headD 0 - a.X (ptP k))) (by grind) w

end E2E.AW
