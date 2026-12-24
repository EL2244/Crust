import Model.AW.True
/-! The true shares stay at a corruption, and those of the party that is corrupted are visible. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local irreducible] unifT tab fakeB fakeK
variable {N : Nat} {E : Env} {k : FKey} {r : StS} {s : SL} {h : Hid}

/-- T holds the true shares; the table is untouched where no family stands yet. -/
structure Tru (s : SL) (h : Hid) (T : Bool × Nat → Id → Sec) (u0 u : Us N) : Prop where
  own : ∀ (m : Nat) F, s.shs[m]? = some F → F.m = m
  tru : ∀ x F, s.fam x = some F → ∀ j, (F.vis u x j).add ((s.hid h x).at (s.C F.m) j) = T x j
  new : ∀ x, s.fam x = none → rawAt u x = rawAt u0 x
theorem fam_corruption (own : ∀ (m : Nat) F, s.shs[m]? = some F → F.m = m) (m i x) : (s.corruption E m i).fam x = (s.fam x).map fun F =>
    if F.m = m then { F with a := fun j => (F.a j).add (drop (s.fake E x) (s.C m) i j) } else F := by
  obtain ⟨_ | _, b⟩ := x
  · simp only [SL.fam, SL.corruption, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
    cases e : s.shs[b]? with
    | none => rfl
    | some F => simp only [Option.map_some, Function.comp, own b F e]; split <;> simp_all
  · simp only [SL.fam, SL.corruption]
    cases s.bats[b]? <;> cases s.rd b <;> simp only [Option.bind_some, Option.bind_none, Option.map_some, Option.map_none]
    split
    · next c => rw [if_pos (show (famB _ _ _).m = m from c)]; rfl
    · next c => rw [if_neg (show ¬ (famB _ _ _).m = m from c)]
theorem hid_corruption (m i x) : (s.corruption E m i).hid h x = s.hid h x := by
  obtain ⟨_ | _, b⟩ := x
  · rfl
  · simp only [SL.hid, SL.corruption]
    cases h.2.2[b]? <;> cases s.rd b <;> simp only [Option.map_some, Option.map_none]
    split <;> rfl
theorem swap (a z d : Sec) : (a.add d).add z = (a.add z).add d :=
  sec_ext (fun n => by simp only [Sec.add]; grind) fun n => by simp only [Sec.add]; grind
theorem Tru.corruption {T u0} {u : Us N} (t : Tru s h T u0 u) (g : Fine N E k r s h) {m : Nat} {G : Fam} (hm : s.fam (false, m) = some G)
    (hl : (s.C m).length < G.f) (i : Id) : Tru (s.corruption E m i) h T u0 (shiftU (s.gap E h m) (s.since m) i u) := by
  refine ⟨fun b F e => ?_, fun x F' e j => ?_, fun x e => ?_⟩
  · have := fam_corruption (E := E) t.own m i (false, b)
    obtain ⟨F0, a, rfl⟩ := Option.map_eq_some_iff.1 (this.symm.trans e)
    split <;> exact t.own b F0 a
  · rw [fam_corruption t.own] at e
    obtain ⟨F, c, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨a1, a2, ⟨D, a3⟩, ⟨G', b1, b2, -⟩, a5⟩ := g.fam x F c
    rw [hid_corruption, ← t.tru x F c j]
    split
    · next q =>
      subst q
      obtain rfl : G = G' := Option.some.inj (hm.symm.trans b1)
      have y1 : s.gap E h F.m x = (s.hid h x).sub (s.fake E x) := if_pos (by simp [SL.on, c])
      have d : s.since F.m x ++ F.C0 = s.C F.m := by simp only [SL.since, c, Option.map_some, Option.getD_some, ← a3]; simp
      have v := vis_shift F u _ (s.since F.m) i x a1 a2 (by rw [d]; omega) (y1 ▸ a5) j
      rw [d, y1] at v
      rw [← rebase (F.vis u x j) _ (s.fake E x) _ i, ← v]
      simp only [Fam.vis, SL.corruption, E2E.upd, if_true, swap (F.a j) (zeroAt ..)]
    · next q =>
      simp only [Fam.vis, SL.corruption, E2E.upd, if_neg q, raw_zero u _ _ i x (show s.gap E h m x = .zero from if_neg (by simp [SL.on, c, q]))]
  · rw [fam_corruption t.own, Option.map_eq_none_iff] at e
    rw [raw_zero u _ _ i x (show s.gap E h m x = .zero from if_neg (by simp [SL.on, e])), t.new x e]
theorem Tru.shown {T u0} {u : Us N} (t : Tru s h T u0 u) {x F} (c : s.fam x = some F) {i : Id} (hi : i ∈ s.C F.m) : (s.show F.m i u).2 x = T x i := by
  rw [← t.tru x F c i]
  simp only [SL.show, SL.on, SL.vis, c, Option.map_some, Option.getD_some, decide_true, if_true]
  exact sec_ext (fun n => by simp only [Sec.add, Sec.at, ell_pt ptP hi]; grind) fun n => by simp only [Sec.add, Sec.at, ell_pt ptQ hi]; grind
/-- An entry is the visible form plus the value times l at the present set. -/
theorem entry (φ : Lin) (o : φ.Ok) (v kv a b : Sec) (C : List Id) (i : Id) :
    φ.ev E (v.add (a.at C i)) (kv.add (b.at C i)) = (φ.ev E v kv).plus (φ.ev E a b) C i := ev_lc E v a kv b _ _ φ o

end E2E.AW
