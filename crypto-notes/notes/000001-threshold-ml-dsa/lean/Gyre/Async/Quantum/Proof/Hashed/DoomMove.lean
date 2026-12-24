import Gyre.Async.Quantum.Proof.Hashed.DoomTree
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Luck.Deal Classical
open Gyre.Async.Base.Luck (claims colsOn)
open Gyre.Async.Dealing (members_bounds)
section General
variable {K F A P : Type} [CommRing K] [Field F] [Fintype F] [DecidableEq F] [CommRing A] [Algebra K A] [Algebra F A]
  [DecidableEq A] [DecidableEq P] {c : Ctx K A P} {s : Sid P A} {i : ℕ} {H H' : Header P A}
theorem boundPt_root {l} (h1 : H'.prev = H.prev) (h2 : H'.N = H.N) (h3 : rootOf H' l = rootOf H l) :
    c.boundPt s i H' l = c.boundPt s i H l := by
  funext v
  simp only [boundPt, boundKey, headLeaves, ptFrom, itemFrom, Header.b, h1, h2, h3]
theorem family_root {S y} (h1 : H'.prev = H.prev) (h2 : H'.N = H.N) (h3 : ∀ l ∈ S, rootOf H' l = rootOf H l) :
    family c s i H' S y = family c s i H S y :=
  funext fun v => congrFun (interp_congr c.I fun l hl => congrFun (boundPt_root h1 h2 (h3 l hl)) v) y
variable {cl : Whole.DealClaims K A P} {m : ℕ} {S : List ℕ}
theorem freed_root (h1 : H'.prev = H.prev) (h2 : H'.N = H.N) (h3 : ∀ l ∈ S, rootOf H' l = rootOf H l)
    (θ : Fin m → F) : (FreedZero c cl (zeroOf s i H') θ S ↔ FreedZero c cl (zeroOf s i H) θ S) ∧
    (∀ v k r z, FreedRound c cl (zeroOf s i H') θ v k r z S ↔ FreedRound c cl (zeroOf s i H) θ v k r z S) ∧
    ∀ v r z, FreedEnd c cl (zeroOf s i H') θ v r z S ↔ FreedEnd c cl (zeroOf s i H) θ v r z S := by
  have e0 : Deal.atZero c (zeroOf s i H') S = Deal.atZero c (zeroOf s i H) S :=
    family_root (H' := (zeroOf s i H').hdr [] []) (H := (zeroOf s i H).hdr [] []) h1 h2 h3
  have ec : claimsOf cl (zeroOf s i H') = claimsOf cl (zeroOf s i H) := congrArg (cl s i) h1
  have ep : (zeroOf s i H').prev = (zeroOf s i H).prev := h1
  have es : (zeroOf s i H').s = (zeroOf s i H).s := rfl
  have ei : (zeroOf s i H').i = (zeroOf s i H).i := rfl
  have sh v : shownAt c (zeroOf s i H') S v = shownAt c (zeroOf s i H) S v := funext fun j => by rw [shownAt, shownAt, e0]
  simp only [FreedZero, FreedRound, FreedEnd, dealS, trueS, MeetsAt, sh, e0, ec, ep, es, ei, implies_true, and_self]
theorem freed_position (h1 : H'.prev = H.prev) (h2 : H'.N = H.N) (h3 : ∀ l ∈ S, rootOf H' l = rootOf H l) {x : ℕ}
    (h4 : (rootOf H' x)[s.m]? = (rootOf H x)[s.m]?) (W) :
    (∀ y, leafAt s H' x y = leafAt s H x y → FreedLeaf c s i H W S x y → FreedLeaf c s i H' W S x y) ∧
    ∀ ψ, c.totalAt s i H' x = c.totalAt s i H x → FreedTotal c s i H W ψ S x → FreedTotal c s i H' W ψ S x := by
  have e : trueItem c s i H' S x = trueItem c s i H S x := funext fun v => by
    simp only [trueItem, family_root h1 h2 h3, hashedKey, h4, Header.b, h1]
  simp only [FreedLeaf, FreedTotal, e, h1]
  exact ⟨fun y k => k ▸ id, fun ψ k => k ▸ id⟩
end General

variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {D D' : Db L} {B : Base L} {s : Sd L} {i : ℕ} {x : In (V L)} {a : V L}
theorem rootOf_O (Hd : Header ℕ (V L)) (l : ℕ) : rootOf ((B.O D).hd Hd) l =
    (openRoot D (rootOf Hd l)).map (mover B.E.p B.τ B.c).leaf := by
  simp only [rootOf, Opn.hd, Base.O, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Hd.roots[l - 1]? <;> rfl
theorem freed_tab {es n h h' t} (h1 : h'.prev = h.prev) (h2 : h'.N = h.N) (h4 : h'.masked = h.masked)
    (h3 : ∀ l ∈ t.1, rootOf h' l = rootOf h l) (h5 : ∀ y ∈ t.2, (rootOf h' y.1)[s.m]? = (rootOf h y.1)[s.m]? ∧
      if n = 0 then leafAt s h' y.1 y.2 = leafAt s h y.1 y.2 else B.c.totalAt s i h' y.1 = B.c.totalAt s i h y.1)
    (k : B.freed (tab s es) s i n h t a) : B.freed (tab s es) s i n h' t a := by
  obtain ⟨prev, N, ro, v, sh⟩ := h
  obtain ⟨_, _, ro', _, sh'⟩ := h'
  obtain ⟨S, o⟩ := t
  cases h1; cases h2; cases h4
  have e θ := freed_root (c := B.c) (cl := claims B.c) (s := s) (i := i) (m := rounds s prev)
    (F := field L (degree s.committee)) (H' := ⟨prev, N, ro', v, sh'⟩) (H := ⟨prev, N, ro, v, sh⟩) rfl rfl h3 θ
  have e1 : tab s es (Luck.zD s i prev N ro') = tab s es (Luck.zD s i prev N ro) := by simp only [tab, if_true]
  have e2 (d m) : roundsIn d (tab s es) (Luck.rD s i prev N ro') v m = roundsIn d (tab s es) (Luck.rD s i prev N ro) v m :=
    funext fun b => by simp only [roundsIn, tab]
  cases o with
  | none =>
    simp only [Base.freed, e1, e2, (e _).1, (e _).2.1, (e _).2.2] at k ⊢
    exact k
  | some y =>
    obtain ⟨h5, h6⟩ := h5 y rfl
    have f W := freed_position (c := B.c) (s := s) (i := i) (H' := ⟨prev, N, ro', [], []⟩) (H := ⟨prev, N, ro, [], []⟩) rfl rfl h3 h5 W
    simp only [Base.freed, e1] at k ⊢
    split_ifs at k h6 ⊢
    exacts [(f _).1 _ h6 k, ⟨k.1, (f _).2 _ h6 k.2⟩]
def Alike (B : Base L) (D D' : Db L) (s : Sd L) (Ds : List (Stmts ℕ (V L))) : Prop :=
  ∀ b, ∀ d ∈ counted .none s (b + 1) (Ds.getD b []), ∀ l ∈ positionsU B.c s (Ds.getD b []) d.1 d.2,
    openRoot D' (rootOf d.2 l) = openRoot D (rootOf d.2 l)
theorem Alike.opened {Ds} (e : Alike B D D' s Ds) (h : B.Opened D s Ds) : B.Opened D' s Ds :=
  ⟨h.1, h.2.1, h.2.2.1, fun b d hd l hl => whole_of (h.2.2.2 b d hd l hl) (e b d hd l hl)⟩
theorem Alike.at' {Ds} (e : Alike B D D' s Ds) (w) : B.at' D' s Ds w = B.at' D s Ds w := by
  suffices B.pts D' s Ds = B.pts D s Ds by rw [Base.at', Base.at', this]
  funext b i l v
  simp only [Base.pts]
  cases k : (counted .none s (b - 1 + 1) (Ds.getD (b - 1) [])).lookup i with
  | none => rw [Option.map_none, Option.map_none]
  | some Hd =>
    rw [Option.map_some, Option.map_some, family_root (H' := (B.O D').hd Hd) (H := (B.O D).hd Hd) rfl rfl fun j hj => by
      rw [rootOf_O, rootOf_O, e _ _ (Values.mem_of_lookup k) j hj]]
theorem alike_of (hD : Apart D) (hs : D' ⊆ D) {Ds} (h : B.Opened D' s Ds) : Alike B D' D s Ds :=
  fun b d hd l hl => whole_same hD hs (h.2.2.2 b d hd l hl)
theorem root_masked (Hd : Header ℕ (V L)) (v l) : rootOf { (B.O D).hd Hd with masked := v, shown := [] } l =
    (openRoot D (rootOf Hd l)).map (mover B.E.p B.τ B.c).leaf := rootOf_O Hd l
def Keeps (D D' : Db L) (r : List (Leaf ℕ (V L))) (k : ℕ) : Prop := ∀ lf, (openRoot D r)[k]? = some lf → lf.l ≠ 0 → lf.h < 130 →
  lf.frag.length < 2 ^ 30 → (openRoot D' r)[k]? = some lf
def Kept (D D' : Db L) (s : Sd L) (n : ℕ) (Hd : Header ℕ (V L)) (x y : ℕ) : Prop := Keeps D D' (rootOf Hd x) s.m ∧
  if n = 0 then Keeps D D' (rootOf Hd x) (s.members.idxOf y) else Keeps D D' (Hd.roots.getD s.n []) (s.members.idxOf x)
theorem found_open {n Hd x y} (v) (hn : s.n ≤ 128) (hf : s.f ≤ 128) (hx : x ∈ s.members) (f : B.Found D s i n Hd x y)
    (e : Kept D D' s n Hd x y) : B.Found D' s i n Hd x y ∧
      let h := { (B.O D).hd Hd with masked := v, shown := [] }; let h' := { (B.O D').hd Hd with masked := v, shown := [] }
      (rootOf h' x)[s.m]? = (rootOf h x)[s.m]? ∧
        if n = 0 then leafAt s h' x y = leafAt s h x y else B.c.totalAt s i h' x = B.c.totalAt s i h x := by
  have m := members_bounds hx
  obtain ⟨⟨k, f1⟩, f2⟩ := f
  have e1 := e.1 _ f1 (by show x ≠ 0; omega) (by show 0 < 130; omega) (by show 0 < 2 ^ 30; positivity)
  have e2 := e.2
  simp only [Base.Found, leafAt, root_masked, List.getElem?_map, f1, e1, true_and]
  split_ifs at f2 e2 ⊢
  · obtain ⟨lf, g1, g2⟩ := f2
    exact ⟨⟨⟨k, rfl⟩, lf, e2 lf g1 g2.1 g2.2.1 g2.2.2, g2⟩, by rw [g1, e2 lf g1 g2.1 g2.2.1 g2.2.2]⟩
  · obtain ⟨lf, g1, g2⟩ := f2
    exact ⟨⟨⟨k, rfl⟩, lf, e2 lf g1 g2.1 g2.2.1 g2.2.2, g2⟩, rfl⟩
  · rcases f2 with g | ⟨tot, g1, g2⟩
    · exact ⟨⟨⟨k, rfl⟩, .inl g⟩, (if_pos g).trans (if_pos g).symm⟩
    have g3 := e2 _ g2 (by show x ≠ 0; omega) (by show s.n + 1 < 130; omega) (by show tot.length < 2 ^ 30; omega)
    refine ⟨⟨⟨k, rfl⟩, .inr ⟨tot, g1, g3⟩⟩, ?_⟩
    have sum (D : Db L) : (((B.O D).hd Hd).roots.getD s.n [])[s.members.idxOf x]? =
        ((openRoot D (Hd.roots.getD s.n []))[s.members.idxOf x]?).map (mover B.E.p B.τ B.c).leaf :=
      (congrArg (·[s.members.idxOf x]?) (rootOf_O Hd (s.n + 1))).trans List.getElem?_map
    simp only [totalAt, sum, g2, g3]
    rfl
theorem bad_open {ws es Hd} {t : List ℕ × Option (ℕ × ℕ)} {n} (hp : Coupling.Luck.PremD B.U B.c s i Hd.prev)
    (e : ∀ l ∈ t.1, openRoot D' (rootOf Hd l) = openRoot D (rootOf Hd l)) (e' : ∀ y ∈ t.2, Kept D D' s n Hd y.1 y.2)
    (h6 : ∀ l ∈ t.1, B.Whole D s i Hd l) (h7 : ∀ y ∈ t.2, y.1 ∈ s.cyc i ∧ y.2 ∈ s.members ∧ B.Found D s i n Hd y.1 y.2)
    (k : B.freed (tab s es) s i n { (B.O D).hd Hd with masked := ws, shown := [] } t a) : (∀ l ∈ t.1, B.Whole D' s i Hd l) ∧
      (∀ y ∈ t.2, y.1 ∈ s.cyc i ∧ y.2 ∈ s.members ∧ B.Found D' s i n Hd y.1 y.2) ∧
      B.freed (tab s es) s i n { (B.O D').hd Hd with masked := ws, shown := [] } t a := by
  have hs := Dealing.sized hp.ok
  have hn : s.n ≤ 128 := (Basic.committeeOk_spec hp.ok).2.1.2
  have f y hy := found_open ws hn (by omega) (((Dealing.cyc_spec hp.mem).2 _).1 (h7 y hy).1).1 (h7 y hy).2.2 (e' y hy)
  exact ⟨fun l hl => whole_of (h6 l hl) (e l hl), fun y hy => ⟨(h7 y hy).1, (h7 y hy).2.1, (f y hy).1⟩,
    freed_tab (h := { (B.O D).hd Hd with masked := ws, shown := [] }) (h' := { (B.O D').hd Hd with masked := ws, shown := [] })
      rfl rfl rfl (fun l hl => by rw [root_masked, root_masked, e l hl]) (fun y hy => (f y hy).2) k⟩
theorem bad_mono (hD : Apart D) (hs : D' ⊆ D) : (B.BadD D' x a → B.BadD D x a) ∧ (B.BadG D' x a → B.BadG D x a) ∧
    (B.BadK D' x a → B.BadK D x a) ∧ (B.BadM D' x a → B.BadM D x a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, i, Hd, ws, es, t, h1, h2, h3, h0, h4, h5, h6, h7, h8⟩
    have k r n : Keeps D' D r n := fun _ => entry_mono hD hs
    exact ⟨s, i, Hd, ws, es, t, h1.mono hs, h2, h3, h0, h4, h5, bad_open h4 (fun l hl => whole_same hD hs (h6 l hl))
      (fun y _ => ⟨k _ _, by split_ifs <;> exact k _ _⟩) h6 h7 h8⟩
  · rintro ⟨dg, h1, h2, h3, h4⟩
    exact ⟨dg, h1, (alike_of hD hs h2).opened h2, h3, by rw [(alike_of hD hs h2).at']; exact h4⟩
  · rintro ⟨s, st, j, dg, y, ts, ws, es, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨s, st, j, dg, y, ts, ws, es, h1.mono hs, hs h2, h3, h4, h5, (alike_of hD hs h6).opened h6,
      by rw [(alike_of hD hs h6).at']; exact h7⟩
  · rintro ⟨s, ds, st, j, hs₀, hs', ws, es, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨s, ds, st, j, hs₀, hs', ws, es, h1.mono hs, h2, h3, (alike_of hD hs h4).opened h4,
      fun n e k1 k2 => (h5 n e k1 k2).imp_right fun ⟨a, y, b, c⟩ => ⟨a, y, b, hs c⟩, h6, h7,
      by rw [(alike_of hD hs h4).at']; exact h8⟩
end Gyre.Async.Hashed.Doom
