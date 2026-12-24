import RecursiveVerifier.TaggedStep
/-! The tagged layout: counter = marker | rank | shape | role | class | block | output block; the side bit is in a node's key and in a leaf's index word. -/
set_option linter.deprecated false
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell w8 part)
/-- role 1 step, 2 leaf, 3 node, 4 root block, 5 root parent; class; side; block; length; flags -/
@[ext] structure Tg where
  (ro cl : ℕ)
  sd : Bool
  (bk ln fl : ℕ)
  deriving DecidableEq, Inhabited
def Tg.ok (g : Tg) : Prop := (0 < g.ro ∧ g.ro < 6) ∧ g.cl < 4096 ∧ g.bk < 256 ∧ g.ln ≤ 64 ∧ g.fl < 256
instance (g : Tg) : Decidable g.ok := by unfold Tg.ok; infer_instance
@[irreducible] def cn (r dm : ℕ) (g : Tg) : ℕ := 65536 * (g.bk + 65536 * (g.cl + 4096 * (g.ro + 8 * (dm + 256 * (r + 256)))))
@[irreducible] def dn (g : Tg) : ℕ := g.ln + 4294967296 * g.fl
def ct (r dm : ℕ) (g : Tg) : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, .ofNat 64 (cn r dm g), .ofNat 64 (dn g)⟩
def un (t : D) (b : Bool := false) : Tg := let c := t.c.toNat; ⟨c / 2 ^ 44 % 8, c / 2 ^ 32 % 4096, b, c / 2 ^ 16 % 256, t.d.toNat % 2 ^ 32, t.d.toNat / 2 ^ 32⟩
/-- the side: bit 0 of a node's key; bit 0 of the last word of a leaf's ROOT block -/
def sdT (g : Tg) (z : In) : Bool := if g.ro = 3 then z.cv.a.getLsbD 0 else if g.ro = 2 ∧ g.fl / 8 % 2 = 1 then ((w8 z).getD (g.ln / 8 - 1) 0).getLsbD 0 else false
/-- The slice X_r: marker, rank r, a check role -/
def Sl (r : ℕ) (t : D) : Prop := Wf t ∧ t.c.toNat / 2 ^ 55 = 256 + r ∧ 0 < (un t).ro ∧ (un t).ro < 6
def xo (r n : ℕ) : Prop := n / 2 ^ 47 = 256 + r ∧ n / 2 ^ 36 % 8 = 1
def slT (t c : Tg) : ℕ := match t.ro with
  | 1 => if c.ro = 1 then (if t.bk = 0 then 1 else 0) else 2
  | 3 => 1 + c.sd.toNat
  | 4 => if c.ro = 4 then 0 else 1 + c.sd.toNat
  | 5 => if (if c.ro = 5 then c.bk else c.bk / 16) < t.bk + t.cl % 32 then 1 else 2
  | _ => 0
theorem ct_nat {r dm g} (a : r < 256) (b : dm < 256) (h : Tg.ok g) {t : D} (c : t.c.toNat = cn r dm g % 2 ^ 64) (d : t.d.toNat = dn g % 2 ^ 64) :
    (∀ b, un t b = { g with sd := b }) ∧ t.c.toNat / 2 ^ 47 % 256 = dm ∧ t.d.toNat < 2 ^ 40 ∧ t.c.toNat / 2 ^ 55 = 256 + r ∧ t.c.toNat % 256 = 0 ∧ (g.ro = 1 → xo r (t.c.toNat / 256)) := by
  obtain ⟨⟨h0, h1⟩, h2, h4, h6, h7⟩ := h
  unfold cn at c; unfold dn at d
  exact ⟨fun _ => by ext <;> simp only [un] <;> omega, by omega, by omega, by omega, by omega, fun x => ⟨by omega, by omega⟩⟩
theorem ct_ok {r dm g} (a : r < 256) (b : dm < 256) (h : Tg.ok g) : (∀ b, un (ct r dm g) b = { g with sd := b }) ∧ (ct r dm g).c.toNat / 2 ^ 47 % 256 = dm ∧ Sl r (ct r dm g) ∧ Pl (xo r) (ct r dm g) ∧
    (g.ro = 1 → xo r ((ct r dm g).c.toNat / 256) ∧ (ct r dm g).c.toNat % 256 = 0) := by
  obtain ⟨u, v, w, x, y, z⟩ := ct_nat a b h (t := ct r dm g) (BitVec.toNat_ofNat _ _) (BitVec.toNat_ofNat _ _)
  exact ⟨u, v, ⟨⟨rfl, rfl, w⟩, x, by rw [u]; exact h.1⟩, fun _ => y, fun e => ⟨z e, y⟩⟩
/-- length and flags of block i of a keyed hash of n words -/
def lfk (i n : ℕ) : ℕ × ℕ := let l := (n - 1) / 8; (if i = l then 8 * (n - 8 * l) else 64, 16 + (i % 16 == 0).toNat + 2 * (i == l || i % 16 == 15).toNat + 8 * (i == l && l < 16).toNat)
theorem lfk_ok (i n) : (lfk i n).1 ≤ 64 ∧ (lfk i n).2 < 256 := by
  simp only [lfk]; refine ⟨by split <;> omega, ?_⟩
  have := Bool.toNat_le (i % 16 == 0); have := Bool.toNat_le (i == (n - 1) / 8 || i % 16 == 15); have := Bool.toNat_le (i == (n - 1) / 8 && (n - 1) / 8 < 16); omega
/-- the calls of step n on m words; e = the step ends its segment -/
def stepC (n m : ℕ) (e f : Bool) : List (Tg × Bool × Bool) := (List.range ((m + 11) / 8)).map fun b => (⟨1, n, false, b, (lfk b (m + 4)).1, (lfk b (m + 4)).2⟩, e && b == (m + 3) / 8, f)
def segC (n m : ℕ) (f : Bool) : List (Tg × Bool × Bool) := (List.range ((m + 123) / 124)).flatMap fun j => stepC (n + j) (min 124 (m - 124 * j)) (j == (m - 1) / 124) f
def calls : ℕ → List (ℕ × Bool) → List (Tg × Bool × Bool)
  | _, [] => []
  | n, s :: l => segC n s.1 s.2 ++ calls (n + (s.1 + 123) / 124) l
/-- shape: domain; words of each segment, with 'starts with a root'; strata, depth and leaf words of each tree -/
structure Sh where
  dm : ℕ
  sg : List (ℕ × Bool)
  (t d w : ℕ → ℕ)
namespace Sh
variable (s : Sh) (l X : ℕ)
def cs : List (Tg × Bool × Bool) := calls 1 s.sg
def tL (b : ℕ) : Tg := ⟨2, 32 * l, if b = s.w l / 8 then X.testBit 0 else false, b, (lfk b (s.w l + 1)).1, (lfk b (s.w l + 1)).2⟩
def tN (h : ℕ) : Tg := ⟨3, 32 * l + h, X.testBit h, 0, 64, 27⟩
def tC (j : ℕ) : Tg := ⟨4, 32 * l, false, j, (lfk j (8 * s.t l)).1, (lfk j (8 * s.t l)).2⟩
def tP (h a : ℕ) (rt : Bool) : Tg := ⟨5, 32 * l + h, false, a, 64, 20 + 8 * rt.toNat⟩
def lf : ℕ → List (Tg × Bool) | 0 => [(s.tL l X 0, true)] | b + 1 => (s.tL l X (b + 1), true) :: lf b
def nd : ℕ → List (Tg × Bool) | 0 => s.lf l X (s.w l / 8) | h + 1 => (tN l X (h + 1), false) :: nd h
def ch : ℕ → List (Tg × Bool) | 0 => (s.tC l (X / 2 ^ s.d l), false) :: s.nd l X (s.d l - 1) | k + 1 => (s.tC l (X / 2 ^ s.d l + (k + 1)), false) :: ch k
/-- the last root block of the chunk of X's stratum, counted from that stratum -/
def up : ℕ := min (X / 2 ^ s.d l / 16 * 16 + 15) (s.t l - 1) - X / 2 ^ s.d l
/-- parents over the n <= 2^k chunks from place a -/
def pr : ℕ → ℕ → ℕ → Bool → List (Tg × Bool)
  | 0, _, _, _ => s.ch l X (s.up l X)
  | k + 1, a, n, rt => if n ≤ 2 ^ k then pr k a n rt else (tP l (2 ^ k) a rt, false) :: if X / 2 ^ s.d l / 16 < a + 2 ^ k then pr k a (2 ^ k) false else pr k (a + 2 ^ k) (n - 2 ^ k) false
def rt : List (Tg × Bool) := s.pr l X 4 0 ((s.t l + 15) / 16) true
/-- a closed test -/
def ok : Prop := s.dm < 256 ∧ (∀ a ∈ s.cs, a.1.ok ∧ a.1.ro = 1) ∧ (s.cs.map fun a => a.1.cl * 256 + a.1.bk).IsChain (· < ·)
instance : Decidable s.ok := by unfold ok; infer_instance
end Sh
variable {X : Type} (sh : X → Sh) (ok : ∀ x, (sh x).ok) (dm : ∀ x y, (sh x).dm = (sh y).dm → x = y) {r : ℕ} (hr : r < 256) (key : D)
def mp (r dm : ℕ) (l : List (Tg × Bool)) : List ((D × Bool) × Bool) := l.map fun g => ((ct r dm g.1, g.1.sd), g.2)
/-- all shapes at rank r -/
@[reducible] def builtIop : Lay where
  X := X
  Sl := Sl r
  wf _ h := h.1
  xo := xo r
  sd z := sdT (un z.ct) z
  sl t c := slT (un t) (un c.1 c.2)
  n x := (sh x).cs.length
  tg x i := ct r (sh x).dm ((sh x).cs.getD i default).1
  inj x i y j a b e := by
    simp only [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at e
    have p := ct_ok hr (ok x).1 ((ok x).2.1 _ (List.getElem_mem a)).1; have q := ct_ok hr (ok y).1 ((ok y).2.1 _ (List.getElem_mem b)).1
    obtain rfl := dm x y (by rw [← p.2.1, ← q.2.1, e])
    have u := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 (ok x).2.2)
    have v := (p.1 false).symm.trans (e ▸ q.1 false); have v1 := congrArg Tg.cl v; have v2 := congrArg Tg.bk v; dsimp only at v1 v2
    refine ⟨rfl, by_contra fun n => ?_⟩
    rcases Nat.lt_or_gt_of_ne n with n | n
    · have := u i j (by simpa) (by simpa) n; rw [List.getElem_map, List.getElem_map] at this; omega
    · have := u j i (by simpa) (by simpa) n; rw [List.getElem_map, List.getElem_map] at this; omega
  ok x i a := by
    rw [List.getD_eq_getElem _ _ a]; have u := (ok x).2.1 _ (List.getElem_mem a); have p := ct_ok hr (ok x).1 u.1
    exact ⟨p.2.2.1, (p.2.2.2.2 u.2).1, (p.2.2.2.2 u.2).2, fun z e => by simp [e, p.1, sdT, u.2]⟩
  fd _ := key
  en x i := ((sh x).cs.getD i default).2.1
  cm x i := ((sh x).cs.getD i default).2.2
  rt x l i := mp r (sh x).dm ((sh x).rt l i)
  nw x l := (sh x).w l
variable {sh ok dm hr key} {B : In × Out → Prop} {x : X} {z : In} {y : Out}
local notation "N" => builtIop sh ok dm hr key
local notation "s" => sh x
/-- a transcript call holds the state in its first message words (block 0) or as chaining value -/
theorem lk {i v} (a : i < (s).cs.length) (c : z.ct = ct r (s).dm (s).cs[i].1) (z0 : i = 0 → (s).cs[i].1.bk = 0) (e : (if (s).cs[i].1.bk = 0 then z.m0 else z.cv) = v) : (N).Lk x i v z := by
  refine ⟨a, by simpa only [List.getD_eq_getElem _ _ a] using c, ?_⟩
  split
  · rwa [if_pos (z0 ‹_›)] at e
  have b : i - 1 < (s).cs.length := by omega
  have u := (ok x).2.1 _ (List.getElem_mem a); have v := (ok x).2.1 _ (List.getElem_mem b)
  simp only [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b, (ct_ok hr (ok x).1 u.1).1, (ct_ok hr (ok x).1 v.1).1, slT, u.2, v.2, if_true]
  split <;> simp only [*, if_true, if_false] at e <;> exact e
theorem is_of {t : Tg} (a : t.ok) (e : z.ct = ct r (s).dm t) (d : sdT t z = t.sd) : (N).Is z (ct r (s).dm t, t.sd) :=
  have u := ct_ok hr (ok x).1 a; ⟨Prod.ext e (show sdT (un z.ct) z = _ by rw [e, u.1]; exact d), e ▸ u.2.2.1, e ▸ u.2.2.2.1⟩
theorem nxt {t c : Tg} {f g R w} (a : t.ok) (b : c.ok) (n : c ≠ t) (e : z.ct = ct r (s).dm t) (d : sdT t z = t.sd) (m : B (z, y)) (p : (N).Pa B (mp r (s).dm ((c, g) :: R)) w (part z (slT t c))) :
    (N).Pa B (mp r (s).dm ((t, f) :: (c, g) :: R)) (if f then w ++ w8 z else w) y.lo := by
  have u := (ct_ok hr (ok x).1 a).1; have v := (ct_ok hr (ok x).1 b).1
  exact .next (t := (_, f)) (c := (_, g)) (is_of a e d) (fun q => n ((v c.sd).symm.trans ((congrArg (fun k : D × Bool => un k.1 k.2) q).trans (u t.sd)))) m (by simp only [e, u, v]; exact p)
variable {l i : ℕ} (hl : l < 8 ∧ (sh x).w l < 128 ∧ (sh x).d l < 32 ∧ (sh x).t l ≤ 256 ∧ i / 2 ^ (sh x).d l < (sh x).t l)
include hl
theorem tL_ok {b} (h : b ≤ (s).w l / 8) : ((s).tL l i b).ok := by have := lfk_ok b ((s).w l + 1); simp only [Tg.ok, Sh.tL]; omega
theorem tN_ok {h} (u : h < 32) : (Sh.tN l i h).ok := by simp only [Tg.ok, Sh.tN]; omega
theorem tC_ok {j} (u : j < (s).t l) : ((s).tC l j).ok := by have := lfk_ok j (8 * (s).t l); simp only [Tg.ok, Sh.tC]; omega
theorem tP_ok {h a f} (u : h < 32) (v : a < 256) : (Sh.tP l h a f).ok := by have := Bool.toNat_le f; simp only [Tg.ok, Sh.tP]; omega
theorem sd_leaf {b} (d : b = (s).w l / 8 → ((w8 z).getD ((s).w l % 8) 0).getLsbD 0 = i.testBit 0) : sdT ((s).tL l i b) z = ((s).tL l i b).sd := by
  have := Bool.toNat_le (b % 16 == 0); have := Bool.toNat_le (b == (s).w l / 8 || b % 16 == 15)
  simp only [sdT, Sh.tL, lfk, Nat.add_sub_cancel, true_and]; rw [if_neg (by omega)]
  by_cases e : b = (s).w l / 8
  · rw [if_pos e, if_pos e, if_pos (by rw [show (b == (s).w l / 8 && decide ((s).w l / 8 < 16)) = true by simp [e]; omega, Bool.toNat_true]; omega), ← d e]; congr 2; omega
  · rw [if_neg (by rw [show (b == (s).w l / 8 && decide ((s).w l / 8 < 16)) = false by simp [e], Bool.toNat_false]; omega), if_neg e]
theorem pa_leaf0 (e : z.ct = ct r (s).dm ((s).tL l i 0)) (d : 0 = (s).w l / 8 → ((w8 z).getD ((s).w l % 8) 0).getLsbD 0 = i.testBit 0) (m : B (z, y)) : (N).Pa B (mp r (s).dm ((s).lf l i 0)) (w8 z) y.lo :=
  .first (t := (_, true)) (is_of (tL_ok hl (Nat.zero_le _)) e (sd_leaf hl d)) m
theorem pa_leaf {b w} (h : b + 1 ≤ (s).w l / 8) (e : z.ct = ct r (s).dm ((s).tL l i (b + 1))) (d : b + 1 = (s).w l / 8 → ((w8 z).getD ((s).w l % 8) 0).getLsbD 0 = i.testBit 0) (m : B (z, y))
    (p : (N).Pa B (mp r (s).dm ((s).lf l i b)) w z.cv) : (N).Pa B (mp r (s).dm ((s).lf l i (b + 1))) (w ++ w8 z) y.lo := by
  cases b <;> exact nxt (f := true) (tL_ok hl h) (tL_ok hl (by omega)) (fun q => by have := congrArg Tg.bk q; simp [Sh.tL] at this) e (sd_leaf hl d) m p
omit hl in
theorem lf_hd (b) : ∃ R, (s).lf l i b = ((s).tL l i b, true) :: R := by cases b <;> exact ⟨_, rfl⟩
theorem nd_hd {h} (u : h < 32) : ∃ c g R, (s).nd l i h = (c, g) :: R ∧ c.ok ∧ c.sd = i.testBit h ∧ c.ro < 4 ∧ c.cl = 32 * l + h := by
  cases h with
  | zero => obtain ⟨R, e⟩ := lf_hd (sh := sh) (x := x) (l := l) (i := i) ((s).w l / 8); exact ⟨_, _, R, e, tL_ok hl le_rfl, if_pos rfl, show 2 < 4 by omega, rfl⟩
  | succ h => exact ⟨_, _, _, rfl, tN_ok hl u, rfl, show 3 < 4 by omega, rfl⟩
omit hl in
theorem side (b : Bool) : part z (1 + b.toNat) = if b then z.m1 else z.m0 := by cases b <;> rfl
theorem pa_node {h w} (u : h + 1 < 32) (e : z.ct = ct r (s).dm (Sh.tN l i (h + 1))) (k : z.cv.a.getLsbD 0 = i.testBit (h + 1)) (m : B (z, y))
    (p : (N).Pa B (mp r (s).dm ((s).nd l i h)) w (if i.testBit h then z.m1 else z.m0)) : (N).Pa B (mp r (s).dm ((s).nd l i (h + 1))) w y.lo := by
  obtain ⟨c, g, R, a, b, d, -, o⟩ := nd_hd hl (h := h) (by omega)
  rw [Sh.nd, a]; rw [a, ← side, ← d] at p
  exact nxt (f := false) (tN_ok hl u) b (fun q => by rw [q] at o; simp [Sh.tN] at o) e k m p
theorem pa_top {w} (e : z.ct = ct r (s).dm ((s).tC l (i / 2 ^ (s).d l))) (m : B (z, y)) (p : (N).Pa B (mp r (s).dm ((s).nd l i ((s).d l - 1))) w (if i.testBit ((s).d l - 1) then z.m1 else z.m0)) :
    (N).Pa B (mp r (s).dm ((s).ch l i 0)) w y.lo := by
  obtain ⟨c, g, R, a, b, d, k, -⟩ := nd_hd hl (h := (s).d l - 1) (by omega)
  rw [Sh.ch, a]; rw [a, ← side, ← d] at p
  exact nxt (f := false) (tC_ok hl hl.2.2.2.2) b (fun q => by rw [q] at k; simp [Sh.tC] at k) e rfl m (by rwa [show slT ((s).tC l (i / 2 ^ (s).d l)) c = 1 + c.sd.toNat from if_neg (by omega)])
theorem pa_chain {k w} (u : i / 2 ^ (s).d l + (k + 1) < (s).t l) (e : z.ct = ct r (s).dm ((s).tC l (i / 2 ^ (s).d l + (k + 1)))) (m : B (z, y)) (p : (N).Pa B (mp r (s).dm ((s).ch l i k)) w z.cv) :
    (N).Pa B (mp r (s).dm ((s).ch l i (k + 1))) w y.lo := by
  cases k <;> exact nxt (f := false) (tC_ok hl u) (tC_ok hl (by omega)) (fun q => by have := congrArg Tg.bk q; simp [Sh.tC] at this) e rfl m p
theorem pr_hd : ∀ k a n f, k ≤ 4 → a < 256 → ∃ c g R, (s).pr l i k a n f = (c, g) :: R ∧ c.ok ∧ (c.ro = 4 ∧ c.bk / 16 = i / 2 ^ (s).d l / 16 ∨ c.ro = 5 ∧ c.bk = a ∧ c.cl < 32 * l + 2 ^ k)
  | 0, a, n, f, _, _ => by
    have : i / 2 ^ (s).d l + (s).up l i < (s).t l ∧ (i / 2 ^ (s).d l + (s).up l i) / 16 = i / 2 ^ (s).d l / 16 := by unfold Sh.up; omega
    rw [Sh.pr]; generalize (s).up l i = k at this; cases k <;> exact ⟨_, _, _, rfl, tC_ok hl this.1, .inl ⟨rfl, this.2⟩⟩
  | k + 1, a, n, f, u, v => by
    have w := pow_succ 2 k; have := Nat.two_pow_pos k; have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos (by omega)
    rw [Sh.pr]; split
    · obtain ⟨c, g, R, p, q, t⟩ := pr_hd k a n f (by omega) v; exact ⟨c, g, R, p, q, t.imp_right fun t => ⟨t.1, t.2.1, by omega⟩⟩
    · exact ⟨_, _, _, rfl, tP_ok hl (by omega) (by omega), .inr ⟨rfl, rfl, by simp only [Sh.tP]; omega⟩⟩
theorem pa_par {k a n f w} (u : k < 4) (v : a < 16) (q : 2 ^ k < n) (e : z.ct = ct r (s).dm (Sh.tP l (2 ^ k) a f)) (m : B (z, y))
    (p : if i / 2 ^ (s).d l / 16 < a + 2 ^ k then (N).Pa B (mp r (s).dm ((s).pr l i k a (2 ^ k) false)) w z.m0 else (N).Pa B (mp r (s).dm ((s).pr l i k (a + 2 ^ k) (n - 2 ^ k) false)) w z.m1) :
    (N).Pa B (mp r (s).dm ((s).pr l i (k + 1) a n f)) w y.lo := by
  have := Nat.two_pow_pos k; have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos (by omega)
  have sl : ∀ c, slT (Sh.tP l (2 ^ k) a f) c = if (if c.ro = 5 then c.bk else c.bk / 16) < a + (32 * l + 2 ^ k) % 32 then 1 else 2 := fun _ => rfl
  rw [Sh.pr, if_neg (by omega)]; split_ifs at p ⊢ with o
  · obtain ⟨c, g, R, a1, a2, a3⟩ := pr_hd hl k a (2 ^ k) false (by omega) (by omega); rw [a1] at p ⊢
    exact nxt (f := false) (tP_ok hl (by omega) (by omega)) a2 (fun q => by rw [q] at a3; simp [Sh.tP] at a3) e rfl m (by rwa [sl, if_pos (by split <;> omega)])
  · obtain ⟨c, g, R, a1, a2, a3⟩ := pr_hd hl k (a + 2 ^ k) (n - 2 ^ k) false (by omega) (by omega); rw [a1] at p ⊢
    exact nxt (f := false) (tP_ok hl (by omega) (by omega)) a2 (fun q => by rw [q] at a3; simp [Sh.tP] at a3) e rfl m (by rwa [sl, if_neg (by split <;> omega)])
/-- the root lies in words 4..7 of the transcript call z -/
theorem opn {j w} (a : j < (s).cs.length) (c : z.ct = ct r (s).dm (s).cs[j].1) (p : (N).Pa B (mp r (s).dm ((s).rt l i)) w z.m1) : (N).Opn B x l z i (w.take ((s).w l)) := by
  have u := (ok x).2.1 _ (List.getElem_mem a); have v := (ct_ok hr (ok x).1 u.1).1
  obtain ⟨g, f, R, a1, a2, a3⟩ := pr_hd hl 4 0 (((s).t l + 15) / 16) true le_rfl (by omega)
  have k := (ct_ok hr (ok x).1 a2).1
  refine ⟨((ct r (s).dm g, g.sd), f), by simp only [Sh.rt, a1]; rfl, fun q => ?_, w, ?_, rfl⟩
  · have := congrArg (fun t => (un t).ro) ((congrArg Prod.fst q).trans c); simp only [k, v] at this; omega
  · simp only [c, k, v, slT, u.2]; rwa [if_neg (by omega)]
omit hl
/-- segments of a narrow two-level fixed shape: nv = nb + 8, row bits k0, kk, mm, lp, mp; words of the key, g, h, g2 -/
def segs (zk : Bool) (nv k0 kk mm lp mp nk k1 nh k2 : ℕ) : List (ℕ × Bool) := let S := fun n => List.replicate n (6, false); let Z := fun n => if zk then [(n, false)] else []
  [(8, false), (4 + nk, true), (189, false)] ++ S nv ++ Z 6 ++ [(18, false)] ++ S 8 ++ Z 3 ++ [(192, false)] ++ S k0 ++ Z 6 ++ [(4, true), (k1 + 1, false)] ++ S (kk + mm) ++ [(3 * nh, false), (k2 + 1, false)] ++ S (lp + (mp - mm))
def shZ : Sh := ⟨1, segs true 20 6 5 4 7 10 62 597 31 543, ([48, 16].getD · 0), ([13, 13].getD · 0), ([63, 96].getD · 0)⟩
/-- the shape of the seal where merging has no bound on depth (plain, nb = 11) -/
def shS : Sh := ⟨3, segs false 19 6 4 4 6 10 0 608 31 543, ([36, 14].getD · 0), ([14, 14].getD · 0), ([52, 48].getD · 0)⟩
theorem sh_ok : shZ.ok ∧ shS.ok := by decide +kernel
#print axioms opn
#print axioms pa_par
#print axioms lk
#print axioms sh_ok
end RecursiveVerifier.Tag
