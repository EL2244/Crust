import RecursiveVerifier.DeferredPointer
import RecursiveVerifier.SliceSegments
/-! The fold's layout (roles 6, 7) and its hashing as programs. -/
set_option linter.deprecated false
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell w8 part)
def Tg.okFold (g : Tg) : Prop := (6 ≤ g.ro ∧ g.ro < 8) ∧ g.cl < 4096 ∧ g.bk < 256 ∧ g.ln ≤ 64 ∧ g.fl < 256 ∧ g.sd = false
instance (g : Tg) : Decidable g.okFold := by unfold Tg.okFold; infer_instance
/-- The slice of the last game: marker, role 6 or 7 -/
def SlF (t : D) : Prop := Wf t ∧ t.c.toNat / 2 ^ 63 = 1 ∧ 6 ≤ (un t).ro
def xoF (n : ℕ) : Prop := n / 2 ^ 36 % 8 = 6
theorem ctOkn {r dm g} (a : r < 256) (b : dm < 256) (h : Tg.okFold g) {t : D} (c : t.c.toNat = cn r dm g % 2 ^ 64) (d : t.d.toNat = dn g % 2 ^ 64) (w : t.a = 0xBB67AE856A09E667#64 ∧ t.b = 0xA54FF53A3C6EF372#64) :
    un t = g ∧ t.c.toNat / 2 ^ 47 % 256 = dm ∧ t.c.toNat / 2 ^ 55 = 256 + r ∧ SlF t ∧ t.c.toNat % 256 = 0 ∧ (g.ro = 6 → xoF (t.c.toNat / 256)) := by
  obtain ⟨⟨h0, h1⟩, h2, h4, h6, h7, h8⟩ := h
  unfold cn at c; unfold dn at d
  exact ⟨by ext <;> simp only [un, h8] <;> omega, by omega, by omega, ⟨⟨w.1, w.2, by omega⟩, by omega, by simp only [un]; omega⟩, by omega, fun x => by unfold xoF; omega⟩
theorem ct_fold {r dm g} (a : r < 256) (b : dm < 256) (h : Tg.okFold g) : un (ct r dm g) = g ∧ (ct r dm g).c.toNat / 2 ^ 47 % 256 = dm ∧ (ct r dm g).c.toNat / 2 ^ 55 = 256 + r ∧ SlF (ct r dm g) ∧
    (ct r dm g).c.toNat % 256 = 0 ∧ (g.ro = 6 → xoF ((ct r dm g).c.toNat / 256)) := ctOkn a b h (BitVec.toNat_ofNat ..) (BitVec.toNat_ofNat ..) ⟨rfl, rfl⟩
theorem wz_fold {r d} {g : Tg} (a : r < 256) (b : d < 256) (h : g.okFold) (f : g.fl % 2 = 1 ↔ g.bk = 0) (q : g.bk = 0 → 32 ≤ g.ln) (kt v) {u : List K} (l : u.length = nwd g) : wz (tz r d kt g v u) = u := by
  have c : (tz r d kt g v u).ct = ct r d g := by unfold tz; split <;> rfl
  have e := (ct_fold a b h).1; have e1 : (ct r d g).d.toNat % 2 ^ 32 = g.ln := congrArg Tg.ln e; have e2 : (ct r d g).d.toNat / 2 ^ 32 = g.fl := congrArg Tg.fl e
  have n := h.2.2.2.1
  rw [wz, c, e1, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, e2]; simp only [f, decide_eq_true_eq]; unfold tz; unfold nwd at l
  split_ifs at l ⊢ with z
  · have := q z; have t := TowerProofs.BlakeCipher.take_of (n := u.length) (m := u) (by omega) le_rfl
    rw [List.take_length, List.take_append_of_le_length (by show _ ≤ 4; omega)] at t
    rw [List.drop_take, ← l]; exact t
  · rw [List.drop_zero, ← Nat.sub_zero (g.ln / 8), ← l]; exact (TowerProofs.BlakeCipher.take_of (by omega) le_rfl).trans List.take_length
theorem sl_slF {r t} (a : Sl r t) : ¬ SlF t := fun b => by have := a.2.2.2; have := b.2.2; omega
def t7 (cl n b : ℕ) : Tg := ⟨7, cl, false, b, (lfk b n).1, (lfk b n).2⟩
def p7 (cl : ℕ) : Tg := ⟨7, 2048 + 32 * cl + 1, false, 0, 64, 28⟩
def ch7 (cl n a : ℕ) : ℕ → List (Tg × Bool) | 0 => [(t7 cl n a, true)] | b + 1 => (t7 cl n (a + (b + 1)), true) :: ch7 cl n a b
/-- chunk c of a string of n <= 256 words -/
def rtFold (cl n c : ℕ) : List (Tg × Bool) := if n ≤ 128 then ch7 cl n 0 ((n - 1) / 8) else (p7 cl, false) :: ch7 cl n (16 * c) (if c = 0 then 15 else (n - 1) / 8 - 16)
theorem t7_ok {cl n} (c : cl < 8) {b} (h : b < 256) : (t7 cl n b).okFold := by have := lfk_ok b n; simp only [Tg.okFold, t7, and_true]; omega
theorem ch7_cl {cl n a} (c : cl < 8) : ∀ b, a + b < 256 → ∀ t ∈ mp 255 0 (ch7 cl n a b), (un t.1.1).cl = cl
  | 0, h => List.forall_mem_singleton.2 (congrArg Tg.cl (ct_fold (by omega) (by omega) (t7_ok c h)).1)
  | b + 1, h => List.forall_mem_cons.2 ⟨congrArg Tg.cl (ct_fold (by omega) (by omega) (t7_ok c h)).1, ch7_cl c b (by omega)⟩
theorem rtFold_cl {cl n j} (c : cl < 8) (l : n ≤ 256) (u : j < 2) : ∀ t ∈ mp 255 0 (rtFold cl n j), (un t.1.1).cl = cl ∨ (un t.1.1).cl = 2048 + 32 * cl + 1 := by
  unfold rtFold; split; exact fun t m => .inl (ch7_cl c _ (by omega) t m)
  exact List.forall_mem_cons.2 ⟨.inr (congrArg Tg.cl (ct_fold (by omega) (by omega) (by simp only [Tg.okFold, p7, and_true]; omega)).1), fun t m => .inl (ch7_cl c _ (by split <;> omega) t m)⟩
/-- a folding circuit: children, words a child, rounds, pads -/
structure Fo where
  (k cw pt : ℕ)
  zk : Bool
namespace Fo
variable (f : Fo)
def n : ℕ := f.cw * f.k + if f.zk then 19 else 0
def cs : List (Tg × Bool × Bool) := (calls 1 ((f.n, false) :: List.replicate f.pt (6, false))).map fun a => ({ a.1 with ro := 6 }, a.2)
def pa (t : Tg) : ℕ := if t.bk ≠ 0 ∧ f.cw ∣ 124 * (t.cl - 1) + 8 * t.bk - 4 then 1 else 2
/-- the call that holds word cw j -/
def tp (j : ℕ) : ℕ := 16 * (f.cw * j / 124) + (f.cw * j % 124 + 4) / 8
def ok : Prop := (∀ a ∈ f.cs, a.1.okFold ∧ a.1.ro = 6 ∧ (a.1.fl % 2 = 1 ↔ a.1.bk = 0) ∧ (a.1.bk = 0 → 32 ≤ a.1.ln)) ∧ (f.cs.map fun a => a.1.cl * 256 + a.1.bk).IsChain (· < ·) ∧ (∀ a ∈ f.cs.head?, a.1.bk = 0) ∧
  (128 < 3 * f.pt ∧ 13 + 3 * f.pt ≤ 256 ∧ 3 * f.k < 2 ^ 32) ∧ ∀ j < f.k + f.zk.toNat, let g := (f.cs.getD (f.tp j) default).1; let o := if g.bk ≠ 0 ∧ f.pa g = 2 then 4 else 0
    f.tp j < cnt f.cs ∧ ((f.cs.take (f.tp j)).map (nwd ·.1)).sum + o = f.cw * j ∧ o + 4 ≤ nwd g
instance : Decidable f.ok := by unfold ok; infer_instance
/-- the pads' digest: y + k + T s, with (T, k) after d and (y, s) = w -/
def lt (m w : List K) : D := .of (fun q => (List.range 8).foldl (fun u i => u ^^^ kmul (m.getD (f.cw * f.k + 4 + q + i) 0) (w.getD (4 + i) 0)) (w.getD q 0 ^^^ m.getD (f.cw * f.k + 15 + q) 0)) 0
end Fo
variable (fo : ℕ → Fo) (ok : ∀ i, (fo i).ok) (key : D)
/-- all ranks and ids; strings 2j, 2j + 1 = the header of child j, 2k = (y, s); the late strings are the pads -/
@[reducible] def fL : Lay where
  X := Fin 256 × Fin 256
  Sl := SlF
  wf _ h := h.1
  xo := xoF
  sd _ := false
  sl t c := if (un t).ro = 6 then (if (un c.1).ro = 6 then (if (un t).bk = 0 then 1 else 0) else (fo (t.c.toNat / 2 ^ 47 % 256)).pa (un t)) else if (un t).cl < 2048 then 0 else 1 + (un c.1).bk / 16
  n x := (fo x.2).cs.length
  tg x i := ct x.1 x.2 ((fo x.2).cs.getD i default).1
  inj x i y j a b e := by
    simp only [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at e
    have p := ct_fold x.1.2 x.2.2 ((ok _).1 _ (List.getElem_mem a)).1; have q := ct_fold y.1.2 y.2.2 ((ok _).1 _ (List.getElem_mem b)).1
    rw [e] at p
    obtain rfl : x = y := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have u := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 (ok x.2).2.1)
    have v := p.1.symm.trans q.1
    refine ⟨rfl, by_contra fun n => ?_⟩
    rcases Nat.lt_or_gt_of_ne n with n | n
    · have := u i j (by simpa) (by simpa) n; rw [List.getElem_map, List.getElem_map, v] at this; omega
    · have := u j i (by simpa) (by simpa) n; rw [List.getElem_map, List.getElem_map, v] at this; omega
  ok x i a := by
    rw [List.getD_eq_getElem _ _ a]; have u := (ok _).1 _ (List.getElem_mem a); have p := ct_fold x.1.2 x.2.2 u.1
    exact ⟨p.2.2.2.1, p.2.2.2.2.2 u.2.1, p.2.2.2.2.1, fun _ _ => rfl⟩
  fd _ := key
  en x i := ((fo x.2).cs.getD i default).2.1
  cm _ _ := false
  rt x l _ := mp 255 0 (if l < 2 * (fo x.2).k then rtFold 1 (13 + 3 * (fo x.2).pt) (l % 2) else rtFold 3 12 0)
  nw _ _ := 128
@[reducible] def fl : Lt where
  toLay := fL fo ok key
  cm0 _ _ := rfl
  k1 x := 2 * (fo x.2).k + (fo x.2).zk.toNat
  k2 x := 2 * (fo x.2).zk.toNat
  tp x l := (fo x.2).tp (l / 2)
  lt x m d := (fo x.2).lt m (d (2 * (fo x.2).k))
  rl x c := mp 255 0 (rtFold 2 (3 * (fo x.2).pt) (c % 2))
  LC c := un c.1 = p7 2
  lc1 x i a e := by
    have u := (ok _).1 _ (List.getElem_mem a); simp only [List.getD_eq_getElem _ _ a, (ct_fold x.1.2 x.2.2 u.1).1] at e
    have := u.2.1; rw [e] at this; cases this
  lc2 x j c m e := by
    have := (ok x.2).2.2.2.1
    dsimp only at m; split at m <;> rcases rtFold_cl (by omega) (by omega) (by omega) c m with y | y <;> rw [e] at y <;> cases y
  lc3 x j c r e := by
    have := (ok x.2).2.2.2.1
    rw [rtFold, if_neg (by omega)] at e; obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨(ct_fold (by omega) (by omega) (by decide)).1, fun c m e => by have y := ch7_cl (by omega) _ (by split <;> omega) c m; rw [e] at y; cases y⟩
def bk7 (cl n : ℕ) (k : D) (m : ℕ → K) (a : ℕ) : ℕ → OP In Out D
  | 0 => one ⟨k, ct 255 0 (t7 cl n a), .of m (8 * a), .of m (8 * a + 4)⟩
  | b + 1 => (bk7 cl n k m a b).bind fun v => one ⟨v, ct 255 0 (t7 cl n (a + (b + 1))), .of m (8 * (a + (b + 1))), .of m (8 * (a + (b + 1)) + 4)⟩
/-- the keyed hash of n words in role 7; m is 0 from n on -/
def kh7 (cl n : ℕ) (k : D) (m : ℕ → K) : OP In Out D := if n ≤ 128 then bk7 cl n k m 0 ((n - 1) / 8) else
  (bk7 cl n k m 0 15).bind fun l => (bk7 cl n k m 16 ((n - 1) / 8 - 16)).bind fun r => one ⟨k, ct 255 0 (p7 cl), l, r⟩
/-- the words of chunk c, in whole blocks -/
def ckTop (n : ℕ) (m : ℕ → K) (c : ℕ) : List K := (List.range (8 * ((if n ≤ 128 then (n - 1) / 8 else if c = 0 then 15 else (n - 1) / 8 - 16) + 1))).map fun i => m (128 * c + i)
variable {fo ok key} {B : In × Out → Prop} {x : Fin 256 × Fin 256} {cl n : ℕ} {k : D} {m : ℕ → K}
local notation "N" => fL fo ok key
theorem is7 {t : Tg} (a : t.okFold) {z : In} (e : z.ct = ct 255 0 t) : (N).Is z (ct 255 0 t, t.sd) :=
  have u := ct_fold (r := 255) (dm := 0) (by omega) (by omega) a; ⟨Prod.ext e a.2.2.2.2.2.symm, e ▸ u.2.2.2.1, fun _ => e ▸ u.2.2.2.2.1⟩
theorem nx7 {t c : Tg} {f g R w z y} (a : t.okFold) (b : c.okFold) (n : c ≠ t) (r : t.ro = 7) (e : z.ct = ct 255 0 t) (m : B (z, y)) (p : (N).Pa B (mp 255 0 ((c, g) :: R)) w (part z (if t.cl < 2048 then 0 else 1 + c.bk / 16))) :
    (N).Pa B (mp 255 0 ((t, f) :: (c, g) :: R)) (if f then w ++ w8 z else w) y.lo := by
  have u := (ct_fold (r := 255) (dm := 0) (by omega) (by omega) a).1; have v := (ct_fold (r := 255) (dm := 0) (by omega) (by omega) b).1
  exact .next (t := (_, f)) (c := (_, g)) (is7 a e) (fun q => n (v.symm.trans ((congrArg (fun k : D × Bool => un k.1) q).trans u))) m (by simp only [e, u, v, r]; exact p)
theorem ch7_hd (a b) : ∃ R, ch7 cl n a b = (t7 cl n (a + b), true) :: R := by cases b <;> exact ⟨_, rfl⟩
theorem bk7_pa (c : cl < 8) {a} : ∀ b d, a + b < 256 → (bk7 cl n k m a b).Runs B d → (N).Pa B (mp 255 0 (ch7 cl n a b)) ((List.range (8 * (b + 1))).map fun i => m (8 * a + i)) d
  | 0, _, u, h => by obtain ⟨y, e, rfl⟩ := one_run h; exact .first (t := (_, true)) (is7 (t7_ok c u) rfl) e
  | b + 1, _, u, h => by
    obtain ⟨v, p, h⟩ := OP.runs_bind.1 h; obtain ⟨y, e, rfl⟩ := one_run h
    have q := bk7_pa c b v (by omega) p; obtain ⟨R, r⟩ := ch7_hd (cl := cl) (n := n) a b
    rw [ch7, Nat.mul_succ, List.range_add, List.map_append, List.map_map, r]; rw [r] at q
    have := nx7 (f := true) (t7_ok c u) (t7_ok c (show a + b < 256 by omega)) (fun z => by have := congrArg Tg.bk z; simp only [t7] at this; omega) rfl rfl e (by rw [if_pos (show (t7 cl n (a + (b + 1))).cl < 2048 from c.trans (by decide))]; exact q)
    rw [if_pos rfl, w8_of] at this; simpa only [Function.comp_def, mul_add, add_assoc] using this
theorem kh7_pa (c : cl < 8) (l : n ≤ 256) {d j} (h : (kh7 cl n k m).Runs B d) (u : j < 2) (v : n ≤ 128 → j = 0) : (N).Pa B (mp 255 0 (rtFold cl n j)) (ckTop n m j) d := by
  unfold kh7 at h; unfold rtFold ckTop; split at h <;> rename_i z <;> simp only [z, if_true, if_false]
  · rw [v z]; exact bk7_pa c _ _ (by omega) h
  obtain ⟨a, p, h⟩ := OP.runs_bind.1 h; obtain ⟨b, q, h⟩ := OP.runs_bind.1 h; obtain ⟨y, e, rfl⟩ := one_run h
  have p := bk7_pa (fo := fo) (ok := ok) (key := key) c _ _ (by omega) p; have q := bk7_pa (fo := fo) (ok := ok) (key := key) c _ _ (by omega) q
  have o : (p7 cl).okFold := by simp only [Tg.okFold, p7, and_true]; omega
  obtain ⟨R, r⟩ := ch7_hd (cl := cl) (n := n) (16 * j) (if j = 0 then 15 else (n - 1) / 8 - 16)
  rw [r]; refine nx7 (f := false) o (t7_ok c (by split <;> omega)) (fun z => by have := congrArg Tg.cl z; simp only [t7, p7] at this; omega) rfl rfl e ?_
  rw [← r, if_neg (show ¬ (p7 cl).cl < 2048 by simp only [p7]; omega)]
  interval_cases j
  · rw [show (t7 cl n _).bk / 16 = 0 by simp only [t7, if_true]]; exact p
  rw [show (t7 cl n _).bk / 16 = 1 by simp only [t7, one_ne_zero, if_false]; omega]; exact q
/-- two strings with one digest on calls of the log agree -/
theorem kh7_inj {D k' m' d} (b : (fl fo ok key).Bind D) (c : cl < 8) (l : n ≤ 256) (h : (kh7 cl n k m).Runs (prim xoF (· ∈ D)) d) (h' : (kh7 cl n k' m').Runs (prim xoF (· ∈ D)) d) : ∀ i < n, m i = m' i := fun i u => by
  have := List.map_inj_left.1 (b _ _ _ _ (kh7_pa (ok := ok) (j := i / 128) c l h (by omega) (by omega)) (kh7_pa (ok := ok) c l h' (by omega) (by omega))) (i % 128) (List.mem_range.2 (by split_ifs <;> omega))
  rwa [Nat.div_add_mod] at this
theorem ab_segF (kt) : ∀ L i v m o z y, (fo x.2).cs.drop i = L → m.length = len L → (ab x.1 x.2 kt L v m).Runs B (some (o, z, y)) → (N).Seg B x i v o z y ∧ wds o = m ∧ o.length = cnt L
  | [], _, _, _, _, _, _, _, _, h => by cases h
  | a :: L, i, v, m, o, z, y, e, l, h => by
    have p : i < (fo x.2).cs.length := by_contra fun n => by rw [List.drop_of_length_le (by omega)] at e; cases e
    rw [List.drop_eq_getElem_cons p] at e; obtain ⟨rfl, e'⟩ := List.cons.inj e
    have w := (ok _).1 _ (List.getElem_mem p)
    have k : (N).Lk x i v (tz x.1 x.2 kt (fo x.2).cs[i].1 v (m.take (nwd (fo x.2).cs[i].1))) := by
      refine ⟨p, by simp only [List.getD_eq_getElem _ _ p]; unfold tz; split <;> rfl, ?_⟩
      split
      · subst i; rw [tz, if_pos ((ok x.2).2.2.1 _ (by simp [List.head?_eq_getElem?, p]))]; rfl
      have b : i - 1 < (fo x.2).cs.length := by omega
      have u := (ok _).1 _ (List.getElem_mem b)
      simp only [List.getD_eq_getElem _ _ p, List.getD_eq_getElem _ _ b, (ct_fold x.1.2 x.2.2 w.1).1, (ct_fold x.1.2 x.2.2 u.1).1, w.2.1, u.2.1, if_true, tz]; split <;> rfl
    have en : (N).en x i = (fo x.2).cs[i].2.1 := by simp only [List.getD_eq_getElem _ _ p]
    rw [len] at l
    have t := wz_fold x.1.2 x.2.2 w.1 w.2.2.1 w.2.2.2 kt v (u := m.take (nwd (fo x.2).cs[i].1)) (by rw [List.length_take]; omega)
    cases h with | ask c h =>
    rw [cnt]; split_ifs at h l ⊢ with f
    · cases h; exact ⟨.last k (en.trans f) c, by rw [wds, List.flatMap_singleton, t, List.take_of_length_le (by omega)], rfl⟩
    · obtain ⟨q, h', g⟩ := OP.runs_bind.1 h
      obtain _ | ⟨o', z', y'⟩ := q <;> cases g
      obtain ⟨a1, a2, a3⟩ := ab_segF kt L (i + 1) _ _ _ _ _ e' (by rw [List.length_drop]; omega) h'
      exact ⟨.more k (en.trans (by simpa using f)) c a1, by rw [wds, List.flatMap_cons, t, ← wds, a2, List.take_append_drop], by rw [List.length_cons, a3, add_comm]⟩
theorem ab_at {r d kt} : ∀ L v (m : List K) o z y, (ab r d kt L v m).Runs B (some (o, z, y)) → ∀ i < cnt L, ∃ u, o[i]? = some (tz r d kt (L.getD i default).1 u ((m.drop ((L.take i).map (nwd ·.1)).sum).take (nwd (L.getD i default).1)))
  | [], _, _, _, _, _, h, _, _ => by cases h
  | a :: L, v, m, o, z, y, h, i, l => by
    cases h with | ask c h =>
    rw [cnt] at l; split_ifs at h l with f
    · cases h; cases Nat.lt_one_iff.1 l; exact ⟨v, rfl⟩
    obtain ⟨q, h', g⟩ := OP.runs_bind.1 h
    obtain _ | ⟨o', z', y'⟩ := q <;> cases g
    cases i; exact ⟨v, rfl⟩
    simpa only [List.getElem?_cons_succ, List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_drop] using ab_at L _ _ _ _ _ h' _ (by omega)
/-- the hashing of a fold gives the strings: H j = header of child j, w = (y, s), p = pads -/
theorem fold_d2 {kt ka kc kp} {m : List K} {o z y} {H : ℕ → ℕ → K} {w p : ℕ → K} (l : m.length = len (fo x.2).cs) (h : (ab x.1 x.2 kt (fo x.2).cs key m).Runs B (some (o, z, y)))
    (hH : ∀ j < (fo x.2).k, (kh7 1 (13 + 3 * (fo x.2).pt) ka (H j)).Runs B (.of (m.getD · 0) ((fo x.2).cw * j)))
    (hz : (fo x.2).zk → (kh7 3 12 kc w).Runs B (.of (m.getD · 0) ((fo x.2).cw * (fo x.2).k)) ∧ (kh7 2 (3 * (fo x.2).pt) kp p).Runs B ((fo x.2).lt m (ckTop 12 w 0))) :
    (fl fo ok key).D2 B x o (fun j => if j < 2 * (fo x.2).k then ckTop (13 + 3 * (fo x.2).pt) (H (j / 2)) (j % 2) else if j < 2 * (fo x.2).k + (fo x.2).zk.toNat then ckTop 12 w 0 else [])
      fun j => if j < 2 * (fo x.2).zk.toNat then ckTop (3 * (fo x.2).pt) p j else [] := by
  obtain ⟨o1, -, -, o4, o5⟩ := ok x.2
  have b := Bool.toNat_le (fo x.2).zk
  have zk : 0 < (fo x.2).zk.toNat → (fo x.2).zk := by cases (fo x.2).zk <;> simp
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> dsimp only <;> split <;> rename_i c; rotate_left
  · rw [if_neg (by omega)]
  · rw [(ab_segF (ok := ok) (key := key) kt _ 0 _ _ _ _ _ rfl l h).2.1, if_neg (by omega), if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; exact kh7_pa (by omega) (by omega) (hz (zk (by omega))).2 (by omega) (by omega)
  · rfl
  obtain ⟨a1, a2, a3⟩ := o5 (j / 2) (by omega)
  obtain ⟨u, e⟩ := ab_at _ _ _ _ _ _ h _ a1
  have cl : ∀ L, cnt L ≤ L.length := fun L => by induction L with | nil => rfl | cons a L i => rw [cnt, List.length_cons]; split <;> omega
  have g := o1 _ (List.getElem_mem (a1.trans_le (cl _))); rw [← List.getD_eq_getElem _ default] at g
  generalize ((fo x.2).cs.getD ((fo x.2).tp (j / 2)) default).1 = t, (((fo x.2).cs.take ((fo x.2).tp (j / 2))).map (nwd ·.1)).sum = s at *
  have q := ct_fold x.1.2 x.2.2 g.1
  have tc : (tz x.1 x.2 kt t u ((m.drop s).take (nwd t))).ct = ct x.1 x.2 t := by unfold tz; split <;> rfl
  have pt : part (tz x.1 x.2 kt t u ((m.drop s).take (nwd t))) ((fo x.2).pa t) = .of (m.getD · 0) ((fo x.2).cw * (j / 2)) := by
    have k : ∀ o, o + 4 ≤ nwd t → D.of (((m.drop s).take (nwd t)).getD · 0) o = .of (m.getD · 0) (s + o) := fun o v => by
      simp only [D.of, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, add_assoc, show o < nwd t by omega, show o + 1 < nwd t by omega, show o + 2 < nwd t by omega, show o + 3 < nwd t by omega, if_true]
    rw [← a2, ← k _ a3]; unfold tz Fo.pa; by_cases z : t.bk = 0; simp [z, ChildLayoutSteps.part]
    split_ifs <;> simp_all [ChildLayoutSteps.part]
  have one : ∀ cl n c w, cl < 8 → n ≤ 256 → c < 2 → (N).rt x j 0 = mp 255 0 (rtFold cl n c) → (N).Pa B (mp 255 0 (rtFold cl n c)) (ckTop n w c) (.of (m.getD · 0) ((fo x.2).cw * (j / 2))) →
      (N).Opn B x j (tz x.1 x.2 kt t u ((m.drop s).take (nwd t))) 0 (ckTop n w c) := fun cl n c w a1 a2 a4 r p => by
    obtain ⟨t', f, R, e, k, r7⟩ : ∃ t' f R, rtFold cl n c = (t', f) :: R ∧ t'.okFold ∧ t'.ro = 7 := by
      unfold rtFold; split
      · obtain ⟨R, r⟩ := ch7_hd (cl := cl) (n := n) 0 ((n - 1) / 8); exact ⟨_, _, _, r, t7_ok a1 (by omega), rfl⟩
      · exact ⟨_, _, _, rfl, by simp only [Tg.okFold, p7, and_true]; omega, rfl⟩
    have v := (ct_fold (r := 255) (dm := 0) (by omega) (by omega) k).1
    refine ⟨((ct 255 0 t', t'.sd), f), by rw [r, e]; rfl, fun z => ?_, _, ?_, (List.take_of_length_le (by simp only [ckTop, List.length_map, List.length_range]; split_ifs <;> omega)).symm⟩
    · have := congrArg (fun t => (un t).ro) ((congrArg Prod.fst z).trans tc); simp only [v, q.1] at this; omega
    · rw [r]; simp only [tc, v, q.1, q.2.1, g.2.1, r7, if_true, Nat.reduceEqDiff, if_false, pt]; exact p
  refine ⟨_, e, ?_⟩; split
  · exact one 1 _ _ _ (by omega) (by omega) (by omega) (congrArg _ (if_pos ‹_›)) (kh7_pa (by omega) (by omega) (hH _ (by omega)) (by omega) (by omega))
  · exact one 3 _ _ _ (by omega) (by omega) (by omega) (congrArg _ (if_neg ‹_›)) (kh7_pa (by omega) (by omega) (show j / 2 = (fo x.2).k by omega ▸ (hz (zk (by omega))).1) (by omega) (by omega))
/-- ids: pay 1, null 2, mg 3, rl 4, ye 5, my 6; the seal, which is no child, has id 8, the first past the three id bits of children -/
def foSeal (i : ℕ) : Fo := if i = 3 then ⟨2, 356, 44, true⟩ else if i = 5 then ⟨4, 356, 44, true⟩ else if i = 6 then ⟨2, 364, 44, true⟩ else if i = 8 then ⟨1, 364, 44, false⟩ else ⟨1, 356, 44, true⟩
theorem foSeal_ok (i) : (foSeal i).ok := by unfold foSeal; split_ifs <;> decide +kernel
#print axioms fold_d2
#print axioms foSeal_ok
end RecursiveVerifier.Tag
