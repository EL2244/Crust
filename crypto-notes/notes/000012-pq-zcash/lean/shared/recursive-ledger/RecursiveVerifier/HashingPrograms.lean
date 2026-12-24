import RecursiveVerifier.TaggedLayout
/-! The hashing as programs on single calls (answers = output blocks): a run gives the steps of Ex. Keys are parameters; only the side bit of a node's key is read. -/
set_option linter.deprecated false
namespace RecursiveVerifier.Tag
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell w8 part)
def one (z : In) : OP In Out D := .ask z fun y => .ret y.lo
theorem one_run {B z d} (h : (one z).Runs B d) : ∃ y, B (z, y) ∧ d = y.lo := by cases h with | ask m r => cases r; exact ⟨_, m, rfl⟩
/-- message words of a transcript call; of the first segment; its calls -/
def nwd (g : Tg) : ℕ := g.ln / 8 - if g.bk = 0 then 4 else 0
def len : List (Tg × Bool × Bool) → ℕ | [] => 0 | a :: L => nwd a.1 + if a.2.1 then 0 else len L
def cnt : List (Tg × Bool × Bool) → ℕ | [] => 0 | a :: L => 1 + if a.2.1 then 0 else cnt L
def tz (r dm : ℕ) (kt : ℕ → D) (g : Tg) (v : D) (u : List K) : In := if g.bk = 0 then ⟨kt g.cl, ct r dm g, v, .of (u.getD · 0) 0⟩ else ⟨v, ct r dm g, .of (u.getD · 0) 0, .of (u.getD · 0) 4⟩
/-- absorbs one segment: its calls, the last call and its output -/
def ab (r dm : ℕ) (kt : ℕ → D) : List (Tg × Bool × Bool) → D → List K → OP In Out (Option (List In × In × Out))
  | [], _, _ => .ret none
  | a :: L, v, m => let z := tz r dm kt a.1 v (m.take (nwd a.1))
    .ask z fun y => if a.2.1 then .ret (some ([z], z, y)) else (ab r dm kt L y.lo (m.drop (nwd a.1))).bind fun o => .ret (o.map fun o => (z :: o.1, o.2))
/-- output blocks 1..n of the call z -/
def sq (z : In) : ℕ → OP In Out (List Out)
  | 0 => .ret []
  | n + 1 => (sq z n).bind fun l => .ask (xt z (n + 1)) fun y => .ret (l ++ [y])
theorem sq_run {B z y c} (a : Agree B z y c) : ∀ n l, n < 256 → (sq z n).Runs B l → l = (List.range n).map fun j => c (.ofNat _ (j + 1))
  | 0, _, _, h => by cases h; rfl
  | n + 1, l, u, h => by
    obtain ⟨k, p, q⟩ := OP.runs_bind.1 h
    cases q with | ask m r =>
    cases r; have e : (Fin.ofNat 257 (n + 1)).1 = n + 1 := Nat.mod_eq_of_lt (by omega)
    rw [List.range_succ, List.map_append, ← sq_run a n k (by omega) p, List.map_singleton, a.2 _ (by omega) _ (by rwa [e])]
def Sh.okShape (s : Sh) : Prop := (∀ a ∈ s.cs, (a.1.fl % 2 = 1 ↔ a.1.bk = 0) ∧ (a.1.bk = 0 → 32 ≤ a.1.ln)) ∧ ∀ a ∈ s.cs.head?, a.1.bk = 0
instance (s : Sh) : Decidable s.okShape := by unfold Sh.okShape; infer_instance
theorem sh_okShape : shZ.okShape ∧ shS.okShape := by decide +kernel
namespace Sh
variable (s : Sh) (r l : ℕ) (k0 kr : D) (kn : ℕ → Bool → D) (X : ℕ → ℕ) (m : ℕ → ℕ → K) (sb : ℕ → ℕ → D)
/-- query j at position X j: leaf words m j (the index word at place w, zeros behind it), siblings sb j -/
def lfP (j : ℕ) : ℕ → OP In Out D
  | 0 => one ⟨k0, ct r s.dm (s.tL l (X j) 0), .of (m j) 0, .of (m j) 4⟩
  | b + 1 => (lfP j b).bind fun c => one ⟨c, ct r s.dm (s.tL l (X j) (b + 1)), .of (m j) (8 * (b + 1)), .of (m j) (8 * (b + 1) + 4)⟩
def pair (k t : D) (b : Bool) (c u : D) : In := ⟨k, t, if b then u else c, if b then c else u⟩
def ndP (j : ℕ) : ℕ → OP In Out D
  | 0 => s.lfP r l k0 X m j (s.w l / 8)
  | h + 1 => (ndP j h).bind fun c => one (pair (kn (h + 1) ((X j).testBit (h + 1))) (ct r s.dm (tN l (X j) (h + 1))) ((X j).testBit h) c (sb j h))
def tpP (j : ℕ) (v : D) : OP In Out D := (s.ndP r l k0 kn X m sb j (s.d l - 1)).bind fun c => one (pair v (ct r s.dm (s.tC l j)) ((X j).testBit (s.d l - 1)) c (sb j (s.d l - 1)))
def chP (a : ℕ) : ℕ → OP In Out D
  | 0 => s.tpP r l k0 kn X m sb a kr
  | k + 1 => (chP a k).bind (s.tpP r l k0 kn X m sb (a + (k + 1)))
def prP : ℕ → ℕ → ℕ → Bool → OP In Out D
  | 0, a, _, _ => s.chP r l k0 kr kn X m sb (16 * a) (min (16 * a + 15) (s.t l - 1) - 16 * a)
  | k + 1, a, n, f => if n ≤ 2 ^ k then prP k a n f else (prP k a (2 ^ k) false).bind fun u => (prP k (a + 2 ^ k) (n - 2 ^ k) false).bind fun v => one ⟨kr, ct r s.dm (tP l (2 ^ k) a f), u, v⟩
/-- the root that t openings give -/
def rtP : OP In Out D := s.prP r l k0 kr kn X m sb 4 0 ((s.t l + 15) / 16) true
end Sh
variable {Y : Type} {sh : Y → Sh} {ok : ∀ x, (sh x).ok} {dm : ∀ x y, (sh x).dm = (sh y).dm → x = y} {r : ℕ} {hr : r < 256} {key : D} {B : In × Out → Prop} {x : Y}
local notation "N" => builtIop sh ok dm hr key
local notation "s" => sh x
theorem wz_tz {g : Tg} (a : r < 256) {d} (b : d < 256) (h : g.ok) (f : g.fl % 2 = 1 ↔ g.bk = 0) (q : g.bk = 0 → 32 ≤ g.ln) (kt v) {u : List K} (l : u.length = nwd g) : wz (tz r d kt g v u) = u := by
  have c : (tz r d kt g v u).ct = ct r d g := by unfold tz; split <;> rfl
  have e := (ct_ok a b h).1 false; have e1 : (ct r d g).d.toNat % 2 ^ 32 = g.ln := congrArg Tg.ln e; have e2 : (ct r d g).d.toNat / 2 ^ 32 = g.fl := congrArg Tg.fl e
  have n := h.2.2.2.1
  rw [wz, c, e1, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, e2]; simp only [f, decide_eq_true_eq]; unfold tz; unfold nwd at l
  split_ifs at l ⊢ with z
  · have := q z; have t := TowerProofs.BlakeCipher.take_of (n := u.length) (m := u) (by omega) le_rfl
    rw [List.take_length, List.take_append_of_le_length (by show _ ≤ 4; omega)] at t
    rw [List.drop_take, ← l]; exact t
  · rw [List.drop_zero, ← Nat.sub_zero (g.ln / 8), ← l]; exact (TowerProofs.BlakeCipher.take_of (by omega) le_rfl).trans List.take_length
theorem ab_seg (o2 : (s).okShape) (kt) : ∀ L i v m o z y, (s).cs.drop i = L → m.length = len L → (ab r (s).dm kt L v m).Runs B (some (o, z, y)) → (N).Seg B x i v o z y ∧ wds o = m ∧ o.length = cnt L
  | [], _, _, _, _, _, _, _, _, h => by cases h
  | a :: L, i, v, m, o, z, y, e, l, h => by
    have p : i < (s).cs.length := by_contra fun n => by rw [List.drop_of_length_le (by omega)] at e; cases e
    rw [List.drop_eq_getElem_cons p] at e; obtain ⟨rfl, e'⟩ := List.cons.inj e
    have u := List.getElem_mem p; have w := o2.1 _ u
    have k : (N).Lk x i v (tz r (s).dm kt (s).cs[i].1 v (m.take (nwd (s).cs[i].1))) := lk p (by unfold tz; split <;> rfl) (by rintro rfl; exact o2.2 _ (by simp [List.head?_eq_getElem?, p])) (by unfold tz; split <;> rfl)
    have en : (N).en x i = (s).cs[i].2.1 := by simp only [List.getD_eq_getElem _ _ p]
    rw [len] at l
    have t := wz_tz hr (ok x).1 ((ok x).2.1 _ u).1 w.1 w.2 kt v (u := m.take (nwd (s).cs[i].1)) (by rw [List.length_take]; omega)
    cases h with | ask c h =>
    rw [cnt]; split_ifs at h l ⊢ with f
    · cases h; exact ⟨.last k (en.trans f) c, by rw [wds, List.flatMap_singleton, t, List.take_of_length_le (by omega)], rfl⟩
    · obtain ⟨q, h', g⟩ := OP.runs_bind.1 h
      obtain _ | ⟨o', z', y'⟩ := q <;> cases g
      obtain ⟨a1, a2, a3⟩ := ab_seg o2 kt L (i + 1) _ _ _ _ _ e' (by rw [List.length_drop]; omega) h'
      exact ⟨.more k (en.trans (by simpa using f)) c a1, by rw [wds, List.flatMap_cons, t, ← wds, a2, List.take_append_drop], by rw [List.length_cons, a3, add_comm]⟩
variable {l : ℕ} {k0 kr : D} {kn : ℕ → Bool → D} {X : ℕ → ℕ} {m : ℕ → ℕ → K} {sb : ℕ → ℕ → D} (hl : l < 8 ∧ (sh x).w l < 128 ∧ (sh x).d l < 32 ∧ (sh x).t l ≤ 256)
  (hk : ∀ h b, (kn h b).a.getLsbD 0 = b) (hX : ∀ j < (sh x).t l, X j / 2 ^ (sh x).d l = j ∧ (m j ((sh x).w l)).getLsbD 0 = (X j).testBit 0) {j : ℕ} (hj : j < (sh x).t l)
theorem w8_of (f : ℕ → K) (c t o) : w8 ⟨c, t, .of f o, .of f (o + 4)⟩ = (List.range 8).map fun i => f (o + i) := rfl
include hl hX hj
theorem hl' : l < 8 ∧ (s).w l < 128 ∧ (s).d l < 32 ∧ (s).t l ≤ 256 ∧ X j / 2 ^ (s).d l < (s).t l := ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, (hX j hj).1.symm ▸ hj⟩
theorem lf_run : ∀ b d, b ≤ (s).w l / 8 → ((s).lfP r l k0 X m j b).Runs B d → (N).Pa B (mp r (s).dm ((s).lf l (X j) b)) ((List.range (8 * (b + 1))).map (m j)) d := by
  have sd : ∀ b c t, b = (s).w l / 8 → ((w8 ⟨c, t, .of (m j) (8 * b), .of (m j) (8 * b + 4)⟩).getD ((s).w l % 8) 0).getLsbD 0 = (X j).testBit 0 := fun b c t e => by
    rw [w8_of, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, e, Nat.div_add_mod]; exact (hX j hj).2
  intro b; induction b with
  | zero => intro d _ h; obtain ⟨y, c, rfl⟩ := one_run h; exact pa_leaf0 (hl' hl hX hj) rfl (sd 0 _ _) c
  | succ b ih =>
    intro d u h; obtain ⟨v, p, h⟩ := OP.runs_bind.1 h; obtain ⟨y, c, rfl⟩ := one_run h
    rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    exact pa_leaf (hl' hl hX hj) u rfl (sd _ _ _) c (ih v (by omega) p)
include hk
theorem nd_run : ∀ h d, h < 32 → ((s).ndP r l k0 kn X m sb j h).Runs B d → (N).Pa B (mp r (s).dm ((s).nd l (X j) h)) ((List.range (8 * ((s).w l / 8 + 1))).map (m j)) d
  | 0, d, _, p => lf_run hl hX hj _ d le_rfl p
  | h + 1, d, u, p => by
    obtain ⟨v, p', q⟩ := OP.runs_bind.1 p; obtain ⟨y, c, rfl⟩ := one_run q
    exact pa_node (hl' hl hX hj) u rfl (hk _ _) c (by have := nd_run h v (by omega) p'; unfold Sh.pair; split <;> exact this)
theorem ch_run {a} : ∀ k d, a ≤ j → j ≤ a + k → a + k < (s).t l → ((s).chP r l k0 kr kn X m sb a k).Runs B d → (N).Pa B (mp r (s).dm ((s).ch l (X j) (a + k - j))) ((List.range (8 * ((s).w l / 8 + 1))).map (m j)) d := by
  have tp : ∀ v d, ((s).tpP r l k0 kn X m sb j v).Runs B d → (N).Pa B (mp r (s).dm ((s).ch l (X j) 0)) ((List.range (8 * ((s).w l / 8 + 1))).map (m j)) d := fun v d p => by
    obtain ⟨v, p', q⟩ := OP.runs_bind.1 p; obtain ⟨y, c, rfl⟩ := one_run q
    exact pa_top (hl' hl hX hj) (by rw [(hX j hj).1]; rfl) c (by have := nd_run (ok := ok) (dm := dm) (hr := hr) (key := key) hl hk hX hj _ v (by omega) p'; unfold Sh.pair; split <;> exact this)
  intro k; induction k with
  | zero => intro d u v _ p; obtain rfl : a = j := by omega
            rw [add_zero, Nat.sub_self]; exact tp _ _ p
  | succ k ih =>
    intro d u v w p; obtain ⟨e, p', q⟩ := OP.runs_bind.1 p
    by_cases t : j = a + (k + 1)
    · rw [← t] at q ⊢; rw [Nat.sub_self]; exact tp _ _ q
    obtain ⟨_, _, q'⟩ := OP.runs_bind.1 q; obtain ⟨y, c, rfl⟩ := one_run q'
    have g : X j / 2 ^ (s).d l + (a + k - j + 1) = a + (k + 1) := by rw [(hX j hj).1]; omega
    rw [show a + (k + 1) - j = a + k - j + 1 by omega]
    exact pa_chain (hl' hl hX hj) (by omega) (by rw [g]; rfl) c (ih e u (by omega) (by omega) p')
theorem pr_run : ∀ k a n f d, k ≤ 4 → n ≤ 2 ^ k → a ≤ j / 16 → j / 16 < a + n → ((s).prP r l k0 kr kn X m sb k a n f).Runs B d →
    (N).Pa B (mp r (s).dm ((s).pr l (X j) k a n f)) ((List.range (8 * ((s).w l / 8 + 1))).map (m j)) d
  | 0, a, n, f, d, _, u, v, w, p => by
    rw [Sh.pr, show (s).up l (X j) = 16 * a + (min (16 * a + 15) ((s).t l - 1) - 16 * a) - j by rw [Sh.up, (hX j hj).1]; omega]
    exact ch_run hl hk hX hj _ d (by omega) (by omega) (by omega) p
  | k + 1, a, n, f, d, t, u, v, w, p => by
    have := pow_succ 2 k
    rw [Sh.prP] at p; split_ifs at p with o
    · rw [Sh.pr, if_pos o]; exact pr_run k a n f d (by omega) o v w p
    obtain ⟨e, p', q⟩ := OP.runs_bind.1 p; obtain ⟨g, q', z⟩ := OP.runs_bind.1 q; obtain ⟨y, c, rfl⟩ := one_run z
    refine pa_par (hl' hl hX hj) (by omega) (by omega) (by omega) rfl c ?_
    rw [(hX j hj).1]; split
    exacts [pr_run k _ _ _ e (by omega) le_rfl v ‹_› p', pr_run k _ _ _ g (by omega) (by omega) (by omega) (by omega) q']
/-- if the t openings give the root that the transcript call z holds, each column is opened -/
theorem rt_run {i} {z : In} (a : i < (s).cs.length) (c : z.ct = ct r (s).dm (s).cs[i].1) (p : ((s).rtP r l k0 kr kn X m sb).Runs B z.m1) : (N).Opn B x l z (X j) ((List.range ((s).w l)).map (m j)) := by
  have := opn (hl' hl hX hj) a c (pr_run (ok := ok) (dm := dm) (hr := hr) (key := key) hl hk hX hj 4 0 _ true _ le_rfl (by omega) (by omega) (by omega) p)
  rwa [← List.map_take, List.take_range, min_eq_left (by omega)] at this
#print axioms ab_seg
#print axioms sq_run
#print axioms rt_run
end RecursiveVerifier.Tag
