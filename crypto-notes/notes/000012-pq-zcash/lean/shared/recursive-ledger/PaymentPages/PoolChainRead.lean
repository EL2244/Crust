import PaymentPages.PageGround
import PaymentPages.PoolWordFacts
/-! LawL.page, the pool's half: what k reads on a chain. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat
variable (S : Setup) (k : Key)
def item (y : Got W4) : Item W4 := ⟨y.nt.cm S.o, (y.fp, y.nt.v.toNat, if y.j < 2 ^ 127 then y.text else []), 0⟩
/-- notes before ded -/
def notes0 (n : Nat) (x : Tx) : List (Got W4) := let P := (br S n).par
  let a := x.body.toList.flatMap fun b => ((DefaultFormat.all S.T.tab).flatMap (·.scan S.o P k.au k.vr b)).eraseDups.filter fun y =>
    y.nt.pk == (pakV S.o k.au k.vr y.j).pk S.o P && b.leaves.contains (y.nt.cm S.o)
  let m := (x.rows S).filterMap fun y => ((k.mint S y.1 y.2).filter fun _ => isMint y.2).map ({ · with fp := lfp S y.2 })
  (a ++ m).filter (·.nt.v != 0)
/-- all rows that k ever reads, oldest first -/
def allN : List Blk → List (Got W4) | [] => [] | b :: c => allN c ++ (txsOf S b).flatMap (notes0 S k c.length)
abbrev poolN (n : Nat) (x : Tx) : List (Got W4) := notes0 S k n { x with sec := none }
def mintN (n : Nat) (x : Tx) : List (Got W4) := (notes0 S k n x).drop (poolN S k n x).length
/-- owed by the lane's half: k's mint rows are mints of their block, each once -/
def Mints (c : List Blk) : Prop := ∀ b r, b :: r <:+ c → ∀ x ∈ (chOf S (b :: r)).head?, ((txsOf S b).flatMap (mintN S k r.length)).map (·.nt.cm S.o) <+~ x.2.map (mintCm S.o)
def hn (g : Got W4) : HN W4 := (pakV S.o k.au k.vr g.j, g.nt)
/-- calls of k's readers on body b -/
def readC (b : Body W4) : List (Safe.Call W4) := let o := S.o; let P := S.b0.par; (DefaultFormat.all S.T.tab).flatMap fun V =>
  PD.rdC o P V (V.s.key o k.vr 0 0) (fun j _ => some ((pakV o k.au k.vr j).pk o P)) k.vr b ++ chgC o P V.s k.au k.vr b
def chainC (F : Fam S.o S.b0.par S.Hs) (c : List Blk) : List (Safe.Call W4) :=
  (allN S k c).flatMap (fun g => (hn S k g).calls (F.N 0).sc (S.b0.par.x c.length + 1)) ++ (c.flatMap (bodies S)).flatMap (readC S k)
def relC1 {R : ChainCircuits.Reads W4} (F : Fam S.o S.b0.par S.Hs) (ρ : Rel R) (b : Body W4) : List (Safe.Call W4) := let o := S.o; let P := S.b0.par; let vr := ρ.c.view o ρ.sd
  devC (F.N ρ.t).sc.core (ρ.c.avk o S.b0.d ρ.sd) ρ.F.q ++ calls o P ρ.Y ρ.ys ρ.who ++ ρ.txt o P [b] ++ PD.rdC o P ρ.Y vr (fun _ _ => none) vr b
def toP (t : W4 × U × List W4) : To W4 := (t.1, t.2.1.toNat, t.2.2)
def goneP (c : List Blk) (b : Blk) (y : Tx × Box (net S)) : List (Item W4) := ((y.2.map (·.1)).filter (hit S k c b y.1)).filter (·.kind == 0)
variable {S k}
theorem ded_sub_P {α} {f : α → W4} : ∀ {l}, ded f l <+ l | [] => .slnil | _ :: _ => (filter_sublist.trans ded_sub_P).cons_cons _
theorem ded_eq {α} {f : α → W4} : ∀ {l}, (l.map f).Nodup → ded f l = l
  | [], _ => rfl
  | a :: l, h => by have h := nodup_cons.1 h; rw [ded, ded_eq h.2, filter_eq_self.2 fun x m => bne_iff_ne.2 fun e => h.1 (mem_map.2 ⟨x, m, e⟩)]
theorem notes_ded {n x} : notes S k n x = ded (·.nt.cm S.o) (notes0 S k n x) := rfl
theorem order_perm_P : ∀ f l, order S f l ~ l
  | 0, _ => .refl _
  | f + 1, l => by
    unfold order; split
    · next h => exact ((order_perm_P f _).cons _).trans (Lane.pick_perm h)
    · rfl
theorem notes_split {n x} : notes0 S k n x = poolN S k n x ++ mintN S k n x ∧ ∀ g ∈ mintN S k n x, g.nt.pk = (hn S k g).1.pk S.o S.b0.par := by
  have e : ∃ m, notes0 S k n x = poolN S k n x ++ m ∧ ∀ g ∈ m, g.nt.pk = (hn S k g).1.pk S.o S.b0.par := ⟨_, by simp only [notes0, Tx.rows, filter_append, Option.toList_none, flatMap_nil, filterMap_nil, filter_nil, append_nil]; rfl, fun g m => by
    obtain ⟨_, _, m⟩ := mem_filterMap.1 (mem_filter.1 m).1
    obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 m
    cases (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 q).1).1).1; rfl⟩
  obtain ⟨m, e, p⟩ := e; rw [mintN, e, drop_left]; exact ⟨rfl, p⟩
theorem subperm_flat {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x <+~ g x) → l.flatMap f <+~ l.flatMap g
  | [], _ => .refl _ | x :: _, h => (h x (.head _)).append (subperm_flat fun y m => h y (.tail _ m))
theorem txs_bodies (b) : (txsOf S b).flatMap (·.body.toList) <+~ bodies S b := by
  refine ((order_perm_P _ _).flatMap_right _).subperm.trans (Sublist.subperm ?_)
  simp only [flatMap_append, flatMap_map, Option.toList_some, Option.toList_none, ← map_eq_flatMap]
  rw [flatMap_eq_nil_iff.2 fun _ _ => rfl, append_nil]
  generalize bodies S b = l, (readB S.c _).1 = r
  induction l generalizing r with | nil => exact .slnil | cons a l i => cases r; exact nil_sublist _; exact (i _).cons₂ _
theorem chOf_suf {r} : ∀ {c}, r <:+ c → chOf S r <:+ chOf S c
  | [], h => by cases eq_nil_of_suffix_nil h; exact suffix_refl _
  | _ :: _, h => (suffix_cons_iff.1 h).elim (· ▸ suffix_refl _) fun h => (chOf_suf h).trans (suffix_cons ..)
theorem chOf_len_P : ∀ c, (chOf S c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (chOf_len_P c)
theorem mem_suf {α} {a : α} {l} (m : a ∈ l) : ∃ r, a :: r <:+ l := let ⟨s, t, e⟩ := append_of_mem m; ⟨t, s, e.symm⟩
theorem allN_suf {r} : ∀ {c}, r <:+ c → allN S k r ⊆ allN S k c
  | [], h => by cases eq_nil_of_suffix_nil h; exact Subset.refl _
  | _ :: _, h => (suffix_cons_iff.1 h).elim (· ▸ Subset.refl _) fun h => (allN_suf h).trans (subset_append_left ..)
theorem leafs_cons {x ch} : leafs S.o (x :: ch) = leafs S.o ch ++ (x.1.leaves ++ x.2.map (mintCm S.o)) := by simp [leafs, leavesM, Fam.mb]
/-- kind-0 items of a box -/
def k0 (y : Box (net S)) : List (Item W4) := (y.map (·.1)).filter (·.kind == 0)
theorem made_k0 {c b x} : (made S k c b x).filter (·.kind == 0) <+ (notes0 S k c.length x).map (item S) := by
  rw [made, filter_append, (filter_eq_nil_iff (l := map _ (filter _ (x.rows S)))).2 (forall_mem_map.2 fun _ _ => by dsimp only; split <;> decide), append_nil]
  exact filter_sublist.trans ((filter_sublist.trans ded_sub_P).map _)
theorem fold_sub {c b} : ∀ (p : List Tx) (y : Box (net S)), k0 (p.foldl (grow (N := net S) k c b) y) <+ k0 y ++ (p.flatMap (notes0 S k c.length)).map (item S)
  | [], _ => sublist_append_left ..
  | x :: p, y => by
    rw [foldl_cons, flatMap_cons, map_append, ← append_assoc]
    refine (fold_sub p _).trans (.append_right ?_ _)
    simp only [k0, grow, map_append, filter_append, map_map, Function.comp_def, map_id']
    exact ((filter_sublist.map _).filter _).append ((filter_sublist.filter _).trans made_k0)
theorem credit_sub : ∀ c, k0 (credit (N := net S) k 0 c) <+ (allN S k c).map (item S)
  | [] => by simp [k0, credit, allN]
  | b :: c => by rw [allN, map_append]; exact ((filter_sublist.map _).filter _).trans ((fold_sub _ _).trans ((credit_sub c).append_right _))
theorem zip_scanl {α β} {f : β → α → β} {y} : ∀ {l : List α} {z}, y ∈ l.zip (l.scanl f z) → ∃ p s, l = p ++ y.1 :: s ∧ y.2 = p.foldl f z
  | a :: l, z, h => by
    rw [scanl_cons, zip_cons_cons] at h
    obtain rfl | h := mem_cons.1 h; · exact ⟨[], l, rfl, rfl⟩
    obtain ⟨p, s, rfl, e⟩ := zip_scanl h; exact ⟨a :: p, s, rfl, e⟩
theorem box_sub {c b} {y : Tx × Box (net S)} (my : y ∈ walk (N := net S) k 0 c b) : y.1 ∈ txsOf S b ∧ ∃ l, k0 y.2 <+ l.map (item S) ∧ l ++ notes0 S k c.length y.1 <+ allN S k (b :: c) := by
  obtain ⟨p, s, e, u⟩ := zip_scanl my
  have e : txsOf S b = _ := e
  refine ⟨e ▸ mem_append_right _ (.head _), allN S k c ++ p.flatMap (notes0 S k c.length), ?_, ?_⟩
  · rw [u, map_append]; exact (fold_sub _ _).trans ((credit_sub c).append_right _)
  · rw [allN, e, flatMap_append, flatMap_cons, ← append_assoc, ← append_assoc]; exact sublist_append_left ..
variable {Sg : W4 × W4 → Prop} {D D2 : List (Safe.Call W4)} {BL : List (_root_.Lane.Cl Nat)} {Sh : List (Safe.Scr Bytes)} {c : List Blk}
section
variable (G : Ground S Sg D D2 BL Sh c)
include G
theorem Ground.cx : Cx S.o S.b0.par D := G.w.elim fun _ w => w.1
theorem mem_poolN {n x g} : g ∈ poolN S k n x ↔ (∃ b ∈ x.body, ∃ V ∈ DefaultFormat.all S.T.tab, g ∈ V.scan S.o S.b0.par k.au k.vr b) ∧ g.nt.v ≠ 0 := by
  simp only [notes0, ← G.par, scan_up, Tx.rows, Option.toList_none, flatMap_nil, filterMap_nil, append_nil, mem_filter, mem_flatMap, mem_eraseDups, Option.mem_toList, bne_iff_ne,
    Bool.and_eq_true, beq_iff_eq, contains_iff_mem]
  exact and_congr_left fun _ => exists_congr fun b => and_congr_right fun _ => ⟨(·.1), fun h => ⟨h, let ⟨_, _, h⟩ := h; Vs.scan_sound G.cx.ok.on h⟩⟩
theorem Ground.body {b t} (m : b ∈ c) (mt : t ∈ bodies S b) : t ∈ Safe.bodies ((chOf S c).map (·.1)) ∧ (t.cmF :: t.pairs.flatMap fun g => [g.1, g.2]).Nodup := by
  obtain ⟨r, s⟩ := mem_suf m
  have : t ∈ Safe.bodies ((chOf S c).map (·.1)) := mem_flatMap.2 ⟨_, mem_reverse.2 (mem_map_of_mem ((chOf_suf s).subset (.head _))), (G.blk b r s).2.2 _ rfl ▸ mt⟩
  obtain ⟨_, _, Z, zb, H, _⟩ := G.w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ this); exact ⟨this, (H.body z mz).1.nodup⟩
theorem allN_pk : ∀ {r}, ∀ g ∈ allN S k r, g.nt.pk = (hn S k g).1.pk S.o S.b0.par
  | _ :: _, g, m => (mem_append.1 m).elim (allN_pk g) fun m => let ⟨_, _, m⟩ := mem_flatMap.1 m
    (mem_append.1 (notes_split.1 ▸ m)).elim (fun m => let ⟨⟨_, _, _, _, h⟩, _⟩ := (mem_poolN G).1 m; (Vs.scan_sound G.cx.ok.on h).1) (notes_split.2 g)
variable (la : Lawful S.o S.T) (mi : Mints S k c) (kc : chainC S k G.F c ⊆ D)
include la mi kc
theorem blk_leafs {b r} (s : b :: r <:+ c) : ∀ x ∈ (chOf S (b :: r)).head?, ((txsOf S b).flatMap (notes0 S k r.length)).map (·.nt.cm S.o) <+~ x.1.leaves ++ x.2.map (mintCm S.o) := fun x e => by
  rw [flatMap_congr fun _ _ => notes_split.1]
  refine (((flatMap_append_perm ..).symm.map _).subperm).trans (map_append ▸ Subperm.append ?_ (mi b r s x e))
  have : x.1.leaves = (bodies S b).flatMap (·.leaves) := by rw [← (G.blk b r s).2.2 x e, flatMap_map]; rfl
  rw [this, map_flatMap]
  refine .trans (subperm_flat fun t mt => ?_) (flatMap_assoc ▸ Safe.subperm_flatMap Body.leaves (txs_bodies (S := S) b))
  refine subperm_of_subset (Nodup.map_on (fun g m g' m' e => ?_) ?_) fun _ m => ?_
  · obtain ⟨⟨u, a, V, mv, h⟩, -⟩ := (mem_poolN G).1 m; obtain ⟨⟨_, a', V', mv', h'⟩, -⟩ := (mem_poolN G).1 m'
    cases a.symm.trans a'
    have mu := (txs_bodies b).subset (mem_flatMap.2 ⟨t, mt, Option.mem_toList.2 a⟩); have mb := s.subset (.head _)
    exact scan_one G.cx (G.body mb mu).2 (la.one V mv V' mv') (fun X q _ z => kc (mem_append_right _ (mem_flatMap.2 ⟨u, mem_flatMap.2 ⟨b, mb, mu⟩, mem_flatMap.2 ⟨X,
      (cons_subset.2 ⟨mv, cons_subset.2 ⟨mv', nil_subset _⟩⟩ : [V, V'] ⊆ _) q, z⟩⟩))) h h' e
  · obtain ⟨_, _ | u, _⟩ := t; · exact .nil
    simp only [notes0, Tx.rows, Option.toList_none, Option.toList_some, flatMap_nil, filterMap_nil, append_nil, flatMap_singleton]
    exact ((nodup_eraseDups ..).filter _).filter _
  · obtain ⟨g, q, rfl⟩ := mem_map.1 m
    obtain ⟨⟨u, a, V, _, h⟩, -⟩ := (mem_poolN G).1 q
    exact mem_flatMap.2 ⟨u, Option.mem_toList.2 a, (Vs.scan_sound G.cx.ok.on h).2⟩
theorem all_leafs : ∀ {r}, r <:+ c → (allN S k r).map (·.nt.cm S.o) <+~ leafs S.o (chOf S r)
  | [], _ => nil_subperm
  | b :: r, s => by rw [allN, map_append, chOf, leafs_cons]; exact (all_leafs ((suffix_cons ..).trans s)).append (blk_leafs G la mi kc s _ rfl)
omit la mi in
theorem hn_calls {g} (m : g ∈ allN S k c) : (hn S k g).calls (G.F.N 0).sc (S.b0.par.x (chOf S c).length + 1) ⊆ D := fun _ q => kc (mem_append_left _ (mem_flatMap.2 ⟨g, m, chOf_len_P c ▸ q⟩))
omit la mi in
theorem cmOnce {g} (m : g ∈ allN S k c) : (leafs S.o (chOf S c)).count (g.nt.cm S.o) ≤ 1 :=
  (G.w.words (Lg := []) (Hn := [hn S k g]) (forall_mem_singleton.2 ⟨allN_pk G g m, hn_calls G kc m⟩) nofun (Nat.lt_succ_self _)).cmOnce _ (.head _)
theorem all_nodup : ((allN S k c).map (·.nt.cm S.o)).Nodup := nodup_iff_count_le_one.2 fun w => by
  by_cases m : w ∈ (allN S k c).map (·.nt.cm S.o)
  · obtain ⟨g, q, rfl⟩ := mem_map.1 m; exact Nat.le_trans ((all_leafs G la mi kc (suffix_refl _)).count_le _) (cmOnce G kc q)
  · rw [count_eq_zero.2 m]; exact Nat.zero_le _
/-- a row whose nullifier a body of the chain shows -/
theorem nf_spent {g a t} (m : g ∈ allN S k c) (ma : a ∈ c) (mt : t ∈ bodies S a) (h : nfIn S k g [t] = true) : g.nt.cm S.o ∈ leafs S.o (chOf S c).tail ∧
    ∀ p, Ran S.o S.b0.par D p → p.2.hd.m S.o S.b0.par = t.m S.o S.b0.par → (p.2.display S.o S.b0.par).rest = 0 → g.nt ∈ p.2.acts true := by
  simp only [nfIn, hitK, map_cons, map_nil, flatten_cons, flatten_nil, append_nil, any_cons, any_nil, Bool.or_false, Bool.and_eq_true, any_eq_true, beq_iff_eq] at h
  obtain ⟨_, u, mu, e⟩ := h; obtain ⟨_, w⟩ := G.w
  exact w.spent (x := hn S k g) (allN_pk G g m) (hn_calls G kc m) ((all_leafs G la mi kc (suffix_refl _)).subset (mem_map_of_mem m)) (G.body ma mt).1 mu e
end
/-- FRESH: a row of this tx (mints too) is unspent below and is not yet in the box -/
theorem fresh {b} (G : Ground S Sg D D2 BL Sh (b :: c)) (la : Lawful S.o S.T) (mi : Mints S k (b :: c)) (kc : chainC S k G.F (b :: c) ⊆ D) {y : Tx × Box (net S)}
    (my : y ∈ walk (N := net S) k 0 c b) : ∀ g ∈ notes0 S k c.length y.1, nfIn S k g (c.flatMap (bodies S)) = false ∧ ∀ e ∈ y.2, e.1.kind = 0 → e.1.id ≠ g.nt.cm S.o := fun g m => by
  obtain ⟨mx, l, s, u⟩ := box_sub my
  have m1 := mem_flatMap.2 ⟨_, mx, m⟩; have m0 : g ∈ allN S k (b :: c) := mem_append_right _ m1
  refine ⟨Bool.eq_false_iff.2 fun h => ?_, fun e me z q => ?_⟩
  · obtain ⟨_, mt, h⟩ := any_eq_true.1 h
    rw [flatten_singleton] at mt; obtain ⟨t, q, rfl⟩ := mem_map.1 mt; obtain ⟨a, ma, mt⟩ := mem_flatMap.1 q
    have p := count_pos_iff.2 (nf_spent G la mi kc m0 (.tail _ ma) mt (any_eq_true.2 ⟨_, .head _, h⟩)).1
    have q := count_pos_iff.2 ((blk_leafs G la mi kc (suffix_refl _) _ rfl).subset (mem_map_of_mem m1))
    have := cmOnce G kc m0; rw [chOf, leafs_cons, count_append] at this; rw [chOf, tail_cons] at p; omega
  · obtain ⟨g', m', e'⟩ := mem_map.1 (s.subset (mem_filter.2 ⟨mem_map_of_mem me, beq_iff_eq.2 z⟩))
    have := (all_nodup G la mi kc).sublist (u.map _); rw [map_append] at this
    exact (nodup_append.1 this).2.2 _ (mem_map_of_mem m') _ (mem_map_of_mem m) ((congrArg Item.id e').trans q)
/-- on a Ground, ded drops nothing -/
theorem notes_eq {b} (G : Ground S Sg D D2 BL Sh (b :: c)) (la : Lawful S.o S.T) (mi : Mints S k (b :: c)) (kc : chainC S k G.F (b :: c) ⊆ D) {y : Tx × Box (net S)}
    (my : y ∈ walk (N := net S) k 0 c b) : ((notes0 S k c.length y.1).map (·.nt.cm S.o)).Nodup ∧ notes S k c.length y.1 = poolN S k c.length y.1 ++ mintN S k c.length y.1 ∧
      notes S k c.length { y.1 with sec := none } = poolN S k c.length y.1 := by
  obtain ⟨_, l, _, u⟩ := box_sub my
  have n := (all_nodup G la mi kc).sublist (((sublist_append_right ..).trans u).map _)
  exact ⟨n, (ded_eq n).trans notes_split.1, ded_eq (n.sublist (Sublist.map _ (notes_split.1 ▸ sublist_append_left ..)))⟩
theorem mint_fresh {b} (G : Ground S Sg D D2 BL Sh (b :: c)) (la : Lawful S.o S.T) (mi : Mints S k (b :: c)) (kc : chainC S k G.F (b :: c) ⊆ D) {y : Tx × Box (net S)}
    (my : y ∈ walk (N := net S) k 0 c b) {g} (m : g ∈ mintN S k c.length y.1) : nfIn S k g (c.flatMap (bodies S)) = false ∧ ∀ e ∈ y.2, e.1.kind = 0 → e.1.id ≠ g.nt.cm S.o :=
  fresh G la mi kc my g (mem_of_mem_drop m)
theorem row_id {F g} (kc : chainC S k F c ⊆ D) (m : g ∈ allN S k c) : Safe.noteC S.o g.nt ⊆ D ∧ ∃ x ∈ D, g.nt.cm S.o = S.o.H x.1 x.2 :=
  have h : Safe.noteC S.o g.nt ⊆ D := fun _ q => kc (mem_append_left _ (mem_flatMap.2 ⟨g, m, mem_append_left _ (mem_append_left _ ((mem_cons.1 q).elim (· ▸ .head _) fun q => mem_singleton.1 q ▸ .tail _ (.head _)))⟩))
  ⟨h, _, h (.head _), rfl⟩
theorem rd_tg {V : Vs W4} {ik pk vr b} : Tg (PD.rdC S.o S.b0.par V ik pk vr b) := Tg_flat fun _ => by unfold PS.gotC; tg
theorem chain_tg {F : Fam S.o S.b0.par S.Hs} (t : ∀ t, (F.N t).sc.core.Tg) : Tg (chainC S k F c) :=
  Tg_app.2 ⟨Tg_flat fun _ => Tg_app.2 ⟨by unfold openC keyC cmC; tg, Tg_flat fun _ => (t 0).nf _ _⟩, Tg_flat fun _ => Tg_flat fun _ => Tg_app.2 ⟨rd_tg, by unfold chgC Safe.noteC cmC; tg⟩⟩
theorem rel_tg {F : Fam S.o S.b0.par S.Hs} (t : ∀ t, (F.N t).sc.core.Tg) {R} {ρ : Rel R} {b} : Tg (relC1 S F ρ b) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨devC_tg (t _).a _ _, Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩⟩, Tg_flat fun _ => by tg⟩, rd_tg⟩
variable {b F} (kc : chainC S k F (b :: c) ⊆ D) {y : Tx × Box (net S)} (my : y ∈ walk (N := net S) k 0 c b)
include kc my
theorem new_id {g} (m : g ∈ notes0 S k c.length y.1) : ∃ x ∈ D, g.nt.cm S.o = S.o.H x.1 x.2 := (row_id kc (mem_append_right _ (mem_flatMap.2 ⟨_, (box_sub my).1, m⟩))).2
theorem box_id {e} (m : e ∈ y.2) (z : e.1.kind = 0) : ∃ x ∈ D, e.1.id = S.o.H x.1 x.2 := by
  obtain ⟨_, l, s, u⟩ := box_sub my
  obtain ⟨g, m', e'⟩ := mem_map.1 (s.subset (mem_filter.2 ⟨mem_map_of_mem m, beq_iff_eq.2 z⟩))
  exact e' ▸ (row_id kc (u.subset (mem_append_left _ m'))).2
end LedgerRules.HushGames.OnceLinks
