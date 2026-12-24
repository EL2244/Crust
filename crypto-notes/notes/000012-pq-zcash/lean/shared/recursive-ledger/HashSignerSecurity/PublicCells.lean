import HashSignerSecurity.Descent
/-! Key and signature are read off the table, and only off its public cells and the selected secrets. -/
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits
open ChainSigSet (kL ad)
open WordSigSet (L Lay Sig Sec lo flat keyI msgI one tg digit cut slack cval draw adW adF leafF digit3)
variable (c : Cf) (S : WordSigSet.Set) (k : List K → Dg) (V : Addr → Dg) (Z : Sc → L K)
/-- V is the table of k and of the secrets z, named by Z -/
structure Tab (z : Sec) : Prop where
  k : ∀ T, ok S T → k (enc c T (ms S V Z T)) = V T
  w : ∀ l b, ok S (.lf l b) → z.w l b = (List.range S.v).map fun i => Z (.st l b i)
  f : ∀ ib i b, ok S (.fn ib i 0 b) → z.f ib i b = Z (.fs ib i b)
def zOf : Sec := ⟨fun l b => (List.range S.v).map fun i => Z (.st l b i), fun ib i b => Z (.fs ib i b)⟩
def au (f : ℕ → List Bool → Addr) : ℕ → ℕ → List Bool → List (L K)
  | n + 1, j, b :: bs => lo (V (f j ((!b) :: bs))) :: au f n (j + 1) bs
  | _, _, _ => []
def sL : List ℕ → List Bool → Option (List (Lay K))
  | [], _ => some []
  | h :: r, bs => (gs S V r.length bs).bind fun t => (sL r (bs.drop h)).map
      (⟨t, (List.range S.v).map fun i => cv V Z (xc r.length bs i (dgt S V r.length bs i)), au V (.nd r.length) h 0 bs⟩ :: ·)
/-- ib = index, f i = leaf of tree i -/
def sT (p r : Dg) (ib : List Bool) (f : ℕ → List Bool) : Option (Sig K) :=
  (sL S V Z S.hs.reverse ib).map (⟨p, r, (List.range S.k).map fun i => (Z (.fs ib i (f i)), au V (.fn ib i) S.a 0 (f i)), ·⟩)
variable {c S k V Z}
theorem gs_congr {V'} (h : ∀ T, ¬ hid S V (.inl T) → V' T = V T) : gs S V' = gs S V ∧ dgt S V' = dgt S V := by
  have : ∀ l b t, V' (.dg l b t) = V (.dg l b t) := fun _ _ _ => h _ id
  constructor <;> funext l b <;> simp only [gs, dgt, this]
theorem sT_congr {V' Z' p r ib f} (h : ∀ T, ¬ hid S V (.inl T) → V' T = V T) (g : ∀ s, ¬ hid S V (.inr s) ∨ (∃ i < S.k, s = .fs ib i (f i)) → Z' s = Z s) : sT S V' Z' p r ib f = sT S V Z p r ib f := by
  have a : ∀ G : ℕ → List Bool → Addr, (∀ j b, ¬ hid S V (.inl (G j b))) → ∀ n j b, au V' G n j b = au V G n j b := fun G u n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => intro j b; cases b; rfl; rw [au, au, ih, h _ (u _ _)]
  have x : ∀ l b i, cv V' Z' (xc l b i (dgt S V l b i)) = cv V Z (xc l b i (dgt S V l b i)) := fun l b i => by
    have : ¬ hid S V (xc l b i (dgt S V l b i)) := mt (hid_xc (digit3 ..)).1 (Nat.lt_irrefl _)
    cases e : xc l b i (dgt S V l b i) <;> rw [e] at this
    exacts [congrArg lo (h _ this), g _ (.inl this)]
  have b : ∀ l bs, sL S V' Z' l bs = sL S V Z l bs := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons _ l ih => intro _; simp only [sL, gs_congr h, ih, x, a (.nd l.length) fun _ _ => id]
  rw [sT, sT, b, List.map_congr_left fun i m => by rw [g _ (.inr ⟨i, List.mem_range.1 m, rfl⟩), a _ fun _ _ => id]]
variable (F : Fit S) {z : Sec} (B : Tab c S k V Z z)
include B
theorem vals_tab {l b f} (o : ok S (.lf l b)) (h : ∀ i, f i ≤ 3) : vals c k z l b f = (List.range S.v).map fun i => cv V Z (xc l b i (f i)) :=
  List.ext_getElem (by simp [vals, B.w _ _ o]) fun i _ x => by
    have x : i < S.v := by simpa using x
    have q := fun p u => congrArg lo (B.k (.ch l b i p) ⟨o.1, o.2, x, u⟩)
    have q2 : cval (step c k l b · · (tg i)) (Z (.st l b i)) 2 = _ := q 2 (by omega)
    have q1 : cval (step c k l b · · (tg i)) (Z (.st l b i)) 1 = _ := (congrArg (step c k l b true false (tg i)) q2).trans (q 1 (by omega))
    have q0 : cval (step c k l b · · (tg i)) (Z (.st l b i)) 0 = _ := (congrArg (step c k l b false false (tg i)) q1).trans (q 0 (by omega))
    simp only [vals, B.w _ _ o, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
    have := h i; rcases e : f i with _ | _ | _ | _ | _
    exacts [q0, q1, q2, rfl, by omega]
theorem node_tab {adr leaf n} {G : ℕ → List Bool → Addr} (o : ∀ j b, j + List.length b = n → ok S (G j b)) (y : ∀ b, List.length b = n → leaf b = enc c (G 0 b) (ms S V Z (G 0 b)))
    (g : ∀ j b, enc c (G (j + 1) b) (ms S V Z (G (j + 1) b)) = (adr (j + 1) b).1 :: (adr (j + 1) b).2 :: flat ((duo (G j) b).map (cv V Z))) :
    (∀ j b, j + b.length = n → node k adr leaf j b = enc c (G j b) (ms S V Z (G j b))) ∧ ∀ m j b, j + b.length = n → auth k adr leaf m j b = au V G m j b := by
  have a : ∀ j b, j + b.length = n → node k adr leaf j b = enc c (G j b) (ms S V Z (G j b)) := fun j => by
    induction j with
    | zero => exact fun b e => y b (by omega)
    | succ j ih => intro b e; rw [node, ih _ (by simp; omega), ih _ (by simp; omega), th, th, B.k _ (o _ _ (by simp; omega)), B.k _ (o _ _ (by simp; omega)), g]; rfl
  refine ⟨a, fun m => ?_⟩
  induction m with
  | zero => exact fun _ _ _ => rfl
  | succ m ih => intro j b e; cases b; rfl; rw [auth, au, a _ _ (by exact e), th, B.k _ (o _ _ (by exact e)), ih _ _ (by simp at e; omega)]
theorem nodeW {l} (h : l < S.hs.length) : (∀ j b, j + b.length = nl S l → node k (adW c l) (leafW c k z l) j b = enc c (.nd l j b) (ms S V Z (.nd l j b))) ∧
    ∀ m j b, j + b.length = nl S l → auth k (adW c l) (leafW c k z l) m j b = au V (.nd l) m j b :=
  node_tab B (fun _ _ e => ⟨h, e⟩) (fun b e => by
    have := B.k (.lf l b) ⟨h, e⟩
    simp only [leafW, two, one, vals_tab B (f := fun _ => 0) ⟨h, e⟩ (by simp), (flat_cut 39 _).1, (flat_cut 39 _).2, enc, ms, kids, tl, hd, List.append_nil, List.map_cons, List.map_take, List.map_drop, endsA, List.map_map, th] at this ⊢
    exact this ▸ rfl) fun _ _ => by simp [enc, hd, tl, ms, kids]
theorem nodeF {ib i} (h : List.length ib = S.hs.sum) (g : i < S.k) : (∀ j b, j + b.length = S.a → node k (adF c ib i) (leafF c z ib i) j b = enc c (.fn ib i j b) (ms S V Z (.fn ib i j b))) ∧
    ∀ m j b, j + b.length = S.a → auth k (adF c ib i) (leafF c z ib i) m j b = au V (.fn ib i) m j b :=
  node_tab B (fun _ _ e => ⟨h, g, e⟩) (fun _ e => by rw [leafF, B.f _ _ _ ⟨h, g, by omega⟩]; rfl) fun _ _ => by simp [enc, hd, tl, ms, kids]
include F
theorem root_tab : root c k z S = V (top S) := by
  rw [root, show S.hs.headD 0 = S.hs.getD 0 0 by cases S.hs <;> rfl, (nodeW B (ok_top F).1).1 _ _ (ok_top F).2]; exact B.k _ (ok_top F)
theorem signL_tab : ∀ hs bs x, hs = (S.hs.take hs.length).reverse → List.length bs = (S.hs.take hs.length).sum → List.drop 2 x = flat ((pk S hs.length bs).map (cv V Z)) →
    signL c k z S.v S.d hs bs x = sL S V Z hs bs
  | [], _, _, _, _, _ => rfl
  | h :: r, bs, x, e, f, u => by
    obtain ⟨l, f, e1, f1, s0, ss, p, q, g⟩ := shape_step F (y := ⟨0, [], .replicate h (0, 0, 0)⟩) (r := r.map (⟨0, [], .replicate · (0, 0, 0)⟩)) (bs := bs) (by simpa [Function.comp_def] using e) (by simpa using f)
    have p : h = ss.length + 1 := by simpa using congrArg List.length p
    simp only [List.length_map, List.map_map, Function.comp_def, List.length_replicate, List.map_id'] at l f e1 f1 g
    have m : ∀ t, t &&& 0xffffffff == 0 → msg c k S.v S.d r.length bs x t = slack S.v S.d (cut S.v (V (.dg r.length bs t))) := fun t a => by
      rw [← B.k (.dg _ _ t) ⟨l, f, a⟩, msg, msgI, u, enc, tl, List.append_nil]; rfl; nofun
    have a : ctr c k S.v S.d r.length bs x = gs S V r.length bs := by simp only [ctr, gs, WordSigSet.grind, m _ (WordSigSet.shl_low _)]
    rw [signL, sL, a, signL_tab r _ _ e1 f1 (by rw [(nodeW B l).1 _ _ (by simp; omega), pk, if_neg (by omega), g, p]; exact List.append_nil _), (nodeW B l).2 _ _ _ (by omega)]
    refine Option.bind_congr fun t a => ?_
    rw [vals_tab B ⟨l, f⟩ fun _ => digit3 .., m t (WordSigSet.grind_ok a).2, dgt, a]; rfl
theorem sgn_tab (p x) : sgn c k z S p x = sT S V Z p x.1 (draw S x.2).1 (lv S.a (draw S x.2).2) := by
  have f := draw_len F x.2; have := F.fb; have := F.a
  have a : ∀ n i fb, i + n ≤ S.k → n * S.a ≤ List.length fb → signF c k z S.a (draw S x.2).1 n i fb = (List.range n).map fun t => (Z (.fs (draw S x.2).1 (i + t) (lv S.a fb t)), au V (.fn (draw S x.2).1 (i + t)) S.a 0 (lv S.a fb t)) := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ => rfl
    | succ n ih =>
      intro i fb g h; rw [Nat.succ_mul] at h
      rw [signF, ih _ _ (by omega) (by simp; omega), (nodeF B f.1 (by omega)).2 _ _ _ (by simp; omega), B.f _ _ _ ⟨f.1, by omega, by simp; omega⟩, List.range_succ_eq_map]
      simp [lv, Nat.succ_mul, Nat.add_assoc, Nat.add_comm 1, Nat.add_comm S.a]
  have r : roots c k z S.a (draw S x.2).1 S.k 0 = (prsA S (draw S x.2).1).map fun u => flat (u.map (cv V Z)) := by
    rw [roots, prsA, List.map_map, ← List.range_eq_range']
    refine List.map_congr_left fun i m => ?_
    rw [(nodeF B f.1 (List.mem_range.1 m)).1 _ _ rfl, show S.a = S.a - 1 + 1 by omega]; exact List.append_nil _
  have q : ∀ (r : Bool) (u : List (List Ce)), keyI (kL c) (draw S x.2).1 r.toNat (u.map fun u => flat (u.map (cv V Z))) = enc c (.fk (draw S x.2).1 r) (u.flatten.map (cv V Z)) := fun r u => by
    simp only [keyI, enc, tl, hd, List.append_nil, flat, List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map, Function.comp_def]
  rw [sgn, sT, a _ _ _ (by omega) (by omega), signL_tab F B _ _ _ (by simp) (by simp [f.1])]
  · simp only [Nat.zero_add]
  · rw [r, halves, ← List.map_take, ← List.map_drop, pk, if_pos (by simp)]
    exact congrArg flat (congrArg₂ ([·, ·]) (congrArg lo ((congrArg k (q false _)).trans (B.k (.fk _ false) f.1))) (congrArg lo ((congrArg k (q true _)).trans (B.k (.fk _ true) f.1))))
end QuantumVerifier
#print axioms QuantumVerifier.sgn_tab
