import LargeRobust.Proof.Wire.Board.Swap

/-! # Sums of terms over the honest signers, and normal forms of the steps -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {α β Z : Type} {V : Z → Type} {g : Fix R}
  {M : Notes W} {v : View W} {N : Names W} {x : Values W} {j : p.Party} {b b' : Blinds W} {k k' : p.Party → W.E} {σ : Sets W}

/-- The use that reads blinds and keys on v, and the factor of a blind in its sums. -/
def main (v : View W) : Use := if v.poly = none then .number else .release
variable (R) in
def factor (v : View W) (x : Values W) : W.E := if v.poly = none then x.coin - (v.toss.map R.enc).getD 0 else 1 - if x.bit then 1 else 0
theorem factor_zero (t : v.toss ≠ none) : factor R v x = 0 ↔ if v.poly = none then Rec.TrueCoin R v x else x.bit := by
  obtain ⟨κ, e⟩ := Option.ne_none_iff_exists'.1 t
  unfold factor Rec.TrueCoin; split_ifs with a c
  · simp only [e, Option.map_some, Option.getD_some, sub_eq_zero, Option.some.injEq]; exact eq_comm
  all_goals simp [c]
theorem blindOf_add (S : Finset p.Party) (l) (f f' : Fin p.T → W.E) : blindOf (f + f') S l = blindOf f S l + blindOf f' S l := sum_add_distrib
theorem blindOf_sub (S : Finset p.Party) (l) (f f' : Fin p.T → W.E) : blindOf (f - f') S l = blindOf f S l - blindOf f' S l := sum_sub_distrib ..
theorem tm_sum (ok : Bounded W C C') (hS : #v.list.signers = p.T) (l) : (∑ i ∈ hon C v, tm R C C' b k N v x (main v) i) l =
    (∑ i ∈ hon C v, tm R C C' (0, b.2) 0 N v x (main v) i) l + (if l ∈ v.list.signers then blindOf b.1 v.list.signers l * factor R v x else 0) + if l ∈ hon C v then k l else 0 := by
  obtain ⟨y, y₀, sh, e, f⟩ : ∃ (y : p.Party → W.E) (y₀ : W.E), W.ptsE.Shares W.slotE v.list.signers p.f y y₀ ∧ y₀ = factor R v x ∧ ∀ b k i, term R (main v) v (pts R C' b N v x i) k i l =
      if l ∈ v.list.signers then W.ptsE.weight W.slotE v.list.signers i * (blindOf (pts R C' b N v x i).blind v.list.signers l * y i) + if l = i then k else 0 else 0 := by
    by_cases d : v.poly = none
    · exact ⟨_, _, (ok.card ▸ Points.shares_fill ok.ok.slot.2 _ C' x.coin (N.of (.coin v.list.coin)).coin).sub_const _, (if_pos d).symm,
        fun b k i => by simp [main, d, term, Use.owners, pts, points]⟩
    · exact ⟨_, _, (Points.Shares.const _ _ _ _ 1).sub (ok.card ▸ Points.shares_fill ok.ok.slot.2 _ C' (if x.bit then 1 else 0) ((N.of (.kit v.kit)).bit · (cell v.number))),
        (if_neg d).symm, fun b k i => by simp [main, d, term, Use.owners, pts, points]⟩
  have m : main v = .number ∨ main v = .release := by unfold main; split_ifs <;> simp
  simp only [Finset.sum_apply, tm, f, m, and_true]
  by_cases c : l ∈ v.list.signers
  swap; · simp [c]
  have bl (i) : blindOf (pts R C' b N v x i).blind v.list.signers l =
      blindOf (pts R C' (0, b.2) N v x i).blind v.list.signers l + blindOf b.1 v.list.signers l * W.ptsE.phi W.slotE C' (W.ptsE.x i) := by
    simp only [blindOf, pts, points, Points.fill, Pi.zero_apply, zero_mul, zero_add, sum_add_distrib, sum_mul]; exact add_comm ..
  have ph : W.ptsE.Shares W.slotE v.list.signers p.f (fun i => W.ptsE.phi W.slotE C' (W.ptsE.x i)) 1 := by
    have := ok.card ▸ Points.shares_fill ok.ok.slot.2 v.list.signers C' 1 0
    convert this using 2; simp [Points.fill]
  have top := Proof.Check.sum_weight_mul W.ptsE (by have := ok.ok.quorum.2.1; omega) ph sh
  rw [← sum_sdiff (sdiff_subset (t := C)), sum_eq_zero (s := _ \ _) fun i hi => by
    have : i ∈ C := by simpa [(mem_sdiff.1 hi).1] using (mem_sdiff.1 hi).2
    have := Points.fill_mem ok.ok.slot.2 1 0 (ok.sub this)
    simp only [Points.fill, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, one_mul] at this
    rw [this, zero_mul, mul_zero], zero_add, one_mul, e] at top
  simp only [if_pos c, bl, sum_add_distrib, add_mul, mul_add, Pi.zero_apply, ite_self, add_zero, ← top, mul_sum]
  congr 1
  · congr 1; exact sum_congr rfl fun i _ => by ring
  · rw [sum_ite_eq]; split_ifs <;> rfl
/-- The keys k of the honest signers over c, at their ranks. -/
def lift (C : Finset p.Party) (v : View W) (c : W.E) (k : p.Party → W.E) (i : Fin p.T) : W.E := ∑ l ∈ hon C v with i.val = #{l' ∈ v.list.signers | l' < l}, k l / c
theorem blindOf_lift (hS : #v.list.signers = p.T) {l} (hl : l ∈ v.list.signers) (c) : blindOf (lift C v c k) v.list.signers l = if l ∈ hon C v then k l / c else 0 := by
  have lt : #{l' ∈ v.list.signers | l' < l} < p.T := hS ▸ card_lt_card (filter_ssubset.2 ⟨l, hl, lt_irrefl l⟩)
  have mono {a b} (ha : a ∈ v.list.signers) (h : a < b) : #{l' ∈ v.list.signers | l' < a} < #{l' ∈ v.list.signers | l' < b} :=
    card_lt_card ⟨fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, (mem_filter.1 hy).2.trans h⟩, fun s => lt_irrefl a (mem_filter.1 (s (mem_filter.2 ⟨ha, h⟩))).2⟩
  rw [blindOf, sum_eq_single_of_mem ⟨_, lt⟩ (by simp) fun i hi ne => (ne (Fin.ext (mem_filter.1 hi).2)).elim, lift, ← sum_ite_eq' (hon C v) l fun l => k l / c, sum_filter]
  refine sum_congr rfl fun a ha => if_congr ⟨fun e => ?_, by rintro rfl; rfl⟩ rfl rfl
  rcases lt_trichotomy a l with h | h | h
  exacts [((mono (mem_sdiff.1 ha).1 h).ne' e).elim, h, ((mono hl h).ne e).elim]
theorem sum_open (ok : Bounded W C C') (hS : #v.list.signers = p.T) (c : factor R v x = 0) (ρ) :
    ∑ i ∈ hon C v, tm R C C' (b.1, ρ) k N v x (main v) i = ∑ i ∈ hon C v, tm R C C' (b'.1, ρ) k N v x (main v) i := by
  funext l; rw [tm_sum ok hS, tm_sum (b := (b'.1, ρ)) ok hS, c]; simp
theorem sum_shut (ok : Bounded W C C') (hS : #v.list.signers = p.T) (c : factor R v x ≠ 0) :
    ∑ i ∈ hon C v, tm R C C' (b.1 - lift C v (factor R v x) k, b.2) k N v x (main v) i = ∑ i ∈ hon C v, tm R C C' b 0 N v x (main v) i := by
  funext l; rw [tm_sum ok hS, tm_sum (b := b) ok hS, blindOf_sub]
  by_cases a : l ∈ v.list.signers
  · rw [blindOf_lift hS a]; by_cases h : l ∈ hon C v <;> simp [a, h, sub_mul, c, add_assoc]
  · simp [a]
theorem tm_refusal (e : b.2 = b'.2) : tm R C C' b k N v x .refusal = tm R C C' b' k' N v x .refusal := by
  funext j l; simp only [tm, term, pts, points, e, reduceCtorEq, or_self, and_false, if_false]

/-! ## Normal forms -/
def twinOf (g : Fix R) : (z : Hash W) → z.Val | .wrap v j _ => g (.wrapped v j) | .lock v j _ => g (.locked v j) | .tag v j _ => g (.tagged v j)
variable (C C' g) in
/-- What Notes.reveal sets. -/
def shownSet (N : Names W) (v : View W) (x : Values W) (σ : Sets W) (z : Hash W) : Option z.Val :=
  if Spot C g z ∧ (at' z).1 = v then some (twinOf g z - off (pts R C' 0 N v x (at' z).2.1) z) else σ z
variable {s : (z : Table R) → Prog Z V z.Val}
/-- The substitution s gives the blinds b and the keys k on v, and g for pads, wraps, locks and tags. -/
structure Gives (s : (z : Table R) → Prog Z V z.Val) (g : Fix R) (v : View W) (b : Blinds W) (k : p.Party → W.E) : Prop where
  (blinds : s (.blinds v.attempt) = pure b) (key : ∀ j, s (.key v j) = pure (k j)) (pads : ∀ u w, s (.pads u w) = pure (g (.pads u w)))
  (tagged : ∀ j, s (.tagged v j) = pure (g (.tagged v j))) (wrapped : ∀ j, s (.wrapped v j) = pure (g (.wrapped v j))) (locked : ∀ j, s (.locked v j) = pure (g (.locked v j)))
theorem ev_reveal (h : Gives s g v b fun j => g (.key v j)) (t : v.toss ≠ none) (c : v.chal ≠ none) (e : M.names = N) (e' : M.values = fun _ => x) :
    ev s (M.reveal C C' v) = pure (ws M (shownSet C C' g N v x M.set)) := by
  rw [Notes.reveal, ev_bind, ev_points C' h.blinds, pure_bind, ev_foldlM, e, e']
  simp -index only [ev_bind, ev_look, h.key, h.tagged, h.wrapped, h.locked, pure_bind, ev_pure]
  have H (l : List p.Party) (hl : ∀ i ∈ l, i ∈ hon C v) (M : Notes W) : l.foldlM (m := Prog Z V) (fun M j => pure { M with set := (if v.poly = none then
      update (update M.set (.tag v j (g (.key v j))) (some (g (.tagged v j)))) (.wrap v j (g (.key v j))) (some (g (.wrapped v j) - (pts R C' b N v x j).number))
      else update (update M.set (.tag v j (g (.key v j))) (some (g (.tagged v j)))) (.lock v j (g (.key v j))) (some (g (.locked v j) - (pts R C' b N v x j).response))) }) M =
      pure (ws M fun z => if (at' z).2.1 ∈ l then shownSet C C' g N v x M.set z else M.set z) := by
    induction l generalizing M with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldlM_cons, pure_bind, ih fun y hy => hl y (.tail _ hy)]
      refine congrArg (fun σ => pure (ws M σ)) (funext fun z => ?_)
      dsimp only
      have hi := hl i (by simp)
      have ne (y : Hash W) (hy : Spot C g y) (e₁ : (at' y).1 = v) (e₂ : (at' y).2.1 = i) (n : ¬ (Spot C g z ∧ (at' z).1 = v ∧ (at' z).2.1 = i)) : z ≠ y := by
        rintro rfl; exact n ⟨hy, e₁, e₂⟩
      by_cases n : Spot C g z ∧ (at' z).1 = v ∧ (at' z).2.1 = i
      · obtain ⟨n, e₁, e₂⟩ := n
        simp only [shownSet, n, e₁, e₂, and_self, if_true, List.mem_cons, true_or]
        obtain ⟨⟨-, -, -, u⟩, q⟩ := n
        split_ifs with d d' <;> [rfl; skip; skip] <;> cases z <;> cases e₁ <;> cases e₂ <;> dsimp only [at'] at q u <;> subst q
        · exact update_self ..
        · exact (u d').elim
        · exact (update_of_ne (by simp) ..).trans ((update_self ..).trans (congrArg some (sub_zero _).symm))
        · exact (d' u).elim
        · exact update_self ..
        · exact (update_of_ne (by simp) ..).trans ((update_self ..).trans (congrArg some (sub_zero _).symm))
      · have same : (if v.poly = none then update (update M.set (.tag v i (g (.key v i))) (some (g (.tagged v i)))) (.wrap v i (g (.key v i)))
              (some (g (.wrapped v i) - (pts R C' b N v x i).number))
            else update (update M.set (.tag v i (g (.key v i))) (some (g (.tagged v i)))) (.lock v i (g (.key v i)))
              (some (g (.locked v i) - (pts R C' b N v x i).response))) z = M.set z := by
          have tg := ne (.tag v i (g (.key v i))) ⟨⟨hi, t, c, trivial⟩, rfl⟩ rfl rfl n
          split_ifs with d
          exacts [(update_of_ne (ne (.wrap v i _) ⟨⟨hi, t, c, d⟩, rfl⟩ rfl rfl n) ..).trans (update_of_ne tg ..),
            (update_of_ne (ne (.lock v i _) ⟨⟨hi, t, c, d⟩, rfl⟩ rfl rfl n) ..).trans (update_of_ne tg ..)]
        simp only [shownSet, same, List.mem_cons]
        by_cases q : (at' z).2.1 = i
        · simp only [q, and_true] at n; simp [n]
        · simp [q]
  refine (H _ (fun _ => mem_toList.1) M).trans (congrArg (fun σ => pure (ws M σ)) (funext fun z => ?_))
  split_ifs with q
  · rfl
  · rw [shownSet, if_neg fun n : Spot C g z ∧ (at' z).1 = v => q (mem_toList.2 (n.2 ▸ n.1.1.1))]
theorem sayOn_congr {u last t t'} (a : M.pads u v = none → last → ∑ i ∈ hon C v, t i = ∑ i ∈ hon C v, t' i) (c : M.pads u v ≠ none → t j = t' j) :
    sayOn (Z := Z) (V := V) C M u v j last t = sayOn C M u v j last t' := by
  unfold sayOn
  rcases e : M.pads u v with _ | π
  · simp only [Option.elim]; split_ifs with l; exacts [by rw [a e l], rfl]
  · simp only [Option.elim]; rw [c (by simp [e])]
theorem sayOn_ws {u last t} : sayOn (Z := Z) (V := V) C (ws M σ) u v j last t = (fun r => (r.1, ws r.2 σ)) <$> sayOn C M u v j last t := by
  rw [sayOn, sayOn, Functor.map_map]; rfl
variable (C g) in
/-- The step of a send, without what it sets. -/
def sendOn (M : Notes W) (v : View W) (j : p.Party) (last : Prop) (t : Use → p.Party → p.Party → W.E) : Prog Z V (Sent W × Notes W) :=
  if v.toss = none then (fun y => ({ terms := y.1 }, y.2)) <$> sayOn C M .list v j last (t .list)
  else if v.chal = none then pure ({}, M) else if v.poly = none then
    (fun y => ({ terms := y.1, tag := g (.tagged v j), wrap := g (.wrapped v j) }, y.2)) <$> sayOn C M .number v j last (t .number)
  else do
    let y ← sayOn C M .release v j last (t .release)
    (fun y' => ({ terms := y.1, refusal := y'.1, tag := g (.tagged v j), lock := g (.locked v j) }, y'.2)) <$> sayOn C y.2 .refusal v j last (t .refusal)
/-- A send reveals. -/
def Opens (v : View W) (x : Values W) (last : Prop) : Prop := v.toss ≠ none ∧ v.chal ≠ none ∧ last ∧ (v.poly ≠ none → x.bit)
theorem ev_saying (h : Gives s g v b k) {rv : Rv R} {ρ : Sets W → Sets W} {last} (hr : v.toss ≠ none → v.chal ≠ none → ∀ M : Notes W, M.names = N → M.values = (fun _ => x) → ev s (rv M v) = pure (ws M (ρ M.set))) :
    ev s (sayingBy C C' rv (knowing (ws M σ) N x) v j last) =
      (fun r => (r.1, ws r.2 (if Opens v x last then ρ σ else σ))) <$> sendOn C g (knowing M N x) v j last (tm R C C' b k N v x) := by
  have say {M : Notes W} (e : M.names = N) (e' : M.values = fun _ => x) (u) : ev s ((ws M σ).say C C' u v j last) = (fun r => (r.1, ws r.2 σ)) <$> sayOn C M u v j last (tm R C C' b k N v x u) := by
    rw [ev_say C C' (ev_terms C C' h.blinds u fun _ j _ => h.key j), ← sayOn_ws, ← e, show (ws M σ).values v.list = x from congrFun e' _]; rfl
  rw [sayingBy, sendOn, show knowing (ws M σ) N x = ws (knowing M N x) σ from rfl]
  by_cases c₁ : v.toss = none
  · simp only [if_pos c₁, ev_map, Functor.map_map]; rw [say rfl rfl, Functor.map_map, if_neg fun z : Opens v x last => z.1 c₁]
  rw [if_neg c₁, if_neg c₁]
  by_cases c₂ : v.chal = none
  · rw [if_pos c₂, if_pos c₂, if_neg fun z : Opens v x last => z.2.1 c₂]; rfl
  rw [if_neg c₂, if_neg c₂]
  have rev (d : Prop) [Decidable d] (hd : d ↔ last ∧ (v.poly ≠ none → x.bit)) {M : Notes W} (e : M.names = N) (e' : M.values = fun _ => x) :
      ev s (if d then rv (ws M σ) v else pure (ws M σ)) = pure (ws M (if Opens v x last then ρ σ else σ)) := by
    by_cases k : d
    · rw [if_pos k, if_pos (show Opens v x last from ⟨c₁, c₂, hd.1 k⟩), hr c₁ c₂ (ws M σ) e e']; rfl
    · rw [if_neg k, if_neg fun z : Opens v x last => k (hd.2 z.2.2)]; rfl
  have lv {M : Notes W} (e : M.names = N) (e' : M.values = fun _ => x) (u t) : Leaves (fun r => r.2.names = N ∧ r.2.values = fun _ => x) (sayOn (Z := Z) (V := V) C M u v j last t) := by
    rw [sayOn, ← bind_pure_comp]; exact leaves_then _ fun _ => ⟨e, e'⟩
  by_cases c₃ : v.poly = none
  · simp only [if_pos c₃, ite_join, ev_bind]
    rw [say rfl rfl, bind_map_left, Functor.map_map, ← bind_pure_comp]
    refine bind_leaves (lv rfl rfl _ _) fun r k => ?_
    rw [rev last (by simp [c₃]) k.1 k.2]
    simp -index only [pure_bind, ev_look, h.tagged, h.wrapped, ev_pure]
  · simp only [if_neg c₃, ite_join, ev_bind]
    rw [say rfl rfl, bind_map_left, _root_.map_bind]
    refine bind_leaves (lv rfl rfl _ _) fun r k => ?_
    rw [say k.1 k.2, bind_map_left, Functor.map_map, ← bind_pure_comp]
    refine bind_leaves (lv k.1 k.2 _ _) fun r' k' => ?_
    rw [rev _ (by simp [c₃, ws, k'.2]) k'.1 k'.2]
    simp -index only [pure_bind, ev_look, h.tagged, h.locked, ev_pure]
variable (C g) in
/-- The notes after the pads of a step with bare points are fixed. -/
def fixes (M : Notes W) (o : Opening) (v : View W) (t : Use → View W → p.Party → p.Party → W.E) : Notes W :=
  let M := (o.uses v).1.elim M fun u => fixG C M u.1 u.2 (t u.1 u.2) (g (.pads u.1 u.2))
  (o.uses v).2.elim M fun u => fixG C M u v (t u v) (g (.pads u v))
variable (C) in
def bareOn (M : Notes W) (o : Opening) (v : View W) (j : p.Party) (signer : Prop) (m : Mine W) (k : W.E) : Sent W := if signer then
  { bare := o.cut v m, key := (o.uses v).2.elim 0 fun _ => k, pads := own C v (((o.uses v).1.bind fun u => M.pads u.1 u.2).getD 0) j
    pads' := own C v (((o.uses v).2.bind (M.pads · v)).getD 0) j } else { bare := o.cut v m }
theorem ev_showing {o signer} (h : Gives s g v b k) (hk : (o.uses v).2 ≠ none → k = fun j => g (.key v j)) (t : v.toss ≠ none) (c : o = .fourth → v.chal ≠ none) :
    let M' := fixes C g (signing C' (knowing M N x) v signer) o v fun u w => tm R C C' b k N w x u
    ev s (showingBy C C' (fun M v => M.reveal C C' v) (signing C' (knowing (ws M σ) N x) v signer) o v j signer) =
      pure (bareOn C M' o v j signer (pts R C' b N v x j) (k j), ws M' (if (o.uses v).2 = none then σ else shownSet C C' g N v x σ)) := by
  rw [showingBy, show signing C' (knowing (ws M σ) N x) v signer = ws (signing C' (knowing M N x) v signer) σ from rfl, fixes]
  generalize hM : signing C' (knowing M N x) v signer = M₀
  have k₀ : M₀.names = N ∧ M₀.values = fun _ => x := by subst hM; exact ⟨rfl, rfl⟩
  have fix {M : Notes W} (e : M.names = N ∧ M.values = fun _ => x) (u w) (a : w.attempt = v.attempt) (z : u = .number ∨ u = .release → w = v) :
      ev s ((ws M σ).fix C C' u w) = pure (ws (fixG C M u w (tm R C C' b k N w x u) (g (.pads u w))) σ) := by
    rw [ev_fixG (ev_terms C C' (a ▸ h.blinds) u fun y j _ => z y ▸ h.key j) (h.pads u w), fixG_ws, ← e.1, show (ws M σ).values w.list = x from congrFun e.2 _]; rfl
  have nm {M : Notes W} (e : M.names = N ∧ M.values = fun _ => x) (u w t π) : (fixG C M u w t π).names = N ∧ (fixG C M u w t π).values = fun _ => x :=
    ⟨(fixG_names ..).1.trans e.1, (fixG_names ..).2.1.trans e.2⟩
  have fin {M : Notes W} (e : M.names = N ∧ M.values = fun _ => x) (σ) : ev s (do
      let m := o.cut v ((← (ws M σ).points C' v) j)
      if signer then do
        let k : W.E ← (o.uses v).2.elim (pure 0) fun _ => look (.key v j)
        pure (({ bare := m, key := k, pads := own C v (((o.uses v).1.bind fun u => (ws M σ).pads u.1 u.2).getD 0) j
                 pads' := own C v (((o.uses v).2.bind ((ws M σ).pads · v)).getD 0) j } : Sent W), ws M σ)
      else pure ({ bare := m }, ws M σ)) = pure (bareOn C M o v j signer (pts R C' b N v x j) (k j), ws M σ) := by
    rw [ev_bind, ev_points C' h.blinds, pure_bind, ev_ite, bareOn, show (ws M σ).names = N from e.1, show (ws M σ).values v.list = x from congrFun e.2 _]
    split_ifs
    · rcases (o.uses v).2 with _ | u
      · rfl
      · simp -index only [Option.elim, ev_bind, ev_look, h.key, pure_bind]; rfl
    · rfl
  have two {M : Notes W} (e : M.names = N ∧ M.values = fun _ => x) {u} (hu : (o.uses v).2 = some u) (c : v.chal ≠ none) : ev s (do (← (ws M σ).fix C C' u v).reveal C C' v) =
      pure (ws (fixG C M u v (tm R C C' b k N v x u) (g (.pads u v))) (shownSet C C' g N v x σ)) := by
    obtain rfl := hk (by simp [hu])
    rw [ev_bind, fix e u v rfl fun _ => rfl, pure_bind, ev_reveal (M := ws _ σ) h t c (nm e ..).1 (nm e ..).2]; rfl
  cases o
  · by_cases d : v.chal = none
    · simp only [Opening.uses, if_pos d, Option.elim, if_true] at fin ⊢
      rw [ev_bind, fix k₀ .list { list := v.list } rfl (by simp), pure_bind, ev_bind, ev_pure, pure_bind, fin (nm k₀ ..)]
    · simp only [Opening.uses, if_neg d, Option.elim, reduceCtorEq, if_false] at fin two ⊢
      rw [ev_bind, fix k₀ .list { list := v.list } rfl (by simp), pure_bind, ev_bind, two (nm k₀ ..) rfl d, pure_bind, fin (nm (nm k₀ ..) ..)]
  · simp only [Opening.uses, Option.elim, if_true] at fin ⊢
    rw [ev_bind, fix k₀ .refusal v rfl (by simp), pure_bind, ev_bind, ev_pure, pure_bind, fin (nm k₀ ..)]
  · simp only [Opening.uses, Option.elim, reduceCtorEq, if_false] at fin two ⊢
    rw [ev_bind, ev_pure, pure_bind, ev_bind, two k₀ rfl (c rfl), pure_bind, fin (nm k₀ ..)]
  · simp only [Opening.uses, Option.elim, if_true] at fin ⊢
    rw [ev_bind, ev_pure, pure_bind, ev_bind, ev_pure, pure_bind, fin k₀]

end LargeRobust.Wire.Board
