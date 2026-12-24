import RimeCapped.Levers.Proof.Any.Front.Rules
/-! # Any T of N: the masks of a response -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b b' : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' U : Table D} {u : Rec G} {S : Signers G}
  {vw : Dig} {j : Fin G.ρ.K} {ct : Bytes} {c : Challenge} {i l : Party G} {P : Finset (Party G)}

/-! ## Reading masks -/
/-- The calls for the masks that i shares with the parties in P. -/
def masks (D : Draws G) (P : Finset (Party G)) (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i : Party G) : Code D (Party G → Masked) :=
  each _ fun l => if l ∈ P then Code.seal D (pairMask vw j ct c i l) else pure 0
/-- The mask of i and l in the table T, with its sign in the response of i. -/
def signed (T : Table D) (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i l : Party G) : Masked :=
  if i < l then (T.mask vw j ct c i l).getD 0 else -(T.mask vw j ct c i l).getD 0
theorem pair_inj {l' : Party G} (e : sealed (pairMask vw j ct c i l) = sealed (pairMask vw j ct c i l')) : l = l' := by
  simp only [sealed, pairMask, Sum.inr.injEq, Sealed.mask.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := e
  simp only [Fin.ext_iff, Fin.coe_min, Fin.coe_max] at e1 e2 ⊢
  omega
theorem mask_comm : T.mask vw j ct c i l = T.mask vw j ct c l i := by
  have key : ∀ x y x' y' : Party G, x = x' → y = y' → T (sealed (.mask vw j ct c x y)) = T (sealed (.mask vw j ct c x' y')) := by
    rintro _ _ _ _ rfl rfl; rfl
  exact key _ _ _ _ (min_comm i l) (max_comm i l)
theorem signed_grows (gr : Grows T U) (h : T.mask vw j ct c i l ≠ none) : signed U vw j ct c i l = signed T vw j ct c i l := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [signed, signed, e, show U.mask vw j ct c i l = some m from gr _ _ e]
/-- The masks of a team cancel. -/
theorem signed_sum (T : Table D) (P : Finset (Party G)) : ∑ i ∈ P, ∑ l ∈ P.erase i, signed T vw j ct c i l = 0 := by
  induction P using Finset.induction_on with
  | empty => rfl
  | insert x P hx ih =>
    have e : ∀ i ∈ P, ∑ l ∈ (insert x P).erase i, signed T vw j ct c i l = signed T vw j ct c i x + ∑ l ∈ P.erase i, signed T vw j ct c i l :=
      fun i hi => by rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi hx).symm, sum_insert fun q => hx (mem_of_mem_erase q)]
    rw [sum_insert hx, erase_insert hx, sum_congr rfl e, sum_add_distrib, ih, add_zero, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    rw [signed, signed, mask_comm]
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hi hx) with h | h <;> simp [h, h.not_gt]
theorem run_masks (h : ∀ l ∈ P, T.mask vw j ct c i l ≠ none) :
    run (masks D P vw j ct c i) T = .pure (fun l => if l ∈ P then (T.mask vw j ct c i l).getD 0 else 0, T) := run_each_pure fun l => by
  split_ifs with q
  · obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (h l q)
    rw [e]; exact run_known e
  · rfl
/-- The table U extends T by at most n masks that i shares with parties in P. -/
structure Adds (P : Finset (Party G)) (vw : Dig) (j : Fin G.ρ.K) (ct : Bytes) (c : Challenge) (i : Party G) (n : ℕ) (T U : Table D) : Prop where
  grows : Grows T U
  frame : ∀ z, (∀ l ∈ P, z ≠ sealed (pairMask vw j ct c i l)) → U z = T z
  size : Tab.size U ≤ Tab.size T + n
theorem mem_masks {r} (hr : r ∈ (run (masks D P vw j ct c i) T).support) :
    Adds P vw j ct c i G.N T r.2 ∧ ∀ l ∈ P, r.2.mask vw j ct c i l ≠ none := by
  refine ⟨⟨run_grows _ _ r hr, fun z hz => ?_, ?_⟩, fun l hl => ?_⟩
  · refine run_frame (o := fun y => decide (y = z)) (Prog.Calls.each (a := 0) fun l => ?_) r hr z (by simp)
    split_ifs with q
    exacts [.call_zero (o := fun y => decide (y = z)) (decide_eq_false fun e => hz l q (Eq.symm e)) 0, .pure _ _]
  · have : (masks D P vw j ct c i).Calls (fun _ => true) (G.N * 1) :=
      Prog.Calls.each fun l => by split_ifs; exacts [.call_one _, .pure _ _]
    simpa using ro_table_grows (oracle D) this.law (fun _ => rfl) T r hr
  · refine mem_run_each (P := fun l _ S => l ∈ P → Table.mask S vw j ct c i l ≠ none) (fun l _ S S' gr h q => ?_) (fun l S _ r hr q => ?_) r hr l hl
    · obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (h q)
      rw [show Table.mask S' vw j ct c i l = some m from gr _ _ e]; nofun
    · rw [if_pos q] at hr
      rw [show Table.mask r.2 vw j ct c i l = some r.1 from (mem_run_call hr).2]; nofun

/-! ## The relation after a response -/
theorem tabs_answered (k : Tabs a b t ω T T') {X : Aimed G} {r : Ready G.ρ} {z : Vec 5 ℤ} {n : ℕ} (hX : t.aims u.last = some X) (hS : X.S = S)
    (hx : X.hit j = some (r.input, ct, r.c)) (hi : u.i ∉ t.done (u.last, j)) (A : Adds (S.honest.erase u.i) u.last j ct r.c u.i n T U)
    (hb : b + n ≤ b') (known : ∀ l ∈ S.honest.erase u.i, U.mask u.last j ct r.c u.i l ≠ none) :
    Tabs a b' (answered t u j r z ((fun p => Int.cast (z p)) + ∑ l ∈ S.honest.erase u.i, signed U u.last j ct r.c u.i l)) ω U T' := by
  have cells (y : Spot G) (hy : ∀ vw j ct c i l, y ≠ sealed (.mask vw j ct c i l)) : U y = T y := A.frame y fun l _ => hy _ _ _ _ _ _
  have marked {y : Spot G} {v : Val D y} {m} (e : U y = some v) (q : mark y v = some m) : T y = some v :=
    cells y (by rintro _ _ _ _ _ _ rfl; cases q) ▸ e
  have base : Base a b' t ω U T' := k.toBase.extend A.grows (.refl _)
    (A.size.trans ((add_le_add_left k.size _).trans (by exact_mod_cast hb)))
    (fun y y' v v' m e e' q q' => k.clean y y' v v' m (marked e q) (marked e' q') q q')
    (fun v hv n j q => (cells _ (by simp)).trans (k.unread v hv n j q))
    (fun y q => (cells y fun _ _ _ _ _ _ e => q (.inl ⟨_, e⟩)).trans (k.same y q)) k.blank
  have more (y) : t.done y ⊆ update t.done (u.last, j) (insert u.i (t.done (u.last, j))) y := by
    by_cases e : y = (u.last, j)
    · rw [e, update_self]; exact subset_insert _ _
    · rw [update_of_ne e]
  refine ⟨base.frame ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun g hg => ⟨(k.guards g hg).opened.of_same fun _ _ => cells _ (by simp),
    (k.guards g hg).revealed.of_same fun _ _ => cells _ (by simp)⟩, fun vw i l => (cells _ (by simp)).trans (k.seals.tags vw i l),
    fun vw j' ct' c i l q => ?_, fun vw Y hY j' x hx' => ?_⟩
  · by_cases p : ∀ l' ∈ S.honest.erase u.i, sealed (.mask vw j' ct' c i l) ≠ sealed (pairMask u.last j ct r.c u.i l')
    · exact (k.seals.unread vw j' ct' c i l (A.frame _ p ▸ q)).imp (more _ ·) (more _ ·)
    · push Not at p
      obtain ⟨l', -, e⟩ := p
      simp only [sealed, pairMask, Sum.inr.injEq, Sealed.mask.injEq] at e
      obtain ⟨rfl, rfl, -, -, rfl, rfl⟩ := e
      simp only [answered, update_self]
      rcases le_total u.i l' with h | h <;> simp [h]
  · have old := k.seals.masks vw Y hY j' x hx'
    have keep : ∀ i ∈ t.done (vw, j'), ∀ l ∈ Y.S.honest.erase i, U.mask vw j' x.2.1 x.2.2 i l ≠ none := fun i hi l hl => by
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (old.1 i hi l hl)
      rw [show U.mask vw j' x.2.1 x.2.2 i l = some m from A.grows _ _ e]; nofun
    have sum : t.given (vw, j') = (fun p => Int.cast (t.owed (vw, j') p)) + ∑ i ∈ t.done (vw, j'), ∑ l ∈ Y.S.honest.erase i,
        signed U vw j' x.2.1 x.2.2 i l := by
      rw [sum_congr rfl fun i hi => sum_congr rfl fun l hl => signed_grows A.grows (old.1 i hi l hl)]; exact old.2
    by_cases e : (vw, j') = (u.last, j)
    · cases e
      cases hX.symm.trans hY
      cases hx.symm.trans hx'
      subst hS
      refine ⟨?_, ?_⟩ <;> simp only [answered, update_self]
      · exact fun i q => (mem_insert.1 q).elim (fun e => e ▸ known) (keep i)
      · show _ = _ + ∑ i ∈ insert u.i (t.done (u.last, j)), ∑ l ∈ X.S.honest.erase i, signed U u.last j ct r.c i l
        rw [sum_insert hi, sum]
        have : (fun p => (Int.cast ((t.owed (u.last, j) + z) p) : ZMod (2 ^ 20))) = (fun p => Int.cast (t.owed (u.last, j) p)) + fun p => Int.cast (z p) :=
          funext fun p => Int.cast_add _ _
        rw [this]; abel
    · refine ⟨?_, ?_⟩ <;> simp only [answered, update_of_ne e]
      exacts [keep, sum]
/-- The last response completes the sum. -/
theorem last_sum {z : Vec 5 ℤ} (h : Masks t T vw j S ct c) (hi : i ∈ S.honest) (e : t.done (vw, j) = S.honest.erase i) :
    (fun p => Int.cast (z p)) + ∑ l ∈ S.honest.erase i, signed T vw j ct c i l = (fun p => Int.cast ((t.owed (vw, j) + z) p)) - t.given (vw, j) := by
  have zero := signed_sum (vw := vw) (j := j) (ct := ct) (c := c) T S.honest
  rw [← add_sum_erase _ _ hi, ← e] at zero
  have : (fun p => (Int.cast ((t.owed (vw, j) + z) p) : ZMod (2 ^ 20))) = (fun p => Int.cast (t.owed (vw, j) p)) + fun p => Int.cast (z p) :=
    funext fun p => Int.cast_add _ _
  rw [this, show t.given (vw, j) = _ + ∑ i ∈ t.done (vw, j), ∑ l ∈ S.honest.erase i, signed T vw j ct c i l from h.2, ← e,
    eq_neg_of_add_eq_zero_left zero]
  abel
end RimeCapped.Levers.Any.Middle
