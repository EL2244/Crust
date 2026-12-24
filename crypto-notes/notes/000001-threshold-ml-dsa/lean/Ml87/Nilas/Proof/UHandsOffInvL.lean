import Ml87.Nilas.Proof.UHandsOffInv
-- A copy of `Nilas.Proof.UHandsOffInvL` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the left game's invariants over each move of the left host -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {γ : (z : All P I) → All.Ans P I z}

/-- The left game's invariants of the box, the runs and the group. -/
structure InvL (d : Desk P I U) : Prop where
  box : InvC d.grp d.s d.b
  twins : ¬ Twins d.s.2
theorem after_clean {d : Desk P I U} {s : Held P I} {b : Box P U} (h : (d.after s b).flag = .fair) :
    ¬ b.lost ∧ ¬ Twins s.2 ∧ d.flag = .fair := by
  unfold Desk.after Desk.raise at h
  by_cases c : d.flag = .fair ∧ (b.lost ∨ Twins s.2)
  · rw [if_pos c] at h; simp at h
  · rw [if_neg c] at h
    exact ⟨fun l => c ⟨h, .inl l⟩, fun t => c ⟨h, .inr t⟩, h⟩
theorem raise_flag_fair {d : Desk P I U} {c : Prop} {f : Flag} (h : (d.raise c f).flag = .fair) (hf : f ≠ .fair) :
    d.flag = .fair := by
  unfold Desk.raise at h; split_ifs at h with e
  · exact absurd h hf
  · exact h
theorem runAt_bind_mem (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)) {α β : Type}
    {p : Low P I α} {f : α → Low P I β} {t : Signers P} {y : β × Signers P} (hy : y ∈ (runAt mh γ (p >>= f) t).support) :
    ∃ z ∈ (runAt mh γ p t).support, y ∈ (runAt mh γ (f z.1) z.2).support := by
  rw [runAt_bind] at hy
  exact (PMF.mem_support_bind_iff ..).1 hy
/-- Showing a target's value keeps the box's invariants. -/
theorem invC_showAs {G : Option (ℕ × ℕ)} {s : Held P I} {b : Box P U} (hi : InvC G s b) (ℓ k : ℕ) (x : Label) (dg : Dig)
    (pad : x.Pd P.b) (n : Seed) : InvC G s ⟨b.used, (handle P U ℓ k).elim b.made fun h => update b.made h none,
      ⟨x, dg, pad⟩ :: b.known, b.noted, update b.cells (x, n) (some (dg, pad)), b.lost⟩ := by
  refine ⟨fun h x' dg' body q f e => ?_, hi.used, fun x' n' dg' pd' c => ?_, hi.good⟩
  · dsimp only at e
    have e' : b.made h = some ⟨x', dg', body, q, f⟩ := by
      cases eh : handle P U ℓ k with
      | none => rw [eh] at e; exact e
      | some h0 =>
        rw [eh] at e
        by_cases c : h = h0
        · subst c; simp at e
        · rw [Option.elim, update_of_ne c] at e; exact e
    rcases hi.made h x' dg' body q f e' with l | ⟨w, ep, kw⟩
    · exact .inl l
    · exact .inr ⟨w, ep, List.mem_cons_of_mem _ kw⟩
  · dsimp only at c ⊢
    by_cases cc : (x', n') = (x, n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj cc
      rw [update_self] at c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj c)
      exact List.mem_cons_self
    · rw [update_of_ne cc] at c
      exact List.mem_cons_of_mem _ (hi.written x' n' dg' pd' c)
/-- A run that moves on, with its count of commitments and its goodness, keeps the invariants. -/
theorem invC_put {G : Option (ℕ × ℕ)} {s : Held P I} {b : Box P U} (hi : InvC G s b) {ℓ : ℕ} {r r' : Run I.PK P.b}
    (e : s.2.runs ℓ = some r) (l : r.Later r') (m : r'.made = r.made) (gd : r.Good P → r'.Good P) (log) :
    InvC G (s.1, { s.2 with runs := update s.2.runs ℓ (some r'), log := log }) b := by
  have runs' : ∀ k q, s.2.runs k = some q → ∃ q', update s.2.runs ℓ (some r') k = some q' ∧ q.Later q' ∧ q'.made = q.made ∧
      (q.Good P → q'.Good P) := fun k q eq => by
    by_cases c : k = ℓ
    · subst c; rw [e] at eq; cases eq; exact ⟨r', update_self .., l, m, gd⟩
    · exact ⟨q, (update_of_ne c ..).trans eq, .refl q, rfl, id⟩
  refine ⟨fun h x dg body q f e' => ?_, fun h mm => ?_, hi.written, fun k q eq => ?_⟩
  · rcases hi.made h x dg body q f e' with ⟨q0, hq, gr, lab⟩ | w
    · obtain ⟨q1, hq1, l1, -, -⟩ := runs' _ q0 hq
      refine .inl ⟨q1, hq1, by rw [l1.p, l1.L, l1.i]; exact gr, ?_⟩
      rcases lab with lab | ⟨o, ho, lab⟩
      · exact .inl (by rw [l1.h, l1.i]; exact lab)
      · exact .inr ⟨o, l1.opened o ho, by rw [l1.i]; exact lab⟩
    · exact .inr w
  · obtain ⟨q0, hq, le⟩ := hi.used h mm
    obtain ⟨q1, hq1, -, m1, -⟩ := runs' _ q0 hq
    exact ⟨q1, hq1, by rw [m1]; exact le⟩
  · dsimp only at eq
    by_cases c : k = ℓ
    · subst c; rw [update_self] at eq; cases eq
      obtain ⟨lt, g0⟩ := hi.good k r e
      exact ⟨lt, gd g0⟩
    · rw [update_of_ne c] at eq; exact hi.good k q eq

/-- Box code with no commitment keeps the invariants, the state staying. -/
theorem invC_boxNoCommit (g : Table P I) (J : Set (Handle P U)) {α : Type} (p : Steps.Boxed P I U α) (hp : CommitsIn ∅ p)
    {G : Option (ℕ × ℕ)} {s : Held P I} {b : Box P U} (hi : InvC G s b) :
    ∀ y ∈ (leftAt g J p b).support, InvC G s y.2 := by
  intro y hy
  obtain ⟨eu, em, ek, -, ew⟩ := noCommit_leftAt g J p hp b y hy
  refine ⟨fun h x dg body q f e => ?_, fun h m => hi.used h (eu ▸ m), ew hi.written, hi.good⟩
  rcases hi.made h x dg body q f (em h _ e) with l | ⟨w, ep, kw⟩
  · exact .inl l
  · exact .inr ⟨w, ep, ek _ kw⟩
theorem after_parts (d : Desk P I U) (s : Held P I) (b : Box P U) :
    (d.after s b).s = s ∧ (d.after s b).b = b ∧ (d.after s b).grp = d.grp := by
  unfold Desk.after Desk.raise; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
/-- What the left desk keeps over a move of the game's own code. -/
theorem invL_plain (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P))
    (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) (J : Set (Handle P U)) (x : Move P I)
    (d : Desk P I U) (t : Signers P) {G : Option (ℕ × ℕ)}
    (hb : ∀ z ∈ (leftAt (tableOf γ t.2.table) J (boxHost P I U x d.s) d.b).support, InvC G z.1.2 z.2) :
    ∀ y ∈ (runAt mh γ (plain P I J x d) t).support,
      y.1.2.flag ≠ .fair ∨ (InvC G y.1.2.s y.1.2.b ∧ ¬ Twins y.1.2.s.2 ∧ y.1.2.grp = d.grp) := by
  intro y hy
  rw [runAt_plain mh hh] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  by_cases f : (d.after z.1.2 z.2).flag = .fair
  · obtain ⟨-, tw, -⟩ := after_clean f
    obtain ⟨es, eb, eg⟩ := after_parts d z.1.2 z.2
    right
    dsimp only
    rw [es, eb, eg]
    exact ⟨hb z hz, tw, rfl⟩
  · exact .inl f

theorem runAt_boxed_mem {mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)}
    (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) (J : Set (Handle P U)) {α : Type}
    {p : Steps.Boxed P I U α} {b : Box P U} {t : Signers P} {z : (α × Box P U) × Signers P}
    (hz : z ∈ (runAt mh γ (boxed P I U J p b) t).support) :
    z.2 = t ∧ z.1 ∈ (leftAt (tableOf γ t.2.table) J p b).support := by
  rw [runAt_boxed γ hh] at hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  exact ⟨rfl, hw⟩
theorem after_inv {d : Desk P I U} {S : Held P I} {B : Box P U} {G : Option (ℕ × ℕ)} (h : InvC G S B) (eg : d.grp = G) :
    (d.after S B).flag ≠ .fair ∨ (InvC G (d.after S B).s (d.after S B).b ∧ ¬ Twins (d.after S B).s.2 ∧ (d.after S B).grp = G) := by
  by_cases f : (d.after S B).flag = .fair
  · obtain ⟨-, tw, -⟩ := after_clean f
    obtain ⟨es', eb', eg'⟩ := after_parts d S B
    right; rw [es', eb', eg', eg]; exact ⟨h, tw, rfl⟩
  · exact .inl f
theorem after_raise_inv {d : Desk P I U} {S : Held P I} {B : Box P U} {G : Option (ℕ × ℕ)} {c : Prop} (h : InvC G S B)
    (eg : d.grp = G) : ((d.after S B).raise c .lost).flag ≠ .fair ∨ (InvC G ((d.after S B).raise c .lost).s
      ((d.after S B).raise c .lost).b ∧ ¬ Twins ((d.after S B).raise c .lost).s.2 ∧ ((d.after S B).raise c .lost).grp = G) := by
  by_cases f : ((d.after S B).raise c .lost).flag = .fair
  · have f' := raise_flag_fair f (by simp)
    rcases after_inv (d := d) h eg with k | ⟨i1, i2, i3⟩
    · exact absurd f' k
    · right
      have eb : ((d.after S B).raise c .lost).b = (d.after S B).b := by unfold Desk.raise; split_ifs <;> rfl
      rw [raise_s, eb, raise_grp]
      exact ⟨i1, i2, i3⟩
  · exact .inl f
/-- A target's Open keeps the invariants. -/
theorem invL_openTarget {mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)}
    (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) {ℓ : ℕ} (S ds salt sum terms)
    {r : Run I.PK P.b} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (hi : InvC d.grp d.s d.b) (t : Signers P) :
    ∀ y ∈ (runAt mh γ (openTarget P I ℓ S ds salt sum terms r d) t).support,
      y.1.2.flag ≠ .fair ∨ (InvC d.grp y.1.2.s y.1.2.b ∧ ¬ Twins y.1.2.s.2 ∧ y.1.2.grp = d.grp) := by
  intro y hy
  unfold openTarget at hy
  obtain ⟨z0, hz0, hy⟩ := runAt_bind_mem mh hy
  obtain ⟨et0, hw0⟩ := runAt_boxed_mem hh ∅ hz0
  have kz : Keeps P r (z0.1.1.1, z0.1.1.2) ∧ z0.1.1.2.made = r.made :=
    ⟨leftAt_leaves _ ∅ (leaves_via (keeps_open S ds salt sum terms r) _) d.b z0.1 hw0,
      leftAt_leaves _ ∅ (leaves_via (made_open S ds salt sum terms r) _) d.b z0.1 hw0⟩
  have ib1 : InvC d.grp d.s z0.1.2 := invC_boxNoCommit _ ∅ _ (CommitsIn.via _) hi z0.1 hw0
  have fin : ∀ (r' : Run I.PK P.b) (b' : Box P U) (d0 : Desk P I U), d0.grp = d.grp → d0.s = d.s →
      r.Later r' → r'.made = r.made → (r.Good P → r'.Good P) → InvC d.grp d.s b' →
      (d0.after (d.s.put ℓ r') b').flag ≠ .fair ∨ (InvC d.grp (d0.after (d.s.put ℓ r') b').s (d0.after (d.s.put ℓ r') b').b ∧
        ¬ Twins (d0.after (d.s.put ℓ r') b').s.2 ∧ (d0.after (d.s.put ℓ r') b').grp = d.grp) := by
    intro r' b' d0 eg es l m gd ib
    by_cases f : (d0.after (d.s.put ℓ r') b').flag = .fair
    · obtain ⟨-, tw, -⟩ := after_clean f
      obtain ⟨es', eb', eg'⟩ := after_parts d0 (d.s.put ℓ r') b'
      right
      rw [es', eb', eg', eg]
      exact ⟨invC_put ib e l m gd _, tw, rfl⟩
    · exact .inl f
  split at hy
  · rename_i a o h1 h2
    obtain ⟨z1, hz1, hy⟩ := runAt_bind_mem mh hy
    rw [runAt_map] at hz1
    obtain ⟨z1', hz1', rfl⟩ := (PMF.mem_support_map_iff ..).1 hz1
    obtain ⟨et1, hw1⟩ := runAt_boxed_mem hh ∅ hz1'
    have ib2 : InvC d.grp d.s z1'.1.2 := invC_boxNoCommit _ ∅ _ (CommitsIn.notes _ _ _) ib1 z1'.1 hw1
    obtain ⟨z2, -, hy⟩ := runAt_bind_mem mh hy
    obtain ⟨z3, -, hy⟩ := runAt_bind_mem mh hy
    obtain ⟨z4, hz4, hy⟩ := runAt_bind_mem mh hy
    rw [showAs, runAt_bind] at hz4
    obtain ⟨z5, hz5, hz4⟩ := (PMF.mem_support_bind_iff ..).1 hz4
    rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hz4
    rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
    subst hz4 hy
    have l : r.Later { z0.1.1.2 with op := z5.1 } :=
      ⟨kz.1.1.p, kz.1.1.L, kz.1.1.h, kz.1.1.i, kz.1.1.opened, kz.1.1.key⟩
    exact fin _ _ _ rfl rfl l kz.2 (fun G => by
      have := kz.1.2 G; exact ⟨this.1, this.2.1, fun o' ho' => this.2.2 o' ho'⟩) (invC_showAs ib2 _ _ _ _ _ _)
  · rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
    subst hy
    exact fin _ _ _ rfl rfl kz.1.1 kz.2 kz.1.2 ib1

/-- A target's Reveal keeps the invariants. -/
theorem invL_revealTarget {mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)}
    (hh : ∀ y t, mh (.hash y) t = (·, t) <$> ShortLived.look t.2.table y) {ℓ : ℕ} (n salt ds sum ctx M)
    {r : Run I.PK P.b} {d : Desk P I U} (e : d.s.2.runs ℓ = some r) (hi : InvC d.grp d.s d.b) (t : Signers P) :
    ∀ y ∈ (runAt mh γ (revealTarget P I ℓ n salt ds sum ctx M r d) t).support,
      y.1.2.flag ≠ .fair ∨ (InvC d.grp y.1.2.s y.1.2.b ∧ ¬ Twins y.1.2.s.2 ∧ y.1.2.grp = d.grp) := by
  intro y hy
  unfold revealTarget at hy
  obtain ⟨z0, hz0, hy⟩ := runAt_bind_mem mh hy
  obtain ⟨et0, hw0⟩ := runAt_boxed_mem hh ∅ hz0
  have kz : Keeps P r (z0.1.1.1, z0.1.1.2) ∧ z0.1.1.2.made = r.made :=
    ⟨leftAt_leaves _ ∅ (leaves_via (keeps_reveal n salt ds sum ctx M r) _) d.b z0.1 hw0,
      leftAt_leaves _ ∅ (leaves_via (made_reveal (a := d.s.1.1) n salt ds sum ctx M r) _) d.b z0.1 hw0⟩
  have ib1 : InvC d.grp d.s z0.1.2 := invC_boxNoCommit _ ∅ _ (CommitsIn.via _) hi z0.1 hw0
  split at hy
  · rename_i a o w op cm β h1 h2 h3
    obtain ⟨z1, hz1, hy⟩ := runAt_bind_mem mh hy
    rw [runAt_map] at hz1
    obtain ⟨z1', hz1', rfl⟩ := (PMF.mem_support_map_iff ..).1 hz1
    obtain ⟨et1, hw1⟩ := runAt_boxed_mem hh ∅ hz1'
    have ib2 : InvC d.grp d.s z1'.1.2 := invC_boxNoCommit _ ∅ _ (CommitsIn.notes _ _ _) ib1 z1'.1 hw1
    obtain ⟨z2, -, hy⟩ := runAt_bind_mem mh hy
    obtain ⟨z3, -, hy⟩ := runAt_bind_mem mh hy
    obtain ⟨z4, hz4, hy⟩ := runAt_bind_mem mh hy
    rw [showAs, runAt_bind] at hz4
    obtain ⟨z5, hz5, hz4⟩ := (PMF.mem_support_bind_iff ..).1 hz4
    rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hz4
    rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
    subst hz4 hy
    dsimp only
    exact after_raise_inv (invC_put (r' := { z0.1.1.2 with nonces := update z0.1.1.2.nonces n (some ⟨w, z5.1, cm, some β⟩) })
      (invC_showAs ib2 _ _ _ _ _ _) e ⟨kz.1.1.p, kz.1.1.L, kz.1.1.h, kz.1.1.i, kz.1.1.opened,
      kz.1.1.key⟩ kz.2 (fun G => by have := kz.1.2 G; exact ⟨this.1, this.2.1, fun o' ho' => this.2.2 o' ho'⟩) _) rfl
  · rw [show runAt mh γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
    subst hy
    dsimp only
    exact after_inv (invC_put ib1 e kz.1.1 kz.2 kz.1.2 _) rfl

/-- The invariants read the state, the box and the group alone. -/
theorem InvL.of_parts {d d' : Desk P I U} (h : InvL d) (es : d'.s = d.s) (eb : d'.b = d.b) (eg : d'.grp = d.grp) : InvL d' :=
  ⟨by rw [es, eb, eg]; exact h.box, by rw [es]; exact h.twins⟩
theorem keepsInv_raise {d : Desk P I U} (h : d.flag ≠ .fair ∨ InvL d) (c : Prop) (f : Flag) :
    (d.raise c f).flag ≠ .fair ∨ InvL (d.raise c f) := by
  rcases h with h | h
  · left; unfold Desk.raise; rw [if_neg fun e => h e.1]; exact h
  · right; exact h.of_parts (raise_s ..) (by unfold Desk.raise; split_ifs <;> rfl) (raise_grp ..)
theorem keepsInv_record {d : Desk P I U} (h : d.flag ≠ .fair ∨ InvL d) (c : Prop) (ℓ n k : ℕ) :
    (d.record c ℓ n k).flag ≠ .fair ∨ InvL (d.record c ℓ n k) := by
  unfold Desk.record
  dsimp only
  apply keepsInv_raise
  rcases h with h | h
  · exact .inl h
  · exact .inr (h.of_parts rfl rfl rfl)
/-- **What the left host keeps.** -/
theorem invL_step (W : Widths) (u : ℕ) (x : Move P I) (d : Desk P I U) (t : Signers P) (hi : InvL d)
    (hgu : ∀ r, d.s.2.runs u = some r → d.grp = some (r.p, rank r.L r.i))
    (hgr : ∀ g, d.grp = some g → ∃ r, d.s.2.runs u = some r) :
    ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (host P I (ofRun P U u) u (u + 1) x d) t).support, y.1.2.flag ≠ .fair ∨ InvL y.1.2 := by
  have hh := manyHost_hash (P := P) (U := U) (W := W) (u + 1)
  have pl : ∀ (J : Set (Handle P U)) (x : Move P I), NoCommit x →
      ∀ y ∈ (runAt (manyHost P U W (u + 1)) γ (plain P I J x d) t).support, y.1.2.flag ≠ .fair ∨ InvL y.1.2 := by
    intro J x hx y hy
    rcases invL_plain _ hh J x d t (invC_noCommit _ J x hx hi.box) y hy with k | ⟨i1, i2, i3⟩
    · exact .inl k
    · exact .inr ⟨by rw [i3]; exact i1, i2⟩
  intro y hy
  cases x with
  | point x =>
    simp only [host] at hy
    rw [runAt_map] at hy
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact .inr hi
  | offer p L i =>
    simp only [host] at hy
    generalize hG : (if d.grp = none ∧ d.s.2.next = u then some (p, rank L i) else d.grp) = G' at hy
    rw [runAt_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [runAt_plain _ hh] at hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    have hJ : ∀ h, handle P U d.s.2.next 0 = some h →
        h ∈ (if u + 1 ≤ d.s.2.next ∧ G' = some (p, rank L i) then Set.univ else ofRun P U u) → G' = some (p, rank L i) := by
      intro h eh m
      by_cases c : u + 1 ≤ d.s.2.next ∧ G' = some (p, rank L i)
      · exact c.2
      · rw [if_neg c] at m
        have e1 : h.1.val = u := m
        rw [(handle_eq.1 eh).1] at e1
        rw [← hG]
        cases eg : d.grp with
        | none => rw [if_pos ⟨rfl, e1⟩]
        | some g =>
          obtain ⟨r, hr⟩ := hgr g eg
          have := (hi.box.good u r hr).1
          omega
    have hgrp : ∀ gg, d.grp = some gg → G' = some gg := fun gg e => by
      rw [← hG, if_neg fun c => by rw [e] at c; exact nomatch c.1]; exact e
    have inv := invC_offer _ _ p L i hi.box hgrp hJ w hw
    dsimp only
    by_cases f : (d.after w.1.2 w.2).flag = .fair
    · obtain ⟨-, tw, -⟩ := after_clean f
      obtain ⟨es, eb, eg⟩ := after_parts d w.1.2 w.2
      right
      split_ifs with k
      · refine ⟨?_, by dsimp only; rw [es]; exact tw⟩
        dsimp only
        rw [es, eb]
        simpa [k] using inv
      · refine ⟨?_, by rw [es]; exact tw⟩
        rw [es, eb, eg]
        simpa [k] using inv
    · left
      split_ifs <;> exact f
  | «open» ℓ S ds salt sum terms =>
    simp only [host] at hy
    split at hy
    · rename_i r e
      split_ifs at hy
      · rcases invL_openTarget (γ := γ) hh S ds salt sum terms e hi.box t y hy with k | ⟨i1, i2, i3⟩
        · exact .inl k
        · exact .inr ⟨by rw [i3]; exact i1, i2⟩
      · exact pl _ (.open ℓ S ds salt sum terms) trivial y hy
    · exact pl _ (.open ℓ S ds salt sum terms) trivial y hy
  | commit ℓ =>
    simp only [host] at hy
    have hJ : ∀ (r : Run I.PK P.b) (h : Handle P U), d.s.2.runs ℓ = some r → handle P U ℓ (r.made + 1) = some h →
        h ∈ (if u + 1 ≤ ℓ ∧ d.InGroup ℓ then Set.univ else ofRun P U u) → d.grp = some (r.p, rank r.L r.i) := by
      intro r h e eh m
      split_ifs at m with c
      · obtain ⟨r', e', g⟩ := c.2
        rw [e] at e'; cases e'; exact g
      · have : h.1.val = u := m
        rw [(handle_eq.1 eh).1] at this
        subst this
        exact hgu r e
    rcases invL_plain _ hh _ (.commit ℓ) d t (invC_commit _ _ ℓ hi.box hJ) y hy with k | ⟨i1, i2, i3⟩
    · exact .inl k
    · exact .inr ⟨by rw [i3]; exact i1, i2⟩
  | finish ℓ ops =>
    simp only [host] at hy
    rw [runAt_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact keepsInv_raise (pl _ (.finish ℓ ops) trivial z hz) _ _
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host] at hy
    split at hy
    · rename_i r e
      rw [runAt_map] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have inner : z.1.2.flag ≠ .fair ∨ InvL z.1.2 := by
        split_ifs at hz
        · rcases invL_revealTarget (γ := γ) hh n salt ds sum ctx M e hi.box t z hz with k | ⟨i1, i2, i3⟩
          · exact .inl k
          · exact .inr ⟨by rw [i3]; exact i1, i2⟩
        · exact pl _ (.reveal ℓ n salt ds sum ctx M) trivial z hz
      dsimp only
      split_ifs
      · exact keepsInv_record inner _ _ _ _
      · exact inner
    · exact pl _ (.reveal ℓ n salt ds sum ctx M) trivial y hy
  | answer ℓ n ops =>
    simp only [host] at hy
    obtain ⟨z, hz, hy⟩ := runAt_bind_mem _ hy
    have inner := pl _ (.answer ℓ n ops) trivial z hz
    split_ifs at hy
    · obtain ⟨z', -, hy⟩ := runAt_bind_mem _ hy
      rw [show runAt _ γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
      subst hy; exact inner
    · rw [show runAt _ γ (pure _ : Low P I _) _ = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
      subst hy; exact inner
  | corrupt p =>
    simp only [host] at hy
    rw [runAt_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact keepsInv_raise (pl _ (.corrupt p) trivial z hz) _ _
  | other p ctx M => exact pl _ (.other p ctx M) trivial y hy
end Nilas.U.Hands
