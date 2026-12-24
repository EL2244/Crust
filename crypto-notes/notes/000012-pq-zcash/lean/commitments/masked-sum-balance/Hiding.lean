import Masks
/-! Masks from pairwise pads, and the last step of Theorem 2 and of Proposition 6: the masked values are simulated from
the honest total. -/
namespace MaskedSum
open Finset BigOperators

variable {I S A K M Γ Y R Out : Type*} [Fintype I] [LinearOrder I] [DecidableEq S] [AddCommGroup K] [AddCommGroup M]
  (sess : I → S) (matched : SimpleGraph I)

/-! ### Round 1 -/

/-- r i j is the pad that i holds for the pair i, j. The two pads of a matched pair are equal. -/
def pads (M : Type*) [AddCommGroup M] (matched : SimpleGraph I) : AddSubgroup (I → I → M) where
  carrier := {r | ∀ i j, matched.Adj i j → r i j = r j i}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb i j h => by simp [ha i j h, hb i j h]
  neg_mem' := fun {a} ha i j h => by simp [ha i j h]

noncomputable instance [Finite M] : Fintype (pads M matched) := Fintype.ofFinite _

/-- μ_i = Σ_{j>i} r_ij - Σ_{j<i} r_ij, over the parties j of the session of i. -/
def maskOf (r : I → I → M) (i : I) : M :=
  ∑ j with sess j = sess i ∧ i < j, r i j - ∑ j with sess j = sess i ∧ j < i, r i j

/-- All the pairs of the session are matched. -/
def AllMatched (s : S) : Prop := ∀ i j, sess i = s → sess j = s → i ≠ j → matched.Adj i j

def maskHom : pads M matched →+ (I → M) where
  toFun r := maskOf sess r
  map_zero' := by ext; simp [maskOf]
  map_add' a b := by ext; simp [maskOf, sum_add_distrib]; abel

theorem maskOf_single {a b : I} (e : sess b = sess a) (n : a ≠ b) (x : M) :
    maskOf sess (Pi.single a (Pi.single b (if a < b then x else -x))) = Pi.single a x := by
  ext i
  by_cases h : i = a
  · subst h
    rcases lt_or_gt_of_ne n with l | l <;> simp [maskOf, Pi.single_apply, e, l, l.not_gt]
  · simp [maskOf, h]

theorem range_maskHom : (maskHom sess matched (M := M)).range = zeroSum M sess (AllMatched sess matched) := by
  classical
  have split : ∀ a b, sess b = sess a → a ≠ b → ¬ matched.Adj a b → ∀ x : M,
      Pi.single a x ∈ (maskHom sess matched (M := M)).range := fun a b e n h x =>
    ⟨⟨_, fun i j hij => by
      have h1 : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact h hij
      have h2 : ¬ (j = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact h hij.symm
      show (Pi.single a (Pi.single b _) : I → I → M) i j = (Pi.single a (Pi.single b _) : I → I → M) j i
      rw [Pi.single_apply, Pi.single_apply, ite_apply, ite_apply, Pi.single_apply, Pi.single_apply, Pi.zero_apply,
        Pi.zero_apply, ← ite_and, ← ite_and, if_neg h1, if_neg h2]⟩, maskOf_single sess e n x⟩
  have pair : ∀ a b, sess b = sess a → ∀ x : M,
      Pi.single a x - Pi.single b x ∈ (maskHom sess matched (M := M)).range := fun a b e x => by
    by_cases n : a = b
    · simp [n]
    refine ⟨⟨Pi.single a (Pi.single b (if a < b then x else -x)) +
      Pi.single b (Pi.single a (if b < a then -x else - -x)), fun i j _ => ?_⟩, ?_⟩
    · have : (if b < a then -x else - -x) = if a < b then x else -x := by
        rcases lt_or_gt_of_ne n with l | l <;> simp [l, l.not_gt]
      simp only [this, Pi.add_apply, Pi.single_apply, ite_apply, Pi.zero_apply, ← ite_and, and_comm, add_comm]
    · have := (maskHom sess ⊥ (M := M)).map_add ⟨Pi.single a (Pi.single b (if a < b then x else -x)), by simp [pads]⟩
        ⟨Pi.single b (Pi.single a (if b < a then -x else - -x)), by simp [pads]⟩
      refine this.trans ?_
      show maskOf sess _ + maskOf sess _ = _
      rw [maskOf_single sess e n, maskOf_single sess e.symm (Ne.symm n), Pi.single_neg, sub_eq_add_neg]
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩ s hs
    show ∑ i with sess i = s, maskOf sess r.1 i = 0
    simp only [maskOf, sum_sub_distrib, sub_eq_zero, sum_filter, ← ite_sum_zero]
    simp only [← sum_ite_irrel, ite_sum_zero, ← ite_and]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    refine if_ctx_congr (by constructor <;> rintro ⟨rfl, a, b⟩ <;> exact ⟨a, a.symm, b⟩) (fun h => ?_) fun _ => rfl
    exact r.2 _ _ (hs _ _ (h.2.1.trans h.1) h.1 h.2.2.ne)
  · intro μ hμ
    let rep : I → I := fun i => (univ.filter fun j => sess j = sess i).min' ⟨i, by simp⟩
    have hr : ∀ i, sess (rep i) = sess i := fun i =>
      (mem_filter.1 (min'_mem (univ.filter fun j => sess j = sess i) ⟨i, by simp⟩)).2
    have hr' : ∀ i j, rep i = rep j ↔ sess i = sess j := fun i j =>
      ⟨fun e => by rw [← hr i, e, hr], fun e => by simp only [rep, e]⟩
    have e : μ = ∑ i, (Pi.single i (μ i) - Pi.single (rep i) (μ i)) +
        ∑ a ∈ univ.image rep, Pi.single a (∑ i with sess i = sess a, μ i) := by
      rw [sum_sub_distrib, univ_sum_single, ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image rep) (g := rep)
        (fun i _ => mem_image_of_mem _ (mem_univ i)), sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨b, _, rfl⟩ := mem_image.1 ha
      refine Eq.trans ?_ (map_sum (AddMonoidHom.single (fun _ : I => M) (rep b)) _ _).symm
      exact sum_congr (by ext; simp [hr', hr]) fun i hi => by
        rw [(hr' i b).2 ((mem_filter.1 hi).2.trans (hr b))]; rfl
    rw [e]
    refine add_mem (sum_mem fun i _ => pair _ _ (hr i) _) (sum_mem fun a _ => ?_)
    by_cases t : AllMatched sess matched (sess a)
    · simp [hμ _ t]
    · simp only [AllMatched, not_forall] at t
      obtain ⟨i, j, hi, hj, n, h⟩ := t
      exact sub_add_cancel (Pi.single a _ : I → M) _ ▸ add_mem (pair a i hi _) (split i j (hj.trans hi.symm) n h _)

/-- Uniform pads give uniform masks, with sum zero in the sessions in which all pairs are matched and free in those
with a split pair. -/
theorem pads_uniform [Fintype M] (p : (I → M) → Prop) :
    pr (fun r : pads M matched => p (maskOf sess r.1)) =
    pr (fun μ : zeroSum M sess (AllMatched sess matched) => p μ.1) := by
  rw [pr_eq, pr_eq]
  exact ex_hom_range (maskHom sess matched) _ (range_maskHom sess matched) fun μ => ind (p μ)

/-! ### The real and the ideal masked values -/

/-- What is public in a request for an answer: the party, the digest y that it is shown, and the part ν of its mask
that comes from pads shared with the coalition. -/
structure Request (I Y M : Type*) where
  i : I
  y : Y
  ν : M

/-- A request with the party's net value. -/
abbrev Query (I Y M A : Type*) := Request I Y M × (A →₀ ℤ)

variable (C : Code A K M Γ) (G : Y → Γ) (agree : Set Y → Prop) (close : Set Γ → K → K → K)

/-- The party's masked value, from the inner pads r. -/
noncomputable def real (r : I → I → M) (_ : History I (Query I Y M A) K) (q : Query I Y M A) : K :=
  C.lam (G q.1.y) (maskOf sess r q.1.i + q.1.ν) + C.phi (G q.1.y) q.2

open Classical in
/-- The honest total V, given when the last member of the session answers and the views agree. -/
noncomputable def leak (h : History I (Query I Y M A) K) (q : Query I Y M A) : Option (A →₀ ℤ) :=
  if Last sess (fun _ => True) (·.1.i) h q ∧ agree (challenges sess (·.1.i) (·.1.y) h q) then
    some (q.2 + earlier sess (·.1.i) h q (·.1.2)) else none

open Classical in
/-- The simulator sees requests without values, its own earlier answers, the marks on pairs and the leak. -/
noncomputable def simulator (u : I → K) (h : History I (Request I Y M) K) (q : Request I Y M) :
    Option (A →₀ ℤ) → K
  | none => u q.i
  | some V =>
    if AllMatched sess matched (sess q.i) then
      close (G '' challenges sess (·.i) (·.y) h q)
        (C.lam (G q.y) (q.ν + earlier sess (·.i) h q (·.1.ν)) + C.phi (G q.y) V - earlier sess (·.i) h q (·.2)) (u q.i)
    else u q.i

noncomputable def ideal (u : I → K) (h : History I (Query I Y M A) K) (q : Query I Y M A) : K :=
  simulator sess matched C G close u (fun j => (h j).map fun e => (e.1.1, e.2)) q.1 (leak sess agree h q)

open Classical in
/-- What the lock ensures (Game 4): in a session of matched pairs, the last answer is not seen unless all the digests
are equal. -/
noncomputable def lock (h : History I (Query I Y M A) K) (q : Query I Y M A) (z : K) : Option K :=
  if Last sess (AllMatched sess matched) (·.1.i) h q ∧ ¬ (challenges sess (·.1.i) (·.1.y) h q).Subsingleton then none
  else some z

/-! #### Proofs -/
section
variable {Q Q' N N' : Type*} (who : Q → I) [AddCommMonoid N] [AddCommMonoid N']

omit [AddCommGroup K] in
theorem earlier_map (f : Q → Q') (who' : Q' → I) (hw : ∀ q, who' (f q) = who q) (h : History I Q K) (q : Q)
    (e : Q' × K → N) : earlier sess who' (fun j => (h j).map fun e => (f e.1, e.2)) (f q) e =
      earlier sess who h q fun x => e (f x.1, x.2) :=
  sum_congr (by simp [hw]) fun j _ => by beta_reduce; cases h j <;> rfl

omit [AddCommGroup K] [Fintype I] [LinearOrder I] [DecidableEq S] in
theorem challenges_map (f : Q → Q') (who' : Q' → I) (hw : ∀ q, who' (f q) = who q) (c : Q' → Y) (h : History I Q K)
    (q : Q) : G '' challenges sess who' c (fun j => (h j).map fun e => (f e.1, e.2)) (f q) =
      challenges sess who (fun q => G (c (f q))) h q := by
  ext γ; constructor
  · rintro ⟨_, rfl | ⟨j, q', z, a, b, d, rfl⟩, rfl⟩
    · exact .inl rfl
    · obtain ⟨⟨q'', z'⟩, d', e⟩ := Option.map_eq_some_iff.1 d
      cases e
      exact .inr ⟨j, q'', z', hw q ▸ a, hw q ▸ b, d', rfl⟩
  · rintro (rfl | ⟨j, q', z, a, b, d, rfl⟩)
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr ⟨j, f q', z, (hw q).symm ▸ a, (hw q).symm ▸ b, by simp [d], rfl⟩, rfl⟩

omit [AddCommGroup K] in
theorem map_earlier (π : N →+ N') (h : History I Q K) (q : Q) (e : Q × K → N) :
    π (earlier sess who h q e) = earlier sess who h q fun x => π (e x) := by
  rw [earlier, map_sum]; exact sum_congr rfl fun j _ => by cases h j <;> simp

omit [AddCommGroup K] in
theorem earlier_add (h : History I Q K) (q : Q) (e e' : Q × K → N) :
    earlier sess who h q e + earlier sess who h q e' = earlier sess who h q fun x => e x + e' x := by
  rw [earlier, earlier, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by cases h j <;> simp

omit [AddCommGroup K] in
theorem earlier_congr (c : Q → Y) (h : History I Q K) (q : Q) (e e' : Q × K → N)
    (he : ∀ x, c x.1 ∈ challenges sess who c h q → e x = e' x) : earlier sess who h q e = earlier sess who h q e' :=
  sum_congr rfl fun j hj => by
    cases a : h j with
    | none => rfl
    | some x => exact he x (.inr ⟨j, x.1, x.2, (mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2, a, rfl⟩)

/-- f reads the history only in the session of the query. -/
def InSession {α : Type*} (f : History I Q K → Q → α) : Prop :=
  ∀ h h' q, (∀ j, sess j = sess (who q) → h j = h' j) → f h q = f h' q

omit [AddCommGroup K] [AddCommGroup M] [Fintype I] [LinearOrder I] [DecidableEq S] in
theorem last_in (tied : S → Prop) : InSession (K := K) sess who (Last sess tied who) := fun h h' q e =>
  congrArg _ (forall_congr fun j => propext (imp_congr_right fun a => by rw [e j a]))

omit [AddCommGroup K] [AddCommGroup M] [Fintype I] [LinearOrder I] [DecidableEq S] in
theorem challenges_in (c : Q → Y) : InSession (K := K) sess who (challenges sess who c) := fun h h' q e => by
  ext γ
  refine or_congr_right (exists_congr fun j => exists_congr fun _ => exists_congr fun _ => and_congr_right fun a => ?_)
  rw [e j a]

omit [AddCommGroup K] in
theorem earlier_in (f : Q × K → N) : InSession sess who fun h q => earlier sess who h q f := fun h h' q e =>
  sum_congr rfl fun j hj => by rw [e j (mem_filter.1 hj).2.1]

omit [AddCommGroup K] [Fintype I] [DecidableEq S] in
theorem play_hidden (a a' : History I Q K → Q → K) (see : History I Q K → Q → K → R) (ha : InSession sess who a')
    (hs : InSession sess who see)
    (e : ∀ h q, a h q = a' h q ∨ Last sess (fun _ => True) who h q ∧ ∀ z z', see h q z = see h q z') (t : Alg Q R Out) :
    ∀ done h h', Once who t done → (∀ j, (h j).isSome → j ∈ done) →
      (∀ j, h j = h' j ∨ ∀ i, sess i = sess j → i ∈ done) → play who a see t h = play who a' see t h' := by
  induction t with
  | out o => intros; rfl
  | ask q k ih =>
    intro done h h' ho hd hh
    have s : ∀ j, sess j = sess (who q) → h j = h' j := fun j a => (hh j).resolve_right fun b => ho.1 (b _ a.symm)
    have : see h q (a h q) = see h' q (a' h' q) := by
      rw [← hs h h' q s, ← ha h h' q s]
      exact (e h q).elim (fun e => by rw [e]) fun e => e.2 _ _
    simp only [play, this]
    refine ih _ _ _ _ (ho.2 _) (fun j b => ?_) fun j => ?_
    · by_cases c : j = who q
      · simp [c]
      · exact mem_insert_of_mem (hd j (by simpa [c] using b))
    · by_cases c : j = who q
      · subst c
        refine (e h q).imp (fun e => by simp [e, ha h h' q s]) fun e i b => ?_
        by_cases d : i = who q
        · simp [d]
        · exact mem_insert_of_mem (hd i (e.1.2 i b d))
      · exact (hh j).imp (fun e => by simp [c, e]) fun e i b => mem_insert_of_mem (e i b)
end

theorem ideal_in (u : I → K) : InSession sess (·.1.i) (ideal sess matched C G agree close u) := fun h h' q e => by
  have e' : ∀ j, sess j = sess q.1.i → (h j).map (fun e => (e.1.1, e.2)) = (h' j).map fun e => (e.1.1, e.2) :=
    fun j a => by rw [e j a]
  have l : leak sess agree h q = leak sess agree h' q := by
    unfold leak
    rw [last_in sess (·.1.i) _ h h' q e, challenges_in sess (·.1.i) _ h h' q e]
    simp only [earlier_in sess (·.1.i) _ h h' q e]
  unfold ideal
  rw [l]
  cases leak sess agree h' q with
  | none => rfl
  | some V => simp only [simulator, challenges_in sess _ _ _ _ q.1 e', earlier_in sess _ _ _ _ q.1 e']

theorem hiding_general [Fintype K] [Fintype M] (hc : Closes I C.lam close)
    (see : History I (Query I Y M A) K → Query I Y M A → K → R) (hs : InSession sess (·.1.i) see)
    (yes : ∀ (D : Set Y) s s' u, agree D → (∀ (N : Type _) [AddCommGroup N] (π : K →+ N) y, y ∈ D →
      (∀ y' ∈ D, ∀ ν v, π (C.lam (G y') ν + C.phi (G y') v) = π (C.lam (G y) ν + C.phi (G y) v)) → π s = π s') →
      D.Nonempty → close (G '' D) s u = close (G '' D) s' u)
    (no : ∀ h q, Last sess (AllMatched sess matched) (·.1.i) h q → ¬ agree (challenges sess (·.1.i) (·.1.y) h q) →
      (∀ s u, close (G '' challenges sess (·.1.i) (·.1.y) h q) s u = u) ∨ ∀ z z', see h q z = see h q z')
    (t : Alg (Query I Y M A) R Out) (ho : Once (·.1.i) t ∅) (p : Out → Prop) :
    pr (fun r : pads M matched => p (play (·.1.i) (real sess C G r.1) see t fun _ => none)) =
    pr (fun u => p (play (·.1.i) (ideal sess matched C G agree close u) see t fun _ => none)) := by
  let g : Query I Y M A → K := fun q => C.lam (G q.1.y) q.1.ν + C.phi (G q.1.y) q.2
  have r : ∀ r, real sess C G r = fun _ q => C.lam (G q.1.y) (maskOf sess r q.1.i) + g q := fun r => by
    ext h q; simp [real, g, add_assoc]
  simp only [r]
  rw [pads_uniform sess matched fun μ => p (play (·.1.i) (fun _ q => C.lam (G q.1.y) (μ q.1.i) + g q) see t _),
    masks_general sess _ (·.1.i) (fun q => G q.1.y) g C.lam close hc see t ho p]
  refine congrArg _ (funext fun u => congrArg p (play_hidden sess _ _ _ see (ideal_in sess matched C G agree close u) hs
    (fun h q => ?_) t ∅ _ _ ho (by simp) fun _ => .inl rfl))
  have c := challenges_map sess G (fun q : Query I Y M A => q.1.i) id (·.1.i) (fun _ => rfl) (·.1.y) h q
  simp only [id, Prod.mk.eta, Option.map_id_fun', id] at c
  by_cases l : Last sess (AllMatched sess matched) (·.1.i) h q
  · by_cases a : agree (challenges sess (·.1.i) (·.1.y) h q)
    · left
      have k : leak sess agree h q = some _ := if_pos ⟨⟨trivial, l.2⟩, a⟩
      simp only [sampler, if_pos l, ideal, k, simulator, if_pos l.1,
        challenges_map sess G (fun q : Query I Y M A => q.1.i) Prod.fst _ (fun _ => rfl),
        earlier_map sess (fun q : Query I Y M A => q.1.i) Prod.fst _ (fun _ => rfl), ← c]
      refine yes _ _ _ _ a (fun N _ π y hy b => ?_) ⟨_, .inl rfl⟩
      rw [map_sub, map_sub, sub_left_inj, b _ (.inl rfl), map_add π, b _ (.inl rfl), map_earlier,
        earlier_congr sess _ (·.1.y) h q _ _ fun x hx => b _ hx _ _, ← map_earlier, ← earlier_add, ← map_earlier,
        ← map_earlier, ← map_add]
      congr 1
      simp only [map_add]; abel
    · refine (no h q l a).imp (fun e => ?_) fun e => ⟨⟨trivial, l.2⟩, e⟩
      simp only [sampler, if_pos l, ideal, leak, a, and_false, if_false, simulator, ← c, e]
  · left
    simp only [sampler, if_neg l, ideal, leak]
    split_ifs with b
    · exact (if_neg fun m => l ⟨m, b.1.2⟩).symm
    · rfl

/-! ### The theorems

The adversary t is adaptive and unbounded. It chooses each party's value, digest and outer pads, and the order of
answers across sessions. G is any function, and p any property of the adversary's output. -/

variable [Fintype K]

/-- Any code with one mask, and the lock. The views agree if all the digests are equal. -/
theorem hiding_lock (C : Code A K K Γ) (hC : C.lam = oneMask) (t : Alg (Query I Y K A) (Option K) Out)
    (ho : Once (·.1.i) t ∅) (p : Out → Prop) :
    pr (fun r : pads K matched => p (play (·.1.i) (real sess C G r.1) (lock sess matched) t fun _ => none)) =
    pr (fun u => p (play (·.1.i) (ideal sess matched C G Set.Subsingleton close₁ u) (lock sess matched) t
      fun _ => none)) :=
  hiding_general sess matched C G _ _ (hC ▸ closes₁) _
    (fun h h' q e => by
      ext1; unfold lock; rw [last_in sess (·.1.i) _ h h' q e, challenges_in sess (·.1.i) _ h h' q e])
    (fun D s s' u a b ⟨y, hy⟩ => b K (.id K) y hy fun y' h _ _ => by rw [a h hy])
    (fun h q l a => .inr fun _ _ => by simp [lock, l, a]) t ho p

/-- Any code with two masks over a field. The views agree if all the challenges are equal. -/
theorem hiding_two {F : Type*} [Field F] [Fintype F] (C : Code A F (F × F) Γ) (val : Γ → F) (hv : val.Injective)
    (hC : C.lam = twoMasks val) (t : Alg (Query I Y (F × F) A) F Out) (ho : Once (·.1.i) t ∅) (p : Out → Prop) :
    pr (fun r : pads (F × F) matched => p (play (·.1.i) (real sess C G r.1) (fun _ _ z => z) t fun _ => none)) =
    pr (fun u => p (play (·.1.i) (ideal sess matched C G (fun D => (G '' D).Subsingleton) close₂ u) (fun _ _ z => z) t
      fun _ => none)) :=
  hiding_general sess matched C G _ _ (hC ▸ closes₂ val hv) _ (fun _ _ _ _ => rfl)
    (fun D s s' u a b ⟨y, hy⟩ => by
      rw [show s = s' from b F (.id F) y hy fun y' h _ _ => by rw [a ⟨_, h, rfl⟩ ⟨_, hy, rfl⟩]])
    (fun h q l a => .inl fun _ _ => if_neg a) t ho p

/-- The vector code with two masks. The views agree if the challenges are equal in some coordinate. -/
theorem hiding_vector (π l : ℕ) [Fact π.Prime] (G : Y → Fin l → ZMod π)
    (t : Alg (Query I Y _ Unit) (Fin l → ZMod π) Out) (ho : Once (·.1.i) t ∅) (p : Out → Prop) :
    pr (fun r : pads _ matched =>
      p (play (·.1.i) (real sess (vectorCode₂ π l) G r.1) (fun _ _ z => z) t fun _ => none)) =
    pr (fun u => p (play (·.1.i) (ideal sess matched (vectorCode₂ π l) G
      (fun D => ∃ k, ((· k) '' (G '' D)).Subsingleton) closeVec u) (fun _ _ z => z) t fun _ => none)) :=
  hiding_general sess matched _ G _ _ closesVec _ (fun _ _ _ _ => rfl)
    (fun D s s' u _ b ⟨y, hy⟩ => funext fun k => by
      unfold closeVec
      split_ifs with a
      · refine b _ (Pi.evalAddMonoidHom (fun _ => ZMod π) k) y hy fun y' h _ _ => ?_
        have : G y' k = G y k := a ⟨_, ⟨_, h, rfl⟩, rfl⟩ ⟨_, ⟨_, hy, rfl⟩, rfl⟩
        simp [Code.phi_one, vectorCode₂, this]
      · rfl)
    (fun h q l a => .inl fun _ _ => funext fun k => if_neg fun b => a ⟨k, b⟩) t ho p

/-- Committed pads as a code without a challenge: z = μ + v modulo 2^64, in one coordinate for each asset. -/
def padCode (A : Type*) [DecidableEq A] : Code A (A → ZMod (2 ^ 64)) (A → ZMod (2 ^ 64)) Unit :=
  ⟨oneMask, fun _ a => Pi.single a 1, {Δ | ∀ a, |Δ a| < 2 ^ 64}⟩

/-- The hiding step of Proposition 6: no lock, and V is given whenever the last member answers. -/
theorem hiding_pads [Fintype A] [DecidableEq A] (t : Alg (Query I Unit _ A) (A → ZMod (2 ^ 64)) Out)
    (ho : Once (·.1.i) t ∅) (p : Out → Prop) :
    pr (fun r : pads _ matched => p (play (·.1.i) (real sess (padCode A) id r.1) (fun _ _ z => z) t fun _ => none)) =
    pr (fun u => p (play (·.1.i) (ideal sess matched (padCode A) id (fun _ => True) close₁ u) (fun _ _ z => z) t
      fun _ => none)) :=
  hiding_general sess matched _ id _ _ closes₁ _ (fun _ _ _ _ => rfl)
    (fun D s s' u _ b ⟨y, hy⟩ => b _ (.id _) y hy fun _ _ _ _ => rfl) (fun _ _ _ a => (a trivial).elim) t ho p

/-! ### The key of the lock

In one session with honest parties I, F s (i, y) is the value of the pair s at (lock, sid, i, y), and y_i is the digest
that party i answered. -/
section
variable {I Key : Type*} [Fintype I] [DecidableEq I] [DecidableEq Y] [AddCommGroup Key] (y : I → Y)

/-- The part of κ_i that comes from honest pairs. -/
def lockKey (F : Sym2 I → I × Y → Key) (i : I) : Key := ∑ j with j ≠ i, F s(i, j) (i, y i)

/-- The share that i sends for the key of j. -/
def lockShare (F : Sym2 I → I × Y → Key) (i j : I) : Key := F s(i, j) (j, y i)

/-- If y_j ≠ y_h, adding δ to F at one point adds δ to κ_h and changes no other key and no share. -/
theorem lock_shift {h j : I} (n : y j ≠ y h) (F : Sym2 I → I × Y → Key) (δ : Key) :
    let F' := F + Pi.single s(h, j) (Pi.single (h, y h) δ)
    lockKey y F' h = lockKey y F h + δ ∧ (∀ i ≠ h, lockKey y F' i = lockKey y F i) ∧
      ∀ a b, a ≠ b → lockShare y F' a b = lockShare y F a b := by
  have hj : j ≠ h := fun e => n (by rw [e])
  refine ⟨?_, fun i hi => ?_, fun a b ab => ?_⟩
  · simp [lockKey, sum_add_distrib, Pi.single_apply, ite_apply, hj, hj.symm]
  · simp [lockKey, sum_add_distrib, Pi.single_apply, ite_apply, hi]
  · simp only [lockShare, Pi.add_apply, Pi.single_apply, ite_apply, Pi.zero_apply, add_eq_left, ite_eq_right_iff,
      Prod.mk.injEq, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ⟨c, d⟩
    · exact absurd c hj
    · exact absurd d n

omit [DecidableEq Y] in
/-- If all the digests are equal, the shares sent for i combine to κ_i. -/
theorem lock_opens (F : Sym2 I → I × Y → Key) (i : I) (h : ∀ j, y j = y i) :
    ∑ j with j ≠ i, lockShare y F j i = lockKey y F i :=
  sum_congr rfl fun j _ => by rw [lockShare, h, Sym2.eq_swap]
end

#print axioms pads_uniform
#print axioms hiding_lock
#print axioms hiding_two
#print axioms hiding_vector
#print axioms hiding_pads
#print axioms lock_shift
#print axioms lock_opens
end MaskedSum
