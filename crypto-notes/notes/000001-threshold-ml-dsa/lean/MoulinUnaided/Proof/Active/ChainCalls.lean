import MoulinUnaided.Proof.Active.ChainHops
/-! # The calls of the solvers for the KEM, the PRF and the hash -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels Suite
open KeyChain (Plan Context Inner InnerAns Marks Among sided)

section
variable {Q Q' H α β τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_both {o₁ o₂ : Q → Bool} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {a b m n : ℕ}
    (hg : ∀ x, (g x).Calls o (a * (o₁ x).toNat + b * (o₂ x).toNat)) {p : Prog Q R α} (h₁ : p.Calls o₁ m) (h₂ : p.Calls o₂ n) :
    (p.via g).Calls o (a * m + b * n) := by
  induction p generalizing m n with
  | ret => trivial
  | draw d k ih => exact fun c => ih c (h₁ c) (h₂ c)
  | ask x k ih =>
    refine (hg x).bind_le (fun r => ih r (h₁.2 r) (h₂.2 r)) (le_of_eq ?_)
    rw [add_add_add_comm, ← mul_add, ← mul_add, Nat.add_sub_cancel' h₁.1, Nat.add_sub_cancel' h₂.1]
theorem calls_any {o : ι → Q → Bool} {p : Prog Q R α} {d : ℕ} (h : ∀ i, p.Calls (o i) d) (I : Finset ι) :
    p.Calls (fun x => decide (∃ i ∈ I, o i x)) (I.card * d) := by
  induction I using Finset.induction_on with
  | empty => exact (Prog.Calls.none p _).of_le fun x => by simp
  | insert i I n ih =>
    rw [Finset.card_insert_of_notMem n, add_mul, one_mul]
    exact (ih.or (h i)).of_le fun x => by simp [or_comm]
variable {f : Q → Finset H} {S : Finset H}
theorem among_bind {p : Prog Q R α} {k : α → Prog Q R β} (a : Among f S p) (h : ∀ x, Among f S (k x)) : Among f S (p.bind k) := by
  induction p with
  | ret x => exact h x
  | draw d g ih => exact fun b => ih b (a b)
  | ask x g ih => exact ⟨a.1, fun r => ih r (a.2 r)⟩
/-- A host that adds one mark at most for a counted call, and none for another. -/
theorem marks_serve {f : Q' → Finset H} {o : Q → Bool} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {I : τ → Finset H → Prop}
    (hh : ∀ x t S, I t S → ∃ S', S ⊆ S' ∧ S'.card ≤ S.card + (o x).toNat ∧ Among f S' (h x t) ∧ Leaves (fun r => I r.2 S') (h x t))
    {p : Prog Q R α} {m n : ℕ} (c : p.Calls o m) {t S S₀} (i : I t S) (le : S₀ ⊆ S) (room : S.card + m ≤ n) : Marks f n (p.serve h t) S₀ := by
  induction p generalizing m t S S₀ with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (c b) i le room
  | ask x k ih =>
    obtain ⟨S', a, b, d, e⟩ := hh x t S i
    have := c.1
    exact Marks.bind d e (by omega) (le.trans a) fun r _ i' le' => ih r.1 (c.2 _) i' le' (by omega)
theorem lookup_calls {A B : Type} [Fintype B] [Nonempty B] (o : Q → Bool) (T : A → Option B) (x m) : (lookup T x : Prog Q R _).Calls o m := by
  unfold lookup; split; exacts [trivial, fun _ => trivial]
theorem aside_serve {R₂ : Q' → Type} {ν : (z : Q') → PMF (R₂ z)} {o : Q → Bool} {p : Prog (Q ⊕ Q') (Two R R₂) α} {m}
    (h : p.Calls (Sum.elim o fun _ => false) m) (T) : (p.serve (keeps ν) T).Calls o m := by
  refine (Prog.Calls.serve (k := 1) (fun y T => ?_) h T).mono (one_mul m).le
  rcases y with y | y
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
end

variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots}

/-! ## The table of decapsulations -/
section
variable {p : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop}
theorem tabling_via {Q : Type} {R : Q → Type} {g : (y : O ⊕ κ.CT) → Prog Q R (Two RO (fun _ => Option K₀) y)} {a : κ.CT → Option K₀}
    (hg : ∀ c, g (.inr c) = pure (a c)) {T : κ.CT → Option (Option K₀)} (i : ∀ c r, T c = some r → r = a c) :
    Prod.fst <$> (p.serve tabling T).via g = p.via g := by
  induction p generalizing T with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b i)
  | ask y k ih =>
    rcases y with y | c
    · show _ <$> (g (.inl y)).bind _ = (g (.inl y)).bind _
      rw [Prog.map_eq, Prog.bind_assoc]
      exact congrArg _ (funext fun r => ih r i)
    · rcases e : T c with _ | r
      · simp only [Prog.serve, tabling, e, Option.elim, Prog.bind, Prog.via, hg, Prog.pure_eq]
        refine ih _ fun c' r q => ?_
        by_cases z : c' = c
        · subst z; rw [update_self] at q; exact (Option.some.inj q).symm
        · exact i _ _ ((update_of_ne z ..).symm.trans q)
      · simp only [Prog.serve, tabling, e, Option.elim, Prog.bind, Prog.via, hg, Prog.pure_eq, ← i c r e]
        exact ih _ i
theorem cca_tabled [Fintype K₀] [Inhabited K₀] (E : Env O RO) (B : κ.EK × κ.CT × K₀ → Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop) :
    κ.kem.cca E B = κ.kem.cca E fun w => tabled (B w) := by
  unfold Kem.cca
  dsimp only
  congr 1 <;> refine congrArg E.Pr (bind_congr fun k => bind_congr fun c => bind_congr fun u => ?_) <;>
  · refine .trans (tabling_via (κ := κ) (a := fun y => if y = c.1 then none else some (κ.decaps k.2 y)) (T := fun _ => none) (fun y => ?_)
      fun _ _ e => nomatch e).symm (via_map ..).symm
    dsimp only; split_ifs <;> first | rfl | contradiction
theorem tabled_left {k} (h : p.Calls Sum.isLeft k) : (tabled p).Calls Sum.isLeft k := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y T => ?_) h _).mono (one_mul k).le)
  rcases y with y | c
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [tabling]; cases T c; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
def asked : O ⊕ κ.CT → Finset κ.CT := Sum.elim (fun _ => ∅) fun c => {c}
theorem tabling_right {n m S} (h : Marks asked n p S) {T : κ.CT → Option (Option K₀)} (i : ∀ c ∈ S, T c ≠ none) (le : n ≤ S.card + m) :
    (p.serve tabling T).Calls Sum.isRight m := by
  induction p generalizing S T m with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b) i le
  | ask y k ih =>
    rcases y with y | c
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r) (by simpa [asked] using i) (by simpa [asked] using le)⟩
    · have grow : S.card ≤ (S ∪ {c}).card := Finset.card_le_card Finset.subset_union_left
      rcases e : T c with _ | r
      · have new : (S ∪ {c}).card = S.card + 1 := Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 fun q => i c q e)
        have : (S ∪ {c}).card ≤ n := h.1
        simp only [Prog.serve, tabling, e, Option.elim, Prog.bind]
        refine ⟨show 1 ≤ m by omega, fun r => ih r (h.2 r) (fun c' q => ?_) (show n ≤ (S ∪ {c}).card + (m - 1) by omega)⟩
        by_cases z : c' = c
        · subst z; rw [update_self]; nofun
        · rw [update_of_ne z]; exact i _ ((Finset.mem_union.1 q).resolve_right fun q => z (Finset.mem_singleton.1 q))
      · simp only [Prog.serve, tabling, e, Option.elim, Prog.bind, Prog.pure_eq]
        refine ih r (h.2 r) (fun c' q => (Finset.mem_union.1 q).elim (i c') fun q => ?_) (show n ≤ (S ∪ {c}).card + m by omega)
        rw [Finset.mem_singleton.1 q, e]; nofun
end

/-! ## The gate and the public side -/
variable [Inhabited Y] (party : Fin σ.U → π.Id) {D : Reader π κ σ O RO Z K Y}
theorem gated_calls {o : O → Bool} {a : Public κ σ Z → Bool} {b : Bool} (ha : ∀ t, a (.send t) = false) {m}
    (h : D.Calls (Sum.elim (Sum.elim o (Sum.elim a fun _ => false)) fun _ => b) m) :
    (gated party D).Calls (Sum.elim (Sum.elim o a) fun _ => b) m := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y T => ?_) h _).mono (one_mul m).le)
  rcases y with (y | y | ⟨s, t, u, c⟩) | ⟨d, x⟩
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · exact .ite ⟨(congrArg Bool.toNat (ha t)).le, fun _ => trivial⟩ trivial
  · rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T d x with e | ⟨_, _, -, -, e⟩ <;> rw [e]
    exacts [trivial, ⟨(one_mul _).ge, fun _ => trivial⟩]
def isHalf : Public κ σ Z → Bool | .half .. => true | _ => false
variable {k r d : ℕ} (h : Asking D k r d)
section
include h
theorem gated_oracles : (gated party D).Calls (Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => false) k :=
  gated_calls party (fun _ => rfl) (h.oracles.of_le fun y => by rcases y with (_ | _ | _) | _ <;> exact id)
theorem gated_streams : (gated party D).Calls (Sum.elim (Sum.elim (fun _ => false) fun _ => false) fun _ => true) r :=
  gated_calls party (fun _ => rfl) (h.streams.of_le fun y => by rcases y with (_ | _ | _) | _ <;> exact id)
theorem gated_halves : (gated party D).Calls (Sum.elim (Sum.elim (fun _ => false) isHalf) fun _ => false) (σ.U * d) :=
  gated_calls party (fun _ => rfl) (((calls_any h.opens Finset.univ).mono (by simp)).of_le fun y q => by
    rcases y with (_ | (_ | _ | ⟨j, _, _⟩) | _) | _ <;> first | cases q | skip
    exact @decide_eq_true _ (_) ⟨j, Finset.mem_univ _, decide_eq_true rfl⟩)
end
variable [AddCommGroup K] (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
omit [Inhabited Y] in
theorem spared_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {a} {mine : Fin σ.n → _ → Prog Q R K} {dec} (hm : ∀ s x, (mine s x).Calls o a)
    (hd : ∀ j c, (dec j c).Calls o a) (ct j c t x) : (spared F₀ ct mine dec j c t x).Calls o a := by
  unfold spared; cases Channels.slotOf ct j c t; exacts [(hd j c).map, hm ..]
variable [Fintype K]
omit [Inhabited Y] in
theorem sided_calls [Fintype K₀] [Inhabited K₀] {Q α : Type} {R : Q → Type} {o : O → Bool} {o' : Q → Bool}
    {p : Prog ((O ⊕ Public κ σ Z) ⊕ Q) (Two (Two RO (Public.Ans κ σ K)) R) α} {m}
    (c : p.Calls (Sum.elim (Sum.elim o fun _ => false) o') m) : (sided F₀ p).Calls (Sum.elim o o') m := by
  refine .sample_bind fun w => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) c _).mono (one_mul m).le)
  rcases y with (y | _ | _ | ⟨j, c, z⟩) | y
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [KeyChain.siding, KeyChain.publicSide, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [trivial, lookup_calls ..]
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩

/-! ## The solver against the KEM -/
section
variable {ct : Fin σ.n → κ.CT} {sec : Fin σ.n → K₀} {j : Fin σ.U} {dk : Fin σ.U → κ.DK}
/-- The decapsulations of the solver whose challenge key is that of host `j`. -/
def opening [Inhabited K₀] (j : Fin σ.U) (dk : Fin σ.U → κ.DK) (u : Fin σ.U) (c : κ.CT) : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) K₀ :=
  if u = j then .ask (.inr c) fun r => .ret (r.getD default) else pure (κ.decaps (dk u) c)
omit [Inhabited Y] [Fintype K] [AddCommGroup K] in
theorem among_spared [Inhabited K₀] {S : Finset κ.CT} {u c} (e : (u = j → c ∈ S) ∨ ∃ a, σ.host a = u ∧ ct a = c) (x) :
    Among asked S (spared (R := Two RO fun _ => Option K₀) F₀ ct (fun s x => pure (F₀ (sec s) x)) (opening j dk) u c none x) := by
  unfold spared
  rcases q : Channels.slotOf ct u c none with _ | s
  swap; · trivial
  obtain e | ⟨a, e, e'⟩ := e
  swap; · exact absurd e' (slotOf_none q a e)
  simp only [Option.elim, opening]
  split_ifs with z
  exacts [⟨Finset.singleton_subset_iff.2 (e z), fun _ => trivial⟩, trivial]
omit [Fintype K] in
include h in
theorem cca_marks [Inhabited K₀] (ek) : Marks asked d ((network party F hashed D ek).via (exchange ct (fun y => .ask (.inl y) .ret)
    (fun s x => pure (F₀ (sec s) x)) (spared (R := Two RO fun _ => Option K₀) F₀ ct (fun s x => pure (F₀ (sec s) x)) (opening j dk)))) ∅ := by
  rw [network_eq, via_via, gated, via_map, via_serve]
  refine Marks.map (marks_serve (I := fun (T : Holds π κ σ × Prop) S => ∀ s p, T.1 s = some p → p.from s.2 = ct p.slot ∧ (p.host = j → p.from (!s.2) ∈ S))
    (fun y T S i => ?_) (h.opens j) (S := ∅) (fun _ _ e => by cases e) subset_rfl (by simp)) _
  have add (u : Fin σ.U) (c : κ.CT) : ∃ S', S ⊆ S' ∧ S'.card ≤ S.card + (decide (u = j)).toNat ∧ (u = j → c ∈ S') := by
    by_cases z : u = j
    · exact ⟨insert c S, Finset.subset_insert .., by simpa [z] using Finset.card_insert_le c S, fun _ => Finset.mem_insert_self ..⟩
    · exact ⟨S, subset_rfl, Nat.le_add_right .., (absurd · z)⟩
  rcases y with (y | (_ | t | ⟨u, c, z⟩) | ⟨s, t, u, c⟩) | ⟨b, x⟩
  · exact ⟨S, subset_rfl, le_rfl, ⟨Finset.empty_subset _, fun _ => trivial⟩, fun _ => i⟩
  · exact ⟨S, subset_rfl, le_rfl, trivial, i⟩
  · exact ⟨S, subset_rfl, le_rfl, trivial, i⟩
  · obtain ⟨S', a, b, e⟩ := add u c
    exact ⟨S', a, b, among_bind (among_bind (among_spared F₀ (.inl e) _) fun _ => trivial) fun _ => trivial,
      Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ s p q => (i s p q).imp_right fun m z => a (m z)⟩
  · obtain ⟨S', a, b, e⟩ := add u c
    have old (s p) (q : T.1 s = some p) : p.from s.2 = ct p.slot ∧ (p.host = j → p.from (!s.2) ∈ S') := (i s p q).imp_right fun m z => a (m z)
    refine ⟨S', a, b, ?_⟩
    simp only [gate]
    split_ifs
    swap; · exact ⟨trivial, old⟩
    refine ⟨trivial, fun s' p q => ?_⟩
    rcases held_get q with ⟨rfl, rfl⟩ | ⟨-, q⟩
    swap; · exact old _ _ q
    rcases s' with ⟨_, _ | _⟩ <;> exact ⟨rfl, e⟩
  · refine ⟨S, subset_rfl, le_rfl, ?_⟩
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T b x with e | ⟨z, p, -, e', e⟩ <;> rw [e]
    · exact ⟨trivial, i⟩
    · exact ⟨among_bind (among_bind (among_spared F₀ (.inr ⟨_, rfl, (i _ _ e').1.symm⟩) _) fun _ =>
        among_bind (among_spared F₀ (.inl (i _ _ e').2) _) fun _ => trivial) fun _ => trivial,
        Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => i⟩
end
omit [Fintype K] in
include h in
/-- Behind the exchange, each call of an oracle passes on once, a half costs `a` calls and a stream `2 a`. -/
theorem network_calls {Q : Type} {R : Q → Type} {mine : Fin σ.n → _ → Prog (O ⊕ Q) (Two RO R) K} {dec} {a} (ct ek)
    (hm : ∀ s x, (mine s x).Calls Sum.isLeft 0 ∧ (mine s x).Calls Sum.isRight a)
    (hd : ∀ j c, (dec j c).Calls Sum.isLeft 0 ∧ (dec j c).Calls Sum.isRight a) :
    Makes ((network party F hashed D ek).via (exchange ct (fun y => .ask (.inl y) .ret) mine (spared F₀ ct mine dec))) k
      (a * (σ.U * d) + 2 * a * r) := by
  rw [network_eq, via_via]
  have l := spared_calls F₀ (fun s x => (hm s x).1) (fun j c => (hd j c).1) ct
  have l' := spared_calls F₀ (fun s x => (hm s x).2) (fun j c => (hd j c).2) ct
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) (gated_oracles party h)).mono (one_mul k).le,
    via_both (fun y => ?_) (gated_halves party h) (gated_streams party h)⟩
  · rcases y with (y | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial, Prog.Calls.bind (b := 0) (l ..) fun _ => trivial,
      Prog.Calls.bind (b := 0) (l ..) fun _ => Prog.Calls.bind (b := 0) (l ..) fun _ => trivial]
  · rcases y with (y | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial, trivial, Prog.Calls.bind_le (b := 0) (l' ..) (fun _ => trivial) (by simp [isHalf]),
      Prog.Calls.bind_le (b := a + 0) (l' ..) (fun _ => Prog.Calls.bind (b := 0) (l' ..) fun _ => trivial) (by simp [two_mul])]
omit [Inhabited Y] [AddCommGroup K] [Fintype K] in
theorem one_key {H A B C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] (G : A → B → C)
    {p : Prog (O ⊕ H × B) (Two RO fun _ => C) Prop} {k n} (c : Makes p k n) (m) : Makes (toOneKey G m p) k n := by
  refine ⟨Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y s => ?_) c.1 _).mono (one_mul k).le),
    Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y s => ?_) c.2 _).mono (one_mul n).le)⟩
  all_goals
    rcases y with y | y
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact .ite (lookup_calls ..).map (.ite ⟨le_rfl, fun _ => trivial⟩ (lookup_calls ..).map)
omit [Inhabited Y] [AddCommGroup K] [Fintype K] in
theorem solvers : Solvers := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F hashed D E k r d h
  have both {Q : Type} {R : Q → Type} {p : Prog (O ⊕ Q) (Two RO R) Prop} {a b} (l : p.Calls (Sum.elim (fun _ => true) fun _ => false) a)
      (l' : p.Calls (Sum.elim (fun _ => false) fun _ => true) b) : Makes p a b :=
    ⟨l.of_le fun y => by cases y <;> exact id, l'.of_le fun y => by cases y <;> exact id⟩
  have s := sided_calls F₀ (gated_oracles party h)
  have s' := sided_calls F₀ (gated_streams party h)
  have slots : Makes (toPrfOfSlots F₀ (network party F hashed D)) k (σ.U * d + 2 * r) := by
    have (ct ek) (dk : Fin σ.U → κ.DK) := network_calls party h F₀ F hashed (R := fun _ : Fin σ.n × Half κ σ (Context π κ σ Z) => K) (a := 1)
      (mine := fun s x => .ask (.inr (s, x)) .ret) (dec := fun j c => pure (κ.decaps (dk j) c)) ct ek
      (fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩) fun _ _ => ⟨trivial, trivial⟩
    simp only [one_mul, mul_one] at this
    exact ⟨fun w => (this ..).1, fun w => (this ..).2⟩
  have session : Makes (toSession party F₀ F hashed D) k r := by
    refine both ((Prog.Calls.via (k := 1) (fun y => ?_) s).mono (one_mul k).le) ((Prog.Calls.via (k := 1) (fun y => ?_) s').mono (one_mul r).le)
    all_goals rcases y with y | ⟨⟨_, _⟩, _, _ | _, _⟩ <;> exact ⟨le_rfl, fun _ => trivial⟩
  have stored : Makes (toStored party F₀ hashed D) k r := by
    refine both (Prog.Calls.map (aside_serve ((Prog.Calls.via (k := 1) (fun y => ?_) s).mono (one_mul k).le) _))
      (Prog.Calls.map (aside_serve ((Prog.Calls.via (k := 1) (fun y => ?_) s').mono (one_mul r).le) _))
    all_goals rcases y with y | ⟨⟨_, _⟩, _, _ | _, _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩
  refine ⟨fun a => ⟨cca_tabled E _, fun w => ⟨tabled_left ?_, Prog.Calls.map (tabling_right (n := d) (S := ∅)
    (by exact fun keys cap u => cca_marks party h F₀ F hashed (dk := fun j => (keys j).2) _) (fun _ e => absurd e (Finset.notMem_empty _)) (by simp))⟩⟩, ⟨slots, one_key _ slots⟩,
    ⟨session, one_key _ session⟩, ⟨stored, one_key _ stored⟩, fun x₀ => ?_⟩
  · refine fun keys cap u => (network_calls party h F₀ F hashed (a := 1) _ _ (fun _ _ => ?_) fun _ _ => ?_).1
    exacts [⟨trivial, trivial⟩, ⟨.ite ⟨le_rfl, fun _ => trivial⟩ trivial, .ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩]
  refine Prog.Calls.bind (b := 0) (aside_serve (Prog.Calls.map ((Prog.Calls.serve (k := 1)
    (o := Sum.elim (fun _ => true) fun _ => false) (fun y T => ?_) (sided_calls F₀ (Prog.Calls.map
      ((Prog.Calls.serve (k := 1) (fun y T => ?_) h.oracles _).mono (one_mul k).le))) _).mono (one_mul k).le)) _) fun _ => trivial
  · rcases y with y | s | ⟨b, x⟩
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rcases y with (y | y | ⟨s, t, u, c⟩) | y
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
      .ite ⟨le_rfl, fun _ => Prog.Calls.map (.ite ⟨le_rfl, fun _ => trivial⟩ trivial)⟩ trivial, ⟨le_rfl, fun _ => trivial⟩]
end MoulinUnaided.Crossed
