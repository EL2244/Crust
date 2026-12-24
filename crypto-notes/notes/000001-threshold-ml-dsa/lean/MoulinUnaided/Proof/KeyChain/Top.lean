import MoulinUnaided.Proof.KeyChain.Hops
/-! # Streams under made keys are a random function -/
noncomputable section
namespace MoulinUnaided.KeyChain
open Classical Function Common Common.Channels Suite
open Exchanges (setAt setAt_self setAt_ne lookup_none lookup_some chosen chosen_spec)
variable {O K₀ K X Y Z α β τ : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K]
  (F : K → X ⊕ π.Lab → Y × K) (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) (D : Reader π κ σ O RO Z K X Y)

def net (ek : Fin σ.U → κ.EK) : (y : Inner κ σ O Z (Use π σ X)) → Prog (O ⊕ Exchange κ σ (Context π κ σ Z)) (Two RO (Exchange.Ans κ σ K))
    (InnerAns κ σ RO Z K (Use π σ X) Y y)
  | .inl (.inl y) => .ask (.inl y) .ret
  | .inl (.inr .keys) => pure ek
  | .inl (.inr (.send a)) => .ask (.inr (.send a)) .ret
  | .inl (.inr (.half j c z)) => .ask (.inr (.half j c (.inl (z, j, c)))) .ret
  | .inr ((s, a, b), stored, x) => .ask (.inr (.send a)) fun c => .ask (.inr (.send b)) fun c' =>
      .ask (.inr (.half (σ.host a) c (.inr (π.origin s, false, c, c')))) fun k =>
      .ask (.inr (.half (σ.host b) c' (.inr (π.origin s, true, c, c')))) fun k' =>
        .ret (read F (k + k') stored s x)
omit [Fintype K] [Fintype Y] in
theorem network_eq (ek) : network party F D ek = (gated party D).via (net F ek) :=
  congrArg (gated party D).via (funext fun y => by rcases y with (_ | _ | _ | _) | ⟨⟨_, _, _⟩, _, _⟩ <;> rfl)
abbrev Entry (π : Plan) (κ : Capsule K₀) (σ : Slots) (Z : Type) := (Fin σ.n × κ.CT × κ.CT) ⊕ Fin σ.n × Context π κ σ Z
/-- No two slots to one host have one ciphertext. -/
def Once : Prop := ¬ ∃ a a', a ≠ a' ∧ σ.host a = σ.host a' ∧ (w.2 a).1 = (w.2 a').1
theorem slot_self (h : Once w) (a) : Channels.slotOf (fun s => (w.2 s).1) (σ.host a) (w.2 a).1 none = some a := by
  have e : ∃ t, σ.host t = σ.host a ∧ (w.2 t).1 = (w.2 a).1 := ⟨a, rfl, rfl⟩
  unfold Channels.slotOf; rw [if_neg (by simp), dif_pos e]
  exact congrArg some (by_contra fun n => h ⟨_, _, n, e.choose_spec⟩)
/-- No half of the direction `d` is drawn under the slot. -/
def Blank (U : Origins κ σ (Context π κ σ Z) K) (a : Fin σ.n) (d : Bool) : Prop := ∀ o c, U (.inr (a, .inr (o, d, c))) = none
/-- The tables agree on the halves for corrupt senders, and the key of a session is the sum of its two entries. -/
def Sums (T : π.S → Option (Fin σ.n × Fin σ.n)) (U : Origins κ σ (Context π κ σ Z) K) (z : Origins κ σ (Context π κ σ Z) K × (Fin σ.n → Option K)) : Prop :=
  (∀ a x, U (.inr (a, .inl x)) = z.1 (.inr (a, .inl x))) ∧ (∀ a, (∀ s p, T s = some p → p.1 ≠ a) → z.2 a = none ∧ Blank U a false) ∧
  (∀ b, (∀ s p, T s = some p → p.2 ≠ b) → Blank U b true) ∧
  ∀ s p, T s = some p → z.2 p.1 = none ∧ Blank U p.1 false ∧ Blank U p.2 true ∨ ∃ k k',
    U (.inr (p.1, .inr (π.origin s, false, (w.2 p.1).1, (w.2 p.2).1))) = some k ∧
    U (.inr (p.2, .inr (π.origin s, true, (w.2 p.1).1, (w.2 p.2).1))) = some k' ∧ z.2 p.1 = some (k + k')
theorem keys_le (once : Once w) :
    (Prod.fst <$> (network party F D fun j => (w.1 j).1).serve (byOrigin F₀ (fun s => (w.2 s).1) fun j => (w.1 j).2) fun _ => none).Le
    (world party F₀ w D (byKeys F) fun _ => none) := by
  rw [network_eq, serve_via]
  refine gated_le (h' := full F₀ w (byKeys F)) (Rel := Sums w) ?_ ?_ ?_ D
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ e => nomatch e⟩
  · rintro T y U ⟨U', V⟩ g
    rcases y with y | _ | s | ⟨j, d, x⟩
    · exact .ask y fun _ => .ret ⟨rfl, g⟩
    · exact .ret ⟨rfl, g⟩
    · exact .ret ⟨rfl, g⟩
    simp only [net, full, publicSide, Prog.serve, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j d none with
    | none => exact .ret ⟨rfl, g⟩
    | some t =>
      refine (lookup_half id (PMF.map_id _) (Option.map_id'.trans (g.1 t _))).bind ?_
      rintro _ _ ⟨y, rfl, rfl⟩
      have o (s y') : setAt U (.inr (t, .inl (x, j, d))) y (.inr (s, .inr y')) = U (.inr (s, .inr y')) := setAt_ne nofun
      refine .ret ⟨rfl, fun s z => ?_, by simpa only [Blank, o] using g.2⟩
      simp only [setAt_apply, id]; split_ifs; exacts [rfl, g.1 ..]
  · rintro T s ⟨a, b⟩ d x U ⟨U', V⟩ A e ⟨g₁, g₂, g₃, g₄⟩
    dsimp only at g₁ g₂ g₃ g₄
    simp only [net, full, byKeys, Prog.serve, byOrigin, slot_self w once, Option.elim, Prog.pure_eq, Prog.bind_ret_left, Prog.map_eq,
      Prog.bind_assoc]
    rcases g₄ s _ e with ⟨n, z, z'⟩ | ⟨k, k', f, f', n⟩
    swap
    · rw [lookup_some f, Prog.bind_ret_left, lookup_some f', lookup_some n]
      exact .ret ⟨rfl, g₁, g₂, g₃, g₄⟩
    have ne : (Sum.inr (b, .inr (π.origin s, true, (w.2 a).1, (w.2 b).1)) : Entry π κ σ Z) ≠ .inr (a, .inr (π.origin s, false, (w.2 a).1, (w.2 b).1)) := by simp
    rw [lookup_none (z ..), lookup_none n]
    simp only [Prog.bind, lookup_none ((setAt_ne ne).trans (z' ..))]
    refine sum_draw fun k k' => ?_
    let U₁ := setAt (setAt U (.inr (a, .inr (π.origin s, false, (w.2 a).1, (w.2 b).1))) k) (.inr (b, .inr (π.origin s, true, (w.2 a).1, (w.2 b).1))) k'
    have left {a' o c} (q : a' ≠ a) : U₁ (.inr (a', .inr (o, false, c))) = U (.inr (a', .inr (o, false, c))) :=
      (setAt_ne (by simp)).trans (setAt_ne (by simp [q]))
    have right {b' o c} (q : b' ≠ b) : U₁ (.inr (b', .inr (o, true, c))) = U (.inr (b', .inr (o, true, c))) :=
      (setAt_ne (by simp [q])).trans (setAt_ne (by simp))
    refine .ret ⟨rfl, fun t y => ((setAt_ne (by simp)).trans (setAt_ne (by simp))).trans (g₁ t y),
      fun a' q => ⟨(setAt_ne (q s _ e).symm).trans (g₂ a' q).1, fun o c => (left (q s _ e).symm).trans ((g₂ a' q).2 o c)⟩,
      fun b' q o c => (right (q s _ e).symm).trans (g₃ b' q o c), fun s' p e' => ?_⟩
    rcases A _ _ _ _ e' e with ⟨q, rfl⟩ | ⟨q, q'⟩
    · rw [q]; exact .inr ⟨k, k', (setAt_ne ne.symm).trans setAt_self, setAt_self, setAt_self⟩
    · exact (g₄ s' p e').imp (fun h => ⟨(setAt_ne q).trans h.1, fun o c => (left q).trans (h.2.1 o c), fun o c => (right q').trans (h.2.2 o c)⟩)
        fun ⟨u, u', j, j', l⟩ => ⟨u, u', (left q).trans j, (right q').trans j', (setAt_ne q).trans l⟩
  · rintro T s a b U z f ⟨g₁, g₂, g₃, g₄⟩
    refine ⟨g₁, fun a' q => g₂ a' fun t p e => q t p (slot_keep f.1 e), fun b' q => g₃ b' fun t p e => q t p (slot_keep f.1 e), fun t p q => ?_⟩
    rcases slot_get q with ⟨rfl, rfl⟩ | q
    swap; · exact g₄ t p q
    by_cases old : ∃ s', T s' = some (a, b) ∧ π.origin s' = π.origin t
    · obtain ⟨s', e, o⟩ := old
      exact o ▸ g₄ s' _ e
    · have far (s' p) (e : T s' = some p) := (f.2.2.2 s' p e).resolve_left fun h => old ⟨s', h.2 ▸ e, h.1⟩
      exact .inl ⟨(g₂ a fun s' p e => (far s' p e).1.symm).1, (g₂ a fun s' p e => (far s' p e).1.symm).2, g₃ b fun s' p e => (far s' p e).2.2.2.symm⟩
theorem keeps_inr {A B : Type} [Fintype B] [Nonempty B] (z : A) (T : A → Option B) : keeps (V := RO) (fun _ => unif B) (.inr z) T = lookup T z := by
  simp only [keeps, lookup]; cases T z <;> rfl
theorem ask_serve {Q Q' γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (x) (f : R x → γ) (t) :
    (Prog.ask x fun r => .ret (f r)).serve h t = (fun r => (f r.1, r.2)) <$> h x t := rfl
variable [Fintype K₀] [Inhabited K₀]
def worlds (u : Use π σ X → τ → Prog O RO (Y × τ)) (t : τ) : Prog O RO Prop := sample drawAll >>= fun w => world party F₀ w D u t
theorem session_keys : Prod.fst <$> (toSession party F₀ F D).serve (underKeys F) (fun _ => none) = worlds party F₀ D (byKeys F) fun _ => none := by
  rw [toSession, serve_via]
  refine sided_serve F₀ _ (fun _ _ => rfl) ?_ _ _
  rintro ⟨⟨s, a, b⟩, _ | _, x⟩ T <;> exact (ask_serve ..).trans (Functor.map_map ..)
theorem session_random : aside (fun _ => unif (Y × K)) (toSession party F₀ F D) = worlds party F₀ D (byWide F) fun _ => none := by
  rw [aside, toSession, serve_via]
  refine sided_serve F₀ _ (fun _ _ => rfl) ?_ _ _
  rintro ⟨⟨s, a, b⟩, _ | _, x⟩ T <;> exact (ask_serve ..).trans (congrArg _ (keeps_inr ..))
theorem stored_by {k : (y : O ⊕ (Fin σ.n × π.Lab) × (X ⊕ π.Lab)) → τ → Prog O RO (Two RO (fun _ => Y × K) y × τ)} (u) (t : τ)
    (hk : ∀ y t, k (.inl y) t = .ask y fun r => .ret (r, t))
    (h₁ : ∀ s a b x T, u ((s, a, b), false, x) T = (fun r => (r.1, r.2, T.2)) <$> lookup T.1 (a, x))
    (h₂ : ∀ s a b x T, u ((s, a, b), true, x) T = (fun r => (r.1.1, T.1, r.2)) <$> k (.inr ((a, π.label s), .inl x)) T.2) :
    Prod.fst <$> (toStored party F₀ D).serve k t = worlds party F₀ D u (fun _ => none, t) := by
  rw [toStored, aside, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  refine sided_serve F₀ _ (fun y T => ?_) ?_ _ _
  · simp only [Prog.serve, keeps, serve_map, serve_call, hk]; rfl
  · rintro ⟨⟨s, a, b⟩, _ | _, x⟩ T
    · rw [h₁]
      exact (ask_serve _ _ id _).trans (by rw [keeps_inr, lookup_serve]; simp only [Functor.map_map]; rfl)
    · rw [h₂]
      exact (ask_serve ..).trans (by simp only [keeps, serve_map, serve_call, Functor.map_map])
theorem ideal_random : aside (fun _ => unif Y) (ideal F₀ D) = sample drawAll >>= fun w =>
    Prod.fst <$> (D.via pass).serve (full F₀ w fun y W => lookup W y) (fun _ => none, fun _ => none) := by
  rw [aside, show ideal F₀ D = sided F₀ (D.via pass) from congrArg (fun h => sided F₀ (D.via h))
    (funext fun y => by rcases y with (_ | _ | _) | _ <;> rfl), sided_serve F₀ (fun y W => lookup W y) (fun _ _ => rfl) fun _ _ => keeps_inr ..]
theorem pr_unless {W : Type} (E : Env O RO) (μ : PMF W) (bad : W → Prop) {p q : W → Prog O RO Prop} (h : ∀ w, ¬ bad w → (p w).Le (q w)) :
    E.Pr (sample μ >>= p) ≤ E.Pr (sample μ >>= q) + (μ.map bad True).toReal := by
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  rw [Env.law_sample_seq, Env.law_sample_seq, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind, mean_map, ← mean_add]
  refine mean_mono _ fun w _ => ?_
  by_cases b : bad w
  · exact (mean_ind_le_one _ _).trans (by simp [ind, b])
  · rw [mean_ind_true, mean_ind_true, ← Env.ofReal_pr, ← Env.ofReal_pr]
    exact (ENNReal.ofReal_le_ofReal (Prog.Le.pr E (h w b))).trans le_self_add
theorem claim_of (pair : PairKeys) : Claim := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F D E
  have a := pair _ K₀ K _ _ κ σ E F₀ (network party F D)
  have b : E.Pr (idealKeys F₀ (network party F D)) ≤ E.Pr (worlds party F₀ D (byKeys F) fun _ => none) + _ :=
    pr_unless E drawAll _ fun w once => keys_le F party F₀ w D once
  have d : E.Pr (worlds party F₀ D (byWide F) fun _ => none) ≤ E.Pr (worlds party F₀ D (byStored F) (fun _ => none, fun _ => none)) :=
    Prog.Le.pr E (.draw _ fun w => wide_le F party F₀ w D)
  have f : E.Pr (worlds party F₀ D (byBoth (K := K)) (fun _ => none, fun _ => none)) ≤ E.Pr (aside (fun _ => unif Y) (ideal F₀ D)) :=
    ideal_random F₀ D ▸ Prog.Le.pr E (.draw _ fun w => (both_le party F₀ w D).trans (slot_le party F₀ w D))
  have c : prfMany E F (toSession party F₀ F D) = prfMany E F (toSession party F₀ F D) := rfl
  have e : prfMany E F (toStored party F₀ D) = prfMany E F (toStored party F₀ D) := rfl
  conv_rhs at c => rw [prfMany, session_keys, session_random]
  conv_rhs at e =>
    rw [prfMany, stored_by party F₀ D (byStored F) _ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => by simp only [byStored, underKeys, Functor.map_map]),
      aside, stored_by party F₀ D (byBoth (K := K)) _ (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by rw [keeps_inr]; rfl]
  unfold chance terms faults
  linarith

/-! ## The stored keys are as many as the starts -/
section
variable {Q Q' H γ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the marks of the calls, with those in `S`, are `n` at most. -/
def Marks (f : Q → Finset H) (n : ℕ) : Prog Q R α → Finset H → Prop
  | .ret _, _ => True
  | .draw _ k, S => ∀ b, Marks f n (k b) S
  | .ask x k, S => (S ∪ f x).card ≤ n ∧ ∀ r, Marks f n (k r) (S ∪ f x)
def Among (f : Q → Finset H) (S : Finset H) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Among f S (k b)
  | .ask x k => f x ⊆ S ∧ ∀ r, Among f S (k r)
variable {f : Q → Finset H} {f' : Q' → Finset H} {n : ℕ}
theorem Marks.bind {q : Prog Q R α} {k : α → Prog Q R γ} {S S₀} {P : α → Prop} (a : Among f S q) (l : Leaves P q) (c : S.card ≤ n) (le : S₀ ⊆ S)
    (h : ∀ x S₁, P x → S₁ ⊆ S → Marks f n (k x) S₁) : Marks f n (q.bind k) S₀ := by
  induction q generalizing S₀ with
  | ret x => exact h x _ l le
  | draw d g ih => exact fun b => ih b (a b) (l b) le
  | ask x g ih => exact ⟨(Finset.card_le_card (Finset.union_subset le a.1)).trans c, fun r => ih r (a.2 r) (l r) (Finset.union_subset le a.1)⟩
theorem Marks.serve {h : (x : Q) → τ → Prog Q' R' (R x × τ)} (hh : ∀ x t, Among f' (f x) (h x t)) {p : Prog Q R α} {S S₀} (m : Marks f n p S)
    (le : S₀ ⊆ S) (t) : Marks f' n (p.serve h t) S₀ := by
  have more {β : Type} {q : Prog Q' R' β} {A B} (a : Among f' A q) (le : A ⊆ B) : Among f' B q := by
    induction q with
    | ret => trivial
    | draw d g ih => exact fun b => ih b (a b)
    | ask x g ih => exact ⟨a.1.trans le, fun r => ih r (a.2 r)⟩
  induction p generalizing S S₀ t with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (m b) le t
  | ask x k ih =>
    exact Marks.bind (P := fun _ => True) (more (hh x t) Finset.subset_union_right) (Leaves.of_forall (fun _ => trivial) _) m.1
      (le.trans Finset.subset_union_left) fun r _ _ le => ih _ (m.2 _) le _
theorem Marks.map {p : Prog Q R α} {S} (m : Marks f n p S) (g : α → γ) : Marks f n (g <$> p) S := by
  induction p generalizing S with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (m b)
  | ask x k ih => exact ⟨m.1, fun r => ih r (m.2 r)⟩
theorem Marks.via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Among f' (f x) ((·, ()) <$> h x)) {p : Prog Q R α} {S} (m : Marks f n p S) :
    Marks f' n (p.via h) S := by
  have := (m.serve (fun x _ => hh x) subset_rfl ()).map Prod.fst
  rwa [serve_still, Functor.map_map, id_map'] at this
theorem Marks.handles {A B : Type} {p : Prog (O ⊕ H × A) (Two RO fun _ => B) Prop} {S S₀} (m : Marks (Sum.elim (fun _ => ∅) fun y => {y.1}) n p S)
    (le : S₀ ⊆ S) : Handles n p S₀ := by
  induction p generalizing S S₀ with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (m b) le
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (m.2 r) (le.trans Finset.subset_union_left)
    · have : insert x.1 S₀ ⊆ S ∪ {x.1} := Finset.insert_subset (by simp) (le.trans Finset.subset_union_left)
      exact ⟨(Finset.card_le_card this).trans m.1, fun r => ih r (m.2 r) this⟩
end
def storedAt : Inner κ σ O Z (Use π σ X) → Finset (Fin σ.n × π.Lab) | .inr ((s, a, _), true, _) => {(a, π.label s)} | _ => ∅
omit [Fintype K] [Fintype Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem gate_marks {t m} (h : D.Calls (· matches .inl (.inr (.inr _))) m) (T : Kept π σ X) {S S₀ : Finset (Fin σ.n × π.Lab)}
    (i : ∀ s p, T.slots s = some p → (p.1, π.label s) ∈ S) (c : S.card + m ≤ t) (le : S₀ ⊆ S) : Marks storedAt t (D.serve (gate party) T) S₀ := by
  induction D generalizing m T S S₀ with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (h b) T i c le
  | ask y k ih =>
    have same {i} (y : Inner κ σ O Z (Use π σ X)) (e : storedAt y ⊆ S) :
        (@Union.union _ (@Finset.instUnion _ i) S₀ (storedAt y)).card ≤ t ∧ @Union.union _ (@Finset.instUnion _ i) S₀ (storedAt y) ⊆ S :=
      ⟨(Finset.card_le_card (@Finset.union_subset _ i _ _ _ le e)).trans (by omega), @Finset.union_subset _ i _ _ _ le e⟩
    rcases y with (y | y | ⟨s, a, b⟩) | ⟨g, x⟩
    · exact ⟨(same _ (Finset.empty_subset _)).1, fun r => ih r (h.2 r) T i c (same _ (Finset.empty_subset _)).2⟩
    · exact ⟨(same _ (Finset.empty_subset _)).1, fun r => ih r (h.2 r) T i c (same _ (Finset.empty_subset _)).2⟩
    · have one : 1 ≤ m := h.1
      refine ih () (m := m - 1) (h.2 ()) _ (S := insert (a, π.label s) S) (fun s' p e => ?_)
        (by have := Finset.card_insert_le (a, π.label s) S; omega) (le.trans (Finset.subset_insert ..))
      dsimp only at e; split_ifs at e
      · rcases slot_get e with ⟨rfl, rfl⟩ | e
        exacts [Finset.mem_insert_self .., Finset.mem_insert_of_mem (i _ _ e)]
      · exact Finset.mem_insert_of_mem (i _ _ e)
    · simp only [Prog.serve]
      rcases gate_cases (RO := RO) (κ := κ) (Z := Z) (K := K) (Y := Y) (party := party) T g x with e | ⟨⟨s, d⟩, p, -, e', -, e⟩ <;> rw [e]
      · exact ih _ (h.2 _) _ i c le
      · have : storedAt (O := O) (κ := κ) (Z := Z) (.inr ((s, p), d, x)) ⊆ S := by
          cases d; exacts [Finset.empty_subset _, Finset.singleton_subset_iff.2 (i s p e')]
        exact ⟨(same _ this).1, fun r => ih r (h.2 r) _ i c (same _ this).2⟩
theorem stored_handles {t} (h : D.Calls (· matches .inl (.inr (.inr _))) t) : Handles t (toStored (K := K) party F₀ D) ∅ := by
  have a := (gate_marks party D (t := t) h .init (S := ∅) (fun _ _ e => nomatch e) (by simp) subset_rfl).map fun r => r.1 ∧ ¬ r.2.lost
  have b : Marks (Sum.elim (fun _ => ∅) fun y => storedAt (O := O) (κ := κ) (Z := Z) (.inr y)) t (sided F₀ (gated party D)) ∅ :=
    fun w => Marks.map (a.serve (fun y U => by
      rcases y with (y | _ | _ | ⟨j, c, z⟩) | y
      · exact ⟨subset_rfl, fun _ => trivial⟩
      · trivial
      · trivial
      · simp only [siding, publicSide, byOrigin, lookup]
        cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
        simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
      · exact ⟨subset_rfl, fun _ => trivial⟩) subset_rfl _) _
  refine Marks.handles (Marks.map (Marks.serve (f := Sum.elim (Sum.elim (fun _ => ∅) fun y => {y.1}) fun _ => ∅) (fun y U => ?_)
    (b.via fun y => ?_) subset_rfl _) _) subset_rfl
  · rcases y with y | y
    · exact ⟨subset_rfl, fun _ => trivial⟩
    · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  · rcases y with y | ⟨⟨s, a, b⟩, _ | _, x⟩ <;> exact ⟨subset_rfl, fun _ => trivial⟩
theorem counts_of (many : ManyKeys) : Counts := by
  intro O K₀ K X Y Z RO π κ σ party _ _ _ _ _ _ F₀ F D E t h
  have one {K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (F : K → X → Y) (D : Prog (O ⊕ Fin σ.n × X) (Two RO fun _ => Y) Prop) :
      prfMany E F D = oneKey E F D σ.n := by rw [many _ _ _ _ _ _ _ _ _ _ (WireKeys.handles_all _ ∅), Fintype.card_fin]; rfl
  simp only [terms, one, many _ _ _ _ _ _ E F _ _ (stored_handles party F₀ D h)]; rfl
end MoulinUnaided.KeyChain
