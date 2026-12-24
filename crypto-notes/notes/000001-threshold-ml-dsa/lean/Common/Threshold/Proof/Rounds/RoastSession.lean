import Common.Threshold.Proof.Rounds.RoastRound
/-! # The ROAST-shaped coordinator beside any cheaters: a session ends with a signature -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F}
variable {K : Coordinator (scheme Φ)} {M : Model (scheme Φ)} {s : ℕ} {l : List (Record (scheme Φ))} {p : Polynomial F}
variable {P : Finset (Fin N)} {m : ℕ} {d : Desk F G N}

/-- The round brought no reply. -/
def Blank (fs : List (Frame (scheme Φ))) : Prop := ∀ f ∈ fs, f.heard = none
/-- The parties of `D` sent their own replies, and none of them owed one in a round that brought nothing. -/
def Responsive (D : Finset (Fin N)) (rs : List (List (Frame (scheme Φ)))) : Prop :=
  (∀ c ∈ D, Auth rs c) ∧ ∀ fs ∈ rs, Blank fs → ∀ f ∈ fs, f.card ∉ D
theorem Responsive.tail {D} {new rs : List (List (Frame (scheme Φ)))} (h : Responsive D (new ++ rs)) : Responsive D rs :=
  ⟨fun c hc => (h.1 c hc).tail, fun fs hf => h.2 fs (List.mem_append_right _ hf)⟩
/-- A bound on the replies that can still come. -/
def left (T : ℕ) (P : Finset (Fin N)) (d : Desk F G N) : ℕ := #d.owing + #P * (#P - T + 1 - d.attempts.length)
variable (g K s l p P m) in
/-- How a session ends, seen from the rounds `rs`. `sure` says that the fuel covers the replies that can still come. -/
structure Ends (rs : List (List (Frame (scheme Φ)))) (sure : Prop) (x : Verdict (types F G N) × (Fin N → ℕ)) (z : Place (scheme Φ)) :
    Prop where
  rest : Resting g K s l p x.2 z.2.1 z.1 z.2.2
  found : ∀ f ∈ x.1.found, ∃ c, f = ⟨{c}, false⟩ ∧ c ∈ P ∧ ¬ Auth z.2.1 c
  valid : ∀ v ∈ x.1.sig, v.2 • Φ.b = v.1 + g (.inr (v.1, (pubOf Φ p).1, m)) • (pubOf Φ p).1
  live : ∃ new, z.2.1 = new ++ rs ∧ (sure → ∀ D ⊆ P, 0 < Φ.T → Φ.T ≤ #D → Responsive D z.2.1 →
    x.1.sig.isSome ∧ ∀ fs ∈ new, ¬ Blank fs)
theorem found_guilty {z : Place (scheme Φ)} {h} (I : Inv g K s l p d z) (tid : Tidied h P m Φ.T d) :
    ∀ f ∈ guilty (F := F) (G := G) d.bad, ∃ c, f = ⟨{c}, false⟩ ∧ c ∈ P ∧ ¬ Auth z.2.1 c := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
  exact ⟨c, rfl, tid.bad (mem_toList.1 hc), I.bad c (mem_toList.1 hc)⟩
theorem good_not_bad {z : Place (scheme Φ)} (I : Inv g K s l p d z) {D} (r : Responsive D z.2.1) : ∀ c ∈ D, c ∉ d.bad :=
  fun c hc b => I.bad c b (r.1 c hc)
/-- If too few parties are ready, one of `T` parties that are not named owes a reply. -/
theorem someone_owes {h} (tid : Tidied h P m Φ.T d) {D} (sub : D ⊆ P) (big : Φ.T ≤ #D) (good : ∀ c ∈ D, c ∉ d.bad)
    (few : ¬ Φ.T ≤ #(d.ready P)) : ∃ c ∈ D, c ∈ d.owing := by
  by_contra n
  refine few (big.trans (card_le_card fun c hc => mem_filter.2 ⟨sub hc, ?_⟩))
  rcases tid.cover c (sub hc) with a | a | a
  · exact a
  · exact absurd ⟨c, hc, mem_filter.2 ⟨mem_univ _, a⟩⟩ n
  · exact absurd a (good c hc)
theorem ready_send (R x) (sub : d.ready P ⊆ R) : (d.send R x).ready P = ∅ := by
  refine filter_eq_empty_iff.2 fun c hc => ?_
  by_cases e : c ∈ R
  · simp [Desk.send, e]
  · simp only [Desk.send, if_neg e]; exact fun a => e (sub (mem_filter.2 ⟨hc, a⟩))
theorem owing_send (R x) : #(d.send R x).owing ≤ #d.owing + #R := by
  refine (card_le_card (t := d.owing ∪ R) fun c hc => ?_).trans (card_union_le _ _)
  by_cases e : c ∈ R
  · exact mem_union_right _ e
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by simpa only [Desk.send, if_neg e] using (mem_filter.1 hc).2⟩)
/-- One round, in the form that the loop needs. -/
theorem leads_step (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x)
    {z : Place (scheme Φ)} (I : Inv g K s l p d z) {R x} (sub : R ⊆ P)
    (tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T (d.send R x)) (echo : ∀ r, x = some r → ∀ c ∈ R, d.token c = some (r.aux c)) :
    Rounds.Leads (S := scheme Φ) g K s M (.sign (Φ.holding (pubOf Φ p).1) P m) l (turn Φ (pubOf Φ p) s d R x) z fun d' z' =>
      Inv g K s l p d' z' ∧ Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T d' ∧ d'.attempts = (d.send R x).attempts ∧
      #d'.owing ≤ #(d.send R x).owing ∧ ∃ fs, z'.2.1 = fs :: z.2.1 ∧ ∀ D, Responsive D z'.2.1 → (∃ c ∈ D, c ∈ (d.send R x).owing) →
        ¬ Blank fs ∧ #d'.owing < #(d.send R x).owing := by
  refine leads_turn fun u c said pl => ?_
  obtain ⟨a, b, e⟩ := I.round hK free sub tid echo (said := said) pl
  refine ⟨a, tid.hear okAt_share, rfl, card_le_card owing_hear.1, _, rfl, fun D r ⟨i, hi, ho⟩ => ?_⟩
  obtain ⟨f, hf, rfl⟩ := b i ho
  have nb : ¬ Blank _ := fun q => r.2 _ List.mem_cons_self q f hf hi
  refine ⟨nb, ?_⟩
  simp only [Blank, not_forall] at nb
  obtain ⟨f', hf', hn⟩ := nb
  exact owing_hear.2 _ (e f' hf').1 ((e f' hf').2 hn)
theorem Ends.cons {rs fs sure sure' x z} (h : Ends g K s l p P m (fs :: rs) sure' x z)
    (i : sure → ∀ D ⊆ P, 0 < Φ.T → Φ.T ≤ #D → Responsive D (fs :: rs) → sure' ∧ ¬ Blank fs) : Ends g K s l p P m rs sure x z := by
  obtain ⟨new, e, live⟩ := h.live
  refine ⟨h.rest, h.found, h.valid, new ++ [fs], by simp [e], fun a D b c c' r => ?_⟩
  obtain ⟨x, y⟩ := i a D b c c' (Responsive.tail (e ▸ r))
  refine ⟨(live x D b c c' r).1, fun f hf => ?_⟩
  rcases List.mem_append.1 hf with hf | hf
  · exact (live x D b c c' r).2 f hf
  · rwa [List.mem_singleton.1 hf]
theorem leads_loop (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x)
    (n : ℕ) {z : Place (scheme Φ)} (I : Inv g K s l p d z)
    (tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T d) :
    Rounds.Leads (S := scheme Φ) g K s M (.sign (Φ.holding (pubOf Φ p).1) P m) l
      (loop Φ (pubOf Φ p) s (Φ.holding (pubOf Φ p).1) P m n d) z (Ends g K s l p P m z.2.1 (left Φ.T P d ≤ n)) := by
  have full : ∀ n (d : Desk F G N) z r, Inv g K s l p d z → Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T d →
      (d.attempts.find? fun r => decide (d.Full r)) = some r →
      Rounds.Leads (S := scheme Φ) g K s M (.sign (Φ.holding (pubOf Φ p).1) P m) l
        (loop Φ (pubOf Φ p) s (Φ.holding (pubOf Φ p).1) P m n d) z (Ends g K s l p P m z.2.1 (left Φ.T P d ≤ n)) := by
    intro n d z r I tid e
    rw [loop_full e, Pg.map_eq, leads_bind, hashing, leads_via, fixed_challenge]
    intro v hv
    obtain rfl : v = chal g r := by simpa using hv
    obtain ⟨a, b, -, c⟩ := tid.shape r (List.mem_of_find?_eq_some e)
    have f : d.Full r := by simpa using List.find?_some e
    refine ⟨I.toResting, found_guilty I tid, ?_, [], rfl, fun _ _ _ _ _ _ => ⟨rfl, nofun⟩⟩
    rintro _ ⟨⟩
    have := shares_add (g := g) I.reg.low c (fun c => (d.share r c).getD 0) fun c hc => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (f c hc)
      rw [hv]; exact I.share r c v hv
    rw [this]; simp only [chal, a, b]; rfl
  induction n generalizing d z with
  | zero =>
    cases e : d.attempts.find? fun r => decide (d.Full r) with
    | some r => exact full _ _ _ r I tid e
    | none =>
      rw [loop_zero e]
      refine ⟨I.toResting, found_guilty I tid, nofun, [], rfl, fun a D b c c' r => absurd a ?_⟩
      have few := tid.few (open_of_find e)
      have := card_le_card b
      unfold left
      by_cases q : Φ.T ≤ #(d.ready P)
      · have : 0 < #P * (#P - Φ.T + 1 - d.attempts.length) := Nat.mul_pos (by omega) (by omega)
        omega
      · obtain ⟨i, -, hi⟩ := someone_owes tid b c' (good_not_bad I r) q
        have := card_pos.2 ⟨i, hi⟩
        omega
  | succ n ih =>
    cases e : d.attempts.find? fun r => decide (d.Full r) with
    | some r => exact full _ _ _ r I tid e
    | none =>
      rw [loop_succ e]
      have few := tid.few (open_of_find e)
      split_ifs with a b
      · refine ⟨I.toResting, found_guilty I tid, nofun, [], rfl, fun _ D b c c' r => absurd a ?_⟩
        have := card_le_card (s := D) (t := P \ d.bad) fun i hi => mem_sdiff.2 ⟨b hi, good_not_bad I r i hi⟩
        rw [card_sdiff_of_subset tid.bad] at this
        have := card_le_card tid.bad
        omega
      · have tid' := tid.send (open_of_find e) b
        rw [leads_bind]
        refine (leads_step hK free I (R := d.ready P) (filter_subset _ _) tid' fun r hr c hc => ?_).mono fun d' z' ⟨I', t', at', _, fs, rs', live⟩ => ?_
        · cases hr
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hc).2
          simp [Desk.request, hv]
        · refine (ih I' t').mono fun x z'' h => Ends.cons (rs' ▸ h) fun su D sub pos big r => ?_
          obtain ⟨x, y⟩ := live D (rs' ▸ r) (someone_owes tid' sub big (good_not_bad I (Responsive.tail (new := [fs]) r))
            (by rw [ready_send _ _ subset_rfl]; simp; omega))
          refine ⟨?_, x⟩
          have o := owing_send (d := d) (d.ready P) (some (d.request (Φ.holding (pubOf Φ p).1) P m))
          have k : #P - Φ.T + 1 - d.attempts.length = (#P - Φ.T + 1 - (d.attempts.length + 1)) + 1 := by omega
          have le : #(d.ready P) ≤ #P := by omega
          unfold left at su ⊢
          rw [at', show (d.send (d.ready P) (some (d.request (Φ.holding (pubOf Φ p).1) P m))).attempts.length =
            d.attempts.length + 1 from rfl]
          rw [k, Nat.mul_succ] at su
          omega
      · rw [leads_bind]
        refine (leads_step hK free I (empty_subset _) (send_empty ▸ tid) nofun).mono fun d' z' ⟨I', t', at', _, fs, rs', live⟩ => ?_
        rw [send_empty] at at' live
        refine (ih I' t').mono fun x z'' h => Ends.cons (rs' ▸ h) fun su D sub pos big r => ?_
        obtain ⟨x, y⟩ := live D (rs' ▸ r) (someone_owes tid sub big (good_not_bad I (Responsive.tail (new := [fs]) r)) b)
        refine ⟨?_, x⟩
        unfold left at su ⊢
        rw [at']; omega
/-- **A session.** It ends at rest, names only parties whose link lied or that cheated, and gives only valid signatures. If
`T` parties of the pool are responsive it signs, and unless it is patient, none of its rounds is blank. -/
theorem leads_session (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {patient k u c} (I : Resting g (coordinator Φ patient) s l p k [] u c) :
    Rounds.Leads (S := scheme Φ) g (coordinator Φ patient) s M (.sign (Φ.holding (pubOf Φ p).1) P m) l
      ((coordinator Φ patient).lead (pubOf Φ p) s (.sign (Φ.holding (pubOf Φ p).1) P m) k) (u, [], c) fun x z =>
        Resting g (coordinator Φ patient) s l p x.2 z.2.1 z.1 z.2.2 ∧ (∀ f ∈ x.1.found, ∃ c, f = ⟨{c}, false⟩ ∧ c ∈ P ∧ ¬ Auth z.2.1 c) ∧
        (∀ v ∈ x.1.sig, v.2 • Φ.b = v.1 + g (.inr (v.1, (pubOf Φ p).1, m)) • (pubOf Φ p).1) ∧
        ∀ D ⊆ P, 0 < Φ.T → Φ.T ≤ #D → Responsive D z.2.1 → x.1.sig.isSome ∧ (patient = false → ∀ fs ∈ z.2.1, ¬ Blank fs) := by
  have hK : ∀ run, (coordinator Φ patient).link run = run.unpair.1 := fun _ => rfl
  dsimp only [coordinator]
  rw [if_pos rfl, leads_bind]
  refine (leads_step hK free I.inv subset_rfl (Tidied.first k) nofun).mono fun d z ⟨I₁, t₁, at₁, ow₁, fs, rs₁, live₁⟩ => ?_
  have fu : ∀ d' : Desk F G N, d'.attempts = [] → #d'.owing ≤ #d.owing → ∀ D ⊆ P, Φ.T ≤ #D → left Φ.T P d' ≤ fuel Φ.T P := by
    intro d' a b D sub big
    have := owing_send (d := ({ count := k } : Desk F G N)) P none
    have z : #({ count := k } : Desk F G N).owing = 0 := by simp [Desk.owing]
    unfold left fuel
    rw [a, List.length_nil, Nat.sub_zero, show #P - Φ.T + 2 = (#P - Φ.T + 1) + 1 from rfl, Nat.mul_succ (#P) (#P - Φ.T + 1)]
    omega
  cases patient with
  | false =>
    simp only [Bool.false_eq_true, if_false, Pg.pure_eq, Pg.ret_bind]
    refine (leads_loop hK free _ I₁ t₁).mono fun x z' h => ⟨h.rest, h.found, h.valid, fun D sub pos big r => ?_⟩
    obtain ⟨new, e, live⟩ := h.live
    obtain ⟨a, b⟩ := live (fu d at₁ le_rfl D sub big) D sub pos big r
    refine ⟨a, fun _ f hf => ?_⟩
    rw [e, rs₁] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact b f hf
    · obtain ⟨i, hi⟩ := card_pos.1 (pos.trans_le big)
      rw [List.mem_singleton.1 hf]
      exact (live₁ D (Responsive.tail (e ▸ r)) ⟨i, hi, by simp [Desk.owing, Desk.send, sub hi]⟩).1
  | true =>
    simp only [if_true]
    rw [leads_bind]
    refine (leads_step hK free I₁ (empty_subset _) (send_empty ▸ t₁) nofun).mono fun d' z' ⟨I₂, t₂, at₂, ow₂, _⟩ => ?_
    rw [send_empty] at at₂ ow₂
    refine (leads_loop hK free _ I₂ t₂).mono fun x z'' h => ⟨h.rest, h.found, h.valid, fun D sub pos big r => ?_⟩
    obtain ⟨new, e, live⟩ := h.live
    exact ⟨(live (fu d' (at₂.trans at₁) ow₂ D sub big) D sub pos big r).1, nofun⟩
end Common.Threshold.Rounds.Roast
