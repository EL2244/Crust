import Common.Threshold.Proof.Rounds.RoastObey
/-! # The ROAST-shaped coordinator meets its claims -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F}
variable {K : Coordinator (scheme Φ)} {s : ℕ} {l : List (Record (scheme Φ))} {p : Polynomial F} {patient : Bool}
variable {rule : Log (scheme Φ) → Fin N → ℕ → Command (types F G N) ⊕ Empty → Prop}

theorem mem_filter' {α : Type} {Q : α → Prop} {_ : DecidablePred Q} {X : Finset α} {a} : a ∈ X.filter Q ↔ a ∈ X ∧ Q a := mem_filter
/-- Where no session announced a key, the holders are those of the set-up. -/
theorem holds_iff {w : Log (scheme Φ)} (h : ∀ q ∈ l, q.verdict.key = none) {x c} : Holds w l x c ↔ x = Φ.holding w.pub.1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have no : ∀ h' D, ¬ q.Made w h' D := fun h' D ⟨_, e, _⟩ => by rw [h q List.mem_cons_self] at e; cases e
    simp only [Holds, no, false_and, exists_false, false_or, false_imp_iff, implies_true, true_and]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem done_sign {M : Model (scheme Φ)} {w : Log (scheme Φ)} {h P m rs v d}
    (e : d ∈ (fixed (V := fun _ => F) g (K.done s M w ⟨.sign h P m, rs, v⟩ l)).support) :
    d ↔ ∃ x ∈ v.sig, x.2 • Φ.b = x.1 + g (.inr (x.1, h.key, m)) • h.key := by
  simp only [Coordinator.done] at e
  cases q : v.sig with
  | none => rw [q] at e; simp at e; simp [e]
  | some x =>
    rw [q] at e
    simp only [Option.elim_some, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at e
    simp [e]
variable (g K s) in
/-- What holds between sessions. -/
def Between (k : Fin N → ℕ) (u : Mail (scheme Φ)) (l : List (Record (scheme Φ))) (c : Config (scheme Φ)) : Prop :=
  (∃ p, Resting g K s l p k [] u c) ∧ ∀ q ∈ l, q.verdict.key = none
theorem Resting.close {k rs u c} (h : Resting g K s l p k rs u c) (t v) : Resting g K s (⟨t, rs, v⟩ :: l) p k [] u c :=
  ⟨h.reg, h.set, h.runs, nofun⟩
variable (g patient) in
/-- What the record of a session shows. -/
structure Shows (t : Task (types F G N)) (v : Verdict (types F G N)) (z : Place (scheme Φ)) : Prop where
  found : ∀ f ∈ v.found, ∃ c ∈ t.parties, f = ⟨{c}, false⟩ ∧ ¬ Auth z.2.1 c
  refused : ∀ f ∈ z.2.1.flatten, f.step = some none → z.2.2.log.Corrupt f.card
  signs : (∃ P m, t = .sign (Φ.holding z.2.2.log.pub.1) P m ∧
      (∀ x ∈ v.sig, x.2 • Φ.b = x.1 + g (.inr (x.1, z.2.2.log.pub.1, m)) • z.2.2.log.pub.1) ∧
      ∀ D ⊆ P, 0 < Φ.T → Φ.T ≤ #D → Responsive D z.2.1 → v.sig.isSome ∧ (patient = false → ∀ fs ∈ z.2.1, ¬ Blank fs)) ∨
    z.2.1 = [] ∧ ∀ P m, t ≠ .sign (Φ.holding z.2.2.log.pub.1) P m
theorem loop_key (pub h P m n) (d : Desk F G N) : Leaves (fun x => x.1.key = none) (loop Φ pub s h P m n d) := by
  induction n generalizing d with
  | zero =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_zero e]; rfl
    · rw [loop_full e]; exact leaves_map _ _ (leaves_all _ fun _ => rfl)
  | succ n ih =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_succ e]
      split_ifs
      exacts [rfl, leaves_bind _ _ (leaves_all _ ih), leaves_bind _ _ (leaves_all _ ih)]
    · rw [loop_full e]; exact leaves_map _ _ (leaves_all _ fun _ => rfl)
theorem leads_of_leaves {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {g K s M t l} {P : α → Prop}
    {p : Prog (Act S) Act.Reply α} (h : Leaves P p) (z : Place S) : Rounds.Leads g K s M t l p z fun a _ => P a := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b (h b) z
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ (h _) z
    | net x =>
      simp only [Rounds.Leads]
      split_ifs
      exacts [fun r _ => ih _ (h _) _, ih _ (h _) _]
    | round ask => exact fun _ _ _ _ => ih _ (h _) _
theorem leads_any {M : Model (scheme Φ)} (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {k u c} (t)
    (I : Between g (coordinator Φ patient) s k u l c) :
    Rounds.Leads (S := scheme Φ) g (coordinator Φ patient) s M t l ((coordinator Φ patient).lead c.log.pub s t k) (u, [], c) fun x z =>
      Between g (coordinator Φ patient) s x.2 z.1 (closing t l x.1 z) z.2.2 ∧ Shows g patient t x.1 z := by
  obtain ⟨⟨p, I⟩, keys⟩ := I
  have idle : (∀ P m, t ≠ .sign (Φ.holding c.log.pub.1) P m) → Between g (coordinator Φ patient) s k u (closing t l {} (u, [], c)) c ∧
      Shows g patient t {} (u, [], c) := fun n =>
    ⟨⟨⟨p, I.close _ _⟩, List.forall_mem_cons.2 ⟨rfl, keys⟩⟩, nofun, nofun, .inr ⟨rfl, n⟩⟩
  cases t with
  | sign h P m =>
    by_cases e : h = Φ.holding c.log.pub.1
    · rw [e, I.reg.pub]
      refine ((leads_session free I).and (leads_of_leaves (P := fun x => x.1.key = none) ?_ _)).mono fun x z ⟨⟨a, b, v, live⟩, key⟩ =>
        ⟨⟨⟨p, a.close _ _⟩, List.forall_mem_cons.2 ⟨key, keys⟩⟩, fun f hf => ?_, a.refused, .inl ⟨P, m, ?_⟩⟩
      · dsimp only [coordinator]
        rw [if_pos rfl]
        refine leaves_bind _ _ (leaves_all _ fun _ => ?_)
        split_ifs <;> exact leaves_bind _ _ (leaves_all _ fun _ => loop_key ..)
      · obtain ⟨c, e, hc, n⟩ := b f hf
        exact ⟨c, by simpa [Task.parties, Task.old, Task.new] using hc, e, n⟩
      · rw [a.reg.pub]; exact ⟨rfl, v, live⟩
    · dsimp only [coordinator]
      rw [if_neg e]
      exact idle fun _ _ q => e (by injection q)
  | _ => exact idle nofun
theorem adv_zero {M : Model (scheme Φ)} (B : Cheaters (scheme Φ)) (free : ∀ w i run x, run.unpair.1 = B.name → M.allows w i run x) (C n)
    (P : ℕ → _ → _ → _ → Prop → Prog (Hash F G N) (fun _ => F) Prop)
    (h : ∀ t v l (z : Place (scheme Φ)), (∀ q ∈ l, q.verdict.key = none) → Shows g patient t v z → t.Safe M z.2.2.log →
      Authentic z.2.2.log (closing t l v z) → ∀ d ∈ (fixed (V := fun _ => F) g
        ((coordinator Φ patient).done B.name M z.2.2.log ⟨t, z.2.1, v⟩ l)).support,
        ∀ b ∈ (fixed (V := fun _ => F) g (P B.name z.2.2.log ⟨t, z.2.1, v⟩ l d)).support, ¬ b) :
    (coordinator Φ patient).adv B M (.fixed g) C n (fun s => (coordinator Φ patient).goal s M (P s)) ≤ 0 := by
  refine adv_le (ε := 0) B C n P ENNReal.zero_ne_top (Between g (coordinator Φ patient) B.name) (fun r hr => ?_)
    (fun m l a b ⟨⟨p, i⟩, keys⟩ mv => ⟨⟨p, i.reg.moves mv, i.set.moves mv, i.runs, nofun⟩, keys⟩)
    (fun m u l c t i => (leads_any free t i).mono fun _ _ q => q.1) fun m u l c t i => ?_
  · obtain ⟨p, hp⟩ := Regular.start C hr
    exact ⟨⟨p, hp, Settled.start C r, nofun, nofun⟩, nofun⟩
  · exact ((leads_any free t i).mono fun x z q => (goal_zero fun a b => h t x.1 l z i.2 q.2 a (b trivial)).le).value_le
theorem pos_of_safe {w : Log (scheme Φ)} {h P m} (safe : (Task.sign h P m).Safe (model Φ id rule) w) : 0 < h.com.T :=
  (Nat.zero_le _).trans_lt (safe.2.2 _ rfl).1.1
/-- If `T` parties of the pool are able and kept each request of a blank round, the task is done. -/
theorem Shows.live {t v} {z : Place (scheme Φ)} (h : Shows g patient t v z) (keys : ∀ q ∈ l, q.verdict.key = none)
    (safe : t.Safe (model Φ id rule) z.2.2.log) (links : Authentic z.2.2.log (closing t l v z))
    (due : (coordinator Φ patient).Due z.2.2.log.pub t) {Q : Fin N → Prop}
    (hQ : ∀ c, Q c → (coordinator Φ patient).Able s z.2.2.log ⟨t, z.2.1, v⟩ l c ∧
      ∀ fs ∈ z.2.1, Blank fs → ∀ f ∈ fs, f.card = c → f.Kept) (has : t.Has {} Q)
    {d} (hd : d ∈ (fixed (V := fun _ => F) g
      ((coordinator Φ patient).done s (model Φ id rule) z.2.2.log ⟨t, z.2.1, v⟩ l)).support) :
    d ∧ (patient = false → ∀ fs ∈ z.2.1, ¬ Blank fs) := by
  rcases h.signs with ⟨P, m, rfl, valid, live⟩ | ⟨nil, other⟩
  · obtain ⟨a, b⟩ := live _ (fun _ hc => (mem_filter'.1 hc).1) (pos_of_safe safe) (has.1 _ rfl)
      ⟨fun c hc f hf e => links f (List.mem_append_left _ hf) (e ▸ (hQ c (mem_filter'.1 hc).2).1.1), fun fs hfs bl f hf hc => by
        obtain ⟨ab, kept⟩ := hQ _ (mem_filter'.1 hc).2
        have k := kept fs hfs bl f hf rfl
        rw [Frame.Kept, bl f hf] at k
        refine clean_iff.1 ab.1 (h.refused f (List.mem_flatten.2 ⟨fs, hfs, hf⟩) ?_)
        rcases q : f.step with _ | _ | _ <;> simp_all⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 a
    exact ⟨(done_sign hd).2 ⟨x, hx, valid x hx⟩, b⟩
  · refine ⟨?_, fun _ => by simp [nil]⟩
    cases t with
    | prepare => simpa [Coordinator.done] using hd
    | sign x P m =>
      obtain ⟨c, hc⟩ := card_pos.1 ((pos_of_safe safe).trans_le (has.1 _ rfl))
      have := (holds_iff keys).1 ((hQ c (mem_filter'.1 hc).2).1.2.1 _ rfl (mem_filter'.1 hc).1)
      exact absurd (by rw [show x = _ from this]) (other P m)
    | _ => exact due.2.2.elim
theorem stalled_zero (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n) :
    (coordinator Φ patient).adv B (model Φ id rule) (.fixed g) C n ((coordinator Φ patient).stalled (model Φ id rule) {}) ≤ 0 := by
  refine adv_zero (M := model Φ id rule) B free C n _ fun t v l z keys sh safe links d hd b hb => ?_
  obtain rfl := PMF.mem_support_pure_iff _ _ |>.1 hb
  exact fun ⟨due, has, nd⟩ => nd (sh.live keys safe links due (fun c q => ⟨q.1, fun fs hfs _ f hf e =>
    not_not.1 fun n => q.2 (.inl ⟨f, List.mem_flatten.2 ⟨fs, hfs, hf⟩, e, n⟩)⟩) has hd).1
theorem fixedAndRandom_zero {O : Type} {RO : O → Type} (p : Prog O RO Prop) (h : ∀ g, (Env.fixed g).Pr p ≤ 0) :
    FixedAndRandom fun E : Env O RO => E.Pr p = 0 :=
  (fixedAndRandom_le p h).imp fun E h => le_antisymm h (Env.pr_nonneg E p)
theorem fixedAndRandom_one {O : Type} {RO : O → Type} (p : Prog O RO Prop) (h : ∀ g, (Env.fixed g).Pr p = 1) :
    FixedAndRandom fun E : Env O RO => E.Pr p = 1 :=
  (fixedAndRandom_ge p (ε := 0) fun g => by rw [h g, sub_zero]).imp fun E h => le_antisymm (Env.pr_le_one E p) (by simpa using h)
theorem hung_zero (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n) :
    (coordinator Φ).adv B (model Φ id rule) (.fixed g) C n ((coordinator Φ).hung (model Φ id rule) {}) ≤ 0 := by
  refine adv_zero (M := model Φ id rule) B free C n _ fun t v l z keys sh safe links d hd b hb => ?_
  obtain rfl := PMF.mem_support_pure_iff _ _ |>.1 hb
  rintro ⟨-, due, bad, has⟩
  obtain ⟨x, y⟩ := sh.live keys safe links due (fun c q => q) has hd
  exact bad.elim (fun n => n x) fun ⟨fs, a, b⟩ => y rfl fs a b
theorem framed_zero (B : Cheaters (scheme Φ)) (free : Free B.name rule) (C n) :
    (coordinator Φ).adv B (model Φ id rule) (.fixed g) C n ((coordinator Φ).framed (model Φ id rule) 1) ≤ 0 := by
  refine adv_zero (M := model Φ id rule) B free C n _ fun t v l z keys sh safe links d hd b hb => ?_
  obtain rfl := PMF.mem_support_pure_iff _ _ |>.1 hb
  rintro ⟨f, hf, n⟩
  obtain ⟨c, hc, rfl, na⟩ := sh.found f hf
  exact n ⟨singleton_subset_iff.2 hc, (card_singleton c).le, c, mem_singleton_self c,
    .inl fun cl => na fun f hf e => links f (List.mem_append_left _ hf) (e ▸ cl)⟩
theorem robust : Robust := fun _ _ _ _ _ _ _ _ B C n free =>
  (fixedAndRandom_zero _ fun _ => hung_zero B free C n).and ((fixedAndRandom_zero _ fun _ => stalled_zero B free C n).and
    (fixedAndRandom_zero _ fun _ => framed_zero B free C n))

/-! ## Beside obedient cheaters -/
variable {C : Finset (Fin N)} {nx : G × (Fin N → G) → List (Record (scheme Φ)) → Task (types F G N)}
theorem Calm.safe {held fs} {c : Config (scheme Φ)} (h : Calm p C held fs c) (few : #C < Φ.T) (P m) :
    (Task.sign (Φ.holding c.log.pub.1) P m).Safe (model Φ id rule) c.log := by
  have bears : ∀ (Q : Fin N → Prop) {_ : DecidablePred Q}, (∀ i, Q i → i ∈ C) →
      (model Φ id rule).tolerates (Φ.holding c.log.pub.1).com (univ.filter Q) := fun Q _ q => by
      have := card_le_card (s := univ.filter Q) (t := C) fun i hi => q i (mem_filter.1 hi).2
      exact ⟨this.trans_lt few, this.trans (Nat.le_sub_one_of_lt few)⟩
  refine ⟨fun _ _ e => e, nofun, ?_⟩
  rintro _ ⟨⟩
  refine ⟨bears (fun i => ¬ c.log.Clean i) fun i q => (h.corrupt i).1 (not_not.1 fun n => q (clean_iff.2 n)), ⟨_, rfl, .inl rfl, fun x r => ?_⟩,
    fun i run x y a q => absurd q (h.plain i run x y a)⟩
  obtain rfl : x = Φ.holding c.log.pub.1 := by
    induction r with
    | first => rfl
    | next _ ag _ =>
      obtain ⟨a, ag⟩ := ag
      obtain ⟨_, -, i, -, run, q⟩ := ag
      exact absurd q (h.plain _ _ _ _ _)
  exact bears (fun i => ¬ (model Φ id rule).Honest c.log (Φ.holding c.log.pub.1) i) fun i q => (h.corrupt i).1 (not_not.1 fun n => q ⟨⟨i, rfl, trivial⟩, fun ⟨j, e, b, _⟩ => n (e ▸ b)⟩)
variable (g s patient C nx) in
/-- What holds between sessions beside obedient cheaters, with a property `L` of the newest record. -/
def Easy (k : Fin N → ℕ) (b : (obedient (S := scheme Φ) s nx).σ) (u : Mail (scheme Φ)) (l : List (Record (scheme Φ)))
    (c : Config (scheme Φ)) : Prop := ∃ p, Resting g (coordinator Φ patient) s l p k [] u c ∧ b.1 = pubOf Φ p ∧
  Calm p C b.2.1 (l.flatMap (·.frames)) c ∧ ∀ q ∈ l, q.verdict.found = [] ∧ q.verdict.key = none
theorem easy_start {r} {_ : ∀ i, Decidable (i ∈ C)} (h : r ∈ (fixed (V := fun _ => F) g (scheme Φ).setup).support) :
    Easy g s patient C nx 0 ((obedient s nx).first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) (fun _ => none) [] (start C r) := by
  obtain ⟨p, hp⟩ := Regular.start C h
  have cor : ∀ i, (start (S := scheme Φ) C r).log.Corrupt i ↔ i ∈ C := fun i => by simp [Log.Corrupt]
  refine ⟨p, ⟨hp, Settled.start C r, nofun, nofun⟩, hp.pub, ⟨fun i => ?_, cor, fun i => ?_, fun i run x y a ⟨o, n, q⟩ => by simp at q,
    nofun⟩, nofun⟩
  · rw [cor]; simp [obedient]
  · have : stateAt (Φ := Φ) (fun i => if i ∈ C then some (r.2.1 i) else none) (start C r) i = (start (S := scheme Φ) C r).state i := by
      unfold stateAt; dsimp only; split_ifs <;> rfl
    exact this ▸ hp.key i
theorem runs_any {M : Model (scheme Φ)} (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {k b u c}
    (I : Easy g s patient C nx k b u l c) :
    ∀ y ∈ (guarded (S := scheme Φ) g (coordinator Φ patient) s M (l.flatMap (·.frames)) ((obedient (S := scheme Φ) s nx).pick l b) u c).support,
      Runs (S := scheme Φ) g (coordinator Φ patient) M y.1.1.1 l (obedient s nx) ((coordinator Φ patient).lead c.log.pub s y.1.1.1 k)
        y.1.1.2 (y.1.2, [], y.2) fun x b z => Easy g s patient C nx x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2 ∧
          y.1.1.1 = nx z.2.2.log.pub l ∧ (∀ f ∈ z.2.1.flatten, f.heard ≠ none) ∧
          ∀ P m, y.1.1.1 = .sign (Φ.holding z.2.2.log.pub.1) P m → (patient = true → [] ∈ z.2.1) ∧ (0 < Φ.T → Φ.T ≤ #P →
            ∃ v ∈ x.1.sig, v.2 • Φ.b = v.1 + g (.inr (v.1, z.2.2.log.pub.1, m)) • z.2.2.log.pub.1) := by
  obtain ⟨p, I, e, calm, old⟩ := I
  obtain ⟨b₁, held, b₃⟩ := b
  obtain rfl : b₁ = _ := e
  intro y hy
  obtain rfl := (guarded_pure _ _ _).1 hy
  dsimp only
  rw [I.reg.pub]
  generalize q : nx (pubOf Φ p) l = t
  have idle : (∀ P m, t ≠ .sign (Φ.holding (pubOf Φ p).1) P m) →
      Easy g s patient C nx k (pubOf Φ p, held, t.parties.toList) u (closing t l {} (u, [], c)) c ∧ t = nx c.log.pub l ∧
        (∀ f ∈ ([] : List (List (Frame (scheme Φ)))).flatten, f.heard ≠ none) ∧
        ∀ P m, t = .sign (Φ.holding c.log.pub.1) P m → (patient = true → [] ∈ ([] : List (List (Frame (scheme Φ))))) ∧
          (0 < Φ.T → Φ.T ≤ #P → ∃ v ∈ ({} : Verdict (types F G N)).sig,
            v.2 • Φ.b = v.1 + g (.inr (v.1, c.log.pub.1, m)) • c.log.pub.1) := fun n =>
    ⟨⟨p, I.close _ _, rfl, calm, List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, old⟩⟩, by rw [I.reg.pub, q], nofun,
      fun P m e => absurd (I.reg.pub ▸ e) (n P m)⟩
  cases t with
  | sign h P m =>
    by_cases e : h = Φ.holding (pubOf Φ p).1
    · subst e
      refine (runs_session free I calm).mono fun x b z ⟨d, pat⟩ => ⟨⟨p, d.rest.close _ _, d.pub, d.calm,
        List.forall_mem_cons.2 ⟨d.found, old⟩⟩, by rw [d.rest.reg.pub, q], d.heard, fun P' m' e => ?_⟩
      rw [d.rest.reg.pub] at e ⊢
      cases e
      exact ⟨pat, fun a b => d.sig ⟨a, b⟩⟩
    · dsimp only [coordinator]
      rw [if_neg e]
      exact idle fun _ _ q => e (by injection q)
  | _ => exact idle nofun
theorem able_of_clean {w : Log (scheme Φ)} {P m rs v c} (keys : ∀ q ∈ l, q.verdict.key = none) (cl : w.Clean c) :
    (coordinator Φ patient).Able s w ⟨.sign (Φ.holding w.pub.1) P m, rs, v⟩ l c :=
  ⟨cl, by rintro _ ⟨⟩ -; exact (holds_iff keys).2 rfl, fun q => q.2⟩
theorem due_sign {pub X P m} : (coordinator Φ patient).Due pub (.sign (Φ.holding X) P m) :=
  ⟨by rintro _ ⟨⟩; exact subset_univ _, nofun, trivial⟩
theorem Easy.links {k b u c} (h : Easy g s patient C nx k b u l c) : Authentic c.log l := by
  obtain ⟨p, -, -, calm, -⟩ := h
  exact fun f hf cl => calm.links f hf (clean_iff.1 cl)
theorem serves : Serves := by
  intro F G _ _ _ N Φ rule C s nx n free few big last
  refine fixedAndRandom_one _ fun g => adv_eq_one (obedient s nx) C (n + 1) _
    (fun j k b u l c => Easy g s false C nx k b u l c ∧ l.length + j = n + 1 ∧ (j = 0 → ∃ m rs v l', l =
      ⟨.sign (Φ.holding c.log.pub.1) univ m, rs, v⟩ :: l' ∧ ∃ x ∈ v.sig, x.2 • Φ.b = x.1 + g (.inr (x.1, c.log.pub.1, m)) • c.log.pub.1))
    (fun r hr => ⟨easy_start hr, by simp, nofun⟩) (fun j k b u l c ⟨I, len, _⟩ y hy => ?_) ?_
  · refine (runs_any (M := model Φ id rule) free I y hy).mono fun x b z ⟨a, e, _, sg⟩ => ⟨a, by simp; omega, fun q => ?_⟩
    obtain ⟨m, e'⟩ := last z.2.2.log.pub l (by omega)
    exact ⟨m, _, _, l, by rw [closing, e, e'], (sg _ _ (e.trans e')).2 (by omega) (by simpa using big)⟩
  · rintro k b u l c ⟨I, -, q⟩
    obtain ⟨m, rs, v, l', rfl, sg⟩ := q rfl
    obtain ⟨p, -, -, calm, old⟩ := id I
    refine goal_sure (calm.safe few _ _) (fun _ => I.links) fun d hd b hb => ?_
    obtain rfl := PMF.mem_support_pure_iff _ _ |>.1 hb
    exact ⟨fun _ _ _ x => x.elim, due_sign, ⟨by rintro _ ⟨⟩; rw [filter_true]; simpa [Setting.holding] using big, nofun⟩,
      (done_sign hd).2 sg, ⟨_, m, rfl⟩, fun q hq => (old q hq).1, fun c _ =>
      ⟨⟨c, rfl, trivial⟩, able_of_clean fun q hq => (old q (List.mem_cons_of_mem _ hq)).2⟩⟩
theorem patienceHangs : PatienceHangs := by
  intro F G _ _ _ N Φ
  refine ⟨fun B C n => fixedAndRandom_zero _ fun g => stalled_zero B (fun _ _ _ _ _ => trivial) C n, fun P m pos big => ?_⟩
  refine fixedAndRandom_one _ fun g => adv_eq_one (obedient 0 fun pub _ => .sign (Φ.holding pub.1) P m) ∅ 1 _
    (fun j k b u l c => Easy g 0 true ∅ _ k b u l c ∧ (j = 0 → ∃ rs v l', l = ⟨.sign (Φ.holding c.log.pub.1) P m, rs, v⟩ :: l' ∧
      [] ∈ rs ∧ ∀ f ∈ rs.flatten, f.heard ≠ none))
    (fun r hr => ⟨easy_start hr, nofun⟩) (fun j k b u l c ⟨I, _⟩ y hy => ?_) ?_
  · exact (runs_any (M := model Φ) (fun _ _ _ _ _ => trivial) I y hy).mono fun x b z ⟨a, e, hd, sg⟩ =>
      ⟨a, fun _ => ⟨_, _, l, by rw [closing, e], (sg _ _ e).1 rfl, hd⟩⟩
  · rintro k b u l c ⟨I, q⟩
    obtain ⟨rs, v, l', rfl, nil, hd⟩ := q rfl
    obtain ⟨p, -, -, calm, old⟩ := id I
    refine goal_sure (calm.safe (by simpa using pos) _ _) (fun _ => I.links) fun d _ b hb => ?_
    obtain rfl := PMF.mem_support_pure_iff _ _ |>.1 hb
    refine ⟨I.links, due_sign, .inr ⟨[], nil, nofun⟩, ?_, nofun⟩
    rintro _ ⟨⟩
    refine big.trans (card_le_card fun i hi => mem_filter'.2 ⟨hi, able_of_clean (fun q hq => (old q (List.mem_cons_of_mem _ hq)).2)
      (clean_iff.2 fun q => by simpa using (calm.corrupt i).1 q), fun fs a e f hf _ => ?_⟩)
    exact absurd (e f hf) (hd f (List.mem_flatten.2 ⟨fs, a, hf⟩))
end Common.Threshold.Rounds.Roast
