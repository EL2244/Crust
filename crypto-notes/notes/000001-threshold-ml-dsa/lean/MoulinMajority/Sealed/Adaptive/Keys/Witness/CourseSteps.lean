import MoulinMajority.Sealed.Keys.Witness.HandsMake
/-! # The inner steps of a key generation in a committee of any size, on the static types -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Sessions (Memory Batch send)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent each_after put_at)
open MoulinMajority.Witness (servedLog L V own' nextBody Calm lq lateAt LCalm lateSpread lateGot Calm1L keyQ)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {o : Tables G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N n : ℕ} {th : Dig} {i : Party G} {t : Task G}
  {u : Party G → OutputShares} {D₀ : Transcript G}

/-! ## A party that does not deal sends the sum 0 -/
theorem cut_nothing (n : ℕ × ℕ) : cut n (0 : Vals) = 0 := cut_iff.2 (ends_zero n)
theorem padded_idle (h : i ∉ t.dealers.toFinset) (x : PartyState G) (n k f) : x.padded t i n k f = 0 := by
  simp only [PartyState.padded, weightIn, padOver, if_neg h, zero_smul, add_zero, cut_nothing]
theorem idle_listing {O Q : Type} {R : Q → Type} (s e x st) : Each (·.sum = 0) (listing i s e x st : PartySteps G O Q R _) := ⟨fun _ => rfl, fun _ _ => trivial⟩
theorem idle_openings (h : i ∉ t.dealers.toFinset) (P : Plan) : ∀ (F : Program Affine β) n seen m x, Each (·.sum = 0) (P.openings t i F n seen m x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _; trivial
  | fail => intro _ _ _ _; trivial
  | step c k ih => intro n seen m x; simp only [Plan.openings]; exact ⟨fun _ => padded_idle h .., fun _ _ => ih ..⟩
theorem idle_engine (h : i ∉ t.dealers.toFinset) (P : Plan) : Each (·.sum = 0) (P.engine t i) := by
  have coin (x) : Each (·.sum = 0) (openCoin t i x) := by
    unfold openCoin; exact (idle_listing ..).bind fun _ => (each_fitted ..).bind fun _ => trivial
  have fold (n F x) : Each (·.sum = 0) (foldRound t i n F x) := by
    unfold foldRound; exact (each_exchange fun _ => padded_idle h ..).bind fun _ => trivial
  have check (l n) : Each (·.sum = 0) (P.check t i l n) := by
    unfold Plan.check
    refine (coin _).bind fun _ => ?_
    refine (fold ..).bind fun _ => ?_
    refine (coin _).bind fun ⟨_, _⟩ => ?_
    refine (fold ..).bind fun _ => ?_
    refine (coin _).bind fun ⟨_, _⟩ => ?_
    refine (each_require _).bind fun _ => (idle_listing ..).bind fun _ => ?_
    exact (each_fitted ..).bind fun _ => (each_require _).bind fun _ => (each_fitted ..).bind fun _ => trivial
  unfold Plan.engine
  refine (each_exchange fun _ => padded_idle h ..).bind fun ⟨_, _⟩ => ?_
  refine (each_require _).bind fun _ => ?_
  refine (idle_openings h P ..).bind fun ⟨_, _, _⟩ => ?_
  exact (check ..).bind fun _ => (each_exchange fun _ => rfl).bind fun _ => trivial
theorem idle_finish (h : i ∉ t.dealers.toFinset) (sid no of) :
    EachOn (fun x => x .wideMask = 0 ∧ x .pad = 0) (·.sum = 0) (keygenFinish t i sid no of) := by
  have lst (s e x st) : EachOn (fun x : OutputShares => x .wideMask = 0 ∧ x .pad = 0) (fun b : Message G => b.sum = 0) (listing i s e x st : PostCommit G _) :=
    ⟨fun _ _ => rfl, fun _ _ => trivial⟩
  unfold keygenFinish openChecked openBatched
  refine (on_exchange fun x v => ?_).bind fun ⟨_, _⟩ => ?_
  · simp only [weightIn, if_neg h, v.1, v.2, zero_smul, sub_zero, smul_zero, add_zero, cut_nothing]
  refine EachOn.bind ((lst _ _ _ _).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ω => ?_
  exact EachOn.bind (fun _ => trivial) fun A => EachOn.bind (fun _ => trivial) fun g => EachOn.bind (EachOn.bind (on_exchange fun _ _ => rfl) fun ⟨_, l⟩ =>
    (on_fitted ..).bind fun own => (lst _ _ _ _).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ⟨_, _⟩ =>
      (on_require _).bind fun _ => (on_require _).bind fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ => trivial⟩
theorem joint_any (sp) {b : Party G → Message G} (idle : ∀ j ∈ (born G).parties, j ∉ (born G).dealers.toFinset → (b j).sum = 0) :
    joint (born G) (everyone (born G)) sp (within (everyone (born G)) {} b) = common (born G) sp b {} := by
  refine congrArg₂ (fun s l => ({ sum := s, list := l } : Broadcast G)) ?_ (funext fun j => ?_)
  · exact (sum_congr rfl fun j m => by rw [within, if_pos (all_born ▸ m)]).trans (sum_subset (dealers_subset _) idle).symm
  · by_cases v : j ∈ (born G).parties <;> simp [within, all_born, v]

/-! ## Nothing is stored before the fourth reply after the commit point -/
/-- The steps store nothing, and end after n messages. -/
def Spends : PostCommit G β → ℕ → Prop
  | .done _, n => n = 0
  | .fail, _ => True
  | .send _ k, n => ∃ m, n = m + 1 ∧ ∀ r l, Spends (k r l) m
  | .ask x k, n => (∀ key sh, x ≠ .store key sh) ∧ ∀ y, Spends (k y) n
/-- The steps store nothing before the reply to message n. -/
def Unstored : PostCommit G β → ℕ → Prop
  | .send _ k, n => ∀ m, n = m + 1 → ∀ r l, Unstored (k r l) m
  | .ask x k, n => n ≠ 0 → (∀ key sh, x ≠ .store key sh) ∧ ∀ y, Unstored (k y) n
  | _, _ => True
theorem unstored_zero (p : PostCommit G β) : Unstored p 0 := by
  cases p
  exacts [trivial, trivial, nofun, fun h => (h rfl).elim]
theorem Spends.bind {p : PostCommit G α} {f : α → PostCommit G β} {n k} (h : Spends p n) (h' : ∀ a, Spends (f a) k) : Spends (p >>= f) (k + n) := by
  show Spends (p.bind f) _
  induction p generalizing n with
  | done a => obtain rfl : n = 0 := h; exact h' a
  | fail => trivial
  | send m c ih => obtain ⟨m, rfl, h⟩ := h; exact ⟨k + m, rfl, fun r l => ih r l (h r l)⟩
  | ask x c ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Spends.unstored {p : PostCommit G α} {f : α → PostCommit G β} {n k} (h : Spends p n) (h' : ∀ a, Unstored (f a) k) : Unstored (p >>= f) (k + n) := by
  show Unstored (p.bind f) _
  induction p generalizing n with
  | done a => obtain rfl : n = 0 := h; exact h' a
  | fail => trivial
  | send m c ih => obtain ⟨m, rfl, h⟩ := h; exact fun _ e r l => Nat.succ.inj e ▸ ih r l (h r l)
  | ask x c ih => exact fun _ => ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Unstored.last {p : PostCommit G α} {n} (h : Unstored p n) (b : β) : Unstored (p >>= fun _ => pure b) n := by
  show Unstored (p.bind _) _
  induction p generalizing n with
  | done a | fail => trivial
  | send m c ih => exact fun m e r l => ih r l (h m e r l)
  | ask x c ih => exact fun v => ⟨(h v).1, fun y => ih y ((h v).2 y)⟩
theorem unstored_key (t : Task G) (D₀ j) : Unstored (keyQ t D₀ j) 4 := by
  have ex (m) : Spends (exchange m : PostCommit G _) 1 := ⟨0, rfl, fun _ _ => rfl⟩
  have lst (s e x z) : Spends (listing j s e x z : PostCommit G _) 1 := ⟨0, rfl, fun _ _ => rfl⟩
  have ak (x) (h : ∀ key sh, x ≠ .store key sh) : Spends (ask x : PostCommit G _) 0 := ⟨h, fun _ => rfl⟩
  have ft (s f l) : Spends (fitted s f l : PostCommit G _) 0 := by unfold fitted; cases fit G.point s f l; exacts [trivial, rfl]
  have opn (x z) : Spends (openChecked t j x z) 1 := (lst _ _ _ _).bind (k := 0) fun _ => (ft ..).bind (k := 0) fun _ => rfl
  have bat (n x y z) : Spends (openBatched t j n x y z) 2 :=
    (ex _).bind (k := 1) fun ⟨_, _⟩ => (ft ..).bind (k := 1) fun _ => (lst _ _ _ _).bind (k := 0) fun _ => (ft ..).bind (k := 0) fun _ => rfl
  refine Unstored.last (p := keygenFinish t j _ _ _) ?_ none
  unfold keygenFinish
  refine (ex _).unstored (k := 3) fun ⟨_, _⟩ => ?_
  refine (opn _ _).unstored (k := 2) fun _ => ?_
  refine Spends.unstored (n := 0) (k := 2) (ak _ fun _ _ e => nomatch e) fun _ => ?_
  refine Spends.unstored (n := 0) (k := 2) (ak _ fun _ _ e => nomatch e) fun _ => ?_
  exact (bat ..).unstored (k := 0) fun _ => unstored_zero _
theorem Unstored.served (g own) {p : PostCommit G β} {n} (h : Unstored p (n + 1)) : Unstored (servedLog g p).2 (n + 1) ∧ firstStore own (servedLog g p).1 = none := by
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => exact ((h nofun).1 _ _ rfl).elim
    | spend | offsets => exact ⟨h, rfl⟩
    | _ => exact ih _ ((h nofun).2 _)
  | _ => exact ⟨h, rfl⟩
theorem unstored_late (g) (t : Task G) (S u D₀ j own) : ∀ n k, n + k = 3 → Unstored (lateAt g t S u (keyQ t D₀) n j).2 (k + 1) ∧
    firstStore own (lateAt g t S u (keyQ t D₀) n j).1 = none
  | 0, k, e => by obtain rfl : k = 3 := by omega
                  exact (unstored_key t D₀ j).served g own
  | n + 1, k, e => by
    have ih := (unstored_late g t S u D₀ j own n (k + 1) (by omega)).1
    rw [lateAt]; split
    · rename_i v; rw [v] at ih; exact (ih _ rfl _ _).served g own
    · rename_i v
      refine ⟨?_, rfl⟩
      have no : ∀ x k, (lateAt g t S u (keyQ t D₀) n j).2 ≠ .ask x k := (Witness.lateAt_every t g S u D₀ n j).2
      generalize (lateAt g t S u (keyQ t D₀) n j).2 = p at no v
      cases p
      exacts [trivial, trivial, (v _ _ rfl).elim, (no _ _ rfl).elim]

/-! ## The steps -/
attribute [local irreducible] Plan.engine
/-- The premises on the course of the run up to the commit point. -/
structure Steady (T : Table G) (δ) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (honest : G.corrupt = ∅) (calm : Calm (born G) T δ r N) (bare : ∀ n ≠ 0, r n = {}) (engine : ∀ i, Each Slim ((born G).plan.engine (born G) i))
theorem idle_bodies (h0 : n ≠ 0) (j) (h : j ∉ (born G).dealers.toFinset) : (bodies T δ r n j).sum = 0 := by
  by_cases v : n = 1
  · subst v; rw [bodies, Witness.nextBody_one _ T δ r _ j rfl]
  obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := r) (n := n) (by omega) j
  have := each_after (idle_engine h (born G).plan) γ
  rw [← e] at this
  unfold bodies nextBody
  split
  · rename_i v; rw [v] at this; exact this.1 _
  · rfl
theorem early_any (h : Steady T δ r N) (h0 : n ≠ 0) (hn : n < N) (mi : i ∈ everyone (born G)) {m v} (u : Early T δ r n i m) :
    let t := born G; let b := within (everyone t) {} (bodies T δ r n)
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.past.length = n + 1 ∧ a'.own = own' t T δ i ∧ ∀ th',
      let z := eval (needsAt (inner o) i (bare G i) 0 th th') (replied i t m v 0 0 (joint t (everyone t) false b) (handedTo t false b i)
          fun j => tagsAt (inner o) 0 th (within (everyone t) ∅ (tagSets T δ r n)) b j i)
      (∀ s k, Witness.after t i (L t T δ r (n + 1)) = .send s k → let y := eval (needsAt (inner o) i (bare G i) 0 th th') (send t false a' (.send s k))
        z = (y.1, { batch := some y.2 }, none)) ∧
      ∀ κ, Witness.after t i (L t T δ r (n + 1)) = .done κ → z = eval (needsAt (inner o) i (bare G i) 0 th th') (entered i t m v 0 0 a' κ) := by
  intro t b
  rw [show joint t (everyone t) false b = _ from joint_any false fun j _ => idle_bodies h0 j]
  have mi' : i ∈ t.parties := all_born ▸ mi
  have bj (j) (m : j ∈ t.parties) : b j = bodies T δ r n j := if_pos (all_born ▸ m)
  obtain ⟨x, s, k, e, hi, len, ow, af, hon⟩ := u
  have body (j s k) (e : Witness.after t j (L t T δ r n) = .send s k) : bodies T δ r n j = s.body (own' t T δ j) := by simp only [bodies, nextBody, t, e]
  have cm : common t false (bodies T δ r n) {} = (V t T δ r n).broadcast := by rw [← h.bare n h0]; rfl
  have nx : k (common t false (bodies T δ r n) {}) (common t false (bodies T δ r n) {}).list = Witness.after t i (L t T δ r (n + 1)) := by
    rw [Witness.after_succ, af, cm]; exact (PartySteps.after_nil _).symm
  have own : b i = s.body x.own := by
    rw [bj i mi', body i s k af, ow, ownAt]; split_ifs with u
    · subst u
      obtain ⟨k', u⟩ := Witness.after_one t T δ r i rfl
      cases af.symm.trans u; rfl
    · rfl
  obtain ⟨s₁, k₁, e₁, sp, sub⟩ := h.calm.fly n hn i mi'
  cases af.symm.trans e₁
  have lst (j) (m : j ∈ t.parties) : (common t false (bodies T δ r n) {}).list j = (bodies T δ r n j).entry j := if_pos ⟨m, nofun⟩
  have := fun th' => early_step (o := o) (t := t) (v := v) (w := 0) (rid := 0) (th := th) (th' := th') (y := common t false (bodies T δ r n) {})
    (handed := handedTo t false b i) (E := within (everyone t) ∅ (tagSets T δ r n)) e hi hon sp own ((lst i mi').trans (by rw [bj i mi'])) ?_ (u := own' t T δ i) ?_
  · rw [nx] at this
    exact ⟨⟨x.party, ⟨t, common t false (bodies T δ r n) {} :: x.transcript.past⟩, own' t T δ i, x.log, none, x.result⟩, hi, congrArg (· + 1) len, rfl, this⟩
  · intro j m
    have mj := sub m
    obtain ⟨s', k', e', -, -⟩ := h.calm.fly n hn j mj
    refine ⟨by
      rw [within, if_pos (all_born ▸ mj)]
      simp only [tagSets, Sealed.Seen.echoOf, show Witness.after (born G) j _ = _ from e', ← h.calm.echo n hn i mi' j mj _ _ _ _ af e', m], ?_⟩
    rw [lst j mj, bj j mj, body j s' k' e']
    by_cases u : n = 1
    · subst u
      obtain ⟨_, u⟩ := Witness.after_one t T δ r j rfl
      cases e'.symm.trans u; rfl
    · rw [← h.calm.entry n hn j mj _ _ e' i, Witness.own_ge_two t T δ r h.honest (by omega) j rfl]
  · rw [len, ow, ownAt, Task.hands_plain rfl]
    by_cases u : n = 1
    · subst u
      simp only [if_true]
      refine congrArg₂ (PartyState.mk _) (funext₂ fun z j => ?_) (if_neg fun v => v.2 rfl)
      show _ = (b j).deal z i
      by_cases mj : j ∈ t.parties
      · rw [bj j mj, bodies, Witness.nextBody_one t T δ r _ j rfl]; rfl
      · rw [show b j = {} from if_neg (all_born ▸ mj)]
        exact if_neg fun v => mj (dealers_subset _ (List.mem_toFinset.2 v.1))
    · simp only [u, if_false]; rfl
variable (o th i) in
/-- On the reply to the messages b, party i sends b' i, stores z and goes from the memory m to one that meets P. -/
def Goes (sp : Bool) (b b' : Party G → Message G) (E E' : Party G → Finset (Party G)) (z : Option (KeyInfo × Vals)) (m : Memory G) (P : Memory G → Prop) : Prop :=
  let s := everyone (born G)
  ∃ m', (∀ th', eval (needsAt (inner o) i (bare G i) 0 th th') (replied i (born G) m 0 0 0 (joint (born G) s sp (within s {} b)) (handedTo (born G) sp (within s {} b) i)
      fun j => tagsAt (inner o) 0 th (within s ∅ E) (within s {} b) j i) = ((.sent (within s {} b' i), tagsAt (inner o) 0 th' (within s ∅ E') (within s {} b') i), m', z)) ∧
    m'.batch.isSome ∧ Slim (within s {} b' i) ∧ P m'
theorem before_any (h : Steady T δ r N) (h0 : n ≠ 0) (hn : n + 1 < N) (mi : i ∈ everyone (born G)) {m} (u : Early T δ r n i m) :
    Goes o th i false (bodies T δ r n) (bodies T δ r (n + 1)) (tagSets T δ r n) (tagSets T δ r (n + 1)) none m (Early T δ r (n + 1) i) := by
  obtain ⟨s, k, e, -⟩ := h.calm.fly (n + 1) hn i (all_born ▸ mi)
  have body : within (everyone (born G)) {} (bodies T δ r (n + 1)) i = s.body (own' (born G) T δ i) := by simp only [within, if_pos mi, bodies, nextBody, e]
  obtain ⟨a', hi, len, ow, z⟩ := early_any (o := o) (th := th) (v := 0) h h0 (by omega) mi u
  refine ⟨{ batch := some { a' with wait := some k, log := (s, s.body a'.own) :: a'.log } }, fun th' => ((z th').1 _ _ e).trans ?_, rfl, ?_,
    _, s, k, rfl, hi, len, by rw [ownAt, if_neg (by omega)]; exact ow, e, rfl, rfl⟩
  · rw [sent keyed_bare false hi (E := within (everyone (born G)) ∅ (tagSets T δ r (n + 1))) (b := within (everyone (born G)) {} (bodies T δ r (n + 1)))
      (by simp only [within, if_pos mi, tagSets, Sealed.Seen.echoOf, e]) (by rw [body, ow])]
  · obtain ⟨γ, v⟩ := after_engine (T := T) (δ := δ) (r := r) (n := n + 1) (by omega) i
    have := each_after (h.engine i) γ; rw [← v, e] at this; rw [body]; exact this.1 _
theorem commit_any (h : Steady T δ r (n + 1)) (h0 : n ≠ 0) {κ : PrepResult G} (mi : i ∈ everyone (born G))
    (done : Witness.after (born G) i (L (born G) T δ r (n + 1)) = .done κ)
    (hu : u i = κ.out i (own' (born G) T δ i) + Pi.single .pad (padOver i (born G).parties (own' (born G) T δ i).streams .online))
    (sid : (D₀.reply 1).sid = 0) (brief : Brief (u i)) {m} (v : Early T δ r n i m) :
    Goes o th i false (bodies T δ r n) (fun j => Sealed.Seen.bodyOf (stage o u D₀ 0 j) (u j)) (tagSets T δ r n) (fun j => Sealed.Seen.echoOf (stage o u D₀ 0 j)) none m
      (Holding u (stage o u D₀ 0) i) := by
  obtain ⟨s, k, e, -⟩ := Witness.keyQ_fly (born G) D₀ i
  have e₀ : stage o u D₀ 0 i = .send s k := by simp only [stage, lq, lateAt, e]; rfl
  have q : ((fun _ => none) <$> keygenFinish (born G) i 0 (code 0) (code 0) : PostCommit G (Option ReadyBatch)) = .send s k := by
    rw [← e, keyQ, sid, show code 0 = 0 by simp [code, Nat.ofDigits_eq_foldr, List.ofFn_const]]
  have body : within (everyone (born G)) {} (fun j => Sealed.Seen.bodyOf (stage o u D₀ 0 j) (u j)) i = s.body (u i) := by simp only [within, if_pos mi, e₀, Sealed.Seen.bodyOf]
  obtain ⟨a', hi, len, ow, z⟩ := early_any (o := o) (th := th) (v := 0) h h0 (by omega) mi v
  refine ⟨⟨some a', update m.phases 0 (some ⟨i, a'.transcript, u i, [(s, s.body (u i))], some k, none⟩)⟩, fun th' => ((z th').2 _ done).trans ?_, rfl,
    body ▸ slim_stage e₀ brief, _, s, k, rfl, put_at .., rfl, rfl, e₀, rfl, rfl⟩
  simp only [entered]
  rw [q, ow, ← hu, Pi.single_zero, add_zero]
  exact eval_onward (P := Calm1L (born G)) (s := s) (k := k) _ (e ▸ Witness.everyL_keyQ (born G) D₀ i) rfl rfl
    (E := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ 0 j)) (b := within (everyone (born G)) {} fun j => Sealed.Seen.bodyOf (stage o u D₀ 0 j) (u j))
    (by simp only [within, if_pos mi, e₀, Sealed.Seen.echoOf]) body
theorem late_any {K} (calm : LCalm (ora o) (born G) (born G).parties u (keyQ (born G) D₀) K) (hn : n + 1 < K) (mi : i ∈ everyone (born G)) (brief : Brief (u i))
    (out : ∀ j ∉ (born G).parties, u j = 0) (flat : ∀ j ∈ (born G).parties, u j .wideMask = 0 ∧ u j .pad = 0) {sp}
    (hsp : sp = decide (lateSpread (born G).parties (stage o u D₀ n))) {m} (v : Holding u (stage o u D₀ n) i m) :
    Goes o th i sp (fun j => Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)) (fun j => Sealed.Seen.bodyOf (stage o u D₀ (n + 1) j) (u j)) (fun j => Sealed.Seen.echoOf (stage o u D₀ n j))
      (fun j => Sealed.Seen.echoOf (stage o u D₀ (n + 1) j)) (firstStore (u i) (course o u D₀ (n + 1) i).1) m (Holding u (stage o u D₀ (n + 1)) i) := by
  have mi' : i ∈ (born G).parties := all_born ▸ mi
  have hn' : n < K := by omega
  let b₀ (j) := Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)
  obtain ⟨s', k', e', -⟩ := calm.fly (n + 1) hn i mi'
  have body : within (everyone (born G)) {} (fun j => Sealed.Seen.bodyOf (stage o u D₀ (n + 1) j) (u j)) i = s'.body (u i) := by simp only [within, if_pos mi, stage, e', Sealed.Seen.bodyOf]
  have idle (j) (mj : j ∈ (born G).parties) (w : j ∉ (born G).dealers.toFinset) : (b₀ j).sum = 0 := by
    have := on_lq (g := ora o) (t := born G) (S := (born G).parties) (u := u) (q₀ := keyQ (born G) D₀) j ((idle_finish w _ _ _).bind fun _ => trivial) n
    show (Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)).sum = 0
    cases f : stage o u D₀ n j with
    | send s k => rw [show lq _ _ _ _ _ _ _ = _ from f] at this; exact this.1 _ (flat j mj)
    | _ => rfl
  unfold Goes
  dsimp only
  rw [joint_any sp idle]
  refine (late_inner (o := o) (t := born G) (rid := 0) (th := th) (q' := stage o u D₀ (n + 1)) v
    (Witness.lateAt_every (born G) (ora o) _ u D₀ n i).1 (v := 0) (y := common (born G) sp b₀ {}) (handed := handedTo (born G) sp (within (everyone (born G)) {} b₀) i)
    (l := lateGot (born G) (born G).parties u (stage o u D₀ n) i) (z := firstStore (u i) (course o u D₀ (n + 1) i).1) (b := within (everyone (born G)) {} b₀)
    (E := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ n j)) (E' := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ (n + 1) j))
    (fun s k e => ?_) ⟨s', k', e', by simp only [within, if_pos mi, stage, e', Sealed.Seen.echoOf], body⟩
    (body ▸ slim_stage e' brief)).2
  obtain ⟨_, _, e₁, sub, spr⟩ := calm.fly n hn' i mi'
  cases e.symm.trans e₁
  have bj (j s k) (mj : j ∈ (born G).parties) (e : stage o u D₀ n j = .send s k) : within (everyone (born G)) {} b₀ j = s.body (u j) := by
    simp only [within, if_pos (all_born ▸ mj), b₀, e, Sealed.Seen.bodyOf]
  have nx : course o u D₀ (n + 1) i = servedLog (ora o) (k (common (born G) sp b₀ {}) (lateGot (born G) (born G).parties u (stage o u D₀ n) i)) := by
    rw [course, lateAt, show (lateAt (ora o) (born G) (born G).parties u (keyQ (born G) D₀) n i).2 = .send s k from e, ← (view_on _ rfl _ hsp i).1]; rfl
  refine ⟨?_, bj i _ _ mi' e, by rw [bj i _ _ mi' e]; exact (calm.entry n hn' i mi' _ _ e i mi').symm, fun j m => ?_, congrArg Prod.snd nx, by rw [← nx]⟩
  · rw [show s.spread = sp by rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact spr, (view_on _ rfl _ hsp i).2]
    cases sp
    · rfl
    refine funext fun j => congrArg (codeword _ · _) ?_
    by_cases mj : j ∈ everyone (born G)
    · rw [within, if_pos mj]
    rw [within, if_neg mj]
    have := on_lq (g := ora o) (t := born G) (S := (born G).parties) (u := u) (q₀ := keyQ (born G) D₀) j ((mute_finish _ _ _ _ _).bind fun _ => trivial) n
    show (Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)).toCoordinator = 0
    cases f : stage o u D₀ n j with
    | send s k => rw [show lq _ _ _ _ _ _ _ = _ from f] at this; exact this.1 _ (out j (all_born ▸ mj))
    | _ => rfl
  · have mj := sub m
    obtain ⟨s₂, k₂, e₂, -⟩ := calm.fly n hn' j mj
    exact ⟨by rw [within, if_pos (all_born ▸ mj)]; simp only [stage, e₂, Sealed.Seen.echoOf]; exact calm.echo n hn' i mi' j mj _ _ _ _ e e₂ ▸ m,
      by rw [bj j _ _ mj e₂]; exact (calm.entry n hn' j mj _ _ e₂ i mi').symm⟩
end MoulinMajority.Sealed.Keys.Seen
