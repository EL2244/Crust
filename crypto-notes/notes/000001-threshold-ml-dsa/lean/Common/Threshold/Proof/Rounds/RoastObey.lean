import Common.Threshold.Proof.Rounds.RoastSession
/-! # The ROAST-shaped coordinator beside obedient cheaters -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F}
variable {K : Coordinator (scheme Φ)} {M : Model (scheme Φ)} {s : ℕ} {l : List (Record (scheme Φ))} {p : Polynomial F}
variable {P C : Finset (Fin N)} {m : ℕ} {d : Desk F G N} {nx : G × (Fin N → G) → List (Record (scheme Φ)) → Task (types F G N)}

/-- The state of a machine, whether the game or the cheaters hold it. -/
def stateAt (held : Fin N → Option (Store F G)) (c : Config (scheme Φ)) (i : Fin N) : Store F G := (held i).getD (c.state i)
variable (p C) in
/-- What holds beside obedient cheaters: they hold the states of `C`, keys stay, nobody is told to move a key, and each
reply in the name of an honest party is its own. -/
structure Calm (held : Fin N → Option (Store F G)) (fs : List (Frame (scheme Φ))) (c : Config (scheme Φ)) : Prop where
  own : ∀ i, held i = none ↔ ¬ c.log.Corrupt i
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ C
  key : ∀ i, (stateAt held c i).key = (pubOf Φ p).1 ∧ (stateAt held c i).share = p.eval (Φ.point i)
  plain : ∀ i run h new a, ¬ c.log.Started i run (.reshare h new a)
  links : ∀ f ∈ fs, ¬ c.log.Corrupt f.card → f.Kept ∨ f.heard = none
theorem runs_step (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x)
    {z : Place (scheme Φ)} (I : Inv g K s l p d z) {R x} (sub : R ⊆ P)
    (tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T (d.send R x)) (echo : ∀ r, x = some r → ∀ c ∈ R, d.token c = some (r.aux c))
    {held} (calm : Calm p C held (z.2.1.flatten ++ l.flatMap (·.frames)) z.2.2) :
    let t : Task (types F G N) := .sign (Φ.holding (pubOf Φ p).1) P m
    Runs (S := scheme Φ) g K M t l (obedient s nx) (turn Φ (pubOf Φ p) s d R x) (pubOf Φ p, held, t.parties.toList) z fun d' b z' =>
      Inv g K s l p d' z' ∧ Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T d' ∧ b.1 = pubOf Φ p ∧ b.2.2 = t.parties.toList ∧
      Calm p C b.2.1 (z'.2.1.flatten ++ l.flatMap (·.frames)) z'.2.2 ∧
      (∃ fs, z'.2.1 = fs :: z.2.1 ∧ (∀ f ∈ fs, f.card ∈ (d.send R x).owing) ∧ ∀ f ∈ fs, f.card ∈ R → f.heard ≠ none) ∧
      ∃ o, d' = (d.send R x).hear o (okAt Φ g (pubOf Φ p) (d.send R x) o) ∧
        (∀ c ∉ R, o c = none ∧ stateAt b.2.1 z'.2.2 c = stateAt held z.2.2 c) ∧ ∀ c ∈ R, ∃ n,
          o c = some (shareOf Φ id g c (Nat.pair s (d.count c)) (.inl (x.elim (.other 0) .sign)) (stateAt held z.2.2 c), Φ.token n) ∧
          stateAt b.2.1 z'.2.2 c = stateOf id (stateAt held z.2.2 c) (Nat.pair s (d.count c)) n := by
  intro t
  refine runs_turn (B := obedient s nx) fun y hy => ?_
  have pl := plays_of_guarded _ _ _ y hy
  obtain ⟨I', -, owe⟩ := I.round hK free sub tid echo (said := y.1.1.1) pl
  have es : sent K s t l (asks Φ s d R x) z.2.1 = asks Φ s d R x := sent_asks hK I.toResting rfl sub fun r hr => by
    have := tid.shape r (by simp [Desk.send, hr]); exact ⟨this.1, this.2.1, subset_univ _⟩
  rw [← I.reg.pub] at hy
  obtain ⟨b₁, b₂, ob⟩ := obeys_round free (next := nx) I.set calm.own hy
  replace ob : Obeys (S := scheme Φ) g (asks Φ s d R x) t.parties.toList
    ⟨fun _ => none, held, opened K s t l (asks Φ s d R x) z.2.1 z.1, z.2.2⟩ ⟨y.1.1.1, y.1.1.2.2.1, y.1.2, y.2⟩ := by
    have e : sent K s t l (asks Φ (obedient (S := scheme Φ) s nx).name d R x) z.2.1 = asks Φ s d R x := es
    rw [e] at ob; exact ob
  have mem : ∀ c ∈ R, c ∈ t.parties.toList := fun c hc => by simpa [t, Task.parties, Task.old, Task.new] using sub hc
  have nd := Finset.nodup_toList t.parties
  have mach : ∀ c, machine (scheme Φ) z.2.2.log.pub c = some c := fun c => machine_of_sole (w := z.2.2.log) fun _ => Iff.rfl
  have quiet : ∀ c ∉ R, y.1.1.1 c = none := fun c hc => by
    by_cases e : c ∈ t.parties.toList
    · exact ((ob.kept nd e).1 (if_neg hc)).1
    · exact (ob.other e).1
  have st := fun c => ob.state nd (fun _ _ e => e) c
  have one : ∀ c ∈ R, ∃ n, y.1.1.1 c = some (shareOf Φ id g c (Nat.pair s (d.count c)) (.inl (x.elim (.other 0) .sign))
      (stateAt held z.2.2 c), Φ.token n) ∧ stateAt y.1.1.2.2.1 y.2 c = stateOf id (stateAt held z.2.2 c) (Nat.pair s (d.count c)) n := by
    intro c hc
    obtain ⟨n, -, v, bad, sh, sh', h₁, h₂⟩ := (st c).2 (mem c hc) _ (if_pos hc)
    rw [fixed_step, PMF.support_pure, Set.mem_singleton_iff] at h₁
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 h₁).1
    exact ⟨n, h₂, e⟩
  have same : ∀ c ∉ R, stateAt y.1.1.2.2.1 y.2 c = stateAt held z.2.2 c := fun c hc => (st c).1 (.inr (if_neg hc))
  have sent' : ∀ c ∈ R, sent K s t l (asks Φ s d R x) z.2.1 c = some (Nat.pair s (d.count c), .inl (x.elim (.other 0) .sign)) :=
    fun c hc => by rw [es, asks, if_pos hc]
  refine ⟨I', tid.hear okAt_share, b₁.trans I.reg.pub, b₂, ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i run h new a ⟨o, n, e⟩ => ?_,
    fun f hf nc => ?_⟩, ⟨_, rfl, fun f hf => ?_, fun f hf hc => ?_⟩, _, rfl, fun c hc => ⟨?_, same c hc⟩, fun c hc => ?_⟩
  · exact (ob.held_iff i).trans ((calm.own i).trans (not_congr (ob.corrupt_iff i).symm))
  · exact (ob.corrupt_iff i).trans (calm.corrupt i)
  · by_cases e : i ∈ R
    · obtain ⟨n, -, q⟩ := one i e
      show (stateAt y.1.1.2.2.1 y.2 i).key = _ ∧ (stateAt y.1.1.2.2.1 y.2 i).share = _
      rw [q]; exact calm.key i
    · show (stateAt y.1.1.2.2.1 y.2 i).key = _ ∧ (stateAt y.1.1.2.2.1 y.2 i).share = _
      rw [same i e]; exact calm.key i
  · rcases ob.events _ e with q | ⟨c, -, v, hv, j, -, o', n', q⟩
    · exact calm.plain i run h new a ⟨o, n, q⟩
    · rw [asks] at hv
      split_ifs at hv
      · cases hv; cases x <;> simp at q
      · cases hv
  · simp only [after, List.flatten_cons, List.append_assoc] at hf
    have nc' : ¬ z.2.2.log.Corrupt f.card := fun q => nc ((ob.corrupt_iff _).2 q)
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨-, a, b⟩ := mem_framesOf.1 hf
      by_cases e : f.card ∈ R
      · obtain ⟨v, c₁, c₂⟩ := ((ob.kept nd (mem _ e)).2 _ (if_pos e) _ (mach _)).2 ((calm.own _).2 nc')
        have q : f.step = some (some v) := congrArg (·.2) (Option.some.inj ((due_sub a).symm.trans c₁))
        exact .inl (by rw [Frame.Kept, q, b.trans c₂]; rfl)
      · exact .inr (b.trans (quiet _ e))
    · exact calm.links f hf nc'
  · exact (owe f hf).1
  · rw [(mem_framesOf.1 hf).2.2]
    obtain ⟨n, q, -⟩ := one _ hc
    rw [q]; simp
  · simp [heard, quiet c hc]
  · obtain ⟨n, q, q'⟩ := one c hc
    obtain ⟨_, -, e, -⟩ := frame_of_sent (said := y.1.1.1) (sent' c hc) pl
    exact ⟨n, e.trans q, q'⟩
variable (g K s l p P C m) in
/-- What holds between rounds beside obedient cheaters: nobody owes a reply, nobody is named, and each request got a reply. -/
structure Smooth (d : Desk F G N) (b : G × (Fin N → G)) (held : Fin N → Option (Store F G)) (z : Place (scheme Φ)) : Prop where
  inv : Inv g K s l p d z
  tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T d
  pub : b = pubOf Φ p
  calm : Calm p C held (z.2.1.flatten ++ l.flatMap (·.frames)) z.2.2
  owes : ∀ c, d.owes c = none
  bad : d.bad = ∅
  heard : ∀ f ∈ z.2.1.flatten, f.heard ≠ none
variable (s P) in
/-- Each party of the pool has sent a token, and keeps its nonces for its next run. -/
def Primed (d : Desk F G N) (held : Fin N → Option (Store F G)) (c : Config (scheme Φ)) : Prop := d.attempts = [] ∧
  ∀ i ∈ P, ∃ n, d.token i = some (Φ.token n) ∧ (stateAt held c i).nonce (Nat.pair s (d.count i)) = some n
/-- A round in which each reply passes keeps the session smooth. -/
theorem runs_smooth (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x)
    {z : Place (scheme Φ)} (I : Inv g K s l p d z) {R x} (sub : R ⊆ P)
    (tid : Tidied (Φ.holding (pubOf Φ p).1) P m Φ.T (d.send R x)) (echo : ∀ r, x = some r → ∀ c ∈ R, d.token c = some (r.aux c))
    {held} (calm : Calm p C held (z.2.1.flatten ++ l.flatMap (·.frames)) z.2.2) (owes : ∀ c, d.owes c = none) (bad : d.bad = ∅)
    (hd : ∀ f ∈ z.2.1.flatten, f.heard ≠ none) (gives : ∀ r, x = some r → ∀ c ∈ R,
      (shareOf Φ id g c (Nat.pair s (d.count c)) (.inl (.sign r)) (stateAt held z.2.2 c)).isSome) :
    let t : Task (types F G N) := .sign (Φ.holding (pubOf Φ p).1) P m
    Runs (S := scheme Φ) g K M t l (obedient s nx) (turn Φ (pubOf Φ p) s d R x) (pubOf Φ p, held, t.parties.toList) z fun d' b z' =>
      Smooth g K s l p P C m d' b.1 b.2.1 z' ∧ b.2.2 = t.parties.toList ∧ d'.attempts = x.toList ++ d.attempts ∧
      (∃ fs, z'.2.1 = fs :: z.2.1 ∧ (R = ∅ → fs = [])) ∧ (∀ r, x = some r → ∀ c ∈ R, (d'.share r c).isSome) ∧
      (∀ c ∉ R, d'.token c = d.token c ∧ d'.count c = d.count c ∧ stateAt b.2.1 z'.2.2 c = stateAt held z.2.2 c) ∧
      ∀ c ∈ R, ∃ n, d'.token c = some (Φ.token n) ∧ (stateAt b.2.1 z'.2.2 c).nonce (Nat.pair s (d'.count c)) = some n := by
  refine (runs_step hK free I sub tid echo calm).mono ?_
  rintro _ b z' ⟨I', t', e₁, e₂, calm', ⟨fs, rs', own, hr⟩, o, rfl, out, ins⟩
  have owing : ∀ c ∈ (d.send R x).owing, c ∈ R := fun c hc => by
    by_contra n; simpa [Desk.send, n, owes] using (mem_filter.1 hc).2
  have good : ∀ c ∈ R, ∃ n y, o c = some (y, Φ.token n) ∧ (d.send R x).owes c = some x ∧ okAt Φ g (pubOf Φ p) (d.send R x) o c ∧
      (∀ r, x = some r → y.isSome) ∧ (stateAt b.2.1 z'.2.2 c).nonce (Nat.pair s (d.count c + 1)) = some n := by
    intro c hc
    obtain ⟨n, a, q⟩ := ins c hc
    have w : (d.send R x).owes c = some x := by simp [Desk.send, hc]
    refine ⟨n, _, a, w, ?_, fun r hr => by subst hr; exact gives r rfl c hc, by rw [q]; simp [stateOf, next_pair]⟩
    cases x with
    | none => simp [okAt, w]
    | some r =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (gives r rfl c hc)
      obtain ⟨r', f₁, -, -, f₂⟩ := shareOf_passes (calm.key c).1 (calm.key c).2 hv
      cases f₁
      simp only [okAt, w, a]
      exact ⟨v, hv, f₂⟩
  have quiet := fun c (hc : c ∉ R) => hear_quiet (d := d.send R x) (ok := okAt Φ g (pubOf Φ p) (d.send R x) o) (.inr (out c hc).1)
  refine ⟨⟨I', t', e₁, calm', fun c => ?_, eq_empty_of_forall_notMem fun c hc => ?_, fun f hf => ?_⟩, e₂, rfl,
    ⟨fs, rs', fun e => List.eq_nil_iff_forall_not_mem.2 fun f hf => by simpa [e] using owing _ (own f hf)⟩,
    fun r hr c hc => ?_, fun c hc => ⟨?_, by simp [hear_count, Desk.send, hc], (out c hc).2⟩, fun c hc => ?_⟩
  · by_cases e : c ∈ R
    · obtain ⟨n, y, a, w, k, -⟩ := good c e; exact (hear_good w a k).2.1
    · rw [(quiet c e).2.1]; simp [Desk.send, e, owes]
  · have : c ∈ (d.send R x).bad := by
      by_cases e : c ∈ R
      · obtain ⟨n, y, a, w, k, -⟩ := good c e; exact (hear_good w a k).2.2.2.1 hc
      · exact (quiet c e).2.2.2.1 hc
    simp [Desk.send, bad] at this
  · rw [rs', List.flatten_cons] at hf
    exact (List.mem_append.1 hf).elim (fun hf => hr f hf (owing _ (own f hf))) (hd f)
  · obtain ⟨n, y, a, w, k, q, -⟩ := good c hc
    rw [(hear_good w a k).2.2.1, if_pos hr]; exact q r hr
  · rw [(quiet c hc).1]; simp [Desk.send, hc]
  · obtain ⟨n, y, a, w, k, -, q⟩ := good c hc
    exact ⟨n, (hear_good w a k).1, by simpa [hear_count, Desk.send, hc] using q⟩
variable (g K s l p C m) in
/-- How a session ends beside obedient cheaters. -/
structure Done (big : Prop) (x : Verdict (types F G N) × (Fin N → ℕ)) (b : (obedient (S := scheme Φ) s nx).σ) (z : Place (scheme Φ)) :
    Prop where
  rest : Resting g K s l p x.2 z.2.1 z.1 z.2.2
  pub : b.1 = pubOf Φ p
  calm : Calm p C b.2.1 (z.2.1.flatten ++ l.flatMap (·.frames)) z.2.2
  heard : ∀ f ∈ z.2.1.flatten, f.heard ≠ none
  found : x.1.found = [] ∧ x.1.key = none
  sig : big → ∃ v ∈ x.1.sig, v.2 • Φ.b = v.1 + g (.inr (v.1, (pubOf Φ p).1, m)) • (pubOf Φ p).1
theorem runs_loop (hK : ∀ run, K.link run = run.unpair.1) (free : ∀ w i run x, K.link run = s → M.allows w i run x)
    {z : Place (scheme Φ)} {held} (I : Smooth g K s l p P C m d (pubOf Φ p) held z) (pr : Primed s P d held z.2.2) (n : ℕ) :
    let t : Task (types F G N) := .sign (Φ.holding (pubOf Φ p).1) P m
    Runs (S := scheme Φ) g K M t l (obedient s nx) (loop Φ (pubOf Φ p) s (Φ.holding (pubOf Φ p).1) P m n d)
      (pubOf Φ p, held, t.parties.toList) z fun x b z' =>
        Done g K s l p C m (0 < n ∧ Φ.T ≤ #P) x b z' ∧ ∃ new, z'.2.1 = new ++ z.2.1 := by
  intro t
  have e : (d.attempts.find? fun r => decide (d.Full r)) = none := by rw [pr.1]; rfl
  have nil : guilty (F := F) (G := G) d.bad = [] := by simp [guilty, I.bad]
  have ready : d.ready P = P := filter_true_of_mem fun c hc => by obtain ⟨n, a, -⟩ := pr.2 c hc; simp [a]
  cases n with
  | zero => rw [loop_zero e]; exact ⟨⟨I.inv.toResting, rfl, I.calm, I.heard, ⟨nil, rfl⟩, fun q => absurd q.1 (lt_irrefl 0)⟩, [], rfl⟩
  | succ n =>
    rw [loop_succ e]
    split_ifs with a b
    · exact ⟨⟨I.inv.toResting, rfl, I.calm, I.heard, ⟨nil, rfl⟩, fun q => by rw [I.bad] at a; simp at a; omega⟩, [], rfl⟩
    · refine (runs_bind _ _ _ _ _).2 ?_
      have echo : ∀ c ∈ d.ready P, ∀ n, d.token c = some (Φ.token n) → (d.request (Φ.holding (pubOf Φ p).1) P m).aux c = Φ.token n :=
        fun c _ n q => by simp [Desk.request, q]
      refine (runs_smooth hK free I.inv (R := d.ready P) (filter_subset _ _) (I.tid.send (open_of_find e) b) ?_ I.calm I.owes I.bad
        I.heard ?_).mono ?_
      · rintro _ ⟨⟩ c hc
        obtain ⟨n, q, -⟩ := pr.2 c (ready ▸ hc)
        rw [echo c hc n q, q]
      · rintro _ ⟨⟩ c hc
        obtain ⟨n, q, q'⟩ := pr.2 c (ready ▸ hc)
        exact shareOf_some (place := id) q' (by rw [(I.calm.key c).1]; rfl) hc (echo c hc n q)
      · rintro d' ⟨b₁, held', b₃⟩ z' ⟨I', -, at', ⟨fs, rs', -⟩, full, -⟩
        have f : (d'.attempts.find? fun r => decide (d'.Full r)) = some (d.request (Φ.holding (pubOf Φ p).1) P m) := by
          rw [at', Option.toList_some, List.singleton_append, List.find?_cons_of_pos]
          exact decide_eq_true (full _ rfl)
        rw [loop_full f, Pg.map_eq]
        refine (runs_bind _ _ _ _ _).2 ((runs_via _ _ _ _).2 fun v hv => ?_)
        rw [fixed_challenge] at hv
        obtain rfl : v = chal g _ := by simpa using hv
        refine ⟨⟨I'.inv.toResting, I'.pub, I'.calm, I'.heard, ⟨by simp [guilty, I'.bad], rfl⟩, fun _ => ⟨_, rfl, ?_⟩⟩, [fs], rs'⟩
        exact shares_add (g := g) (r := d.request (Φ.holding (pubOf Φ p).1) P m) I.inv.reg.low b
          (fun c => (d'.share _ c).getD 0) fun c hc => by
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (full _ rfl c hc)
            rw [hv]; exact I'.inv.share _ c v hv
    · rw [ready] at b; rw [I.bad] at a; simp at a; omega
/-- **A session beside obedient cheaters.** It names nobody, signs if the pool is large enough, and has a round with no
request if the coordinator is patient. -/
theorem runs_session (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {patient k u c held}
    (I : Resting g (coordinator Φ patient) s l p k [] u c) (calm : Calm p C held (l.flatMap (·.frames)) c) :
    let t : Task (types F G N) := .sign (Φ.holding (pubOf Φ p).1) P m
    Runs (S := scheme Φ) g (coordinator Φ patient) M t l (obedient s nx) ((coordinator Φ patient).lead (pubOf Φ p) s t k)
      (pubOf Φ p, held, t.parties.toList) (u, [], c) fun x b z =>
        Done g (coordinator Φ patient) s l p C m (0 < Φ.T ∧ Φ.T ≤ #P) x b z ∧ (patient = true → [] ∈ z.2.1) := by
  have hK : ∀ run, (coordinator Φ patient).link run = run.unpair.1 := fun _ => rfl
  have fu : 0 < Φ.T ∧ Φ.T ≤ #P → 0 < fuel Φ.T P ∧ Φ.T ≤ #P := fun q => ⟨Nat.mul_pos (q.1.trans_le q.2) (Nat.succ_pos _), q.2⟩
  intro t
  dsimp only [coordinator, t]
  rw [if_pos rfl]
  refine (runs_bind _ _ _ _ _).2 ?_
  refine (runs_smooth hK free I.inv subset_rfl (Tidied.first k) nofun calm (fun _ => rfl) rfl nofun nofun).mono ?_
  rintro d ⟨b₁, held₁, b₃⟩ z ⟨I₁, rfl, at₁, -, -, -, tok⟩
  obtain rfl : b₁ = _ := I₁.pub
  cases patient with
  | false =>
    simp only [Bool.false_eq_true, if_false, Pg.pure_eq, Pg.ret_bind]
    exact (runs_loop hK free I₁ ⟨at₁, tok⟩ _).mono fun x b z' h => ⟨{ h.1 with sig := fun q => h.1.sig (fu q) }, nofun⟩
  | true =>
    simp only [if_true]
    refine (runs_bind _ _ _ _ _).2 ?_
    refine (runs_smooth hK free I₁.inv (empty_subset _) (send_empty ▸ I₁.tid) nofun I₁.calm I₁.owes I₁.bad I₁.heard nofun).mono ?_
    rintro d' ⟨b₁, held₂, b₃⟩ z' ⟨I₂, rfl, at₂, ⟨fs, rs', nil⟩, -, same, -⟩
    obtain rfl : b₁ = _ := I₂.pub
    refine (runs_loop hK free I₂ ⟨at₂.trans at₁, fun i hi => ?_⟩ _).mono fun x b z'' h =>
      ⟨{ h.1 with sig := fun q => h.1.sig (fu q) }, fun _ => ?_⟩
    · obtain ⟨a₁, a₂, a₃⟩ := same i (notMem_empty i)
      rw [a₁, a₂, a₃]; exact tok i hi
    · obtain ⟨new, e⟩ := h.2
      rw [e, rs', nil rfl]; simp
end Common.Threshold.Rounds.Roast
