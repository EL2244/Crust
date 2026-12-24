import Block.Controls.Proof.WireRounds
/-! # Key generation, resharing and signing through the relay on real messages -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {f : Functions} {g : Table} {c : Cfg f} {cmds notes} {l : (suite f).Local} {w w' : Machine × (suite f).Local} {z z' : Prep × Pair}
  {T : Tabs f} {sid : ℕ} {t : Task} {s : Pair} {x : Keying} {D : Auth} {m₀ m m' : Machine}
variable (sid t) in
/-- The session after its first round. -/
def rest (list : List In → (suite f).Proof → Net f (Fin 21 → Fq)) (v : Val) : Net f ((List In × (suite f).Proof) × Auth × Vec 5 ℤ × Key) := do
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, u) ← round 0 sid (.inr x₁) .none (place sid t [x₁]) []; let sd : LateSeed := ungroup (u .seed)
  let (e, h) ← vow 0 sid (.seed sd) (place sid t [.seed sd, x₁]) []
  let ((l', ms), o) ← round 0 sid (.inr .go) e (place sid t [.go, .committed, .seed sd, x₁]) h
  let l ← list [.seed sd, x₁] (passed (place sid t [.seed sd, x₁]) h ms)
  let t' := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t'
  let L := [x₃, .go, .committed, .seed sd, x₁]; let y := In.listed fun j => if j = 0 then l + l' else 0
  let (e, h) ← vow 0 sid x₃ (place sid t L) h; let (_, ms) ← go 0 sid (.inr y) e
  pure ((y :: L, passed (place sid t L) h ms), v .load, dqOf (v .load) (v .conv).1, keyOf sd t')
theorem keying_eq (start list) : keying (f := f) sid t start list =
    round 0 sid (.inl start) .none (place sid t []) [] >>= fun r => rest sid t list r.2 := rfl
theorem passes_true {e : (suite f).Proof} {a} (h : e.passes = some a) : (answer True e (.passes a) []).1 ∧ (answer True e (.passes a) []).2 = [.passes a] := by
  simp [answer, h]
theorem must_keying (H : Holds sid t s x D m₀) (W : ∀ L, Watched 0 (place sid t L)) {list : List In → (suite f).Proof → Net f (Fin 21 → Fq)} {v nt P}
    (A : At c cmds notes 0 (km sid t m₀ [], l) w (z, T)) (N : Plain T) (U : Unused l (16 * sid + 1) sid) (hh : l.hist sid = [])
    {Q : Machine × (suite f).Local → Prop}
    (hl : ∀ c m T h ms {β} (k : _ → Net f β) P, At c cmds notes 0 m w (z, T) → Plain T → Echoed (place sid t (view₂ x D)) h ms T →
      (∀ c' w', Q w' → At c' cmds notes 0 m w' (z', T) → Must g (k v) c' P) →
      Must g (list (view₂ x D) (passed (place sid t (view₂ x D)) h ms) >>= k) c P)
    (last : ∀ {e : (suite f).Proof}, (answer True e (.passes (place sid t (view₅ g sid t s x D)).at) []).1 →
      RunW g 0 True e ((km sid t m₀ (.committed :: view₅ g sid t s x D)).keying 0 sid sid t
        (.listed (fun j => if j = 0 then v + own g sid t x m₀ else 0) :: .committed :: view₅ g sid t s x D)) z' [] =
      .pure (((none, nt), m'), z', (answer True e (.passes (place sid t (view₅ g sid t s x D)).at) []).2))
    (fin : ∀ c' l' w' T' h ms, Plain T' → Q w' → Unused l' (16 * sid + 16) sid → Echoed (place sid t (view₅ g sid t s x D)) h ms T' →
      At c' cmds (nt.map (0, sid, ·) ++ notes) 0 (m', l') w' (z', T') →
      P (some ((.listed (fun j => if j = 0 then v + own g sid t x m₀ else 0) :: view₅ g sid t s x D, passed (place sid t (view₅ g sid t s x D)) h ms),
        D, dqOf D (conv x).1, keyOf x.sd (tt g t s x))) c') :
    Must g (rest sid t list (Field.load.of D + Field.conv.of (conv x))) c P := by
  have e₁ : (Field.load.of D + Field.conv.of (conv x)) .load = D := by
    rw [Pi.add_apply, Field.of_self, show Field.conv.of (conv x) .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
  have e₂ : (Field.load.of D + Field.conv.of (conv x)) .conv = conv x := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of D .conv = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [rest, e₁, e₂]
  refine must_round A .inr (H.owns _) N U rfl hh (k₁ H ..) fun _ l _ U hh A => ?_
  simp only [Field.of_self, ungroup_group (n := 4) (m := 12) le_rfl]
  refine must_vow A (H.owns _) N U rfl rfl hh (k₂ H ..) (k₃ _) fun _ l T e h N ⟨ps, l₁, hr, hh, U⟩ A => ?_
  refine must_round₂ (Q := Echoed (place sid t (view₂ x D)) h) (j := 16 * sid + 4) A .inr nofun (H.owns _) N rfl hr
    ((k₄ H z [] (passes_true ps).1).trans (by rw [(passes_true ps).2]; rfl)) (fun a ha => ?_) fun _ l ms T N U hh E A => ?_
  · obtain ⟨gr, e, E⟩ := mem_passes (H.owns _) (W _) N ha
    exact ⟨gr, e ▸ U.mono (by omega) le_rfl, e ▸ hh, by rw [e, hh] at E; exact E⟩
  have o : ((if t.gen then some (sid, x.sd, own g sid t x m₀) else none).map (·.2.2)).getD 0 = own g sid t x m₀ := by
    unfold own; split_ifs <;> rfl
  simp only [Field.of_self, ungroup_group (n := 7) (m := 21) le_rfl, leftInverse_invFun slotsAt_injective _, o]
  refine hl _ _ _ _ _ _ _ A N E fun _ w' q A => must_vow A (H.owns _) N U rfl rfl hh (k₅ H ..) (k₃ _) fun _ l T e h N R A => ?_
  refine must_pass (Q := fun ms l' T' => Plain T' ∧ Echoed (place sid t (view₅ g sid t s x D)) (l'.hist sid) ms T') A R
    (fun _ p e => e ▸ (congrArg (RunW g 0 True _ · _ _) (km_step ..)).trans (last p)) (fun _ b hb => ?_) fun _ l ms T U hh q' A => ?_
  · obtain ⟨gr, e, E⟩ := mem_passes (H.owns _) (W _) N hb
    exact ⟨e, N.grow gr, E _⟩
  exact Must.pure (fin _ _ _ _ _ _ q'.1 q (U.mono (by omega) le_rfl) (hh ▸ q'.2) A)
theorem unused_init {k n} : Unused (.init (suite f)) k n := ⟨fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩, fun _ _ => rfl⟩
abbrev blank (f : Functions) : Machine × (suite f).Local := (.init, .init _)
theorem mix_keygen (A : At c [] [] 0 (blank f) (blank f) ((.empty, s), T)) (N : Plain T) :
    Mix g (law₀ s) keygen c fun x o c' => o = some (key g s x, dqOf 0 (conv x).1) ∧ ∃ l T z, Plain T ∧ Unused l 16 0 ∧ Before s 0 z ∧
      At c' [cmd₀] (if Stores true true g s x then [(0, 0, .key (key g s x))] else []) 0 (keyed true true g s x, l) (blank f) (z, T) := by
  refine (yields_name A 0 gen).mix fun _ A => Mix.must ?_
  rw [keying_eq]
  refine Mix.must ((mix_round (n := 0) (j := 0) (x := .inl cmd₀.2.2) (p := place 0 gen []) A (.inl nofun nofun) (owns₀ _) N unused_init rfl rfl
    (start₀ _)).mono ?_)
  rintro x - _ _ ⟨_, l, z, rfl, U, hh, K, A⟩
  simp only [Option.elim_some]
  refine must_keying holds₀ (fun _ => .inr ⟨rfl, .inl rfl⟩) (z' := z) (v := 0) A N U hh (Q := (· = blank f))
    (fun _ _ _ _ _ _ _ _ A _ _ h => h _ _ rfl A) (fun p => k₆ _ z p) fun c' l w T _ _ N e U _ A => ?_
  simp only [Option.elim_some]
  subst e
  exact Must.pure ⟨rfl, l, T, z, N, U, K, by split_ifs at A ⊢ <;> exact A⟩
theorem mix_reshare {k χ} (A : At c [cmd₀] notes 0 (m, l) (blank f) (z, T)) (N : Plain T) (U : Unused l 16 0) (K : Before s 0 z)
    (H : Holder m 0 0 k x 0) (hM : x.M = authOf s χ) (hs : size s.1 ≤ 4) :
    Mix g law₁ (reshare k) c fun y o c' => Short y → o = some (authOf s χ - y.M, dqOf (authOf s χ - y.M) (conv y).1) ∧
      ∃ m l w T z, Plain T ∧ Unused l 32 1 ∧ Before s 1 z ∧ Idle m 1 ∧ Holder m 2 1 k y (authOf s χ - y.M) ∧
        At c' (moves k) ((2, 1, .key k) :: notes) 2 (m, l) w (z, T) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := K.key
  refine (yields_name A 1 _).mix fun _ A => Yields.mix (a := (0, [])) (Q := fun c' => At c' [(2, 1, cmd₁ k true), cmd₀] notes 0 (m, l)
    (new₀ k, .init _) ((b.name caps bad 1 (move₁ k) named0, s'), T)) ?_ fun _ A => Mix.must ?_
  · rw [← bind_pure (go ..)]
    refine must_go (m' := new₀ k) (o := none) (nt := []) (acts := []) (x := .inl (cmd₁ k true)) A.up (.inl (by simp) nofun) (fun _ => rfl)
      hear_none rfl fun b hb _ A => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
    exact Must.pure ⟨rfl, A.down⟩
  rw [keying_eq]
  refine Mix.must ((mix_round (n := 1) (j := 16) (x := .inl (cmd₁ k false)) (p := place 1 (move₁ k) []) A (.inl (by simp) nofun) (owns₁ _ _) N
    (U.mono le_rfl zero_le_one) rfl (U.2 1 one_pos) (start₁ _ K H hM)).mono ?_)
  rintro y - _ _ ⟨_, l, ⟨b, s''⟩, rfl, U, hh, ⟨K, may, φ, hf, hd⟩, A⟩
  obtain rfl : s'' = s' := K.key
  simp only [Option.elim_some]
  refine must_keying (holds₁ H hM y) (fun _ => .inr ⟨rfl, .inr rfl⟩) (z' := (b.give 2 1 true φ, s'')) (v := listing (W0 g 1 y) (dealt y).2) A N U hh
    (Q := fun w => w.1 = new₁ true true k (φ 2) ∧ Unused w.2 18 1) (fun _ _ T h ms _ _ _ A N E fin => ?_) (fun p => r₆ _ _ p)
    fun c' l ⟨_, l₂⟩ T h ms N ⟨e, U₂⟩ U E A => ?_
  · obtain ⟨R, em⟩ := ready_watch (g := g) (n := 1) (owns₁ k _) rfl N E (unused_init (k := 18)) le_rfl
    rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
    refine must_pass (Q := fun _ _ T' => T' = T) A.up R (fun _ p e => e ▸ join₁ _ may hf hd p) (fun _ b hb => ?_) fun _ l _ _ U _ e A => ?_
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 (em _ ▸ hb); exact ⟨rfl, rfl⟩
    · rw [e] at A; rw [pure_bind]; exact fin _ _ ⟨rfl, U⟩ A.down
  simp only [Option.elim_some]
  by_cases short : Short y
  swap; · exact fun _ _ h => absurd h short
  obtain rfl : _ = new₁ true true k (φ 2) := e
  obtain ⟨R, em⟩ := ready_watch (g := g) (n := 1) (owns₁ k _) rfl N E (U₂.mono (k' := 21) (by decide) le_rfl) le_rfl
  rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
  refine must_pass (Q := fun _ _ T' => T' = T) A.up R (fun _ p e => e ▸ join₂ _ _ hs short p) (fun _ b hb => ?_) fun _ l _ _ U _ e A => ?_
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 (em _ ▸ hb); exact ⟨rfl, rfl⟩
  · rw [e] at A; rw [pure_bind]
    exact Must.pure fun _ => ⟨rfl, _, l, _, _, _, N, U.mono (by decide) le_rfl, K.give, (new₂_facts hd).1, (new₂_facts hd).2, A⟩
attribute [local irreducible] pick in
theorem yields_pick {k b msg} : Yields g (OptionT.mk ((Core.pickOn call k msg (unpack (wOf g k b 0))).via fun z =>
    call (Move.oracle (S := Real (protocol caps) (suite f)) z)) : Net f _) c (pickOf g k b msg) (· = c) := by
  rw [unpack_w]
  exact yields_plain fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
theorem mix_signOn [Drew] {k χ msg} (A : At c cmds notes 2 (m, l) w (z, T)) (N : Plain T) (U : Unused l 32 1) (R : Controls.Ready s 1 z) (I : Idle m 1)
    (H : Holder m 2 1 k x D) (hK : x.M + D = authOf s χ) (new : ∀ n t, 1 < n → n < 5 → (2, n, t) ∉ cmds) :
    Mix g (Batch.law Drew.κ) (signOn Drew.κ k D (dqOf D (conv x).1) msg) c fun b o c' => ∀ p, pickOf g k b msg = some p →
      o = some (wOf g k b 0, sumOf true (authOf s χ) 0 b x D p.c) ∧ ∃ m z, After 2 1 k b s z.1 ∧
        At c' ((2, 3, .sign (request 2 k msg)) :: (2, 2, cmd₂ 2 1) :: cmds) ((2, 3, .release []) :: notes) 2 m w z := by
  obtain ⟨r, s'⟩ := z
  obtain rfl : s' = s := R.key
  refine (yields_name A 2 _).mix fun _ A => Mix.must ((mix_round (n := 2) (j := 32) (x := .inl (cmd₂ 2 1)) (p := ⟨2, bat 2 1 k, none, []⟩) A
    (.inl (fun t => new 2 t one_lt_two (by decide)) nofun) (owns₂ good2 _ _) N (U.mono le_rfl one_le_two) rfl (U.2 2 one_lt_two) (start₂ _ good2 one_lt_two R H)).mono ?_)
  rintro b - _ _ ⟨_, l, z, rfl, U, hh, aft, A⟩
  have e₁ : (Field.load.of (x.M + D + D - b.M) + Field.dw.of (dwOf g k b)) .load - D = loadOf (authOf s' χ) 0 b := by
    rw [Pi.add_apply, Field.of_self, show Field.dw.of (dwOf g k b) .load = 0 from Pi.single_eq_of_ne (by decide) _, loadOf, ← hK, lie_zero]; abel
  have e₂ : (Field.load.of (x.M + D + D - b.M) + Field.dw.of (dwOf g k b)) .dw = dwOf g k b := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of _ .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [Option.elim_some, e₁, e₂]
  refine must_vow A (owns₂ good2 _ _) N U rfl rfl hh ((b₁ ..).trans (by rw [loadCheck_true]; rfl)) (b₂ _) fun _ l T e h N R A => ?_
  refine must_pass (Q := fun _ _ T' => Plain T') A R (fun _ p e => e ▸ b₃ z [] p) (fun _ a ha => ?_) fun _ l _ T U hh N A => ?_
  · obtain ⟨gr, e, -⟩ := mem_passes (owns₂ good2 _ _) (.inl rfl) N ha
    exact ⟨e, N.grow gr⟩
  cases hp : pickOf g k b msg with
  | none => exact fun _ _ => nofun
  | some p =>
    refine must_round₂ (Q := fun _ _ => True) (j := 41) A (.inl (fun t => by simpa [begun] using new 3 t (by decide) (by decide)) fun _ _ _ _ _ e => by cases e; rfl)
      (fun _ => rfl) (owns₂ good2 _ _) N rfl hear_none (o₀ z [] I) (fun a ha => ?_) fun _ l _ T N U hh _ A => ?_
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      exact ⟨.refl _, ⟨fun a ha => U.1 a (by omega), fun n hn => (update_of_ne hn.ne' ..).trans (U.2 n (by omega))⟩, by simpa [Local.after] using hh, fun _ => trivial⟩
    simp only [Field.of_self]
    refine must_round A .inr (owns₂ good2 _ _) N U rfl hh ((o₁ z []).trans (by rw [hp]; rfl)) fun _ l _ U hh A => ?_
    simp only [Field.of_self]
    refine must_round A .inr (owns₂ good2 _ _) N U rfl hh (o₂ z [] p) fun _ l _ U hh A => ?_
    simp only [Field.of_self]
    refine must_round A .inr (owns₂ good2 _ _) N U rfl hh (o₃ z [] H one_lt_two ..) fun _ l _ U hh A => ?_
    simp only [Field.of_self]
    refine Yields.bind (a := p) (hp ▸ yields_pick) ?_
    rintro _ rfl
    exact Must.pure fun p' e => by cases e; exact ⟨rfl, _, _, aft, A⟩
theorem mix_toss {k} (A : At c cmds notes 2 (m, l) w (z, T)) (R : Before s 1 z) (H : Holder m 2 1 k x D) (new : ∀ t, (2, 5, t) ∉ cmds) :
    Mix g (unif kit.Pub) toss c fun κ o c' => o = some κ ∧
      ∃ z', @Controls.Ready _ ⟨κ⟩ s 1 z' ∧ At c' ((2, 5, cmd₅ 1) :: cmds) ((2, 5, .token ()) :: notes) 2 (m, l) w (z', T) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  obtain ⟨n, e, -⟩ := H.stored
  refine Yields.mix (a := (0, [])) (Q := fun c' => At c' ((2, 5, cmd₅ 1) :: cmds) ((2, 5, .token ()) :: notes) 2 (m, l) w ((b.join 2, s'), T)) ?_ fun c A => ?_
  · rw [← bind_pure (go ..)]
    refine must_go (m' := m) (o := none) (nt := [.token ()]) (acts := []) (z' := (b.join 2, s')) (x := .inl (cmd₅ 1)) A (.inl new nofun) (fun _ => rfl)
      hear_none (by simp only [Machine.step, Machine.start, e, Option.isSome_some, if_true]; exact run_enter good2.hon _) fun b hb _ A => ?_
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
    exact Must.pure ⟨rfl, A⟩
  have t : (b.join 2).Tosses caps 2 := ⟨Set.mem_insert .., by rw [show (b.join 2).coins = [] from R.coins]; rfl,
    by rw [show (b.join 2).coins = [] from R.coins]; exact one_pos⟩
  have : fixed g ((Real (protocol caps) (suite f)).ideal c.log.Corrupt none (.inl (.coin 2)) ((b.join 2, s'), T)) =
      (unif kit.Pub).map fun κ => (some κ, ((b.join 2).toss 2 κ, s'), T) := by
    refine (fixed_map ..).trans ?_
    simp only [via_self, Prep.answer, if_pos t, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
  refine Mix.must ?_
  rw [Mix, law_ideal, A.shared, this]
  erw [PMF.map_comp]
  refine (Mixes.map _).mono ?_
  rintro κ - _ rfl _ j
  obtain rfl := (PMF.mem_support_pure_iff ..).1 j
  exact ⟨rfl, ((b.join 2).toss 2 κ, s'), @Controls.Ready.mk _ ⟨κ⟩ _ _ _ rfl R.count (R.named 2 one_lt_two) (R.drawn 2 one_lt_two)
    (fun i n => R.fetched i 2 n one_lt_two) (by simp only [Prep.toss, show (b.join 2).coins = [] from R.coins]; rfl), A.shared' _⟩
theorem mix_sign {k χ msg} (A : At c cmds notes 2 (m, l) w (z, T)) (N : Plain T) (U : Unused l 32 1) (R : Before s 1 z) (I : Idle m 1)
    (H : Holder m 2 1 k x D) (hK : x.M + D = authOf s χ) (new : ∀ n t, 1 < n → (2, n, t) ∉ cmds) :
    Mix g blocks (sign k D (dqOf D (conv x).1) msg) c fun ω o c' => let b := ω.2; letI : Drew := ⟨ω.1⟩; ∀ p, pickOf g k b msg = some p →
      o = some (wOf g k b 0, sumOf true (authOf s χ) 0 b x D p.c) ∧ ∃ m z, After 2 1 k b s z.1 ∧
        At c' ((2, 3, .sign (request 2 k msg)) :: (2, 2, cmd₂ 2 1) :: (2, 5, cmd₅ 1) :: cmds)
          ((2, 3, .release []) :: (2, 5, .token ()) :: notes) 2 m w z :=
  Mix.bind ((mix_toss A R H fun t => new 5 t (by omega)).mono fun κ _ _ _ ⟨e, _, R, A⟩ => ⟨κ, e, by
    letI : Drew := ⟨κ⟩
    exact mix_signOn A N U R I H hK fun n t a b => by simpa [b.ne] using new n t a⟩)
end Block.Controls.Wire
