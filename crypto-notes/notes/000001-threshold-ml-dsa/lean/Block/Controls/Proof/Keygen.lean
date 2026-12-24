import Block.Controls.Proof.Pair
/-! # The relay's key generation and resharing, for all draws -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

/-- The parts with or without the cover rows and the key rows of a batch. -/
def edit (cov chk : Bool) (f : Fetched) : Fetched :=
  { f with batch := (f.batch.1, if chk then f.batch.2.1 else 0,
      fun a => let y := f.batch.2.2 a; ((y.1.1, y.1.2.1, if cov then y.1.2.2 else 0), y.2)) }
abbrev gen : Task := .keygen (com 0)
/-- The resource after `r` resharings, before the batch. -/
structure Before (s : Pair) (r : ℕ) (z : Prep × Pair) : Prop where
  (key : z.2 = s) (count : z.1.count = (1, r, 0)) (named : ∀ j, r < j → z.1.named j = none) (drawn : ∀ j, r < j → z.1.drawn j = none)
  (fetched : ∀ i j n, r < j → (i, j, n) ∉ z.1.fetched) (joined : z.1.joined = ∅) (coins : z.1.coins = [])
/-- Party `i` has no batch and no run after the session `old`. -/
structure Idle (m : Machine) (old : ℕ) : Prop where
  (runs : ∀ n, old < n → m.runs n = none) (loaded : m.loaded = fun _ => none) (spent : m.spent = ∅)
/-- Party `i` stores its points of the session `old`. -/
structure Holder (m : Machine) (i old : ℕ) (key : Key) (x : Keying) (D : Auth) : Prop where
  stored : ∃ new, m.stored old = some ⟨⟨key, com i⟩, new, D, dqOf D (conv x).1⟩ ∧ (m.got old new).dealt = dealt x
variable (cov chk : Bool) (g : Table) (s : Pair) (x : Keying)
def key : Key := keyOf x.sd (tt g gen s x)
def got0 : Machine := fetched .init 0 false (edit cov chk ⟨x.total s, 0, x.wide, 0, 0, dealt x, 0⟩)
/-- Party 0 keeps the key. -/
def Stores : Prop := Accepted (bb gen s) (tt g gen s x) ∧
  Conforms (com 0) (W0 g 0 x) (Xi g 0 x 0) (dqOf 0 (conv x).1) fun j => if j = 0 then 0 + own g 0 gen x (got0 cov chk s x) else 0
abbrev cmd₀ : ℕ × ℕ × Command τ := (0, 0, .keygen (com 0) (.keygen 0))
variable {cov chk g s x}
theorem store_stored (m : Machine) (n sid y) : (m.store n sid y).stored sid = some y := by simp [Machine.store]
theorem give_drawn (b : Prep) (i sid n f) : (b.give i sid n f).drawn sid = some f := by simp [Prep.give]
theorem good0 : Good 0 := .inl rfl
theorem good2 : Good 2 := .inr rfl
theorem Holder.sh {m i old k D} (h : Holder m i old k x D) : (2 : Fp) • m.sh old = x.M + D + D := by
  obtain ⟨new, e, e'⟩ := h.stored
  simp only [Machine.sh, e, Option.elim, e', dealt]; exact two_half two_p ..
theorem Holder.sq {m i old k D} (h : Holder m i old k x D) :
    (2 : Fq) • m.sq old = modq x.wide.1 + modq (dqOf D (conv x).1) + modq (dqOf D (conv x).1) := by
  obtain ⟨new, e, e'⟩ := h.stored
  simp only [Machine.sq, e, Option.elim, e', dealt, Prod.smul_fst]; exact two_half two_q ..
theorem keyError_load (s χ) (M : Auth) (j) : keyError M (authOf s χ - M) j = 0 := by
  have := keyError_true s χ (authOf s χ - M) j; rwa [sub_sub_cancel] at this
abbrev move₁ (k : Key) : Task := .reshare 0 ⟨k, com 0⟩ {0, 1} (com 2)
abbrev cmd₁ (k : Key) (new : Bool) : Command τ := .reshare ⟨k, com 0⟩ (com 2) (.reshare 1 0 {0, 1} new)
theorem owns₀ (L) : Owns 0 (place 0 gen L) := ⟨good0, rfl, show ({0, 1} : Finset ℕ) ⊆ _ by decide⟩
theorem owns₁ (k L) : Owns 0 (place 1 (move₁ k) L) := ⟨good0, rfl, show ({2, 3} : Finset ℕ) ⊆ _ by decide⟩
theorem got_0 : (got0 cov chk s x).got 0 false = edit cov chk ⟨x.total s, 0, x.wide, 0, 0, dealt x, 0⟩ := by simp [got0, fetched_got]
theorem holds₀ : Holds 0 gen s x 0 (got0 cov chk s x) := ⟨by rw [got_0]; rfl, by rw [got_0]; rfl, fun _ => rfl, fun h => absurd rfl h, owns₀⟩
variable (cov chk g s x) in
/-- Party 0 after key generation. -/
def keyed : Machine := if Stores cov chk g s x then (got0 cov chk s x).store 0 0 ⟨⟨key g s x, com 0⟩, false, 0, dqOf 0 (conv x).1⟩
  else km 0 gen (got0 cov chk s x) (.committed :: view₅ g 0 gen s x 0)
theorem keyed_idle : Idle (keyed cov chk g s x) 0 := by unfold keyed; split_ifs <;> exact ⟨fun n h => update_of_ne h.ne' .., rfl, rfl⟩
theorem keyed_holder (h : Stores cov chk g s x) : Holder (keyed cov chk g s x) 0 0 (key g s x) x 0 := by
  rw [keyed, if_pos h]; exact ⟨false, store_stored .., (congrArg Fetched.dealt got_0 :)⟩
variable (cov chk s) in
/-- Party 0 at the start of the resharing. -/
def old₁ (m : Machine) (y : Keying) : Machine := fetched m 1 false (edit cov chk ⟨y.total s, 0, y.wide, 0, 0, (vanish Fp (com 2) bad 0 • y.M,
  vanish Fq (com 2) bad 0 • (modq y.wide.1, fun l => (y.wide.2 l : Fq))), 0⟩)
theorem holds₁ {k m χ} (H : Holder m 0 0 k x 0) (hM : x.M = authOf s χ) (y : Keying) :
    Holds 1 (move₁ k) s y (authOf s χ - y.M) (old₁ cov chk s m y) := by
  refine ⟨by simp only [old₁, fetched_got, and_self, if_true]; rfl, by simp only [old₁, fetched_got, and_self, if_true]; rfl, nofun,
    fun _ => ⟨?_, keyError_load _ _ _⟩, owns₁ k⟩
  have : Holder (old₁ cov chk s m y) 0 0 k x 0 := let ⟨n, e, e'⟩ := H.stored; ⟨n, e, by simpa [old₁, fetched_got] using e'⟩
  rw [show (move₁ k).weight Fp 0 = 2 from lagrange_two Fp, show (move₁ k).old.getD 0 = 0 from rfl, this.sh, add_zero, add_zero, hM]
def new₀ (k : Key) : Machine := Machine.init.set 1 (Run.joining 1 (move₁ k) ⟨k, com 2⟩ false)
variable (cov chk) in
def new₁ (k : Key) (f : Fetched) : Machine := (fetched (new₀ k) 1 true (edit cov chk f)).set 1 (Run.joining 1 (move₁ k) ⟨k, com 2⟩ true)
variable (cov chk s) in
def new₂ (k : Key) (f : Fetched) (χ : F) (y : Keying) : Machine :=
  (new₁ cov chk k f).store 1 1 ⟨⟨k, com 2⟩, true, authOf s χ - y.M, dqOf (authOf s χ - y.M) (conv y).1⟩
theorem new₁_got {k f} : ((new₁ cov chk k f).got 1 true).dealt = f.dealt := by
  simp only [new₁, Machine.set, fetched_got, and_self, if_true]; rfl
theorem new₂_facts {k f χ y} (h : f.dealt = dealt y) : Idle (new₂ cov chk s k f χ y) 1 ∧ Holder (new₂ cov chk s k f χ y) 2 1 k y (authOf s χ - y.M) :=
  ⟨⟨fun n h => by simp [new₂, new₁, new₀, Machine.store, Machine.set, fetched, Machine.init], rfl, rfl⟩, true, store_stored .., (new₁_got (k := k)).trans h⟩
/-- What the resource holds once the resharing is drawn. -/
def Drawn (s : Pair) (k : Key) (y : Keying) (z : Prep × Pair) : Prop :=
  Before s 1 z ∧ z.1.may bad 2 1 (move₁ k) true = some named0 ∧ ∃ f, z.1.drawn 1 = some f ∧ (f 2).dealt = dealt y
theorem Before.give {b f} (K : Before s 1 (b, s)) : Before s 1 (b.give 2 1 true f, s) :=
  ⟨rfl, K.count, K.named, fun j h => (update_of_ne h.ne' ..).trans (K.drawn j h), fun i j n h => by simpa [Prep.give, h.ne'] using K.fetched i j n h, K.joined, K.coins⟩
section
variable {σ : Type} {A : Acts σ} (B : σ)
theorem start₀ : Mixes (RunOn (edit cov chk) g 0 A (Machine.init.step 0 0 (.inl cmd₀.2.2)) (Prep.empty.name caps bad 0 gen named0, s) B)
    (Keying.law (authOf s <$> unif F)) fun x r => ∃ z', Before s 0 z' ∧ r = (((none, []), km 0 gen (got0 cov chk s x) []), z',
      (A (.send (place 0 gen []).at (Field.load.of 0 + Field.conv.of (conv x))) B).2) := by
  have name0 : Prep.empty.name caps bad 0 gen named0 = { Prep.empty with named := update Prep.empty.named 0 (gen, named0), count := (1, 0, 0) } :=
    if_pos ⟨rfl, good0.fit, show (0 : ℕ × ℕ × ℕ) + (1, 0, 0) ≤ (1, 1, 1) by decide, trivial⟩
  refine mixes_fetch ?_ (name0 ▸ rfl) rfl (fun x _ u => ?_) fun x _ u z => ?_
  · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
  · rw [name0]; refine ⟨rfl, rfl, fun j h => ?_, fun j h => ?_, fun i j n h => ?_, rfl, rfl⟩ <;> simp [Prep.give, Prep.empty, h.ne']
  · rw [deliver_lead good0 rfl, deliver_dealt good0 rfl, good0.vanish Fp, good0.vanish Fq]; exact k₀ holds₀ ..
theorem k₆ (z) (p : (A (.passes (place 0 gen (view₅ g 0 gen s x 0)).at) B).1) :
    RunOn (edit cov chk) g 0 A ((km 0 gen (got0 cov chk s x) (.committed :: view₅ g 0 gen s x 0)).keying 0 0 0 gen
      (.listed (fun j => if j = 0 then 0 + own g 0 gen x (got0 cov chk s x) else 0) :: .committed :: view₅ g 0 gen s x 0)) z B =
    .pure (((none, if Stores cov chk g s x then [.key (key g s x)] else []), keyed cov chk g s x), z,
      (A (.passes (place 0 gen (view₅ g 0 gen s x 0)).at) B).2) := by
  refine (run_passes p).trans ((run_ora ..).trans ?_)
  unfold keyed
  by_cases ok : Stores cov chk g s x
  · refine (congrArg (RunOn _ g 0 A · z _) (if_pos ok)).trans ?_
    rw [if_pos ok, if_pos ok, show (km ..).store 0 0 _ = (got0 cov chk s x).store 0 0 _ by simp only [km, Machine.store, set_set]; rfl]; rfl
  · refine (congrArg (RunOn _ g 0 A · z _) (if_neg ok)).trans ?_
    rw [if_neg ok, if_neg ok]; rfl
theorem start₁ {k m b χ} (K : Before s 0 (b, s)) (H : Holder m 0 0 k x 0) (hM : x.M = authOf s χ) :
    Mixes (RunOn (edit cov chk) g 0 A (m.step 0 1 (.inl (cmd₁ k false))) (b.name caps bad 1 (move₁ k) named0, s) B) (Keying.law (unif Auth))
      fun y r => ∃ z', Drawn s k y z' ∧ r = (((none, []), km 1 (move₁ k) (old₁ cov chk s m y) []), z',
        (A (.send (place 1 (move₁ k) []).at (Field.load.of (authOf s χ - y.M) + Field.conv.of (conv y))) B).2) := by
  have name1 : b.name caps bad 1 (move₁ k) named0 = { b with named := update b.named 1 (move₁ k, named0), count := (1, 1, 0) } := by
    have c : b.count = (1, 0, 0) := K.count
    rw [Prep.name]; simp only [c]
    exact if_pos ⟨K.named 1 one_pos, ⟨good0.fit, Subset.rfl, le_rfl, good2.fit⟩, show ((1, 0, 0) : ℕ × ℕ × ℕ) + (0, 1, 0) ≤ (1, 1, 1) by decide, trivial⟩
  obtain ⟨n, e, -⟩ := H.stored
  have nf (i n) : (i, 1, n) ∉ b.fetched := K.fetched i 1 n one_pos
  simp only [Machine.step, Machine.start, e, Option.mem_def, Option.some.injEq, exists_eq_left', if_true]
  refine mixes_fetch ?_ (name1 ▸ K.drawn 1 one_pos) rfl (fun y _ u => ?_) fun y _ u z => ?_
  · rw [name1]; simp [Prep.may, bad, Task.S, nf]
  · rw [name1]
    refine ⟨⟨rfl, rfl, fun j h => ?_, fun j h => ?_, fun i j n h => ?_, K.joined, K.coins⟩, ?_, _, give_drawn .., ?_⟩
    · exact (update_of_ne h.ne' ..).trans (K.named j (by omega))
    · exact (update_of_ne h.ne' ..).trans (K.drawn j (by omega))
    · simpa [Prep.give, h.ne'] using K.fetched i j n (by omega)
    · simp [Prep.may, Prep.give, bad, Task.receivers, com, nf]
    · rw [deliver_dealt good2 rfl, good2.vanish Fp, good2.vanish Fq]; rfl
  · rw [deliver_lead good0 rfl, deliver_dealt good2 rfl]; exact k₀ (holds₁ H hM y) ..
theorem r₆ {k m D l} (z) (p : (A (.passes (place 1 (move₁ k) (view₅ g 1 (move₁ k) s x D)).at) B).1) :
    RunOn (edit cov chk) g 0 A ((km 1 (move₁ k) m (.committed :: view₅ g 1 (move₁ k) s x D)).keying 0 1 1 (move₁ k)
      (.listed l :: .committed :: view₅ g 1 (move₁ k) s x D)) z B =
    .pure (((none, []), m.set 1 none), z, (A (.passes (place 1 (move₁ k) (view₅ g 1 (move₁ k) s x D)).at) B).2) :=
  (run_passes p).trans (by rw [km, set_set]; rfl)
theorem join₁ {k b f D} (may : b.may bad 2 1 (move₁ k) true = some named0) (hf : b.drawn 1 = some f) (hd : (f 2).dealt = dealt x)
    (p : (A (.passes (place 1 (move₁ k) (view₂ x D)).at) B).1) :
    RunOn (edit cov chk) g 2 A ((new₀ k).step 2 1 (.inr (.view (view₂ x D)))) (b, s) B =
    .pure (((some (1, x.sd, listing (W0 g 1 x) (dealt x).2), []), new₁ cov chk k (f 2)), (b.give 2 1 true f, s),
      (A (.passes (place 1 (move₁ k) (view₂ x D)).at) B).2) := by
  simp only [Machine.step, new₀, set_runs]
  refine (run_passes p).trans ?_
  refine (run_refetch may hf).trans ?_
  refine (run_ora ..).trans ?_
  rw [← hd, ← new₁_got (cov := cov) (chk := chk) (k := k)]; rfl
theorem join₂ {k f χ m} (z) (hs : size s.1 ≤ 4) (sh : Short x) (p : (A (.passes (place 1 (move₁ k) (view₅ g 1 (move₁ k) s x (authOf s χ - x.M))).at) B).1) :
    RunOn (edit cov chk) g 2 A ((new₁ cov chk k f).step 2 1 (.inr (.view (.listed (fun j => if j = 0 then listing (W0 g 1 x) (dealt x).2 +
      own g 1 (move₁ k) x m else 0) :: view₅ g 1 (move₁ k) s x (authOf s χ - x.M))))) z B =
    .pure (((none, [.key k]), new₂ cov chk s k f χ x), z, (A (.passes (place 1 (move₁ k) (view₅ g 1 (move₁ k) s x (authOf s χ - x.M))).at) B).2) := by
  simp only [Machine.step, new₁, set_runs]
  refine (run_passes p).trans ?_
  refine (run_ora ..).trans ?_
  rw [if_pos]; · rfl
  rw [show own g 1 (move₁ k) x m = 0 from rfl, add_zero]; exact conforms hs (add_sub_cancel ..) sh good2
end
theorem mix_keygen {c : Cfg (edit cov chk)} (A : At c [] [] 0 .init .init ((.empty, s), .init _)) :
    Mix g (Keying.law (authOf s <$> unif F)) keygen c fun x o c' => o = some (key g s x, dqOf 0 (conv x).1) ∧ ∃ m B z, Fresh B 16 ∧
      Before s 0 z ∧ Idle m 0 ∧ if Stores cov chk g s x then Holder m 0 0 (key g s x) x 0 ∧ At c' [cmd₀] [(0, 0, .key (key g s x))] 0 m .init (z, B)
        else m.stored 0 = none ∧ At c' [cmd₀] [] 0 m .init (z, B) := by
  refine (yields_name A 0 gen).mix fun _ A => Mix.must ?_
  rw [keying_eq]
  refine Mix.must ((mix_round (n := 0) (x := .inl cmd₀.2.2) (p := place 0 gen []) A (.inl nofun nofun) (owns₀ _)
    (fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl (start₀ _)).mono ?_)
  rintro x - _ _ ⟨rfl, B, z, F, K, A⟩
  simp only [Option.elim_some]
  refine yields_keying holds₀ (w' := .init) (z' := z) (l := 0) A F (fun _ _ B _ A p p' F => Must.pure ⟨rfl, B, p, p', F, A⟩)
    (fun B p => (seen_of p).2 ▸ k₆ B z (seen_of p).1) fun c' B p F A => ?_
  simp only [Option.elim_some]
  refine Must.pure ⟨rfl, _, B, z, F, K, keyed_idle (cov := cov) (chk := chk) (g := g) (s := s) (x := x), ?_⟩
  split_ifs at A ⊢ with ok
  · exact ⟨keyed_holder ok, A⟩
  · exact ⟨by rw [keyed, if_neg ok]; rfl, A⟩
theorem mix_reshare {c : Cfg (edit cov chk)} {k m z B χ notes} (A : At c [cmd₀] notes 0 m .init (z, B)) (F : Fresh B 16) (K : Before s 0 z)
    (H : Holder m 0 0 k x 0) (hM : x.M = authOf s χ) (hs : size s.1 ≤ 4) :
    Mix g (Keying.law (unif Auth)) (reshare k) c fun y o c' => Short y → o = some (authOf s χ - y.M, dqOf (authOf s χ - y.M) (conv y).1) ∧
      ∃ m m' B z, Fresh B 32 ∧ Before s 1 z ∧ Idle m 1 ∧ Holder m 2 1 k y (authOf s χ - y.M) ∧
        At c' [(0, 1, cmd₁ k false), (2, 1, cmd₁ k true), cmd₀] ((2, 1, .key k) :: notes) 2 m m' (z, B) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := K.key
  refine (yields_name A 1 _).mix fun _ A => (yields_go (m' := new₀ k) (o := none) (l := []) (x := .inl (cmd₁ k true)) A.up
    (.inl (by simp) nofun) rfl).mix fun _ A => Mix.must ?_
  rw [keying_eq]
  refine Mix.must ((mix_round (n := 1) (x := .inl (cmd₁ k false)) (p := place 1 (move₁ k) [])
    A.down (.inl (by simp [begun]) nofun) (owns₁ _ _) F rfl (start₁ _ K H hM)).mono ?_)
  rintro y - _ _ ⟨rfl, B, ⟨b, s''⟩, F, ⟨K, may, f, hf, hd⟩, A⟩
  obtain rfl : s'' = s' := K.key
  simp only [Option.elim_some]
  have seen₂ {B : Board rounds} {a} (p : B.Passes bad a) := seen_of (B := (B.look bad (.offer 2 (some (a, 0)) (some a))).2) (i := 2)
    ⟨by simp [Board.look], p⟩
  refine yields_keying (holds₁ H hM y) (w' := new₁ cov chk k (f 2)) (z' := (b.give 2 1 true f, s'')) (l := listing (W0 g 1 y) (dealt y).2) A F
    (fun _ _ B _ A p p' F => ?_) (fun B p => (seen_of p).2 ▸ r₆ B _ (seen_of p).1) fun c' B p F A => ?_
  · exact (yields_offer A 2 _).bind fun _ A => Must.mono (yields_go A.up .inr (join₁ _ may hf hd (seen₂ p').1)) fun _ _ h =>
      ⟨h.1, _, by simpa [seen, Board.look] using p, by exact p', by exact F, (seen₂ p').2 ▸ h.2.down⟩
  simp only [Option.elim_some]
  by_cases short : Short y
  swap; · exact fun _ _ h => absurd h short
  refine Yields.bind (a := 0) (Q := fun c' => ∃ B, Fresh B 32 ∧ At c' _ ((2, 1, .key k) :: notes) 2 (new₂ cov chk s'' k (f 2) χ y)
    ((old₁ cov chk s'' m y).set 1 none) ((b.give 2 1 true f, s''), B))
    ?_ fun _ ⟨B, F, A⟩ => Must.pure fun _ => ⟨rfl, _, _, B, _, F, K.give, (new₂_facts hd).1, (new₂_facts hd).2, A⟩
  exact (yields_offer A 2 _).bind fun _ A => Must.mono (yields_go A.up .inr (join₂ _ _ hs short (seen₂ p).1)) fun _ _ h =>
    ⟨h.1, _, by exact F, (seen₂ p).2 ▸ h.2⟩
end Block.Controls
