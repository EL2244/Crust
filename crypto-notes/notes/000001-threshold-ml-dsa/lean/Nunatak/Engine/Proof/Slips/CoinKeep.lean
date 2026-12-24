import Nunatak.Engine.Proof.Slips.CoinTrack
/-! # What each step keeps, and where a false coin can be noted

Each run with a name holds its seeds, and each coin that it sent is the coin of its seed at its place; each seed that the hook
holds lies at the name of a well-formed request or at one of its old names. Every step keeps these. From a live state a step
notes a false coin only for a body from the corrupt signer whose false coin has a tag that holds. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The coins that a signer sends -/
/-- The place of a coin after the bodies `l`: the count of their coins, below five. -/
abbrev placeAfter (l : List (Body F)) : Fin 5 := ⟨(l.filterMap (·.coin)).length % 5, Nat.mod_lt _ (by norm_num)⟩
/-- Each coin in the bodies is the coin of `cs` at its place. -/
def SentTrue (cs : Coins F) (l : List (Body F)) : Prop :=
  ∀ n b, l[n]? = some b → ∀ y ∈ b.coin, y.1 = shown cs (placeAfter (l.take n))
theorem SentTrue.nil (cs : Coins F) : SentTrue cs [] := fun n b h => by simp at h
theorem SentTrue.append {cs : Coins F} {l : List (Body F)} (h : SentTrue cs l) {b : Body F}
    (hb : ∀ y ∈ b.coin, y.1 = shown cs (placeAfter l)) : SentTrue cs (l ++ [b]) := by
  intro n b' e y hy
  by_cases hn : n < l.length
  · rw [List.getElem?_append_left hn] at e
    rw [List.take_append_of_le_length hn.le]
    exact h n b' e y hy
  · have hn' : n = l.length := by
      have := (List.getElem?_eq_some_iff.1 e).1
      simp at this; omega
    subst hn'
    simp only [List.getElem?_concat_length, Option.some.injEq] at e
    subst e
    rw [List.take_left']
    · exact hb y hy
    · rfl

section Signer
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
theorem nextBody_leaves : Leaves (fun b => ∀ y ∈ b.coin, y.1 = shown ((I.seedD I.sid).coins I.other) (placeAfter st.mine))
    (I.nextBody P st) := by
  unfold Inputs.nextBody
  refine lv_seq _ fun gs => ?_
  dsimp only
  refine lv_seq _ fun first => lv_seq _ fun level => ?_
  have key : ∀ (q : Prop) [Decidable q] (t : F.E), ∀ y ∈ (if q then some (shown ((I.seedD I.sid).coins I.other)
      (placeAfter st.mine), t) else none), y.1 = shown ((I.seedD I.sid).coins I.other) (placeAfter st.mine) := by
    intro q _ t y hy
    split at hy
    · cases hy; rfl
    · cases hy
  exact lv_ite (fun _ => lv_seq _ fun _ => key _ _) fun _ => key _ _
theorem send_leaves : Leaves (fun r => r.2.mine = st.mine ++ [r.1] ∧
    ∀ y ∈ r.1.coin, y.1 = shown ((I.seedD I.sid).coins I.other) (placeAfter st.mine)) (I.send P st) :=
  lv_bind (nextBody_leaves I P st) fun _ h => ⟨rfl, h⟩
theorem accepts_leaves (b : Body F) :
    Leaves (fun ok => ok → ∀ y ∈ b.coin, TagHolds ((I.seedD I.sid).coinKeys I.me) (nextPlace st) y) (I.accepts P st b) := by
  unfold Inputs.accepts
  refine lv_seq _ fun gs => lv_seq _ fun first => ?_
  obtain ⟨f, halves, coin, level, fin⟩ := b
  cases coin with
  | none => exact lv_mono (lv_true _) fun _ _ _ _ hy => by cases hy
  | some x =>
    obtain ⟨x, tag⟩ := x
    dsimp only
    cases level <;> cases fin
    all_goals
      repeat' refine lv_seq _ fun _ => ?_
      rintro ⟨-, -, -, h, -⟩ y hy
      cases hy
      exact h.2.2
theorem take_leaves (b : Body F) :
    Leaves (fun r => (r.1.isSome → ∀ y ∈ b.coin, TagHolds ((I.seedD I.sid).coinKeys I.me) (nextPlace st) y) ∧
      (SentTrue ((I.seedD I.sid).coins I.other) st.mine → SentTrue ((I.seedD I.sid).coins I.other) r.2.mine))
      (I.take P st b) := by
  unfold Inputs.take
  refine lv_bind (accepts_leaves I P st b) fun ok h => ?_
  refine lv_ite (fun hok => lv_ite (fun _ => lv_pure ⟨fun _ => h hok, id⟩) fun _ => ?_) fun _ => lv_pure ⟨by simp, id⟩
  refine lv_bind (send_leaves I P _) fun r hr => ?_
  refine lv_ite (fun _ => lv_pure ⟨fun _ => h hok, id⟩) fun _ => lv_pure ⟨fun _ => h hok, fun hs => ?_⟩
  rw [hr.1]; exact hs.append hr.2
end Signer

/-! ## The seeds that a read adds -/
/-- Each seed held after the step was held before it, or lies at a name of `S`. -/
def Within (S : Sid → Prop) (st st' : RandState F M) : Prop := ∀ ps, (st'.seeds ps).isSome → (st.seeds ps).isSome ∨ S ps.2
theorem Within.trans {S : Sid → Prop} {st st' st'' : RandState F M} (h : Within S st st') (h' : Within S st' st'') :
    Within S st st'' := fun ps e => (h' ps e).elim (h ps) .inr
/-- The name of a request, or one of its old names. -/
def Near (rq : Request) (sd s' : Sid) : Prop := s' = sd ∨ s' ∈ rq.plan.old.map (·.1)
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
section Read
variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
theorem src_within {S : Sid → Prop} (p : Party) (o : Option Request) {sd : Sid} (h : S sd) (st : RandState F M) :
    Leaves (fun r => Within S st r.2) ((hk c W a s piece Fpr keys).src p o sd st) := by
  rw [src_eq]
  refine lv_ite (fun _ => ?_) fun _ => lv_pure fun _ => .inl
  refine lv_map (P := fun r => Within S st r.2) ?_ fun r hr ps e => hr ps (by rwa [noteAt_seeds] at e)
  unfold drawAt
  cases st.seeds (p, sd) with
  | some v => exact lv_pure fun _ => .inl
  | none =>
    refine lv_map (lv_true _) fun v _ ps e => ?_
    by_cases hp : ps = (p, sd)
    · exact .inr (hp ▸ h)
    · exact .inl (by simpa only [update_of_ne hp] using e)
theorem fetch_within (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Leaves (fun r => Within (Near rq sd) st r.2)
      ((hk c W a s piece Fpr keys).fetch p rq sd st) := by
  unfold Hook.fetch
  refine lv_bind (src_within (S := Near rq sd) c Fpr keys W a s piece p _
    (.inl rfl) st) ?_
  rintro ⟨v, t⟩ g
  have key : ∀ (l : List (Sid × Fin cap)), (∀ x ∈ l, x ∈ rq.plan.old) → ∀ (acc : List (Sid × Seed F M) × RandState F M),
      Leaves (fun r => Within (Near rq sd) acc.2 r.2)
        (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
        let (v, s) ← (hk c W a s piece Fpr keys).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc) := by
    intro l
    induction l with
    | nil => exact fun _ acc _ => .inl
    | cons x l ih =>
      intro hl acc
      rw [List.foldlM_cons]
      refine lv_bind (P := fun r => Within (Near rq sd) acc.2 r.2) ?_ fun b hb =>
        lv_mono (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) b) fun _ h => hb.trans h
      exact lv_bind (src_within (S := Near rq sd) c Fpr keys W a s piece p none
        (.inr (List.mem_map_of_mem (hl x List.mem_cons_self))) acc.2) fun _ h => h
  refine lv_bind (key _ (fun _ h => h) ([], t)) ?_
  rintro ⟨l, u⟩ g'
  exact lv_pure (g.trans g')
theorem seedsZ_within (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun r => Within (Near rq sd) st r.2.2)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc]
  refine lv_bind (fetch_within c Fpr keys W a s piece _ rq sd st) fun _ g₀ => ?_
  refine lv_bind (fetch_within c Fpr keys W a s piece _ rq sd _) fun _ g₁ => ?_
  exact lv_bind (fetch_within c Fpr keys W a s piece _ rq sd _) fun _ g₂ => lv_pure (g₀.trans (g₁.trans g₂))
end Read

/-! ## The invariant -/
/-- A run with a name has its seeds held, and each coin that it sent is the coin of the seed that it shares with the dealer. -/
def RunOk (st : RandState F M) (r : Run F M) : Prop :=
  ∀ rq sd, r.request = some rq → r.sid = some sd →
    (∀ K, (seedAt c Fpr keys st (rq.plan.roles (lacking K)) sd).isSome) ∧
    ∀ v, seedAt c Fpr keys st (rq.plan.roles (lacking (pieceOf r.me))) sd = some v → SentTrue (v.coins (1 - r.me)) r.st.mine
theorem RunOk.grow {st st' : RandState F M} {r : Run F M} (h : RunOk c Fpr keys st r) (g : Grow st st') :
    RunOk c Fpr keys st' r := fun rq sd hq hs => by
  obtain ⟨h₁, h₂⟩ := h rq sd hq hs
  refine ⟨fun K => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h₁ K)
    rw [g.seedAt c Fpr keys hv]; rfl
  · obtain ⟨v₀, h₀⟩ := Option.isSome_iff_exists.1 (h₁ (pieceOf r.me))
    cases (g.seedAt c Fpr keys h₀).symm.trans hv
    exact h₂ _ h₀
/-- What each step keeps: the runs are as `RunOk` says, each seed held lies at the name of a well-formed request or at one of
its old names, and a false coin is noted only if `Bad` holds. -/
structure Keeps (Bad : Prop) (z : RState F M) (st : RandState F M) : Prop where
  runs : ∀ r ∈ z.runs, RunOk c Fpr keys st r
  held : ∀ ps, (st.seeds ps).isSome → ∃ x ∈ z.names, x.1.plan.Ok ∧ Near x.1 x.2 ps.2
  coin : SlipKind.coin ∈ z.slips → Bad
namespace Keeps
variable {c Fpr keys} {Bad : Prop} {z : RState F M} {st : RandState F M}
theorem congr (h : Keeps c Fpr keys Bad z st) {z' : RState F M} {st' : RandState F M} (hr : z'.runs = z.runs)
    (hn : ∀ x ∈ z.names, x ∈ z'.names) (hs : z'.slips = z.slips) (e : st'.seeds = st.seeds) : Keeps c Fpr keys Bad z' st' :=
  ⟨fun r m => (h.runs r (hr ▸ m)).grow c Fpr keys fun _ _ x => e ▸ x,
    fun ps m => (h.held ps (e ▸ m)).imp fun x hx => ⟨hn x hx.1, hx.2⟩, hs ▸ h.coin⟩
theorem slip (h : Keeps c Fpr keys Bad z st) {k : SlipKind} {b : Prop} (hk : k = .coin → b → Bad) :
    Keeps c Fpr keys Bad (z.slip k b) st := by
  refine ⟨by rw [runs_slip]; exact h.runs, by rw [names_slip]; exact h.held, fun m => ?_⟩
  rw [slips_slip, List.mem_append] at m
  rcases m with m | m
  · exact h.coin m
  · split at m
    · exact hk (List.mem_singleton.1 m).symm ‹_›
    · cases m
theorem other (h : Keeps c Fpr keys Bad z st) {k : SlipKind} (hk : k ≠ .coin) (b : Prop) :
    Keeps c Fpr keys Bad (z.slip k b) st := h.slip fun e => absurd e hk
theorem keyCheck (h : Keeps c Fpr keys Bad z st) (l : List B32) : Keeps c Fpr keys Bad (z.keyCheck l) st :=
  h.other (by decide) _
theorem named (h : Keeps c Fpr keys Bad z st) (rq : Request) (sd : Sid) : Keeps c Fpr keys Bad (z.named rq sd) st := by
  unfold RState.named
  split
  · refine ((h.congr (z' := z.reads rq.plan) rfl (fun _ m => m) rfl rfl).other (k := .clash) (by decide) _).congr
      rfl (fun x m => ?_) rfl rfl
    rw [names_slip] at m; exact List.mem_append_left _ m
  · refine (h.other (k := .clash) (by decide) _).congr rfl (fun x m => ?_) rfl rfl
    rw [names_slip] at m; exact List.mem_append_left _ m
theorem setRun (h : Keeps c Fpr keys Bad z st) (i : ℕ) {r : Run F M} (hr : RunOk c Fpr keys st r) :
    Keeps c Fpr keys Bad (z.setRun i r) st :=
  ⟨fun r' m => (List.mem_or_eq_of_mem_set m).elim (h.runs r') fun e => e ▸ hr, h.held, h.coin⟩
theorem addRun (h : Keeps c Fpr keys Bad z st) {r : Run F M} (hr : RunOk c Fpr keys st r) :
    Keeps c Fpr keys Bad { z with runs := z.runs ++ [r] } st :=
  ⟨fun r' m => (List.mem_append.1 m).elim (h.runs r') fun e => List.mem_singleton.1 e ▸ hr, h.held, h.coin⟩
theorem failRun (h : Keeps c Fpr keys Bad z st) (i : ℕ) {r : Run F M} (hr : r ∈ z.runs) :
    Keeps c Fpr keys Bad (z.failRun i r) st := by
  have := h.setRun i (r := { r with st := { r.st with failed := true } }) (h.runs r hr)
  unfold RState.failRun
  dsimp only
  split
  · exact this
  · exact this.congr rfl (fun _ m => m) rfl rfl
end Keeps

/-- What the steps need of the engine's state, which holds on live states: each name has one request; each run with a name has
its request under it; each run is an honest signer's, with a well-formed plan; a run without the other signer's bytes has
sent nothing; and between two honest signers the bodies taken are the first bodies sent. -/
structure Facts (z : RState F M) : Prop where
  one : ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
  runs : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names
  honest : ∀ r ∈ z.runs, ¬ c.At r.plan.roles (roleOf r.me) ∧ r.plan.Ok
  bare : ∀ r ∈ z.runs, r.other = none → r.st.mine = []
  bodies : ∀ r ∈ z.runs, ∀ r' ∈ z.runs, ∀ rq sd, r.request = some rq → r.sid = some sd → r'.sid = some sd → r'.me ≠ r.me →
    ¬ c.At rq.plan.roles 1 → ¬ c.At rq.plan.roles 2 → r.st.theirs <+: r'.st.mine
  old : ∀ x ∈ z.names, x.1.plan.Ok → ∀ o ∈ x.1.plan.old, o.1 ∈ z.read
theorem request_plan {r : Run F M} {rq : Request} (h : r.request = some rq) : rq.plan = r.plan := by
  unfold Run.request at h
  obtain ⟨o, -, e⟩ := Option.map_eq_some_iff.1 h
  rw [← e]; split <;> rfl
theorem Facts.named {z : RState F M} (h : Facts c z) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hq : r.request = some rq) (hs : r.sid = some sd) : (rq, sd) ∈ z.names ∧ rq.plan.Ok := by
  obtain ⟨rq', hq', hm⟩ := h.runs r hr sd hs
  rw [hq] at hq'; cases hq'
  exact ⟨hm, request_plan hq ▸ (h.honest r hr).2⟩
theorem Keeps.toNamed {Bad : Prop} {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) (f : Facts c z) :
    Named c Fpr keys z st where
  one := f.one
  runs := f.runs
  held p sd m := by
    obtain ⟨x, hx, ok, e | e⟩ := h.held (p, sd) m
    · exact .inl (List.mem_map.2 ⟨x, hx, e.symm⟩)
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 e
      exact .inr ((show o.1 = sd from e) ▸ f.old x hx ok o ho)
  own r hr rq sd hq hs := (h.runs r hr rq sd hq hs).1

/-! ## The steps -/
section Steps
variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) {Bad : Prop}
theorem read_keeps {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) {rq : Request} {sd : Sid}
    (hm : (rq, sd) ∈ z.names) (ok : rq.plan.Ok) :
    Leaves (fun r => Keeps c Fpr keys Bad r.2.1 r.2.2 ∧ Grow st r.2.2 ∧
      (∀ K, seedAt c Fpr keys r.2.2 (rq.plan.roles (lacking K)) sd = some (r.1 K sd)) ∧ r.2.1.runs = z.runs)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  refine lv_mono (lv_and (seedsZ_leaves c W a s piece Fpr keys rq sd z st)
    (seedsZ_within c Fpr keys W a s piece rq sd z st)) ?_
  rintro ⟨seed, z', t⟩ ⟨⟨g, e, ez⟩, w⟩
  dsimp only at g e ez w ⊢
  subst ez
  refine ⟨Keeps.keyCheck (z := z.known c rq sd seed) ⟨fun r m => (h.runs r m).grow c Fpr keys g, fun ps m => ?_, h.coin⟩ _,
    g, e, runs_keyCheck ..⟩
  exact (w ps m).elim (h.held ps) fun hs => ⟨(rq, sd), hm, ok, hs⟩
theorem run_leaves {α : Type} {P : α → Prop} {p : Ask F M α} (h : Leaves P p) (st : RandState F M) :
    Leaves (fun r => P r.1 ∧ st = r.2) ((hk c W a s piece Fpr keys).run p st) := by
  rw [run_eq]
  exact lv_map (lv_via h _) fun _ e => ⟨e, rfl⟩
theorem ora_leaves (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun r => st = r.2) ((hk c W a s piece Fpr keys).ora y st) := lv_map (lv_true _) fun _ _ => rfl

theorem takeBody_keeps {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) (f : Facts c z) (i : ℕ)
    {r : Run F M} (hr : r ∈ z.runs) (b : Body F)
    (hb : ∀ rq sd, r.request = some rq → r.sid = some sd → ∀ t (seed : Piece → Sid → Seed F M), Grow st t →
      (∀ r ∈ z.runs, RunOk c Fpr keys t r) →
      (∀ K, seedAt c Fpr keys t (rq.plan.roles (lacking K)) sd = some (seed K sd)) → ∀ y ∈ b.coin,
      TagHolds ((seed (pieceOf r.me) sd).coinKeys r.me) (nextPlace r.st) y →
      y.1 ≠ shown ((seed (pieceOf (1 - r.me)) sd).coins r.me) (nextPlace r.st) → Bad) :
    Leaves (fun res => Keeps c Fpr keys Bad res.2.1 res.2.2)
      (z.takeBody (hk c W a s piece Fpr keys) a.2 c piece i r b st) := by
  unfold RState.takeBody
  cases hq : r.request with
  | none => exact h
  | some rq =>
  cases hs : r.sid with
  | none => exact h
  | some sd =>
  cases hp : r.st.part with
  | none => exact h
  | some P =>
  refine lv_ite (fun _ => ?_) fun _ => h
  have hm := f.named c hr hq hs
  refine lv_bind (read_keeps c Fpr keys W a s piece h hm.1 hm.2) ?_
  rintro ⟨seed, z₁, t⟩ ⟨k, g, e, n⟩
  dsimp only at k g e n ⊢
  refine lv_bind (run_leaves c Fpr keys W a s piece (take_leaves _ P r.st b) t) ?_
  rintro ⟨⟨out, st'⟩, _⟩ ⟨⟨tag, sent⟩, rfl⟩
  dsimp only at tag sent ⊢
  have ok : RunOk c Fpr keys t { r with sid := some sd, st := st', done := decide (st'.delivered ∧ ¬ st'.failed) } := by
    intro rq' sd' hq' hs'
    cases hs'
    cases hq.symm.trans hq'
    refine ⟨fun K => by rw [e K]; rfl, fun v hv => ?_⟩
    obtain rfl := Option.some.inj ((e _).symm.trans hv)
    exact sent ((k.runs r (n ▸ hr) rq sd hq hs).2 _ (e _))
  have k₁ := (((k.slip (k := .coin) (b := out.isSome ∧ ¬ ∀ x ∈ b.coin,
      x.1 = shown ((seed (pieceOf (1 - r.me)) sd).coins r.me) (nextPlace r.st)) fun _ hx => by
        obtain ⟨y, hy⟩ := not_forall.1 hx.2
        obtain ⟨hy, hy'⟩ := Classical.not_imp.1 hy
        exact hb rq sd hq hs t seed g (fun r m => k.runs r (n ▸ m)) e y hy (tag hx.1 y hy) hy').other
      (k := .dealerRel) (by decide)
      (st'.delivered ∧ falseDealerAt c a.2 z₁ seed rq sd { r with sid := some sd, st := st' } P)).other
      (k := .signerRel) (by decide)
      (st'.delivered ∧ falseSignerAt c a.2 seed rq sd { r with sid := some sd, st := st' })).setRun i ok
  cases out with
  | none =>
    refine lv_pure ?_
    split
    · exact k₁
    · exact k₁.congr rfl (fun _ m => m) rfl rfl
  | some o =>
    refine lv_ite (fun _ => lv_ite (fun _ => ?_) fun _ => ?_) fun _ => k₁
    · exact k₁.congr rfl (fun _ m => m) rfl rfl
    · exact k₁.congr rfl (fun _ m => m) rfl rfl

theorem part_keeps {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) (f : Facts c z) (i : ℕ)
    (x : Part F M) (mac : B32) : Leaves (fun res => Keeps c Fpr keys Bad res.2.1 res.2.2)
      (engine (hk c W a s piece Fpr keys) a.2 c piece (.inr (.part i x mac)) (z, st)) := by
  simp only [engine]
  cases hi : z.runs[i]? with
  | none => exact h
  | some r =>
  have hr := List.mem_of_getElem? hi
  dsimp only
  cases hq : r.request with
  | none => exact h
  | some rq =>
  cases hs : r.sid with
  | none => exact h
  | some sd =>
  refine lv_ite (fun _ => ?_) fun _ => h
  have hm := f.named c hr hq hs
  refine lv_bind (read_keeps c Fpr keys W a s piece h hm.1 hm.2) ?_
  rintro ⟨seed, z₁, t⟩ ⟨k, g, e, n⟩
  dsimp only at k g e n ⊢
  have ok : ∀ (st' : RunState F M) gs, (SentTrue ((seed (pieceOf r.me) sd).coins (1 - r.me)) r.st.mine →
      SentTrue ((seed (pieceOf r.me) sd).coins (1 - r.me)) st'.mine) →
      RunOk c Fpr keys t { r with sid := some sd, st := st', gs := gs } := by
    intro st' gs sent rq' sd' hq' hs'
    cases hs'
    cases hq.symm.trans hq'
    refine ⟨fun K => by rw [e K]; rfl, fun v hv => ?_⟩
    obtain rfl := Option.some.inj ((e _).symm.trans hv)
    exact sent ((k.runs r (n ▸ hr) rq sd hq hs).2 _ (e _))
  refine lv_bind (run_leaves c Fpr keys W a s piece (lv_true _) t) ?_
  rintro ⟨mac', _⟩ ⟨-, rfl⟩
  refine lv_ite (fun _ => ?_) fun _ => (k.other (k := .part) (by decide) _).setRun i (ok _ _ id)
  refine lv_bind (run_leaves c Fpr keys W a s piece (lv_true _) _) ?_
  rintro ⟨gs, _⟩ ⟨-, rfl⟩
  refine lv_ite (fun _ => ?_) fun _ => (k.other (k := .part) (by decide) _).setRun i (ok _ _ id)
  refine lv_bind (run_leaves c Fpr keys W a s piece (send_leaves _ _ _) _) ?_
  rintro ⟨⟨out, st'⟩, _⟩ ⟨⟨e₁, e₂⟩, rfl⟩
  refine (k.other (k := .part) (by decide) _).setRun i (ok _ _ fun hs => ?_)
  rw [show st'.mine = _ from e₁]
  exact hs.append e₂

theorem engine_keeps {z : RState F M} {st : RandState F M} (h : Keeps c Fpr keys Bad z st) (f : Facts c z)
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (hb : Pass c Fpr keys W x (z, st) → Bad) :
    Leaves (fun res => Keeps c Fpr keys Bad res.2.1 res.2.2)
      (engine (hk c W a s piece Fpr keys) a.2 c piece x (z, st)) := by
  rcases x with y | x
  · simp only [engine]
    refine lv_bind (ora_leaves c Fpr keys W a s piece y st) ?_
    rintro ⟨r, _⟩ rfl
    rcases y with y | y
    · exact h.keyCheck _
    cases y with
    | sid rq => exact (h.named rq r).keyCheck _
    | digest => refine lv_pure (Keeps.keyCheck ?_ _); exact h.congr rfl (fun _ m => m) rfl rfl
    | mac => refine lv_pure (Keeps.keyCheck ?_ _); exact h.congr rfl (fun _ m => m) rfl rfl
    | _ => exact h.keyCheck _
  cases x with
  | start plan =>
    simp only [engine]
    refine lv_ite (fun _ => lv_seq _ fun n => ?_) fun _ => h
    refine Keeps.addRun (z := (z.slip .fresh (∃ r ∈ z.runs, r.own = n)).reads plan)
      ((h.other (by decide) _).congr rfl (fun _ m => m) rfl rfl) fun _ _ _ e => by cases e
  | join plan n₁ =>
    simp only [engine]
    refine lv_ite (fun ht => lv_seq _ fun n => ?_) fun _ => h
    refine lv_bind (ora_leaves c Fpr keys W a s piece _ st) ?_
    rintro ⟨sd, _⟩ rfl
    refine lv_bind (read_keeps c Fpr keys W a s piece ((h.other (k := .fresh) (by decide) _).named _ sd)
      (by rw [names_named]; simp) ht.2.1) ?_
    rintro ⟨seed, z₁, t⟩ ⟨k, g, e, n⟩
    refine k.addRun fun rq sd' hq hs => ?_
    cases hs
    exact ⟨fun K => by rw [request_plan hq]; exact Option.isSome_iff_exists.2 ⟨_, e K⟩, fun v _ => SentTrue.nil _⟩
  | adopt i n₂ =>
    simp only [engine]
    cases hi : z.runs[i]? with
    | none => exact h
    | some r =>
    have hr := List.mem_of_getElem? hi
    refine lv_ite (fun ht => ?_) fun _ => h
    refine lv_bind (ora_leaves c Fpr keys W a s piece _ st) ?_
    rintro ⟨sd, _⟩ rfl
    refine lv_bind (read_keeps c Fpr keys W a s piece (h.named _ sd) (by rw [names_named]; simp) (f.honest r hr).2) ?_
    rintro ⟨seed, z₁, t⟩ ⟨k, g, e, n⟩
    refine k.setRun i fun rq sd' hq hs => ?_
    cases hs
    have hq' : rq = ⟨r.plan, r.own, n₂⟩ := by
      simp only [Run.request, Option.map_some, if_pos ht.1, Option.some.injEq] at hq; exact hq.symm
    subst hq'
    refine ⟨fun K => by rw [show seedAt _ _ _ _ _ _ = _ from e K]; rfl, fun v _ => ?_⟩
    rw [show r.st.mine = [] from f.bare r hr ht.2]
    exact SentTrue.nil _
  | deal rq t₁ t₂ =>
    simp only [engine]
    refine lv_ite (fun ht => ?_) fun _ => h
    refine lv_bind (ora_leaves c Fpr keys W a s piece _ st) ?_
    rintro ⟨sd, _⟩ rfl
    refine lv_bind (read_keeps c Fpr keys W a s piece (h.named _ sd) (by rw [names_named]; simp) ht.2) ?_
    rintro ⟨seed, z₁, t⟩ ⟨k, g, e, n⟩
    refine lv_ite (fun _ => lv_bind (run_leaves c Fpr keys W a s piece (lv_true _) t) ?_) fun _ => k
    rintro ⟨out, _⟩ ⟨-, rfl⟩
    exact k.congr rfl (fun _ m => m) rfl rfl
  | part i x mac => exact part_keeps c Fpr keys W a s piece h f i x mac
  | body i b =>
    simp only [engine]
    cases hi : z.runs[i]? with
    | none => exact h
    | some r =>
    have hr := List.mem_of_getElem? hi
    dsimp only
    cases hq : r.request with
    | none => exact h
    | some rq =>
    refine lv_ite (fun ha => ?_) fun _ => h
    refine takeBody_keeps c Fpr keys W a s piece h f i hr b fun rq' sd hq' hs t seed g _ e y hy tag ne => hb ?_
    cases hq.symm.trans hq'
    refine ⟨r, rq, sd, _, y, hi, hq, hs, ha, (h.toNamed c Fpr keys f).seed c Fpr keys hr hq hs ha g (e _), hy, ?_, tag⟩
    have := e (pieceOf (1 - r.me))
    rw [lacking_pieceOf', seedAt, if_neg (not_hidden c ha)] at this
    rw [coinsOf, mate_eq c ha, Option.some.inj this]
    exact ne
  | relay i =>
    simp only [engine]
    cases hi : z.runs[i]? with
    | none => exact h
    | some r =>
    have hr := List.mem_of_getElem? hi
    dsimp only
    cases hq : r.request with
    | none => exact h
    | some rq =>
    cases hs : r.sid with
    | none => exact h
    | some sd =>
    refine lv_ite (fun _ => h) fun ha => ?_
    cases hf : z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd with
    | none => exact h
    | some r' =>
    dsimp only
    cases hb' : r'.st.mine[r.st.theirs.length]? with
    | none => exact h
    | some b =>
    refine lv_ite (fun _ => ?_) fun _ => h.failRun i hr
    refine takeBody_keeps c Fpr keys W a s piece h f i hr b fun rq' sd' hq' hs' t seed g ok e y hy _ ne => ?_
    cases hq.symm.trans hq'
    cases hs.symm.trans hs'
    refine absurd ?_ ne
    have hr' := List.mem_of_find?_eq_some hf
    obtain ⟨hme, hsd⟩ : r'.me = 1 - r.me ∧ r'.sid = some sd := by simpa using List.find?_some hf
    obtain ⟨rq', hq'', hm'⟩ := f.runs r' hr' sd hsd
    cases f.one _ hm' _ (f.named c hr hq hs).1 rfl
    have hon := (f.honest r hr).1
    rw [← request_plan hq] at hon
    have pre : r.st.theirs <+: r'.st.mine := by
      refine f.bodies r hr r' hr' rq sd hq hs hsd (by rw [hme]; generalize r.me = j; revert j; decide) ?_ ?_
      · revert ha hon; generalize r.me = j; fin_cases j
        exacts [fun _ h => h, fun h _ => h]
      · revert ha hon; generalize r.me = j; fin_cases j
        exacts [fun h _ => h, fun _ h => h]
    have := (ok r' hr' rq sd hq'' hsd).2 _ (by rw [hme]; exact e _) _ b hb' y hy
    rw [← List.prefix_iff_eq_take.1 pre, hme, sub_sub_cancel] at this
    exact this
  | sign x =>
    have key : Leaves (fun res => Keeps c Fpr keys Bad res.2.1 res.2.2)
        ((fun r => (r.1, (z, r.2))) <$> (hk c W a s piece Fpr keys).sign x st) :=
      lv_map (lv_map (P' := fun r => r.2.seeds = st.seeds) (lv_true _) fun _ _ => rfl) fun _ e =>
        h.congr rfl (fun _ m => m) rfl e
    cases x with
    | batch => exact h
    | nonce => exact h
    | prepare => exact h
    | _ => exact key
  | spoil i =>
    simp only [engine]
    cases hi : z.runs[i]? with
    | none => exact h
    | some r => exact lv_ite (fun _ => h.failRun i (List.mem_of_getElem? hi)) fun _ => h
  | view i => exact h
  | onlineKey i =>
    simp only [engine]
    cases hi : z.runs[i]? with
    | none => exact h
    | some r =>
    dsimp only
    cases hq : r.request with
    | none => exact h
    | some rq =>
    cases hs : r.sid with
    | none => exact h
    | some sd =>
    have hm := f.named c (List.mem_of_getElem? hi) hq hs
    exact lv_bind (read_keeps c Fpr keys W a s piece h hm.1 hm.2) fun _ k => k.1
end Steps
end Nunatak.Engine.Coin
