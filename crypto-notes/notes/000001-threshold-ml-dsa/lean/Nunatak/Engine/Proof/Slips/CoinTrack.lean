import Nunatak.Engine.Proof.Slips.CoinRekey
/-! # A step from a shifted state is the shifted step

The shift of the keys of the tags on coins follows the coins that the corrupt signer holds at each name, which the request
under that name fixes. On live results, a step of the engine from the shifted state is the shifted step, unless the step tests
a false coin whose tag holds under the keys of one of the two states. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The names and the slips of the engine's notes -/
section Notes
variable (z : RState F M)
theorem names_slip (k : SlipKind) (b : Prop) : (z.slip k b).names = z.names := by unfold RState.slip; split <;> rfl
theorem read_slip (k : SlipKind) (b : Prop) : (z.slip k b).read = z.read := by unfold RState.slip; split <;> rfl
theorem runs_slip (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by unfold RState.slip; split <;> rfl
theorem slips_slip (k : SlipKind) (b : Prop) : (z.slip k b).slips = z.slips ++ if b then [k] else [] := by
  unfold RState.slip; split <;> simp
theorem names_keyCheck (l : List B32) : (z.keyCheck l).names = z.names := names_slip ..
theorem runs_keyCheck (l : List B32) : (z.keyCheck l).runs = z.runs := runs_slip ..
theorem names_named (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split <;> rfl
theorem runs_named (rq : Request) (sd : Sid) : (z.named rq sd).runs = z.runs := by
  unfold RState.named; split <;> exact runs_slip ..
theorem names_failRun (i : ℕ) (r : Run F M) : (z.failRun i r).names = z.names := by
  unfold RState.failRun; dsimp only; split <;> rfl
theorem dead_slip {k : SlipKind} {b : Prop} (h : z.slips ≠ []) : (z.slip k b).slips ≠ [] := by
  rw [slips_slip]; exact fun e => h (List.append_eq_nil_iff.1 e).1
/-- A name given with no slip is the name of no other request, and no plan read it before it was first given. -/
theorem named_live {rq : Request} {sd : Sid} (h : (z.named rq sd).slips = []) :
    (∀ x ∈ z.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ z.read → ∃ x ∈ z.names, x.2 = sd) := by
  have key : ∀ z' : RState F M, z'.names = z.names → (∀ y ∈ z.read, y ∈ z'.read) →
      (z'.slip .clash (z'.clash rq sd)).slips = [] →
      (∀ x ∈ z.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ z.read → ∃ x ∈ z.names, x.2 = sd) := by
    intro z' e e' h
    rw [slips_slip] at h
    have hc : ¬ z'.clash rq sd := fun hc => by simp [hc] at h
    unfold RState.clash at hc
    rw [e] at hc
    refine ⟨fun x hx hs => by_contra fun hn => hc (.inl ⟨x, hx, hs, hn⟩), fun hr => by_contra fun hn => hc (.inr ⟨e' _ hr, ?_⟩)⟩
    exact fun x hx hs => hn ⟨x, hx, hs⟩
  unfold RState.named at h
  split at h
  · exact key (z.reads rq.plan) rfl (fun y hy => List.mem_append_left _ hy) h
  · exact key z rfl (fun _ hy => hy) h
end Notes

/-! ## The shift of a state -/
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
/-- The party of the honest signer, in roles where the corrupt party is a signer. -/
def mate (roles : Roles) : Party := if c.role roles = 1 then roles 2 else roles 1
/-- The coins of each signer's proof in the seed that the corrupt signer shares with the dealer, under the request. -/
def coinsOf (rq : Request) (sd : Sid) : Signer → Fin 5 → F.E := fun i => shown ((Fpr (keys (mate c rq.plan.roles)) sd).coins i)
/-- The coins along which the keys at each name are shifted: those under the first request with that name. -/
def dirs (N : List (Request × Sid)) : Dirs F := fun sd =>
  match N.find? (·.2 = sd) with | some x => coinsOf c Fpr keys x.1 sd | none => 0
/-- The shift of a state of the engine with random seeds. -/
def shift (d : F.E) (u : RState F M × RandState F M) : RState F M × RandState F M :=
  (u.1, shiftRand c (dirs c Fpr keys u.1.names) d u.2)
theorem dirs_fits {N : List (Request × Sid)} {rq : Request} {sd : Sid} (h : (rq, sd) ∈ N)
    (one : ∀ x ∈ N, x.2 = sd → x.1 = rq) : dirs c Fpr keys N sd = coinsOf c Fpr keys rq sd := by
  unfold dirs
  cases e : N.find? (·.2 = sd) with
  | none => exact absurd (List.find?_eq_none.1 e _ h) (by simp)
  | some x => rw [← one x (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]
theorem dirs_append {N : List (Request × Sid)} {rq : Request} {sd sd' : Sid} (h : (∃ x ∈ N, x.2 = sd') ∨ sd' ≠ sd) :
    dirs c Fpr keys (N ++ [(rq, sd)]) sd' = dirs c Fpr keys N sd' := by
  unfold dirs
  rw [List.find?_append]
  cases e : N.find? (·.2 = sd') with
  | some x => rfl
  | none =>
    rcases h with ⟨x, hx, hs⟩ | h
    · exact absurd (List.find?_eq_none.1 e _ hx) (by simp [hs])
    · simp [h.symm]
/-- Each seed that the hook holds lies at a name that was given or read. -/
def HeldNamed (z : RState F M) (st : RandState F M) : Prop :=
  ∀ p sd, (st.seeds (p, sd)).isSome → sd ∈ z.names.map (·.2) ∨ sd ∈ z.read
theorem shift_named {z : RState F M} {st : RandState F M} (hn : HeldNamed z st) {rq : Request} {sd : Sid}
    (h : (z.named rq sd).slips = []) (d : F.E) :
    shiftRand c (dirs c Fpr keys z.names) d st = shiftRand c (dirs c Fpr keys (z.named rq sd).names) d st := by
  refine shiftRand_congr c d fun p sd' hp => ?_
  rw [names_named, dirs_append]
  by_cases e : sd' = sd
  · subst e
    rcases hn p sd' hp with h' | h'
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 h'; exact .inl ⟨x, hx, e⟩
    · exact .inl ((named_live z h).2 h')
  · exact .inr e
theorem named_fits {z : RState F M} {rq : Request} {sd : Sid} (h : (z.named rq sd).slips = []) :
    dirs c Fpr keys (z.named rq sd).names sd = coinsOf c Fpr keys rq sd := by
  rw [names_named]
  refine dirs_fits c Fpr keys (by simp) fun x hx e => ?_
  rcases List.mem_append.1 hx with hx | hx
  · exact (named_live z h).1 x hx e
  · rw [List.mem_singleton.1 hx]

/-! ## Roles -/
theorem hit_iff (roles : Roles) (r : Role) : Hit c (roles r) ↔ c.At roles r := by
  unfold Hit Corruption.At Corruption.role
  exact and_congr_right fun _ => ⟨fun h => by rw [← h]; simp, fun h => by rw [← h]; simp⟩
theorem lacking_pieceOf (i : Signer) : lacking (pieceOf i) = roleOf (1 - i) := by fin_cases i <;> rfl
theorem lacking_pieceOf' (i : Signer) : lacking (pieceOf (1 - i)) = roleOf i := by fin_cases i <;> rfl
theorem mate_eq {roles : Roles} {i : Signer} (h : c.At roles (roleOf (1 - i))) : mate c roles = roles (roleOf i) := by
  unfold mate; rw [h.2]; fin_cases i <;> rfl
theorem not_hidden {roles : Roles} {i : Signer} (h : c.At roles (roleOf (1 - i))) : ¬ hiddenKey c (roles (roleOf i)) := by
  intro h'
  have e := h.2
  unfold Corruption.role at e
  rw [← h' h.1, Equiv.symm_apply_apply] at e
  revert e; fin_cases i <;> decide
theorem hidden_of_at {roles : Roles} {r : Role} (h : c.At roles r) : roles r = c.party := ((hit_iff c roles r).2 h).2
/-- The dealer's tags on the true coins are the same under the shifted keys. -/
theorem coinTags_shift {X : Dirs F} {d : F.E} {rq : Request} {sd : Sid} (hX : X sd = coinsOf c Fpr keys rq sd) (i : Signer)
    {st : RandState F M} {v : Seed F M} (hv : seedAt c Fpr keys st (rq.plan.roles (lacking (pieceOf (1 - i)))) sd = some v)
    (κ : Signer → CoinKeys F) :
    coinTags (shiftKeys c X d (rq.plan.roles (lacking (pieceOf i))) sd κ i) (v.coins i) = coinTags (κ i) (v.coins i) := by
  by_cases h : Hit c (rq.plan.roles (lacking (pieceOf i)))
  · have ha : c.At rq.plan.roles (roleOf (1 - i)) := by rw [← lacking_pieceOf]; exact (hit_iff c _ _).1 h
    rw [lacking_pieceOf', seedAt, if_neg (not_hidden c ha)] at hv
    cases hv
    funext k
    simp only [coinTags, shiftKeys, if_pos h, hX, coinsOf, mate_eq c ha]
    ring
  · rw [shiftKeys_miss c X d h]

/-! ## The steps -/
section Steps
variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
theorem run_eq {α : Type} (p : Ask F M α) (st : RandState F M) :
    (hk c W a s piece Fpr keys).run p st = (·, st) <$> p.via fun y => call (Sum.inr y) :=
  serve_still (Q := Call F M) (R := Call.Reply F M) (R' := Two W.R (Call.Reply F M)) (fun y => call (Sum.inr y)) p st
theorem run_follows {α : Type} (p : Ask F M α) (st' st : RandState F M) :
    Follows Never (fun r' r => r'.1 = r.1 ∧ r'.2 = st' ∧ r.2 = st)
      ((hk c W a s piece Fpr keys).run p st') ((hk c W a s piece Fpr keys).run p st) := by
  rw [run_eq, run_eq]
  exact Follows.map (Follows.refl _) fun _ _ e => ⟨e, rfl, rfl⟩
theorem ora_follows (y : W.Q ⊕ Call F M) (st' st : RandState F M) :
    Follows Never (fun r' r => r'.1 = r.1 ∧ r'.2 = st' ∧ r.2 = st)
      ((hk c W a s piece Fpr keys).ora y st') ((hk c W a s piece Fpr keys).ora y st) :=
  Follows.map (Follows.refl _) fun _ _ e => ⟨e, rfl, rfl⟩
theorem run_bind {α β γ : Type} {D : β → Prop} {Rel : β → γ → Prop} (p : Ask F M α) (st' st : RandState F M)
    {f' : α × RandState F M → _} {f : α × RandState F M → _} (h : ∀ y, Follows D Rel (f' (y, st')) (f (y, st))) :
    Follows D Rel ((hk c W a s piece Fpr keys).run p st' >>= f') ((hk c W a s piece Fpr keys).run p st >>= f) :=
  Follows.bind (run_follows c Fpr keys W a s piece p st' st) fun ⟨_, _⟩ ⟨y, _⟩ ⟨e₁, e₂, e₃⟩ => by
    dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃; exact h _
theorem ora_bind {β γ : Type} {D : β → Prop} {Rel : β → γ → Prop} (y : W.Q ⊕ Call F M) (st' st : RandState F M)
    {f' : _ × RandState F M → _} {f : _ × RandState F M → _} (h : ∀ v, Follows D Rel (f' (v, st')) (f (v, st))) :
    Follows D Rel ((hk c W a s piece Fpr keys).ora y st' >>= f') ((hk c W a s piece Fpr keys).ora y st >>= f) :=
  Follows.bind (ora_follows c Fpr keys W a s piece y st' st) fun ⟨_, _⟩ ⟨y, _⟩ ⟨e₁, e₂, e₃⟩ => by
    dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃; exact h _
variable (d : F.E)
/-- A result from the shifted state is the shifted result. -/
def Tr {α : Type} (r' r : α × RState F M × RandState F M) : Prop := r'.1 = r.1 ∧ r'.2 = shift c Fpr keys d r.2
/-- A result with a slip. -/
def Dead {α : Type} (r : α × RState F M × RandState F M) : Prop := r.2.1.slips ≠ []
theorem tr_of {α : Type} {N : List (Request × Sid)} {a : α} {z : RState F M} {st : RandState F M} (h : z.names = N) :
    Tr c Fpr keys d (a, z, shiftRand c (dirs c Fpr keys N) d st) (a, z, st) := ⟨rfl, by rw [← h]; rfl⟩
/-- A read of seeds from the shifted state, with what holds of the read from the state itself. -/
theorem read_follows (X : Dirs F) (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Follows Never (fun r' r => ∃ κ, r' = (rekeyAll r.1 κ, r.2.1, shiftRand c X d r.2.2) ∧
        (∀ K, κ K sd = shiftKeys c X d (rq.plan.roles (lacking K)) sd (r.1 K sd).coinKeys) ∧ Grow st r.2.2 ∧
        (∀ K, seedAt c Fpr keys r.2.2 (rq.plan.roles (lacking K)) sd = some (r.1 K sd)) ∧ r.2.1.names = z.names)
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z (shiftRand c X d st))
      ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) := by
  refine ((seedsZ_follows c X d W a s piece Fpr keys rq sd z st).strengthen
    (seedsZ_leaves c W a s piece Fpr keys rq sd z st)).mono (fun _ h => h) ?_
  rintro ⟨_, _, _⟩ ⟨seed, z', t⟩ ⟨⟨⟨κ, e₁, k⟩, e₂, e₃⟩, g, e, ez⟩
  exact ⟨κ, Prod.ext e₁ (Prod.ext e₂ e₃), k, g, e, by rw [show z' = _ from ez]; exact names_keyCheck ..⟩
theorem read_dead (rq : Request) (sd : Sid) {z : RState F M} (h : z.slips ≠ []) (st : RandState F M) :
    Leaves (fun r => r.2.1.slips ≠ []) ((hk c W a s piece Fpr keys).seedsZ c rq sd z st) :=
  lv_mono (seedsZ_leaves c W a s piece Fpr keys rq sd z st) fun r e => by rw [e.2.2]; exact dead_slip _ h

theorem takeBody_follows (z : RState F M) (st : RandState F M) (i : ℕ) (r : Run F M) (b : Body F)
    (h : ∀ rq sd, r.request = some rq → r.sid = some sd → ∀ st' v, Grow st st' →
      seedAt c Fpr keys st' (rq.plan.roles (lacking (pieceOf r.me))) sd = some v → ∀ y ∈ b.coin,
        TagHolds (shiftKeys c (dirs c Fpr keys z.names) d (rq.plan.roles (lacking (pieceOf r.me))) sd v.coinKeys r.me)
          (nextPlace r.st) y ↔ TagHolds (v.coinKeys r.me) (nextPlace r.st) y) :
    Follows Dead (Tr c Fpr keys d)
      (z.takeBody (hk c W a s piece Fpr keys) a.2 c piece i r b (shiftRand c (dirs c Fpr keys z.names) d st))
      (z.takeBody (hk c W a s piece Fpr keys) a.2 c piece i r b st) := by
  unfold RState.takeBody
  cases hq : r.request with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some rq =>
  cases hs : r.sid with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some sd =>
  cases hp : r.st.part with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some P =>
  refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d rfl)
  refine Follows.bind (read_follows c Fpr keys W a s piece d _ rq sd z st) ?_
  rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
  dsimp only at k g e n ⊢
  rw [inputs_rekey, take_rekey _ _ _ _ _ _ fun y hy => by
    show TagHolds (κ (pieceOf r.me) sd r.me) _ _ ↔ _
    rw [k]; exact h rq sd hq hs t _ g (e _) y hy]
  refine run_bind c Fpr keys W a s piece _ _ t fun ⟨out, st'⟩ => ?_
  dsimp only
  rw [falseDealerAt_rekey, falseSignerAt_rekey]
  cases out with
  | none =>
    refine Follows.pure (tr_of c Fpr keys d ?_)
    split <;> simp only [RState.drop, RState.setRun, names_slip, n]
  | some o =>
    refine Follows.ite (fun _ => Follows.ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
    · refine Follows.pure ?_
      rw [records_rekey]
      refine tr_of c Fpr keys d ?_
      simp only [RState.join, RState.keep, RState.setRun, names_slip, n]
    · refine Follows.pure (tr_of c Fpr keys d ?_)
      simp only [RState.keep, RState.setRun, names_slip, n]
    · refine Follows.pure (tr_of c Fpr keys d ?_)
      simp only [RState.setRun, names_slip, n]

/-- What the shift needs of a live state: each name has one request, each run with a name has its request under it, each seed
held lies at a name that was given or read, and the seeds of a run with a name are held. -/
structure Named (z : RState F M) (st : RandState F M) : Prop where
  one : ∀ x ∈ z.names, ∀ y ∈ z.names, x.2 = y.2 → x.1 = y.1
  runs : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → ∃ rq, r.request = some rq ∧ (rq, sd) ∈ z.names
  held : HeldNamed z st
  own : ∀ r ∈ z.runs, ∀ rq sd, r.request = some rq → r.sid = some sd → ∀ K,
    (seedAt c Fpr keys st (rq.plan.roles (lacking K)) sd).isSome
/-- The ask is a body from the corrupt signer with a false coin whose tag holds under the keys of the hidden seed. -/
def Pass : (W.Q ⊕ Call F M) ⊕ RAsk F M → RState F M × RandState F M → Prop
  | .inr (.body i b), u => ∃ r rq sd v y, u.1.runs[i]? = some r ∧ r.request = some rq ∧ r.sid = some sd ∧
      c.At rq.plan.roles (roleOf (1 - r.me)) ∧ u.2.seeds (c.party, sd) = some v ∧ b.coin = some y ∧
      y.1 ≠ coinsOf c Fpr keys rq sd r.me (nextPlace r.st) ∧ TagHolds (v.coinKeys r.me) (nextPlace r.st) y
  | _, _ => False
omit [EarlyRule] in
theorem Named.fits {z : RState F M} {st : RandState F M} (h : Named c Fpr keys z st) {r : Run F M} (hr : r ∈ z.runs)
    {rq : Request} {sd : Sid} (hq : r.request = some rq) (hs : r.sid = some sd) :
    dirs c Fpr keys z.names sd = coinsOf c Fpr keys rq sd := by
  obtain ⟨rq', hq', hm⟩ := h.runs r hr sd hs
  rw [hq] at hq'; cases hq'
  exact dirs_fits c Fpr keys hm fun x hx e => h.one x hx _ hm e
omit [EarlyRule] in
/-- The seed that a run shares with the dealer, when the other signer is corrupt, is the hidden seed that the hook held. -/
theorem Named.seed {z : RState F M} {st st' : RandState F M} (h : Named c Fpr keys z st) {r : Run F M} (hr : r ∈ z.runs)
    {rq : Request} {sd : Sid} (hq : r.request = some rq) (hs : r.sid = some sd)
    (ha : c.At rq.plan.roles (roleOf (1 - r.me))) (g : Grow st st') {v : Seed F M}
    (hv : seedAt c Fpr keys st' (rq.plan.roles (lacking (pieceOf r.me))) sd = some v) : st.seeds (c.party, sd) = some v := by
  obtain ⟨v₀, h₀⟩ := Option.isSome_iff_exists.1 (h.own r hr rq sd hq hs (pieceOf r.me))
  have := (g.seedAt c Fpr keys h₀).symm.trans hv
  cases this
  rw [lacking_pieceOf, hidden_of_at c ha, seedAt, if_pos (show hiddenKey c c.party from fun _ => rfl)] at h₀
  exact h₀

theorem part_follows (i : ℕ) (x : Part F M) (mac : B32) (z : RState F M) (st : RandState F M) :
    Follows Dead (Tr c Fpr keys d)
      (engine (hk c W a s piece Fpr keys) a.2 c piece (.inr (.part i x mac)) (z, shiftRand c (dirs c Fpr keys z.names) d st))
      (engine (hk c W a s piece Fpr keys) a.2 c piece (.inr (.part i x mac)) (z, st)) := by
  simp only [engine]
  cases z.runs[i]? with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some r =>
  dsimp only
  cases r.request with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some rq =>
  cases r.sid with
  | none => exact Follows.pure (tr_of c Fpr keys d rfl)
  | some sd =>
  refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d rfl)
  refine Follows.bind (read_follows c Fpr keys W a s piece d _ rq sd z st) ?_
  rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
  dsimp only at k g e n ⊢
  simp only [inputs_rekey, digests_rekey, send_rekey, padOne_rekey, padTwo_rekey, linkMac_rekey, seen_rekey]
  cases x
  all_goals
    dsimp only
    refine run_bind c Fpr keys W a s piece _ _ t fun mac' => ?_
    dsimp only
    refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d ((names_slip ..).trans n))
    refine run_bind c Fpr keys W a s piece _ _ _ fun gs => ?_
    dsimp only
    refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d ((names_slip ..).trans n))
    refine run_bind c Fpr keys W a s piece _ _ _ fun ⟨out, st'⟩ => ?_
    exact Follows.pure (tr_of c Fpr keys d ((names_slip ..).trans n))
theorem sign_follows (x : Protocol.Ask M) (z : RState F M) (st : RandState F M) :
    Follows Dead (Tr c Fpr keys d)
      (engine (hk c W a s piece Fpr keys) a.2 c piece (.inr (.sign x)) (z, shiftRand c (dirs c Fpr keys z.names) d st))
      (engine (hk c W a s piece Fpr keys) a.2 c piece (.inr (.sign x)) (z, st)) := by
  have key : Follows Dead (Tr c Fpr keys d)
      ((fun r => (r.1, (z, r.2))) <$> (hk c W a s piece Fpr keys).sign x (shiftRand c (dirs c Fpr keys z.names) d st))
      ((fun r => (r.1, (z, r.2))) <$> (hk c W a s piece Fpr keys).sign x st) :=
    Follows.map (Follows.map (D' := Never) (Rel' := fun r' r => r'.1 = r.1 ∧
      r'.2 = shiftRand c (dirs c Fpr keys z.names) d r.2) (Follows.refl _) fun _ _ e => by subst e; exact ⟨rfl, rfl⟩)
      fun _ _ e => ⟨e.1, by rw [e.2]; rfl⟩
  cases x with
  | batch => exact Follows.pure (tr_of c Fpr keys d rfl)
  | nonce => exact Follows.pure (tr_of c Fpr keys d rfl)
  | prepare => exact Follows.pure (tr_of c Fpr keys d rfl)
  | _ => exact key

theorem engine_follows (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M)
    (hn : Named c Fpr keys z st) (h₀ : ¬ Pass c Fpr keys W x (z, st))
    (h₁ : ¬ Pass c Fpr keys W x (shift c Fpr keys d (z, st))) :
    Follows Dead (Tr c Fpr keys d)
      (engine (hk c W a s piece Fpr keys) a.2 c piece x (z, shiftRand c (dirs c Fpr keys z.names) d st))
      (engine (hk c W a s piece Fpr keys) a.2 c piece x (z, st)) := by
  have same : ∀ {α : Type} (y : α), Follows (Q := W.Q ⊕ Call F M) (R := Two W.R (Call.Reply F M)) Dead (Tr c Fpr keys d)
      (pure (y, z, shiftRand c (dirs c Fpr keys z.names) d st)) (pure (y, z, st)) :=
    fun y => Follows.pure (tr_of c Fpr keys d rfl)
  rcases x with y | x
  · simp only [engine]
    refine ora_bind c Fpr keys W a s piece y _ st fun r => ?_
    rcases y with y | y
    · exact Follows.pure (tr_of c Fpr keys d (names_keyCheck ..))
    cases y with
    | sid rq =>
      by_cases hl : (z.named rq r).slips = []
      · rw [shift_named c Fpr keys hn.held hl]
        exact Follows.pure (tr_of c Fpr keys d (names_keyCheck ..))
      · refine Follows.dead ?_ _
        exact dead_slip _ hl
    | _ => exact Follows.pure (tr_of c Fpr keys d (names_keyCheck ..))
  cases x with
  | start plan =>
    simp only [engine]
    refine Follows.ite (fun _ => Follows.seq _ fun n => Follows.pure (tr_of c Fpr keys d ?_)) fun _ => same _
    exact names_slip ..
  | join plan n₁ =>
    simp only [engine]
    refine Follows.ite (fun _ => Follows.seq _ fun n => ?_) fun _ => same _
    refine ora_bind c Fpr keys W a s piece _ _ st fun sd => ?_
    dsimp only
    by_cases hl : ((z.slip .fresh (∃ r ∈ z.runs, r.own = n)).named ⟨plan, n₁, n⟩ sd).slips = []
    · have := shift_named c Fpr keys (z := z.slip .fresh (∃ r ∈ z.runs, r.own = n))
        (by intro p sd h; rw [names_slip, read_slip]; exact hn.held p sd h) hl d
      rw [names_slip] at this
      rw [this]
      refine Follows.bind (read_follows c Fpr keys W a s piece d _ _ sd _ _) ?_
      rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
      exact Follows.pure (tr_of c Fpr keys d n)
    · refine Follows.dead ?_ _
      exact lv_bind (read_dead c Fpr keys W a s piece _ sd hl _) fun _ h => h
  | adopt i n₂ =>
    simp only [engine]
    cases z.runs[i]? with
    | none => exact same _
    | some r =>
    refine Follows.ite (fun _ => ?_) fun _ => same _
    refine ora_bind c Fpr keys W a s piece _ _ st fun sd => ?_
    dsimp only
    by_cases hl : (z.named ⟨r.plan, r.own, n₂⟩ sd).slips = []
    · rw [shift_named c Fpr keys hn.held hl d]
      refine Follows.bind (read_follows c Fpr keys W a s piece d _ _ sd _ _) ?_
      rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
      exact Follows.pure (tr_of c Fpr keys d n)
    · refine Follows.dead ?_ _
      exact lv_bind (read_dead c Fpr keys W a s piece _ sd hl _) fun _ h => h
  | deal rq t₁ t₂ =>
    simp only [engine]
    refine Follows.ite (fun _ => ?_) fun _ => same _
    refine ora_bind c Fpr keys W a s piece _ _ st fun sd => ?_
    dsimp only
    by_cases hl : (z.named rq sd).slips = []
    · rw [shift_named c Fpr keys hn.held hl d]
      refine Follows.bind (read_follows c Fpr keys W a s piece d _ _ sd _ _) ?_
      rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
      dsimp only at k g e n ⊢
      refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d n)
      have hX := named_fits c Fpr keys hl
      have := dealer_rekey a.2 rq sd (seed 0) (seed 1) (κ 0) (κ 1) (keyPieceAt piece rq.plan.roles 0)
        (keyPieceAt piece rq.plan.roles 1) (by rw [k]; exact coinTags_shift c Fpr keys hX 0 (e 1) _)
        (by rw [k]; exact coinTags_shift c Fpr keys hX 1 (e 0) _)
      unfold rekeyAll
      rw [this]
      refine run_bind c Fpr keys W a s piece _ _ t fun out => ?_
      exact Follows.pure (tr_of c Fpr keys d n)
    · refine Follows.dead (lv_bind (read_dead c Fpr keys W a s piece _ sd hl _) fun _ h => ?_) _
      exact lv_ite (fun _ => lv_seq _ fun _ => h) fun _ => h
  | part i x mac => exact part_follows c Fpr keys W a s piece d i x mac z st
  | body i b =>
    simp only [engine]
    cases hr : z.runs[i]? with
    | none => exact same _
    | some r =>
    dsimp only
    cases hq : r.request with
    | none => exact same _
    | some rq =>
    refine Follows.ite (fun ha => ?_) fun _ => same _
    refine takeBody_follows c Fpr keys W a s piece d z st i r b fun rq' sd hq' hs st' v g hv y hy => ?_
    rw [hq] at hq'; cases hq'
    have hm := List.mem_of_getElem? hr
    have hv' := hn.seed c Fpr keys hm hq hs ha g hv
    have hit : Hit c (rq.plan.roles (lacking (pieceOf r.me))) := by rw [lacking_pieceOf]; exact (hit_iff c _ _).2 ha
    by_cases hx : y.1 = coinsOf c Fpr keys rq sd r.me (nextPlace r.st)
    · simp only [TagHolds, shiftKeys, if_pos hit, hn.fits c Fpr keys hm hq hs, ← hx]
      rw [show ∀ a b e x : F.E, (a + e) * x + (b - e * x) = a * x + b from fun _ _ _ _ => by ring]
    · refine iff_of_false (fun ht => h₁ ⟨r, rq, sd, shiftSeed c (dirs c Fpr keys z.names) d c.party sd v, y, hr, hq, hs, ha,
        ?_, hy, hx, ?_⟩) fun ht => h₀ ⟨r, rq, sd, v, y, hr, hq, hs, ha, hv', hy, hx, ht⟩
      · simp only [shift, shiftRand, hv', Option.map_some]
      · rw [hit.2] at ht; exact ht
  | relay i =>
    simp only [engine]
    cases hr : z.runs[i]? with
    | none => exact same _
    | some r =>
    dsimp only
    cases hq : r.request with
    | none => exact same _
    | some rq =>
    cases r.sid with
    | none => exact same _
    | some sd =>
    refine Follows.ite (fun _ => same _) fun ha => ?_
    cases z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd with
    | none => exact same _
    | some r' =>
    dsimp only
    cases r'.st.mine[r.st.theirs.length]? with
    | none => exact same _
    | some b =>
    refine Follows.ite (fun _ => ?_) fun _ => Follows.pure (tr_of c Fpr keys d (names_failRun ..))
    refine takeBody_follows c Fpr keys W a s piece d z st i r b fun rq' sd hq' hs st' v g hv y hy => ?_
    rw [hq] at hq'; cases hq'
    rw [shiftKeys_miss]
    rw [lacking_pieceOf]; exact fun h => ha ((hit_iff c _ _).1 h)
  | sign x => exact sign_follows c Fpr keys W a s piece d x z st
  | spoil i =>
    simp only [engine]
    cases z.runs[i]? with
    | none => exact same _
    | some r => exact Follows.ite (fun _ => Follows.pure (tr_of c Fpr keys d (names_failRun ..))) fun _ => same _
  | view i => exact same _
  | onlineKey i =>
    simp only [engine]
    cases z.runs[i]? with
    | none => exact same _
    | some r =>
    dsimp only
    cases r.request with
    | none => exact same _
    | some rq =>
    cases r.sid with
    | none => exact same _
    | some sd =>
    refine Follows.bind (read_follows c Fpr keys W a s piece d _ rq sd z st) ?_
    rintro _ ⟨seed, z₁, t⟩ ⟨κ, rfl, k, g, e, n⟩
    exact Follows.pure (tr_of c Fpr keys d n)
end Steps
end Nunatak.Engine.Coin
