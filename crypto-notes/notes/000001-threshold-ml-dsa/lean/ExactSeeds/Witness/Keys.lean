import ExactSeeds.Proof.KeysReduce
/-! # Witnesses: the game on many keys can be won, the factor and the count of runs are needed, and the cap is reached

Under a hash that repeats the first byte of its input, the verifier accepts a signature that depends on the first byte of the seed
alone. A forger that starts two runs of key generation wins with it under the second key. If the reduction plants its key in
the first run, the same signature may fail. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Function Common Protocol Keys Proof.ManyKeys
namespace ManyKeys

section Tools
variable {Q α β : Type} {R : Q → Type} (E : Env Q R)
theorem pr_one {p : Prog Q R Prop} (h : Leaves (fun P : Prop => P) p) : E.Pr p = 1 := by
  rw [Env.pr_eq_mean, mean_congr _ (g' := fun _ => 1) fun s _ => (mean_congr _ (g' := fun _ => 1) fun r hr =>
    ind_pos (lawWith_leaves h s r hr)).trans (mean_const _ _), mean_const, ENNReal.toReal_one]
theorem pr_lt_one {p : Prog Q R Prop} (h : False ∈ (E.law p).support) : E.Pr p < 1 := by
  refine (E.pr_le_one p).lt_of_ne fun e => ?_
  rw [(PMF.apply_eq_one_iff _ _).1 ((ENNReal.toReal_eq_one_iff _).1 e)] at h
  simp at h
theorem reach_draw {l : PMF β} {k : β → Prog Q R α} {a : α} (b : β) (hb : b ∈ l.support)
    (h : a ∈ (E.law (k b)).support) : a ∈ (E.law (.draw l k)).support := by
  rw [Prog.draw_eq, Env.law_sample_seq, PMF.mem_support_bind_iff]; exact ⟨b, hb, h⟩
theorem calls_step {Q' σ : Type} {R' : Q' → Type} {o : Q → Bool} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {x : Q'}
    {k : R' x → Prog Q' R' α} {s s' : σ} {a : R' x} {n : ℕ} (e : h x s = pure (a, s'))
    (c : ((Prog.ask x k).serve h s).Calls o n) : ((k a).serve h s').Calls o n := by
  rw [Prog.serve, e] at c; exact c
end Tools

/-- The hash that repeats the first byte of its input. -/
def byFirst : Bytes → Out := fun x _ => x.headD 0
/-- The signature for seeds whose first byte is `b`. -/
def sigOf (b : Fin 256) : Sig := ⟨take 48 fun _ => b, 0, fun _ => false⟩
theorem byFirst_take (b : Fin 256) (m : ℕ) (l : Bytes) : byFirst (take (m + 1) (fun _ => b) ++ l) = fun _ => b := by
  rw [take, List.ofFn_const, List.take_replicate, show min (m + 1) 256 = min m 255 + 1 by omega]; rfl
theorem byFirst_encode (pk : PK) : byFirst pk.encode = fun _ => pk.rho 0 := by
  funext _; simp [byFirst, PK.encode_form, List.ofFn_succ]
theorem accepts_sigOf (e : Rho → Mat) (pk : PK) (m : Bytes) (b : Fin 256) :
    accepts (World.plain byFirst e).hash 55 pk m (sigOf b) = pure (b = pk.rho 0) := by
  show Prog.ret ((size (centred (0 : Vec 5 Fq)) < 524288 - 196 ∧ (sigOf b).ct =
    take 48 (byFirst (take 64 (byFirst (take 64 (byFirst pk.encode) ++ m)) ++ _))) ∧ weight (sigOf b).h ≤ 55) = .ret _
  rw [byFirst_encode, byFirst_take, byFirst_take]
  congr 1
  have z : size (centred (0 : Vec 5 Fq)) = 0 := by simp [size, centred]
  refine propext ⟨fun h => ?_, fun h => ⟨⟨by omega, by rw [← h]; rfl⟩, by simp [weight, sigOf]⟩⟩
  have := congrArg (fun x => byFirst (x ++ []) 0) h.1.2
  simpa only [sigOf, byFirst_take] using this

variable (W : World) (Γ : Profile) (ρ : Rule)
/-- One ask to the keys. -/
def keyAsk (x : KeyAsk Γ ρ) : Prog (W.Q ⊕ KeyAsk Γ ρ) (Two W.R fun _ => KeyAnswer ρ) (KeyAnswer ρ) :=
  call (R := Two W.R fun _ : KeyAsk Γ ρ => KeyAnswer ρ) (Sum.inr x)
/-- The first byte of the seed that an answer shows. -/
def firstByte : KeyAnswer ρ → Fin 256 | .key pk => pk.1.1 0 | _ => 0
/-- The forger that starts two runs, lets the second key be stored, and signs under it. -/
def second : Keys.Forger W Γ ρ := do
  let _ ← keyAsk W Γ ρ .generate
  let y ← keyAsk W Γ ρ .generate
  let _ ← keyAsk W Γ ρ (.store 1)
  pure (1, [], sigOf (firstByte ρ y))
theorem second_generates : Generates W Γ ρ (second W Γ ρ) 2 :=
  ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
variable (e : Rho → Mat) (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool)
theorem second_wins : (World.plain byFirst e).Pr (Keys.game _ Γ ρ C cap strong (second _ Γ ρ)) = 1 := by
  rw [keysGame_eq]
  refine pr_one _ fun rho s rho' s' => ?_
  show Leaves _ (wins _ strong (rho', e rho') s' (State.start (Held.empty ρ)) [] (sigOf (rho' 0)))
  unfold wins
  rw [accepts_sigOf]
  exact ⟨rfl, by cases strong <;> simp [State.start]⟩
theorem guess_misses (n : ℕ) :
    (World.plain byFirst e).Pr (Protocol.game _ Γ ρ C cap strong (guess _ Γ ρ C cap n (second _ Γ ρ))) < 1 := by
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  rw [guessGame_eq]
  refine pr_lt_one _ (reach_draw _ (0 : Rho) (PMF.mem_support_uniformOfFintype _) (reach_draw _ s hs
    (reach_draw _ (⟨0, n.succ_pos⟩ : Fin (n + 1)) (PMF.mem_support_uniformOfFintype _)
      (reach_draw _ (1 : Rho) (PMF.mem_support_uniformOfFintype _) (reach_draw _ s hs ?_)))))
  show False ∈ (Env.law _ (wins (Γ := Γ) _ strong (0, e 0) s (State.start (Held.empty ρ)) [] (sigOf 1))).support
  unfold wins
  rw [accepts_sigOf, pure_bind, Env.law_pure]
  simp [PK.of]

/-- Three holders, of which one may be corrupt. All prepare and are online, and two approve. -/
def three : Profile := ⟨3, 1, 3, 3, 2, design, false, true, false, false, false, fun O _ P => O ⊆ P⟩
theorem three_valid : three.Valid where
  online := by decide
  approvers := by decide
  meet := by decide
  fast := by decide
  approval := by decide
  late := by decide
  opens O k := ⟨Finset.Subset.refl O, fun P _ P' _ c h h' =>
    lt_of_lt_of_le (by rw [c]; decide) (Finset.card_le_card (Finset.subset_inter h h'))⟩
  small := by decide
/-- A rule with no hidden coins. -/
def plainRule : Rule := ⟨Unit, Unit, fun _ _ => .pure (), fun _ _ _ _ => (none, none), fun _ _ _ _ _ => 0⟩
/-- A batch of all three holders, with one attempt on new parts and one gate. -/
def oneBatch : BatchReq 3 := ⟨Finset.univ, none, 1, 1, 1, [((0, 0), (0, 0))]⟩
/-- The forger that names this batch, lets both honest holders join and lets it go on. -/
def opener (z : ρ.Z) : Protocol.Forger W three ρ := fun _ =>
  let put (x : Ask 3 ρ) := call (R := Two W.R fun _ : Ask 3 ρ => Answer ρ) (Sum.inr x)
  put (.name oneBatch) >>= fun _ => put (.join 1 0) >>= fun _ => put (.join 2 0) >>= fun _ => put (.go 0 z 0) >>= fun _ =>
    pure ([], sigOf 0)
theorem mayJoin {τ : Type} (st : State 3 τ) (i : Fin 3) (h : (st.party i).joined 0 = none) :
    MayJoin three st i 0 oneBatch := by
  refine ⟨Finset.mem_univ _, rfl, h, rfl, fun k => ?_⟩
  cases k <;> simp [partsOf, newOf, oneBatch]
section Host
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ}
  {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
  {st : State Γ.N τ} {b : ℕ} {B : Batch Γ.N}
theorem host_join {i : Fin Γ.N} (hb : st.batches[b]? = some B) (hi : i ∉ C) (may : MayJoin Γ st i b B.req) :
    ∃ st' : State Γ.N τ, host Γ ρ C cap up hash pk val (.inr (.join i b)) st = pure (.done, st') ∧ st'.batches = st.batches ∧
      st'.count = st.count ∧ ∀ j, (st'.party j).joined b = if j = i then some true else (st.party j).joined b := by
  unfold host; dsimp only
  rw [hb]; dsimp only
  refine ⟨_, if_pos ⟨hi, may⟩, rfl, rfl, fun j => ?_⟩
  by_cases e : j = i <;> simp [e]
theorem host_go {z : ρ.Z} (hb : st.batches[b]? = some B) (h₁ : B.going = false) (h₂ : B.req.prep.card = Γ.M)
    (h₃ : ∀ j ∈ B.req.prep, j ∉ C → (st.party j).joined b ≠ none) (h₄ : st.count + B.req.attempts.length ≤ cap) :
    ∃ k, host Γ ρ C cap up hash pk val (.inr (.go b z 0)) st = val.go b B.req z 0 st.values >>= k := by
  unfold host; dsimp only
  rw [hb]; dsimp only
  exact ⟨_, if_pos ⟨h₁, h₂, h₃, h₄, fun _ _ => ⟨le_rfl, by simp⟩⟩⟩
end Host
end ManyKeys
open ManyKeys

/-- Witness: a forger that starts two runs of key generation meets the premise on runs, and under a hash that repeats the first byte
of its input it wins both games on many keys for certain. -/
theorem keys_won (e : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool) :
    Generates _ Γ ρ (second (.plain byFirst e) Γ ρ) 2 ∧
      (World.plain byFirst e).Pr (Keys.game _ Γ ρ C cap strong (second _ Γ ρ)) = 1 :=
  ⟨second_generates .., second_wins ..⟩
/-- Control: the reduction from many keys to one fails without its factor. -/
theorem keys_factor_needed : ¬ ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (cap n : ℕ) (strong : Bool) (B : Keys.Forger (.plain H expandA) Γ ρ), Generates _ Γ ρ B (n + 1) →
    let W : World := .plain H expandA
    W.Pr (Keys.game W Γ ρ C cap strong B) ≤ W.Pr (Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B)) := fun h => by
  have := h byFirst 0 three plainRule ∅ 0 1 false _ (second_generates ..)
  exact absurd ((second_wins ..).ge.trans this) (not_le.2 (guess_misses ..))
/-- Control: it fails without the bound on the runs of key generation. -/
theorem keys_runs_needed : ¬ ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N))
    (cap n : ℕ) (strong : Bool) (B : Keys.Forger (.plain H expandA) Γ ρ),
    let W : World := .plain H expandA
    W.Pr (Keys.game W Γ ρ C cap strong B) ≤ (n + 1) * W.Pr (Protocol.game W Γ ρ C cap strong (guess W Γ ρ C cap n B)) := fun h => by
  have := h byFirst 0 three plainRule ∅ 0 0 false (second ..)
  simp only [Nat.cast_zero, zero_add, one_mul] at this
  exact absurd ((second_wins ..).ge.trans this) (not_le.2 (guess_misses ..))
/-- Control: a forger that spoils a run of key generation sees its key, and never wins under it, whatever it does next. -/
theorem keys_spoiled_loses (W : World) (Γ : Profile) (ρ : Rule) (C : Finset (Fin Γ.N)) (cap : ℕ) (strong : Bool)
    (rest : KeyAnswer ρ → KeyAnswer ρ → Prog (W.Q ⊕ KeyAsk Γ ρ) (Two W.R fun _ => KeyAnswer ρ) (Bytes × Sig)) :
    W.Pr (Keys.game W Γ ρ C cap strong (keyAsk W Γ ρ .generate >>= fun x => keyAsk W Γ ρ (.spoil 0) >>= fun y =>
      (0, ·) <$> rest x y)) = 0 ∧
    ∀ a s st, own W Γ ρ C cap (.inr (.spoil 0)) [⟨a, s, none, st⟩] = pure (.secret s, [⟨a, s, some false, st⟩]) := by
  refine ⟨le_antisymm (W.env.pr_le_ofReal le_rfl ?_) (W.env.pr_nonneg _), fun _ _ _ => rfl⟩
  rw [keysGame_eq, Env.law_true, ENNReal.ofReal_zero]
  refine mean_le _ fun t _ => mean_le _ fun r hr => (ind_neg (lawWith_leaves (P := fun P : Prop => ¬ P) ?_ t r hr)).le
  simp only [keyAsk, serve_seq, serve_call, serve_map, bind_assoc, bind_map_left]
  unfold own; dsimp only
  simp only [bind_assoc, pure_bind]
  refine leaves_then _ fun a => leaves_then _ fun s => ?_
  show Leaves _ ((rest (.key (a, image a.2 s)) (.secret s)).serve (own W Γ ρ C cap)
    [⟨a, s, some false, State.start (Held.empty ρ)⟩] >>= fun r => final W strong ((0, r.1), r.2))
  refine leaves_seq (serve_spoiled (k := 0) _ rfl) fun r h => ?_
  unfold final; dsimp only; rw [h]; exact id
/-- Witness and control: the profile of three holders is valid, and with one corrupt holder a batch of one attempt goes on under a cap of
one. The online forger then starts an attempt, so the count of attempts cannot be lowered. -/
theorem cap_reached (W : World) (ρ : Rule) (z : ρ.Z) : three.Valid ∧
    ¬ Online.Starts W (toOnline W three ρ ({0} : Finset (Fin 3)) 1 (opener W ρ z)) 0 := by
  refine ⟨three_valid, fun h => ?_⟩
  let B : Batch three.N := ⟨oneBatch, false, false, false⟩
  let s₀ : State three.N (Sim ρ) := { State.start (Sim.empty ρ) with batches := [B] }
  have h := calls_step (s' := s₀) rfl (h 0).of_map
  obtain ⟨s₁, e₁, b₁, c₁, j₁⟩ := host_join (Γ := three) (i := (1 : Fin 3)) (C := ({0} : Finset (Fin 3))) (st := s₀) (b := 0) (B := B)
    rfl (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) (mayJoin _ _ rfl)
  have h := calls_step e₁ h
  obtain ⟨s₂, e₂, b₂, c₂, j₂⟩ := host_join (Γ := three) (i := (2 : Fin 3)) (C := ({0} : Finset (Fin 3))) (st := s₁) (b := 0) (B := B)
    (b₁ ▸ rfl) (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))) (mayJoin _ _ (j₁ _))
  have h := calls_step e₂ h
  obtain ⟨k, e₃⟩ := host_go (Γ := three) (C := ({0} : Finset (Fin 3))) (cap := 1) (z := z) (st := s₂) (b := 0) (B := B)
    (b₂ ▸ b₁ ▸ rfl) rfl rfl (fun j _ hj => by
      rw [j₂, j₁]
      have : ∀ j : Fin 3, j ∉ ({0} : Finset (Fin 3)) → j ≠ 2 → j = 1 := by decide
      split
      · nofun
      · split
        · nofun
        · exact absurd (this j hj ‹_›) ‹_›) (by rw [c₂, c₁]; exact le_rfl)
  have h : (Prog.bind (host three ρ _ 1 _ _ _ _ (.inr (.go 0 z 0)) s₂) _).Calls _ 0 := h
  rw [e₃] at h
  exact absurd h.1 (Nat.not_succ_le_zero 0)
end ExactSeeds.Witness
