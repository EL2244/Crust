import Nunatak.Engine.Proof.Wire.Natural
/-! # The chain of games, from random seeds and pads to the ideal link -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} [EarlyRule] (c : Corruption) (C : Code F M L)
  (Fw : PairKey → Sid → Record F M L) {υ α β : Type}

/-- What the first stage fixes: the public matrix, the key, and the forger's names and state. -/
abbrev First (B : Forger F M W) := (Rho × Mat) × Pair × (Party → ModPair) × (Party → PairKey) × B.σ
/-- The first stage. -/
def first (B : Forger F M W) : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (First B) := do
  let a ← W.matrix.via fun y => call (Sum.inl y); let s ← sample Stock.key
  let r ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  pure (a, s, update r.1 c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, r.1 p), r.2.1, r.2.2)
/-- The last stage, with a further event `f` that counts as a win. -/
def last (strong : Bool) (a : Rho × Mat) (s : Pair) (o : Bytes × Sig) (u : U F M) (f : Prop) :
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) Prop := do
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) o.1 o.2).via fun y => call (Sum.inl y)
  pure ((ok ∧ if strong then (o.1, some o.2) ∉ u.2.proto.log else o.1 ∉ u.2.proto.log.map Prod.fst) ∨ Bad u.1 ∨ f)
/-- The first states. -/
abbrev start : U F M := (RState.init F M, RandState.init)
/-- The second and last stages of the byte game with random seeds and pads. -/
def byteStage (strong : Bool) (B : Forger F M W) (p : First B) : P₂ W F M L Prop :=
  (B.rest p.2.2.2.2).serve (host C (randomOn c Fw lift₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1) hash₂ (padOf c Fw p.2.2.2.1) p.1.2 c p.2.2.1)
    (start, False) >>= fun r => (last strong p.1 p.2.1 r.1 r.2.1 r.2.2).via lift₂
/-- The same for a game between. -/
def midStage (recv : U F M → View F → Bytes → P₂ W F M L Unit) (send : U F M → View F → Body F → P₂ W F M L Bytes) (strong : Bool) (B : Forger F M W) (p : First B) : P₂ W F M L Prop :=
  (B.rest p.2.2.2.2).serve (mid C c Fw p.1 p.2.1 p.2.2.1 p.2.2.2.1 recv send) (fun _ => none, start) >>= fun r =>
    (last strong p.1 p.2.1 r.1 r.2.2 False).via lift₂
theorem playOn_eq (strong : Bool) (B : Forger F M W) : playOn c C Fw (randomOn c Fw lift₂) lift₂ hash₂ pad₂ strong B =
    (first c B).via lift₂ >>= byteStage c C Fw strong B := by
  simp only [playOn, first, byteStage, last, via_bind, via_via, via_call, via_sample, via_pure, bind_assoc, pure_bind]
  rfl
theorem randGame_eq (strong : Bool) (B : Forger F M W) : randGame W c (seeds Fw) strong false (toLink c C Fw B) =
    aside (ν F M) (first c B >>= fun p => ((toLink c C Fw B).rest (p.2.2.2.1, p.2.2.2.2)).serve
      (eng c Fw p.1 p.2.1 p.2.2.1 p.2.2.2.1) start >>= fun r => last strong p.1 p.2.1 r.1 r.2 False) := by
  simp only [randGame, first, last, toLink, via_bind, via_pure, bind_assoc, pure_bind, or_false, Bool.false_eq_true, if_false]
variable {g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)}
omit [EarlyRule] in
theorem val_lift (p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) β) (f : β → P₂ W F M L α) (TP TH e φ) :
    val (base L g) (p.via lift₂ >>= f) (TP, TH, e) φ = mean (lawWith g p e) fun r => val (base L g) (f r.1) (TP, TH, r.2) φ := by
  unfold val; rw [law_lift, mean_bind]
omit [EarlyRule] in
theorem val_lift' (p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) α) (TP TH e φ) :
    val (base L g) (p.via lift₂) (TP, TH, e) φ = val g p e φ := by
  rw [← bind_pure (p.via lift₂), val_lift]; simp only [val_pure]; rfl
omit [EarlyRule] in
theorem val_stage {X Q σ γ : Type} {R : X → Type} {R' : Q → Type} {τ : Type} (G : (y : Q) → τ → PMF (R' y × τ)) (p : Prog X R γ)
    (k : (x : X) → σ → Prog Q R' (R x × σ)) (s : σ) (f : γ × σ → Prog Q R' α) (t φ) :
    val G (p.serve k s >>= f) t φ = mean (lawWith (under G k) p (s, t)) fun r => val G (f (r.1, r.2.1)) r.2.2 φ := by
  rw [val_seq, mean_lawWith_serve]
omit [EarlyRule] in
theorem last_bad (strong a s o) {u : U F M} (b : u.1.slips ≠ []) (f t) :
    val (base L g) ((last (W := W) strong a s o u f).via lift₂) t ind = 1 :=
  le_antisymm (val_le_one _ _ ind_le_one) (le_mean _ fun r hr => (ind_pos (lawWith_leaves (P := id)
    (leaves_via (by unfold last; exact leaves_any _ fun _ => Or.inr (Or.inl b)) _) _ r hr)).ge)
omit [EarlyRule] in
theorem good_start (keys) : Good C c (seeds Fw) keys (RState.init F M) RandState.init :=
  ⟨fun _ h => by simp [RState.init] at h, fun _ => ⟨⟨fun _ h => by simp [RState.init] at h,
    ⟨fun _ h => by simp [RandState.init] at h, fun _ h => by simp [RandState.init] at h, fun _ _ h => by simp [RandState.init] at h⟩,
    List.nodup_nil, fun _ h => by simp [RState.init] at h⟩, fun _ _ _ _ h => by simp [RState.init] at h,
    fun _ h => by simp [RState.init] at h⟩⟩
theorem mac_stage (strong : Bool) (B : Forger F M W) (p : First B) {n : ℕ} (hn : (B.rest p.2.2.2.2).Spent linkCost n) (e : υ) :
    val (base L g) (byteStage c C Fw strong B p) (fun _ => none, fun _ => none, e) ind ≤
      val (base L g) (midStage c C Fw (recvReal C) (sendReal C) strong B p) (fun _ => none, fun _ => none, e) ind +
        n * (1 / 2 ^ 256) := by
  obtain ⟨a, s, piece, keys, x⟩ := p
  rw [byteStage, midStage, val_stage, val_stage]
  have run := run_until (Inv := fun _ => MacInv C c Fw keys) (Bad := Slipped C c Fw keys) (c := linkCost) (δ := 1 / 2 ^ 256)
    (mid_stays (a := a) (s := s) (piece := piece) (base L g) (recvReal C) (sendReal C))
    (fun x t t' _ _ i l => mac_step (randomOn_lifts c Fw a s piece keys) x t t' i l) hn
    (s := ((start, False), fun _ => none, fun _ => none, e)) (t := ((fun _ => none, start), fun _ => none, fun _ => none, e))
    (.inr ⟨rfl, rfl, id, good_start c C Fw keys, ⟨fun _ _ _ _ h => by simp [vw, RState.init] at h, fun _ _ _ h => absurd rfl h,
      fun _ _ _ h => absurd rfl h⟩⟩)
  refine (run _ _ (fun _ => val_le_one _ _ ind_le_one) fun r r' q => ?_).trans_eq (by rw [one_mul])
  rcases q with q | ⟨q1, -, q2, q3, q4, -⟩
  · rw [last_bad _ _ _ _ q.2]; exact val_le_one _ _ ind_le_one
  · rw [q1, q2, q3, eq_false q4]
theorem pad_stage (strong : Bool) (B : Forger F M W) (p : First B) {N : ℕ} (hn : (B.rest p.2.2.2.2).Spent nameCost N) (e : υ) :
    val (base L g) (midStage c C Fw recvNone (sendReal C) strong B p) (fun _ => none, fun _ => none, e) ind ≤
      val (base L g) (midStage c C Fw recvNone (sendGhost C) strong B p) (fun _ => none, fun _ => none, e) ind +
        N * (N / 2 ^ 512) := by
  obtain ⟨a, s, piece, keys, x⟩ := p
  rw [midStage, midStage, val_stage, val_stage]
  have run := run_until (Inv := PadInv C c Fw keys N) (Bad := Slipped C c Fw keys) (c := nameCost) (δ := N / 2 ^ 512)
    (mid_stays (a := a) (s := s) (piece := piece) (base L g) recvNone (sendGhost C))
    (fun x t t' n h i _ => pad_step x t t' n h i) hn
    (s := ((fun _ => none, start), fun _ => none, fun _ => none, e)) (t := ((fun _ => none, start), fun _ => none, fun _ => none, e))
    (.inr ⟨rfl, rfl, good_start c C Fw keys, fun _ _ _ _ h => absurd rfl h, ⟨fun _ _ _ _ _ h => (by cases h), by simp [given']⟩⟩)
  refine (run _ _ (fun _ => val_le_one _ _ ind_le_one) fun r r' q => ?_).trans_eq (by rw [one_mul])
  rcases q with q | ⟨q1, -, q2, q3, -⟩
  · rw [last_bad _ _ _ _ q.2]; exact val_le_one _ _ ind_le_one
  · obtain ⟨o, t, TP, TH, u⟩ := r
    obtain ⟨o', t', TP', x'⟩ := r'
    cases q1; cases q2; cases q3
    rw [val_lift', val_lift']
theorem blind_stage {recv recv' send send'} (hr : ∀ u v x, Blind (base L g) (recv u v x) (recv' u v x))
    (hs : ∀ u v b, Blind (base L g) (send u v b) (send' u v b)) (strong : Bool) (B : Forger F M W) (p : First B) (t φ) :
    val (base L g) (midStage c C Fw recv send strong B p) t φ = val (base L g) (midStage c C Fw recv' send' strong B p) t φ :=
  Blind.serve (blind_mid C c Fw _ _ _ _ hr hs) _ _ _ _ t φ
/-- The link's oracles below the engine, or aside above it. -/
theorem val_below (a s piece keys) (p : LinkProg W F M α) (k : α × U F M → Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) β)
    (u : U F M) (TP TH e φ) :
    val (base L g) (p.serve (below c Fw a s piece keys) u >>= fun r => (k r).via lift₂) (TP, TH, e) φ =
      val g ((Prod.fst <$> p.serve (keeps Hash.ν) TH).serve (eng c Fw a s piece keys) u >>= k) e φ := by
  induction p using Prog.induction_do generalizing u TH e with
  | hp a => exact val_lift' ..
  | hs γ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind, bind_assoc, val_draw]
    exact congrArg _ (funext fun b => ih b u TH e)
  | hc x f ih =>
    rcases x with y | y
    · simp only [serve_seq, serve_call, below, keeps, bind_map_left, map_bind, bind_assoc, eng₂]
      rw [val_lift, val_seq]
      exact congrArg _ (funext fun r => ih _ _ _ _)
    · simp only [serve_seq, serve_call, below, keeps, bind_map_left, map_bind, bind_assoc]
      unfold val; rw [law_hash, mean_bind]
      rcases h : TH y with _ | v
      · rw [ro_none _ h, mean_map]
        dsimp only
        rw [serve_map, serve_sample, Functor.map_map, bind_map_left, mean_lawWith_sample_seq]
        exact congrArg _ (funext fun v => ih _ _ _ _)
      · rw [ro_some _ h, mean_pure]; exact ih _ _ _ _
theorem link_stage {g : (y : W.Q) → υ → PMF (W.R y × υ)} (strong : Bool) (B : Forger F M W) (p : First B) (e) :
    val (base L (both g (ν F M))) (midStage c C Fw recvNone (sendIdeal C) strong B p) (fun _ => none, fun _ => none, e) ind =
      val (both g (ν F M)) (((toLink c C Fw B).rest (p.2.2.2.1, p.2.2.2.2)).serve (eng c Fw p.1 p.2.1 p.2.2.1 p.2.2.2.1) start >>=
        fun r => last strong p.1 p.2.1 r.1 r.2 False) e ind := by
  obtain ⟨a, s, piece, keys, x⟩ := p
  refine .trans ?_ (val_below c Fw a s piece keys (Prod.fst <$> (B.rest x).serve (layer c C Fw keys) fun _ => none) _ start
    (fun _ => none) (fun _ => none) e ind)
  rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
  exact (Blind.serve (fun x t => below_layer C c Fw a s piece keys x t.1 t.2) _ _ _ _ _ _).symm
omit [EarlyRule] in
theorem spent_two {Q : Type} {R : Q → Type} {o o' : Q → Bool} {k : Q → ℕ} (hk : ∀ x, k x = (o' x).toNat + 2 * (o x).toNat)
    {p : Prog Q R α} {n q : ℕ} (h : p.Calls o n) (h' : p.Calls o' q) : p.Spent k (q + 2 * n) := by
  induction p generalizing n q with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih =>
    have := h.1; have := h'.1
    refine ⟨by rw [hk]; omega, fun r => ?_⟩
    rw [show q + 2 * n - k x = (q - (o' x).toNat) + 2 * (n - (o x).toNat) by rw [hk]; omega]
    exact ih r (h.2 r) (h'.2 r)
/-- **The chain.** -/
theorem chain {g : (y : W.Q) → υ → PMF (W.R y × υ)} (strong : Bool) (B : Forger F M W) {n q : ℕ} (h : B.Counts n q) (u : υ) :
    val (base L (both g (ν F M))) (playOn c C Fw (randomOn c Fw lift₂) lift₂ hash₂ pad₂ strong B)
        (fun _ => none, fun _ => none, fun _ => none, u) ind ≤
      val g (randGame W c (seeds Fw) strong false (toLink c C Fw B)) u ind +
        (n * (1 / 2 ^ 256) + (q + 2 * n : ℕ) * ((q + 2 * n : ℕ) / 2 ^ 512)) := by
  rw [playOn_eq, randGame_eq, aside, val_aside, val_lift, val_seq, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  have h1 : (B.rest r.1.2.2.2.2).Spent linkCost n := by
    convert Prog.Spent.of_calls (h _).1 using 2 with x
    rcases x with _ | _ | _ | _ | _ <;> rfl
  have h2 : (B.rest r.1.2.2.2.2).Spent nameCost (q + 2 * n) := spent_two (fun x => by
    rcases x with _ | (_ | _) | _ | _ | _ <;> rfl) (h _).1 (h _).2
  refine (mac_stage c C Fw strong B r.1 h1 r.2).trans ?_
  rw [blind_stage c C Fw (blind_recv C) (fun _ _ _ => .refl _), ← link_stage,
    ← blind_stage c C Fw (fun _ _ _ => .refl _) (blind_send C), add_comm (n * _ : ℝ≥0∞), ← add_assoc]
  gcongr
  exact pad_stage c C Fw strong B r.1 h2 r.2
end Nunatak.Engine.Wire
