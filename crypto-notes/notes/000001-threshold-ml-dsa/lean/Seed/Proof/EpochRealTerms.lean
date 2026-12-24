import Seed.Proof.EpochRealTermsCount
import Seed.Proof.PhasePoly
/-! # The session's terms, and counts of calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
open Session.Real (kPlay xPlay added collide toSigned unsign KCall SCall)
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {N B B' L : ℕ} {ε η η' γ : ℝ} {α β : Type}

/-! ## With ideal signatures the note stays false -/
/-- The answers in which vouch says false. -/
def Unforged : (x : w.SeedCall) → x.Reply w.Y w.Ss → Prop | .signed (.vouch ..), a => a = false | _, _ => True
def innerOk : (x : w.Inner) → x.Reply → Prop | .seed x, a => Unforged x a | _, _ => True
theorem front_unnoted (x : w.Call) (s : Option w.Run × Bool) (hs : s.2 = false) :
    Under innerOk (fun r => True ∧ r.2.2 = false) (front x s) := by
  rcases x with x | ⟨r, u⟩ | ⟨j, x, sg, g⟩ | ⟨t, sg⟩ | x | π | x
  · change Under _ _ (ite _ _ _)
    split
    · exact ⟨trivial, hs⟩
    · exact under_seq fun _ => under_seq fun _ => ⟨trivial, hs⟩
  · change Under _ _ (ite _ _ _)
    split
    · exact ⟨trivial, hs⟩
    refine under_seq fun _ => ?_
    split
    · exact ⟨trivial, hs⟩
    refine under_seq fun _ => ?_
    split
    · exact ⟨trivial, hs⟩
    · exact under_seq fun _ => under_seq fun _ => under_seq fun _ => ⟨trivial, hs⟩
  · rcases s with ⟨_ | r, n⟩
    · exact ⟨trivial, hs⟩
    · exact under_seq fun _ => under_seq fun _ => under_seq fun _ => ⟨trivial, hs⟩
  · rcases s with ⟨_ | r, n⟩
    · exact ⟨trivial, hs⟩
    refine under_seq fun vk => Under.bind (P := fun new : Zp → Bool => ∀ j, new j = false)
      ((under_mapM (D := fun _ b => b = false) (fun j => under_call _) _).map fun l hl j => ?_) fun new hn => ?_
    · cases e : l.find? (·.1 = j) with
      | none => rfl
      | some y => exact hl y (List.mem_of_find?_eq_some e)
    have e : (n || decide (∃ j ∈ parties r, new j = true)) = false := by simpa [hn] using hs
    dsimp only
    split
    · exact under_seq fun _ => ⟨trivial, e⟩
    · exact ⟨trivial, e⟩
  · change Under _ _ (ite _ _ _)
    split
    · exact ⟨trivial, hs⟩
    · exact (under_all (P := fun _ => True) _ fun _ => trivial).map fun _ _ => ⟨trivial, hs⟩
  · refine under_seq fun _ => ?_
    split
    · exact (under_all (P := fun _ => True) _ fun _ => trivial).map fun _ _ => ⟨trivial, hs⟩
    · exact ⟨trivial, hs⟩
  · exact (under_all (P := fun _ => True) _ fun _ => trivial).map fun _ _ => ⟨trivial, hs⟩
theorem toKem_quiet (own : Bool) (𝒜 : w.Adversary) :
    Under (fun _ _ => True) (fun o => o.1.2 = false) (toKem c own 𝒜) := by
  intro ψ
  have h1 : Under innerOk (fun o => o.2 = false) (inner 𝒜) :=
    (Under.serve (ok := fun _ _ => True) (P := fun _ => True) (I := fun s => s.2 = false) front_unnoted
      (under_all 𝒜 fun _ => trivial) rfl).map fun _ h => h.2
  have h2 : ∀ x, Under (fun | .inl y => Unforged y | .inr _ => fun _ => True) (fun o => o.2 = false) (both c x ψ 𝒜) :=
    fun x => (Under.serve (I := fun _ => True) (fun u s _ => by
      cases u with
      | seed y => exact (under_call _).map fun _ h => ⟨h, trivial⟩
      | _ => exact under_all _ fun _ => ⟨trivial, trivial⟩) h1 trivial).map fun _ h => h.1
  have h3 : Under Unforged (fun o => o.1.2 = false) (toSession c ψ own 𝒜) := fun x z g =>
    (Under.serve (I := fun _ => True) (fun u s _ => by
      rcases u with (y | _ | _ | _ | _ | _ | _) | y
      · cases y with
        | vouch => exact (under_call _).map fun _ h => ⟨h, trivial⟩
        | _ => exact under_all _ fun _ => ⟨trivial, trivial⟩
      all_goals exact under_all _ fun _ => ⟨trivial, trivial⟩) (h2 x) trivial).map fun _ h => h.1
  have h4 : Under (fun y => Unforged (.signed y)) (fun o => o.1.2 = false) (toSigned (toSession c ψ own 𝒜)) :=
    fun e => h3.via fun u => by
      cases u with
      | signed y => exact under_call y
      | _ => exact under_all _ fun _ => trivial
  exact fun sd => (Under.serve (I := fun _ => True) (fun y s _ => by
    cases y with
    | vouch => exact ⟨rfl, trivial⟩
    | _ => exact under_all _ fun _ => ⟨trivial, trivial⟩) h4 trivial).bind fun _ h => h.1

theorem added_map (real : Bool) (q n : ℕ) (𝒜 : Prog (KCall w.seed w.Dg) (KCall.Reply w.Y) α) (f : α → β) :
    added real w.kem N q n γ (f <$> 𝒜) = added real w.kem N q n γ 𝒜 := by
  have : ∀ l, Session.Real.toCca real w.kem l (f <$> 𝒜) = Session.Real.toCca real w.kem l 𝒜 := fun l => by
    funext ek y
    simp only [Session.Real.toCca, serve_map, bind_map_left]
  simp only [added, this]
theorem kPlay_map (real : Bool) (𝒜 : Prog (KCall w.seed w.Dg) (KCall.Reply w.Y) α) (f : α → β) (E) :
    kPlay real w.kem (f <$> 𝒜) E = kPlay real w.kem 𝒜 fun a => E (f a) := chance_map _ _ _ _ _

variable (hw : w.Ok N B B' L ε η η' γ) (𝒜 : w.Adversary) {q a a' n l m l' : ℕ} (hq : 𝒜.Calls (fun _ => true) q)
  (ha : 𝒜.Calls (· matches .seed (.signed (.round ..))) a)
  (hl : 𝒜.Calls (· matches .seed (.signed (.kem (.game (.hashWeigh ..))))) l)
include hw
theorem Ok.most (s) : #(w.p.committee s) ≤ N := (hw.seed.setup.2.1 s).2.1
theorem Ok.one : 1 ≤ N := by
  have := (hw.keys.keys (∅, 0, ∅) (Phase.low_const 0)).sizes
  omega
theorem added_nonneg (real : Bool) (q n : ℕ) (𝒜 : Prog (KCall w.seed w.Dg) (KCall.Reply w.Y) α) :
    0 ≤ added real w.kem N q n γ 𝒜 := by
  have h1 : 0 ≤ γ := le_trans (by unfold share; positivity)
    (hw.spread (w.kem.keygen (Classical.arbitrary _)).1 (Classical.arbitrary _))
  have h2 : 0 ≤ w.kem.fails := by unfold Kem.fails share; positivity
  unfold added
  positivity
/-- A mark on calls of the session's game that the simulators pass on one for one. -/
theorem toKem_some (own : Bool) (o : Session.Real.Call w.seed w.Dg → Bool) {o' : w.Call → Bool}
    (o₁ : SCall w.seed w.Dg (w.S × Zp × w.Root ⊕ w.O) w.Rn w.Sg → Bool) (h0 : ∀ y, o' (.seed y) = y.signed?.any o₁)
    (h1 : ∀ y, Own (.signed y) → o₁ y = false) (h2 : ∀ a, o₁ (.signSeed a) = false)
    (h3 : ∀ x, (∀ y, x = .game y → ∃ r i, y = .coins r i) → o₁ (.kem x) = false)
    (h4 : ∀ x, ¬ KCall.Bare (.game x) → o x = o₁ (.kem (.game x)))
    (h5 : ∀ π y y' s r, o (.round π y') = o₁ (.round π y s r))
    (h6 : ∀ t, o (.hash (.root t)) = false ∧ o (.fix t) = false) {k : ℕ} (hk : 𝒜.Calls o' k) :
    (toKem c own 𝒜).Calls (fun | .game x => o x | _ => false) k := by
  refine .sample_bind fun ψ => one_mul k ▸ Session.Real.unsign_calls _ (o := o₁) (c := 1) (fun y hy => ?_)
    (fun π y y' s r => by simp [h5 π y y' s r]) (fun t _ => by simp [h6]) (fun _ => Nat.zero_le _) (one_mul k ▸
      Session.Real.toSigned_calls (o := o₁) (o' := fun y => y.signed?.any o₁) 0 1 (fun _ => (one_mul _).ge)
        (fun a => by simp [h2]) (fun x hx => ?_) (fun _ => Nat.zero_le _)
        (session_some hw.most hw.one own (fun y hy => ?_) h0 hk))
  · cases y with
    | game x => simp [h4 x hy]
    | _ => exact Nat.zero_le _
  · rw [h3 x fun y e => ?_]
    · rfl
    subst e
    cases y <;> first | exact ⟨_, _, rfl⟩ | cases hx
  · cases y with
    | signed y => exact h1 y hy
    | _ => rfl
/-- The reductions for session keys and long-term keys ask for one signature a round or signing call at most. -/
theorem signing_calls (hq : 𝒜.Calls asks q) (ψ real own i) : (Session.Real.toEufAt (schemes (phaseKeys ψ)) w.hash real
    w.kem i (toSigned (toSession c ψ own 𝒜))).Calls (fun _ => true) (q + 1) := by
  have h := Session.Real.toSigned_calls (o := fun y => signs (.signed y)) (o' := signs) 0 1 (fun _ => (one_mul _).ge)
    (fun _ => le_rfl) (fun _ _ => le_rfl) (fun _ => Nat.zero_le _) (session_signs (κ := c) (ψ := ψ) hw.most hw.one own hq)
  have e : (Session.Real.toEuf (signing (phaseKeys ψ)) real w.kem i (toSigned (toSession c ψ own 𝒜))).Calls
      (fun _ => true) (q + 1) := by
    unfold Session.Real.toEuf Session.Real.forgeOn
    refine Prog.Calls.bind_le (Prog.Calls.call_one _) (fun key => Prog.Calls.sample_bind fun y => Prog.Calls.bind
      (Prog.Calls.serve (k := 1) (fun x st => ?_) h _) fun _ => Prog.Calls.pure _ 0) (by omega)
    unfold Session.Real.forger
    dsimp only
    split
    · exact Prog.Calls.pure _ _
    · rename_i r hr
      refine Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.ite (Prog.Calls.pure _ _)
        ((Prog.Calls.call_one _).map.mono ?_))
      cases x <;> first | exact le_rfl | cases hr
  unfold Session.Real.toEufAt Sig.onDigests
  exact Prog.Calls.map (one_mul (q + 1) ▸ Prog.Calls.via (k := 1) (fun x => by
    cases x <;> exact Prog.Calls.call_one _) e)
include hq
theorem open_calls (seeds : Bool) (h1 : 𝒜.Calls (· matches .round ..) a')
    (h2 : 𝒜.Calls (· matches .look (.hashWeigh ..)) l') :
    (toOpen seeds 𝒜).Calls (· matches .play _) ((3 * N + 1) * q) ∧
      (toOpen seeds 𝒜).Calls (· matches .play (.act (.round ..))) a' ∧
      (toOpen seeds 𝒜).Calls (· matches .play (.hashWeigh ..)) l' := by
  refine ⟨open_all hw.most hw.one seeds hq, open_rounds hw.most hw.one seeds h1,
    toOpen_calls (· matches .hashWeigh ..) (fun x => ?_) (fun _ _ => rfl) (fun _ => rfl) seeds (one_mul l' ▸
      costs_inner (a := 0) (b := 0) (c := 0) (e := 0) (k := 1)
        (d := fun x => (x matches .look (.hashWeigh ..)).toNat) ⟨fun _ _ => le_rfl, fun _ _ _ => le_rfl,
        fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => Nat.zero_le _,
        fun _ _ _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun x _ => ?_, fun _ => Nat.zero_le _⟩ hw.most hw.one
        (fun _ => by simp) h2)⟩
  · rcases x with (_ | _ | _ | _) | _ | _ | _ | _ <;> rfl
  · cases x <;> exact le_rfl
theorem toKem_all (own : Bool) :
    (toKem c own 𝒜).Calls (fun _ => true) (6 * ((4 * N + 2 * Fintype.card w.R + 1) * q)) :=
  .sample_bind fun ψ => (Session.Real.unsign_calls _ (o := fun _ => true) (c := 2) (by simp) (by simp) (by simp)
    (by simp) (Session.Real.toSigned_calls 1 3 (fun _ => by simp) (fun _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ => le_rfl) (session_all hw.most hw.one own hq))).mono (by omega)
/-- From the game on expanded secrets to the game with ideal signatures, in the mean over the phase keys. -/
theorem carry (real own : Bool) (E) :
    |(∑ ψ, xPlay (signing (phaseKeys ψ)) real w.kem (toSession c ψ own 𝒜) E) / Fintype.card (w.Pr → w.Ss) -
      kPlay real w.kem (toKem c own 𝒜) E| ≤ (∑ ψ, Session.Real.hforge (schemes (phaseKeys ψ)) w.hash real w.kem
        (toSigned (toSession c ψ own 𝒜))) / Fintype.card (w.Pr → w.Ss) +
      Session.Real.guess w.P w.Pr w.Gs w.Lg L ((4 * N + 2 * Fintype.card w.R + 1) * q) := by
  have e : kPlay real w.kem (toKem c own 𝒜) E = Tree.mean _ fun ψ =>
      kPlay real w.kem (unsign (signing (phaseKeys ψ)) (toSigned (toSession c ψ own 𝒜))) E := chance_first _ _ _ _
  rw [e]
  refine (Tree.mean_abs_le (d := fun ψ => Session.Real.hforge (schemes (phaseKeys ψ)) w.hash real w.kem
    (toSigned (toSession c ψ own 𝒜)) + _) fun ψ => (abs_sub_le _ _ _).trans ((add_le_add
      (Session.Real.expands _ _ _ real _ E L _ hw.restarts ((session_all hw.most hw.one own hq).of_le fun _ _ => rfl))
      (Session.Real.hcarries _ _ real _ _ E)).trans_eq (add_comm _ _))).trans_eq ?_
  rw [Tree.mean_add, Tree.mean_const]
  rfl
include ha
theorem note_le : xMean c true false 𝒜 (fun o _ => o.2 = true) ≤ seedTerm c N q γ 𝒜 L a true false := by
  have h := (abs_le.1 (carry (c := c) hw 𝒜 hq true false fun o _ _ _ => o.1.2 = true)).2
  have z : kPlay true w.kem (toKem c false 𝒜) (fun o _ _ _ => o.1.2 = true) = 0 :=
    chance_under _ _ (toKem_quiet false 𝒜) _ fun _ _ _ h => by simp [h]
  have h1 := added_nonneg hw true (6 * ((4 * N + 2 * Fintype.card w.R + 1) * q)) a (toKem c false 𝒜)
  have h2 : 0 ≤ collide w.Dg N (6 * ((4 * N + 2 * Fintype.card w.R + 1) * q)) a := by unfold collide; positivity
  unfold xMean seedTerm
  dsimp only
  linarith
omit hq
theorem toKem_rounds (own : Bool) {o : KCall w.seed w.Dg → Bool} (ho : ∀ y, o y → ∃ π x, y = .game (.round π x)) :
    (toKem c own 𝒜).Calls o a :=
  (toKem_some hw 𝒜 own (· matches .round ..) (· matches .round ..)
    (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl)
    (fun y hy => by cases y <;> first | rfl | cases hy) (fun _ => rfl) (fun _ _ => rfl)
    (fun x hx => by cases x <;> first | rfl | exact absurd trivial hx) (fun _ _ _ _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    ha).of_le fun y hy => by obtain ⟨_, _, rfl⟩ := ho y hy; rfl
omit ha
/-- The same for a mark on calls of H. -/
theorem toKem_hash (own : Bool) (o : Session.Real.Call w.seed w.Dg → Bool)
    (ho : ∀ x, o x → (x matches .hashPad .. | .hashWeigh .. | .hashSeed ..)) {o' : w.Call → Bool}
    (h0 : ∀ x, o' (.seed (onGame x)) = o x) (h1 : ∀ y, o' (.seed y) → ∃ x, y = onGame x) {k : ℕ} (hk : 𝒜.Calls o' k)
    {o₂ : KCall w.seed w.Dg → Bool} (h2 : ∀ y, o₂ y → ∃ x, y = .game x ∧ o x) : (toKem c own 𝒜).Calls o₂ k := by
  have no : ∀ x, ¬ (x matches .hashPad .. | .hashWeigh .. | .hashSeed ..) → o x = false := fun x hx =>
    Bool.eq_false_iff.2 fun h => hx (ho x h)
  refine (toKem_some hw 𝒜 own o (fun | .kem (.game x) => o x | _ => false) (fun y => ?_) (fun y hy => ?_)
    (fun _ => rfl) (fun x hx => ?_) (fun _ _ => rfl) (fun _ _ _ _ _ => no _ (by exact Bool.false_ne_true))
    (fun _ => ⟨no _ (by exact Bool.false_ne_true), no _ (by exact Bool.false_ne_true)⟩) hk).of_le fun y hy => ?_
  · rcases y with ((x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
    · exact h0 x
    all_goals exact Bool.eq_false_iff.2 fun h => by obtain ⟨_, e⟩ := h1 _ h; cases e
  · rcases y with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
    · cases x <;> first | exact no _ (by exact Bool.false_ne_true) | cases hy
    all_goals rfl
  · rcases x with x | _ | _ | _ | _
    · obtain ⟨r, i, rfl⟩ := hx x rfl
      exact no _ (by exact Bool.false_ne_true)
    all_goals rfl
  · obtain ⟨x, rfl, h⟩ := h2 y hy
    exact h
include hl
theorem toKem_weigh (own : Bool) {o : KCall w.seed w.Dg → Bool}
    (ho : ∀ y, o y → ∃ r i d, y = .game (.hashWeigh r i d)) : (toKem c own 𝒜).Calls o l :=
  toKem_hash hw 𝒜 own (· matches .hashWeigh ..) (fun x h => by cases x <;> first | rfl | cases h)
    (fun x => by cases x <;> rfl) (fun y h => by split at h <;> first | exact ⟨_, Call.seed.inj ‹_›⟩ | cases h) hl
    fun y h => by obtain ⟨_, _, _, rfl⟩ := ho y h; exact ⟨_, rfl, rfl⟩
include hq ha
theorem untrue_le (own : Bool) :
    untrue c own 𝒜 ≤ Session.Frame.split (Pr := w.Pr) N B η l + seedTerm c N q γ 𝒜 L a true own := by
  have h := (abs_le.1 (carry (c := c) hw 𝒜 hq true own fun _ _ z σ => Session.Real.Untrue z σ)).2
  have k := ((Session.Real.kclaim (Y := w.Y) w.seed w.kem N B ε η γ hw.seed hw.spread (by simpa using hw.sizes.1)
    hw.sizes.2.1 hw.sizes.2.2).1 true ((fun _ => ()) <$> toKem c own 𝒜) _ a _ l (toKem_all hw 𝒜 hq own).map
    (toKem_rounds hw 𝒜 ha own fun y h => by split at h <;> first | exact ⟨_, _, rfl⟩ | cases h).map
    ((toKem_all hw 𝒜 hq own).of_le fun _ _ => rfl).map
    (toKem_weigh hw 𝒜 hl own fun y h => by split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h).map).2.1
  rw [kPlay_map, added_map] at k
  unfold untrue seedTerm
  dsimp only
  linarith
theorem hidden_close (hn : 𝒜.Calls (· matches .seed (.signed (.kem (.game (.hashPad ..))))) n)
    (hm : 𝒜.Calls (· matches .seed (.signed (.kem (.game (.hashSeed ..))))) m) (own : Bool) (D) :
    |xMean c true own 𝒜 D - xMean c false own 𝒜 D| ≤ n / Fintype.card w.K + m / Fintype.card Zp ^ w.p.a +
      Session.Frame.split (Pr := w.Pr) N B η l + seedTerm c N q γ 𝒜 L a true own +
      seedTerm c N q γ 𝒜 L a false own := by
  have h1 := abs_le.1 (carry (c := c) hw 𝒜 hq true own fun o _ _ _ => D o.1 o.2)
  have h2 := abs_le.1 (carry (c := c) hw 𝒜 hq false own fun o _ _ _ => D o.1 o.2)
  have k := (Session.Real.kclaim (Y := w.Y) w.seed w.kem N B ε η γ hw.seed hw.spread (by simpa using hw.sizes.1)
    hw.sizes.2.1 hw.sizes.2.2).2 ((fun o => decide (D o.1 o.2)) <$> toKem c own 𝒜) _ a n l m
    (toKem_all hw 𝒜 hq own).map
    (toKem_rounds hw 𝒜 ha own fun y h => by split at h <;> first | exact ⟨_, _, rfl⟩ | cases h).map
    (toKem_hash hw 𝒜 own (· matches .hashPad ..) (fun x h => by cases x <;> first | rfl | cases h)
      (fun x => by cases x <;> rfl) (fun y h => by split at h <;> first | exact ⟨_, Call.seed.inj ‹_›⟩ | cases h) hn
      fun y h => by split at h <;> first | exact ⟨_, rfl, rfl⟩ | cases h).map
    (toKem_weigh hw 𝒜 hl own fun y h => by split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h).map
    (toKem_hash hw 𝒜 own (· matches .hashSeed ..) (fun x h => by cases x <;> first | rfl | cases h)
      (fun x => by cases x <;> rfl) (fun y h => by split at h <;> first | exact ⟨_, Call.seed.inj ‹_›⟩ | cases h) hm
      fun y h => by split at h <;> first | exact ⟨_, rfl, rfl⟩ | cases h).map
  simp only [kPlay_map, added_map, decide_eq_true_eq, abs_le] at k
  unfold xMean seedTerm
  dsimp only
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, k.1, k.2]
end Seed.EpochReal.World
