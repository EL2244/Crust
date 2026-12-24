import ShortLived.Proof.ManyEmbed
import ShortLived.Proof.QuantumLayer
/-! # The calls and writes of the embedding

A signer not yet made holds a budget for its making and for each of its slots, and a made one for each free slot. A message
spends from that budget, and a call of `H` is passed on as one call. -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many ShortLived.Steps Classical Function
variable {S : Signer} {W : Widths} {U j : ℕ} {a : Rho × Mat}

/-- A mark on Env's moves that weighs a call of `H` at most `h`, a write at most `wr`, and the signer's other moves nothing. -/
structure Marks (c : Env.Move S.X S.Off → Bool) (h wr : ℕ) : Prop where
  hash : ∀ y, (c (.core (.hash y))).toNat ≤ h
  write : ∀ x v, (c (.program x v)).toNat ≤ wr
  core : ∀ m : ShortLived.Move S.X S.Off, m.isHash = false → c (.core m) = false
/-- The slots that are not yet opened. -/
def free (S : Signer) (ss : ℕ → Option Session) : ℕ := ((Finset.range S.cap).filter fun k => ss k = none).card
def Other.free (o : Option (Other S)) : ℕ := o.elim 0 fun x => Plan.free S x.sessions
/-- The budget that the other signers hold. -/
def held (U h wr : ℕ) (d : Outer S) : ℕ :=
  S.cap * (5 * h + wr) * (U - d.next) + ∑ i ∈ Finset.range U, (4 * h + wr) * Other.free (d.others i)
/-- No signer has a number from `U` on. -/
def Under (U : ℕ) (d : Outer S) : Prop := ∀ i, U ≤ i → d.others i = none

theorem free_le (ss : ℕ → Option Session) : free S ss ≤ S.cap := (Finset.card_filter_le _ _).trans (by simp)
theorem other_free_le (o : Option (Other S)) : Other.free o ≤ S.cap := by
  cases o with
  | none => exact Nat.zero_le _
  | some x => exact free_le _
theorem free_open {ss : ℕ → Option Session} {k : ℕ} (hk : k < S.cap) (hs : ss k = none) (e : Session) :
    free S (update ss k (some e)) + 1 = free S ss := by
  unfold free
  rw [← Finset.card_insert_of_notMem (a := k) (by simp)]
  congr 1
  ext i
  by_cases c : i = k <;> simp [c, hk, hs, update_apply]
/-- A change of one signer changes the sum at its number alone. -/
theorem sum_update (b : ℕ) (f : ℕ → Option (Other S)) {i : ℕ} (hi : i < U) (o : Option (Other S)) :
    ∑ x ∈ Finset.range U, b * Other.free (update f i o x) + b * Other.free (f i) =
      ∑ x ∈ Finset.range U, b * Other.free (f x) + b * Other.free o := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi), ← Finset.add_sum_erase _ (fun x => b * Other.free (f x)) (Finset.mem_range.2 hi),
    update_self, Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]]
  omega

variable {c : Env.Move S.X S.Off → Bool} {h wr : ℕ}
theorem calls_envHash (m : Marks c h wr) (y : Bytes) : (envHash S y).Calls c h := (Prog.Calls.call _).mono (m.hash y)
theorem calls_onEnv (m : Marks c h wr) {β : Type} {p : Prg β} {n : ℕ} (hp : p.Calls (fun _ => true) n) :
    (onEnv S p).Calls c (h * n) := Prog.Calls.via (fun y => by simpa using calls_envHash m y) hp
theorem calls_makeAt (i k : ℕ) : (makeAt S W i k).Calls (fun _ => true) S.cap := by
  unfold makeAt
  split
  · exact fun _ => trivial
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) Layers.calls_ahead (fun _ _ _ => trivial) le_rfl
theorem leaves_viaTo {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (g : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R α) (hp : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_seq' (g x) fun r => ih r (hp r)

/-- A real signer's message makes four calls of `H` if it opens a slot, and none otherwise. -/
theorem real_pays (m : ShortLived.Move S.X S.Off) (hm : m.isHash = false) (st : State S) :
    ∃ k ≤ free S st.sessions, (stepWith S call a m st).Calls (fun _ => true) (4 * k) ∧
      Leaves (fun r => free S r.2.sessions + k ≤ free S st.sessions) (stepWith S call a m st) := by
  cases m with
  | hash y => cases hm
  | key r o => exact ⟨0, Nat.zero_le _, trivial, by simp only [stepWith]; split <;> exact le_rfl⟩
  | answer k => exact ⟨0, Nat.zero_le _, trivial, by simp only [stepWith]; split <;> [split; skip] <;> exact le_rfl⟩
  | «open» k msg g o =>
    simp only [stepWith]
    split
    · rename_i t _ hs
      split
      · rename_i hk
        refine ⟨1, by have := free_open hk hs ⟨[], 0, 0, 0⟩; omega, Prog.Calls.sample_bind fun y => Prog.Calls.bind_le (a := 2 * 1) (b := 2 * 1) (Prog.Calls.digest (fun x => Prog.Calls.call_one x) _ _)
          (fun mu => Prog.Calls.bind (b := 0) (Prog.Calls.challengeOf (fun x => Prog.Calls.call_one x) _ _) fun _ => trivial) le_rfl,
          leaves_seq' _ fun y => leaves_seq' _ fun mu => leaves_seq' _ fun x => (free_open hk hs _).le⟩
      · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
    · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
/-- An ideal signer's message makes two calls of `H` and one write if it opens a slot, and none otherwise. -/
theorem ideal_pays (mk : Marks c h wr) (p : Fixed) (m : ShortLived.Move S.X S.Off) (hm : m.isHash = false) (t ss) :
    ∃ k ≤ free S ss, (idealStep S a p m t ss).Calls c ((4 * h + wr) * k) ∧
      Leaves (fun r => free S r.2.2 + k ≤ free S ss) (idealStep S a p m t ss) := by
  cases m with
  | hash y => cases hm
  | key r o => exact ⟨0, Nat.zero_le _, trivial, by simp only [idealStep]; split <;> exact le_rfl⟩
  | answer k => exact ⟨0, Nat.zero_le _, trivial, by simp only [idealStep]; split <;> [split; skip] <;> exact le_rfl⟩
  | «open» k msg g o =>
    simp only [idealStep]
    split
    · rename_i t hs
      split
      · rename_i hk
        refine ⟨1, by have := free_open hk hs ⟨[], 0, 0, 0⟩; omega, Prog.Calls.bind_le (calls_onEnv mk (Prog.Calls.digest (k := 1) (fun x => Prog.Calls.call_one x) _ _))
          (fun mu => Prog.Calls.bind (b := 0) ((Prog.Calls.call _).mono (mk.write _ _)) fun _ => trivial) (by omega),
          leaves_seq' _ fun mu => leaves_seq' _ fun x => (free_open hk hs _).le⟩
      · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
    · exact ⟨0, Nat.zero_le _, trivial, le_rfl⟩
theorem held_ge {d : Outer S} {i : ℕ} (hi : i < U) {o : Other S} (hs : d.others i = some o) :
    (4 * h + wr) * free S o.sessions ≤ held U h wr d := by
  have := Finset.single_le_sum (f := fun x => (4 * h + wr) * Other.free (d.others x)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  rw [hs] at this
  exact this.trans (Nat.le_add_left _ _)
/-- A message spends from the budget what it calls. -/
theorem host_pays (mk : Marks c h wr) (x : Move S.X S.Off) (hx : x.isHash = false) (d : Outer S) (hd : Under U d) :
    ∃ k ≤ held U h wr d, (embedHost S W U j a x d).Calls c k ∧
      Leaves (fun r => Under U r.2 ∧ held U h wr r.2 + k ≤ held U h wr d) (embedHost S W U j a x d) := by
  cases x with
  | hash y => cases hx
  | new =>
    simp only [embedHost]
    split
    · rename_i hU
      have e : S.cap * (5 * h + wr) * (U - d.next) = S.cap * (5 * h + wr) * (U - (d.next + 1)) + S.cap * (5 * h + wr) := by
        rw [show U - d.next = U - (d.next + 1) + 1 by omega, Nat.mul_add_one]
      split
      · rename_i hj
        refine ⟨0, Nat.zero_le _, trivial, hd, ?_⟩
        simp only [held]; rw [e, ← hj]; omega
      · refine ⟨h * S.cap, by
            have : h * S.cap ≤ S.cap * (5 * h + wr) := by nlinarith [Nat.zero_le (S.cap * wr), Nat.zero_le (S.cap * h)]
            simp only [held]; omega,
          Prog.Calls.bind (b := 0) (calls_onEnv mk (calls_makeAt _ _)) fun _ => trivial, leaves_seq' _ fun o => ⟨fun i hi => ?_, ?_⟩⟩
        · dsimp only; rw [update_of_ne (by omega)]; exact hd i hi
        · simp only [held]
          rw [e]
          generalize (some _ : Option (Other S)) = z
          have s := sum_update (4 * h + wr) d.others hU z
          have l := Nat.mul_le_mul_left (4 * h + wr) (other_free_le z)
          nlinarith [Nat.zero_le ((4 * h + wr) * Other.free (d.others d.next))]
    · exact ⟨0, Nat.zero_le _, trivial, hd, le_rfl⟩
  | signer i m =>
    have hm : m.isHash = false := by cases m <;> first | rfl | cases hx
    simp only [embedHost]
    split
    · exact ⟨0, Nat.zero_le _, Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero (mk.core m hm) 0) fun _ => trivial,
        leaves_seq' _ fun _ => ⟨hd, le_rfl⟩⟩
    · have hi : ∀ z, d.others i = some z → i < U := fun z hz => by
        by_contra n; rw [hd i (by omega)] at hz; cases hz
      split
      · rename_i st hs
        obtain ⟨k, c0, c1, c2⟩ := real_pays (a := a) m hm st
        refine ⟨h * (4 * k), le_trans (le_trans (by nlinarith [Nat.zero_le (wr * k)]) (Nat.mul_le_mul_left (4 * h + wr) c0))
            (held_ge (hi _ hs) hs),
          (calls_onEnv mk c1).map, Layers.leaves_fmap (Layers.leaves_weaken (leaves_viaTo _ _ c2) fun r hr =>
          ⟨fun i' hi' => ?_, ?_⟩)⟩
        · dsimp only; rw [update_of_ne (by have := hi _ hs; omega)]; exact hd i' hi'
        · have s := sum_update (4 * h + wr) d.others (hi _ hs) (some (.real r.2))
          rw [hs] at s
          simp only [held, Other.free, Option.elim_some, Other.sessions] at s ⊢
          nlinarith [Nat.mul_le_mul_left (4 * h + wr) hr, Nat.zero_le (wr * k)]
      · rename_i p t ss hs
        obtain ⟨k, c0, c1, c2⟩ := ideal_pays (a := a) mk p m hm t ss
        refine ⟨(4 * h + wr) * k, le_trans (Nat.mul_le_mul_left (4 * h + wr) c0) (held_ge (hi _ hs) hs), c1.map, Layers.leaves_fmap (Layers.leaves_weaken c2 fun r hr => ⟨fun i' hi' => ?_, ?_⟩)⟩
        · dsimp only; rw [update_of_ne (by have := hi _ hs; omega)]; exact hd i' hi'
        · have s := sum_update (4 * h + wr) d.others (hi _ hs) (some (.ideal p r.2.1 r.2.2))
          rw [hs] at s
          simp only [held, Other.free, Option.elim_some, Other.sessions] at s ⊢
          nlinarith [Nat.mul_le_mul_left (4 * h + wr) hr]
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · cases m <;> trivial
        · simp only [onEnv, via_map]; exact leaves_map _ fun _ => ⟨hd, le_rfl⟩
/-- A call of `H` is passed on as one call, and the state stays. -/
theorem host_hash (y : Bytes) (d : Outer S) : embedHost S W U j a (.hash y) d = (·, d) <$> envHash S y := rfl
theorem host_signer_hash (i : ℕ) (y : Bytes) (d : Outer S) :
    embedHost S W U j a (.signer i (.hash y)) d = (·, d) <$> envHash S y := by
  simp only [embedHost]
  split
  · rfl
  · split
    · rename_i st hs
      simp only [onEnv, stepWith, via_map, via_call, Functor.map_map, ← hs, update_eq_self]
    · rename_i p t ss hs
      simp only [idealStep, Functor.map_map, ← hs, update_eq_self]
    · simp only [onEnv, refuse, via_map, via_call]
/-- The two forms of a call of `H`. -/
theorem hash_cases {x : Move S.X S.Off} (hx : x.isHash = true) : (∃ y, x = .hash y) ∨ ∃ i y, x = .signer i (.hash y) := by
  cases x with
  | hash y => exact .inl ⟨y, rfl⟩
  | new => cases hx
  | signer i m => cases m <;> first | exact .inr ⟨_, _, rfl⟩ | cases hx
theorem calls_seq {Q α β : Type} {R : Q → Type} {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {k n : ℕ}
    (hp : p.Calls o k) (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o n) : (p >>= f).Calls o (k + n) := by
  induction p generalizing k with
  | ret x => exact (hf x hl).mono (Nat.le_add_left _ _)
  | draw l g ih => exact fun b => ih b (hp b) (hl b)
  | ask x g ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => (ih r (hp.2 r) (hl r)).mono (by have := hp.1; omega)⟩
/-- The run makes a marked call for each call of `H` and those that the budget pays. If calls of `H` are not marked, their
number is free. -/
theorem serve_calls (mk : Marks c h wr) {β : Type} (p : Prog (Move S.X S.Off) Move.Reply β) {q : ℕ}
    (hp : h = 0 ∨ p.Calls Move.isHash q) (d : Outer S) (hd : Under U d) :
    (p.serve (embedHost S W U j a) d).Calls c (h * q + held U h wr d) := by
  induction p generalizing q d with
  | ret x => trivial
  | draw l g ih => exact fun b => ih b (hp.imp_right fun e => e b) d hd
  | ask x g ih =>
    show (embedHost S W U j a x d >>= fun r => (g r.1).serve (embedHost S W U j a) r.2).Calls c _
    cases hx : x.isHash with
    | false =>
      obtain ⟨k, hk, c1, c2⟩ := host_pays (W := W) (j := j) (a := a) mk x hx d hd
      have e : ∀ r, h = 0 ∨ (g r).Calls Move.isHash q := fun r => hp.imp_right fun e => by simpa [hx] using e.2 r
      exact (calls_seq (n := h * q + (held U h wr d - k)) c1 c2 fun r hr => (ih r.1 (e r.1) r.2 hr.1).mono (by omega)).mono (by omega)
    | true =>
      have one : (embedHost S W U j a x d).Calls c h ∧ Leaves (fun r => r.2 = d) (embedHost S W U j a x d) := by
        rcases hash_cases hx with ⟨y, rfl⟩ | ⟨i, y, rfl⟩
        · exact ⟨(calls_envHash mk y).map, leaves_map _ fun _ => rfl⟩
        · rw [host_signer_hash]; exact ⟨(calls_envHash mk y).map, leaves_map _ fun _ => rfl⟩
      rcases hp with h0 | hp
      · exact (calls_seq (n := h * q + held U h wr d) one.1 one.2 fun r hr => hr ▸ ih r.1 (.inl h0) r.2 (hr ▸ hd)).mono (by omega)
      · obtain ⟨h1, h2⟩ := hp
        rw [hx] at h1 h2
        obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' h1
        exact (calls_seq (n := h * q' + held U h wr d) one.1 one.2 fun r hr =>
          hr ▸ ih r.1 (.inr (by simpa using h2 r.1)) r.2 (hr ▸ hd)).mono (by simp [Nat.mul_add]; omega)
theorem held_start : held U h wr (⟨fun _ => none, 0⟩ : Outer S) = S.cap * (5 * h + wr) * U := by simp [held, Other.free]
theorem embed_calls (mk : Marks c h wr) (𝒜 : Adversary S) {q : ℕ} (hp : h = 0 ∨ (𝒜 a).Calls Move.isHash q) :
    (embed S W U j 𝒜 a).Calls c (h * q + S.cap * (5 * h + wr) * U) :=
  Prog.Calls.bind (b := 0) (held_start (S := S) ▸ serve_calls mk (𝒜 a) hp _ fun _ _ => rfl) fun _ => trivial
theorem marks_counts : Marks (S := S) Env.Move.counts 1 1 := ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun m hm => by cases m <;> first | rfl | cases hm⟩
theorem marks_hash : Marks (S := S) Env.Move.isHash 1 0 := ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun m hm => by cases m <;> first | rfl | cases hm⟩
theorem marks_write : Marks (S := S) Env.Move.isWrite 0 1 := ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => rfl⟩
theorem calls_winsWith (out : Bytes × List Sig) (t ss) {w : ℕ} (hw : out.2.length ≤ w) :
    (winsWith S call a out t ss).Calls (fun _ => true) (8 * w + 4) := by
  have one : ∀ x : Bytes, (call x : Prg Out).Calls (fun _ => true) 1 := fun x => Prog.Calls.call_one x
  unfold winsWith
  cases t with
  | none => trivial
  | some t =>
    exact Prog.Calls.bind_le (Layers.calls_list fun s => Prog.Calls.accepts one _ _ _ s) (fun _ =>
      Prog.Calls.bind (Layers.calls_list fun s => (Prog.Calls.recompute one _ _ s).map) fun _ =>
        Prog.Calls.bind (b := 0) (Prog.Calls.digest one _ _) fun _ => trivial) (by omega)
theorem calls_test (x : Told S) (t ss) {w : ℕ} (hw : x.2.1.2.2.length ≤ w) : (test S j x t ss).Calls (fun _ => true) (8 * w + 4) :=
  Prog.Calls.ite (calls_winsWith _ _ _ hw) (calls_winsWith _ _ _ hw)
/-- **Counts.** -/
theorem counts : Counts := fun S W U j q w 𝒜 hq _ =>
  ⟨fun a => (embed_calls marks_counts 𝒜 (.inr (hq a))).mono (by nlinarith [Nat.zero_le U]), fun x t ss hw => calls_test x t ss hw⟩

/-! ## The rules on oracles through the embedding -/
variable (S W U j) in
/-- The embedding as a layer with no private oracle. -/
def embedLayer : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (ℕ × Bytes × List Sig) (Rho × Mat)
    (Env.Move.Reply (X := S.X) (Off := S.Off)) (Told S) where
  σ := (Rho × Mat) × Outer S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first a := pure (a, a, ⟨fun _ => none, 0⟩)
  host x s := Quantum.up ((fun r => (r.1, s.1, r.2)) <$> embedHost S W U j s.1 x s.2)
  last out s := pure (s.1, out, s.2)
theorem embedLayer_run (𝒜 : Adversary S) : (embedLayer S W U j).run 𝒜 = embed S W U j 𝒜 := by
  funext a
  have e := Layers.serve_under (Z := Empty) (V := Nothing)
    (fun x (s : (Rho × Mat) × Outer S) => (fun r => (r.1, s.1, r.2)) <$> embedHost S W U j s.1 x s.2) (𝒜 a) (a, ⟨fun _ => none, 0⟩)
  rw [Layers.serve_const (fun (c : Rho × Mat) x s => embedHost S W U j c x s)] at e
  exact (congrArg (fun u => aside _ (Prog.bind u _)) e).trans ((Quantum.aside_up_bind ..).trans (Law.map_bind ..))
theorem embedLayer_profile : (embedLayer S W U j).Profile Move.isHash Env.Move.isHash id := by
  intro x s hx
  rcases hash_cases hx with ⟨y, rfl⟩ | ⟨i, y, rfl⟩
  · exact ⟨Quantum.up (envHash S y), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · refine ⟨Quantum.up (envHash S y), ?_, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    show Quantum.up (_ <$> embedHost S W U j s.1 (.signer i (.hash y)) s.2) = _
    rw [host_signer_hash]; rfl
theorem spends_left {Q α : Type} {R : Q → Type} {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {k : ℕ} (hp : Law.Calls o p k)
    (hl : Leaves P p) (n : ℕ) : Law.Spends o p (k + n) fun r m => n ≤ m ∧ P r := by
  induction p generalizing k with
  | ret x => exact ⟨Nat.le_add_left _ _, hl⟩
  | draw l g ih => exact fun b hb => ih b (hp b hb) (hl b)
  | ask x g ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    rw [show k + n - (o x).toNat = k - (o x).toNat + n by have := hp.1; omega]
    exact ih r (hp.2 r) (hl r)
theorem embedLayer_mine (p : Prog (Move S.X S.Off) Move.Reply (ℕ × Bytes × List Sig)) (s : (Rho × Mat) × Outer S) (hs : Under U s.2)
    {n : ℕ} (hn : held U 1 0 s.2 ≤ n) : (embedLayer S W U j).Mine Move.isHash (onBelow Env.Move.isHash) p s n := by
  induction p generalizing s n with
  | ret x => trivial
  | draw l g ih => exact fun b _ => ih b s hs hn
  | ask x g ih =>
    show if _ then _ else _
    split
    · exact fun r => ih r s hs hn
    · rename_i hx
      obtain ⟨k, hk, c1, c2⟩ := host_pays (W := W) (j := j) (a := s.1) marks_hash x (by simpa using hx) s.2 hs
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans hn)
      exact (spends_left (P := fun r : _ × (Rho × Mat) × Outer S => Under U r.2.2 ∧ held U 1 0 r.2.2 + k ≤ held U 1 0 s.2)
        (Layers.calls_up c1.map.law) (Layers.leaves_up (Layers.leaves_fmap c2)) m).imp fun r m' hr => ih r.1 r.2 hr.2.1 (by omega)
/-- The rules pass through the embedding, which makes at most `5 U cap` calls of `H` of its own. -/
theorem embed_rules (pass : Hop.RulesPass) (𝒜 : Adversary S) (v : Rules) (hv : v.Bounds Move.isHash 𝒜) :
    (v.under id (5 * U * S.cap)).Bounds Env.Move.isHash (embed S W U j 𝒜) := by
  rw [← embedLayer_run]
  exact pass _ _ _ _ _ _ _ _ (embedLayer S W U j) _ _ _ embedLayer_profile ⟨((0, 0), ⟨fun _ => none, 0⟩)⟩ 𝒜 v _
    (fun a => embedLayer_mine (𝒜 a) (a, ⟨fun _ => none, 0⟩) (fun _ _ => rfl) (by rw [held_start]; nlinarith)) hv
end ShortLived.Many.Plan
