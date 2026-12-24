import Nunatak.Whole.Bound.Witness.Replay
import Nunatak.Whole.Bound.Witness.Late
/-! # Twins of the witnesses

The bit that the batches give is also true if two shares disagree, on a slip and on a fault. The twins here show that the forgers of
the other files win by their signature: with a signature that sets every hint the bit is false, and a signature under the held
pieces needs the key. Further twins put an opening into the event, and show that the replay reaches the check. No win here has a
signature made from the signers' messages. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind.Witness
open Classical Function Common Nunatak.Protocol Keygen.Honest
open Keygen.Control (Steps Fine start fine_start result_map result_of_ev ok_of_ev mean_update)
open Keygen.Wire.Witness (Ready)
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ} {c : Party} {C : Wire.Code G L} {nm : Str64 → Bytes → Str64} {Mac : Str32 → Bytes → Wire.Tag}
  {w : Setup G κ (Yb × Wire.Link L)} {dg : Digest G κ} {D : Roles → (Party → Hello κ) → Str64}
  {new : Runs G κ Yb L → OProg G κ (Draws κ)} [Fintype Yb] [Nonempty Yb]
variable (c C nm Mac w D) in
/-- After `n` rounds of the replay, the instance that hears it and the adversary's two states stand as in the honest run. -/
structure Ag (i : Party) (n : ℕ) (S : Stand G κ) (s : Runs G κ Yb L) (u : PState G κ × PState G κ × Last G κ) : Prop where
  inst : ∃ r, s[1]? = some r ∧ Inst c w D 0 n S r i
  own : u.1 = S.1 c
  other : u.2.1 = S.1 (third i c)
  wire : Wired C nm Mac w n S u.2.2
theorem against_step (hD : ∀ ρ hs, result w.g (dg ρ hs) = some (D ρ hs)) {i : Party} (hi : i ≠ c) {n : ℕ} (hn : n ≤ 1) {S S' t u}
    (f : Fine w n S) (hself : ∀ i, S.2 i i = none) (rd : Ready w n S) (e : Steps w S S') (ea : Early w n S)
    (h : Ag c C nm Mac w D i n S t u) : ∃ s' u', result w.g ((against c C nm Mac w.F w.expandA i (w.coins c) (w.coins (third i c)) u).serve
      (hostOn c C nm Mac w.F w.expandA dg new) t) = some (u', s') ∧ Ag c C nm Mac w D i (n + 1) S' s' u' := by
  obtain ⟨st, sh, z⟩ := u
  obtain ⟨⟨r, er, inst⟩, own, other, wire⟩ := h
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  obtain rfl : st = S.1 c := own
  obtain rfl : sh = S.1 (third i c) := other
  obtain ⟨r', d, j, o, -⟩ := result_give (new := new) (s := t) (k := 1) hD (by omega) wire f hself rd e ea hi er inst fun l => by omega
  let γ := if n = 1 then some (D w.roles w.hello) else none
  refine ⟨t.set 1 r', (S'.1 c, S'.1 (third i c), fun j => if j = c then (sentBy C nm Mac w (c + 1) n S' c, none) else
    if j = i then (sentBy C nm Mac w c n S' i, γ) else (sentBy C nm Mac w (third i c + 1) n S' (third i c), none)), ?_,
    ⟨r', set_self er _, j⟩, rfl, rfl, fun a b ne => ?_⟩
  · simp only [against, serve_seq, result_seq, d, Option.bind_some, result_plays wire f hself rd e, serve_pure]
    rfl
  · dsimp only
    split_ifs with x y
    · subst x; exact sentBy_at (Control.parties b).1.symm ne _ _
    · subst y; exact sentBy_at hi ne _ _
    · obtain rfl := peer_of i b c hi x y
      exact sentBy_at (Control.parties _).1.symm ne _ _
end Nunatak.Engine.Keygen.Bind.Witness
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (blank wireOn draws chance_eq at_note note_at openAt third_facts peer_of byOracle byFunction law_leaves)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α β : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)
open Nunatak.Engine.Keygen.Bind.Witness
theorem bad_sig (k : PK) : ¬ verdict H k [] ⟨[], 0, fun _ => true⟩ := fun hp => by
  have e₂ : (_ ∧ weight (fun _ => true) ≤ 55) = _ :=
    Prog.ret.inj (accepts_pure (Q := Empty) (R := fun _ => Unit) H k [] ⟨[], 0, fun _ => true⟩)
  have := (e₂ ▸ hp : _ ∧ weight (fun _ => true) ≤ 55).2
  simp [weight] at this
/-- **A signature under the held pieces needs the key**: it is valid only if they sum to a short key with the image `t`. -/
theorem signHeld_only (u : PState G κ × PState G κ) (pk : Nunatak.Key) (k : PK) (h : verdict H k [] (signHeld c H u pk)) :
    size (keyOf (held c u)).1 ≤ 4 ∧ size (keyOf (held c u)).2 ≤ 4 ∧ pk.2 = image pk.1.2 (keyOf (held c u)) := by
  by_contra x
  rw [signHeld, if_neg x] at h
  exact bad_sig H k h
/-- **A second signature on a logged message** is no win in the ordinary game, and a win in the strong game if it is valid. With the logged
pair as output, a slip is a win in the strong game and a fault in the ordinary game. -/
theorem logged_twin (k : PK) (m : Bytes) (σ σ' : Sig) (ne : σ' ≠ σ) :
    ¬ won H false k (((m, σ'), [(m, some σ)], False), False) ∧
      (won H true k (((m, σ'), [(m, some σ)], False), False) ↔ verdict H k m σ') ∧
      won H true k (((m, σ), [(m, some σ)], True), False) ∧ won H false k (((m, σ), [(m, some σ)], False), True) := by
  simp [won, ne]
/-- **The two terms for guessed keys**, over all pairs, lie between `2^-26` and `2^-25` at `2^20` runs, and pass 1 between `2^32` and `2^33` runs. -/
theorem keys_window (b : Budget) (h₁ : b.requests = 2 ^ 59) (h₂ : b.keys = 2 ^ 128) :
    1 / 2 ^ 26 < ((2 : ℝ) ^ 20) ^ 2 * (2 * keyTerm b) ∧ ((2 : ℝ) ^ 20) ^ 2 * (2 * keyTerm b) < 1 / 2 ^ 25 ∧
      1 < ((2 : ℝ) ^ 33) ^ 2 * (2 * keyTerm b) ∧ ((2 : ℝ) ^ 32) ^ 2 * (2 * keyTerm b) < 1 := by
  unfold keyTerm; rw [h₁, h₂]; norm_num
/-- Rounds 0 and 1 in run 0, no opening, then the adversary plays the other honest party on draws of its own against party i of run 1. -/
def posed (i : Party) (ρ : Roles) (f' : Str32) (ch : Party → κ.Coins) (f : Str32) (cs : Party → κ.Coins) :
    Bind.Adversary G κ (Raw L) (PState G κ × PState G κ) :=
  carried c D nm Mac prf expandA (fun _ => 0) 2 ρ f cs >>= fun _ =>
    (List.range 10).foldlM (fun u _ => against c D nm Mac prf expandA i cs ch u)
      (.init c ρ f, .init (third i c) ρ f', fun _ => (fun _ => none, none)) >>= fun u => pure (u.1, u.2.1)
/-- The forger on that network, which signs under the pieces that it holds. -/
def impostor (i : Party) (ρ : Roles) (f' : Str32) (ch : Party → κ.Coins) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c (third i c), ·) <$> twoRuns ρ (posed c D nm Mac prf expandA i ρ f' ch),
    fun u pk _ => pure ([], signHeld c H u pk)⟩
theorem support_step {Q γ δ : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R γ} {f : γ → Prog Q R δ} {a : γ} {P : δ → Prop}
    (e : Honest.result g p = some a) (h : ∀ y ∈ (Common.fixed g (f a)).support, P y) : ∀ y ∈ (Common.fixed g (p >>= f)).support, P y := by
  rw [Honest.fixed_seq, Honest.fixed_of_result _ _ e, PMF.pure_bind]; exact h
/-- **The replay reaches the check**: the instance that hears it forms its digest, for either honest party and both kinds of digest. -/
theorem replay_reaches (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun _ N => ∃ n, N[1]? = some n ∧ (n.digest i).isSome)
      (twoRuns ρ (replayed (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i ρ)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  refine le_trans (by simp) (chance_ge c D nm Mac _ prf expandA ρ (third i c) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  let w : Honest.Setup G κ (Raw L × Keygen.Wire.Link L') := ⟨prf, expandA, g,
    update (update v₁.2.1 (third i c) (v₀.2.1 (third i c))) c cs, update (update v₁.1 (third i c) (v₀.1 (third i c))) c f, ρ⟩
  have a (j : Party) (hj : j ≠ i) : (earlier w i v₀).fresh j = w.fresh j ∧ (earlier w i v₀).coins j = w.coins j :=
    ⟨update_of_ne hj _ _, update_of_ne hj _ _⟩
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  obtain ⟨S₀, s, u, d, h, ea, -⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := dg)
    (w := earlier w i v₀) (K := fun _ => 0) hD (by omega : 2 ≤ 10) walks_two
    (fun j hj => ⟨_, rfl, inst_start (by
      by_cases x : j = i
      · subst x; simp [earlier]
      · rw [(a j x).1, (a j x).2, peer_of i j c hi hj x]; simp [w, n₁]) _⟩) (shut_start ρ v₀ v₁)
  rw [(a c hi.symm).1, (a c hi.symm).2] at d
  obtain ⟨r₀, e₀, i₀⟩ := h.inst _ n₁
  obtain rfl : s = [r₀, ⟨Bind.started ρ v₁, blank ρ⟩] := by
    have := h.rest 1 (by simp)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h.len
    exact congrArg₂ (fun x y => [x, y]) (Option.some.inj e₀) (Option.some.inj this)
  have op : Honest.result g ((Bind.Witness.asks (.opens 0 (third i c))).serve (real c D nm Mac prf expandA dg)
      [r₀, ⟨Bind.started ρ v₁, blank ρ⟩]) = some (some (r₀.run.party (third i c), w.coins (third i c)),
        [openAt r₀ (third i c), ⟨Bind.started ρ v₁, blank ρ⟩]) := by
    simp only [Bind.Witness.asks, outerCall, serve_call, Bind.hostOn, List.getElem?_cons_zero, if_neg n₁, i₀.coins, (a _ n₂).2]
    rfl
  have fr : (r₀.run.party (third i c)).fresh = w.fresh (third i c) := by rw [i₀.party, ea.1, (a _ n₂).1]
  obtain ⟨z₀, rd₀, S₁, st₁, f₁, z₁, rd₁, S₂, st₂, -, -⟩ := walks_two (w := w)
  obtain ⟨s₁, u₁, d₁, a₁⟩ := against_step (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := dg) (w := w) (D := Dg) hD hi
    (n := 0) (by omega) (t := [openAt r₀ (third i c), ⟨Bind.started ρ v₁, blank ρ⟩])
    (u := (.init c ρ (w.fresh c), .init (third i c) ρ (w.fresh (third i c)), fun _ => (fun _ => none, none)))
    Control.fine_start z₀ rd₀ st₁ early_start ⟨⟨_, rfl, inst_start (by simp [w, hi, n₂.symm]) 0⟩, rfl, rfl, fun _ _ _ => rfl⟩
  obtain ⟨s₂, u₂, d₂, a₂⟩ := against_step (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := dg) (w := w) (D := Dg) hD hi
    (n := 1) le_rfl f₁ z₁ rd₁ st₂ (early_start.next st₁) a₁
  have wc : w.coins c = cs := update_self ..
  have wf : w.fresh c = f := update_self ..
  rw [wc, wf] at d d₁
  rw [wc] at d₂
  have tidy {γ : Type} {p : Bind.Adversary G κ (Raw L) γ} {s s' : State G κ L L'} {x : γ} (t : ∀ r ∈ s, Bind.Tidy r)
      (e : Honest.result g (p.serve (real c D nm Mac prf expandA dg) s) = some (x, s')) : ∀ r ∈ s', Bind.Tidy r :=
    (leaves_result (stays c D nm Mac prf expandA dg (fun _ => True) (fun _ _ _ _ => trivial) p t trivial) e).1
  have t₂ := tidy (tidy (tidy (tidy (by simp [Bind.tidy_start]) d) op) d₁) d₂
  rw [replayed, serve_seq]
  refine support_step d ?_
  rw [serve_seq]
  refine support_step op ?_
  simp only [Option.getD_some, fr]
  rw [show List.range 10 = 0 :: 1 :: [2, 3, 4, 5, 6, 7, 8, 9] from rfl, List.foldlM_cons, LawfulMonad.bind_assoc, serve_seq]
  refine support_step d₁ ?_
  rw [List.foldlM_cons, LawfulMonad.bind_assoc, serve_seq]
  obtain ⟨r, er, x⟩ := a₂.inst
  refine support_then d₂ (leaves_mono (stays c D nm Mac prf expandA dg (fun s => ∃ r, s[1]? = some r ∧ ∃ γ, r.note.digest i = some γ) ?_ _ t₂
    ⟨r, er, _, (x.heard le_rfl).2.1⟩) ?_)
  · rintro s s' m ⟨r, er, γ, h⟩
    obtain ⟨r', er', gr⟩ := m 1 r er
    exact ⟨r', er', γ, (gr.digest _ _ h).1⟩
  · rintro y ⟨-, r, er, γ, h⟩
    exact ⟨_, at_note er, by simp [h]⟩
variable [EarlyRule] (strong : Bool)
/-- **A win beside an opened instance**, with the opening in the event. -/
theorem beside_marked (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y N => Wins c y N ∧ ∃ n, N[1]? = some n ∧ n.opened a)
      (outside c e e' Fw expandA H C strong (late c D nm Mac prf expandA H 1 a ρ)) := by
  refine late_then c e e' Fw D nm Mac prf expandA dg H C strong hd le_rfl ha ρ _ fun s r g w er hg => ?_
  obtain ⟨r₀, e₀, pa⟩ := w.2 a ha
  have k₀ : pairAt c (across c a) a = 0 := (across_at c a ha).trans (if_pos rfl)
  refine ⟨⟨hg, a, r₀.note, at_note (by rw [k₀] at e₀ ⊢; exact (List.getElem?_set_ne one_ne_zero).trans e₀), pa,
    by simp [w.1 r₀ (List.mem_of_getElem? e₀)], fun b n' _ eb => ?_⟩, (openAt r a).note, at_note (set_self er _), by simp [openAt]⟩
  obtain ⟨u, eu, rfl⟩ := note_at eb
  rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? eu) with x | rfl
  · simp [w.1 u x]
  · simp [openAt, update_of_ne (third_facts a c ha).2.1, w.1 r (List.mem_of_getElem? er)]
/-- The reviver's network with any output. -/
def reviverWith (i : Party) (ρ : Roles) (out : PState G κ × PState G κ → Nunatak.Key → Sig) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c (third i c), ·) <$>
      twoRuns ρ (revived c D nm Mac prf expandA (pairAt c (across c (third i c))) (third i c) ρ),
    fun u pk _ => pure ([], out u pk)⟩
/-- **The twin of `reviver_forges`**: with a signature that sets every hint the bit is false, but for the failures of ML-KEM. -/
theorem reviver_bad (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {i : Party} (hi : i ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y _ => ¬ y.2)
      (outside c e e' Fw expandA H C strong (reviverWith (κ := κ) c D nm Mac prf expandA H i ρ fun _ _ => ⟨[], 0, fun _ => true⟩)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := ⟨[], 0, fun _ => true⟩
  have e₁ : outside c e e' Fw expandA H C strong (reviverWith (κ := κ) c D nm Mac prf expandA H i ρ out) = twoRuns ρ fun f cs =>
      revived c D nm Mac prf expandA (pairAt c (across c (third i c))) (third i c) ρ f cs >>= fun u => (across c (third i c), ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c (third i c)) fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, reviverWith, via_map, via_guard (revive_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) _ _ ρ), bind_map_left]
    simp only [twoRuns, LawfulMonad.bind_assoc]
    rfl
  show _ ≤ Bind.chance c D nm Mac prf expandA dg _ (outside c e e' Fw expandA H C strong (reviverWith (κ := κ) c D nm Mac prf expandA H i ρ out))
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac dg prf expandA ρ (third i c) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  have k₁ : pairAt c (across c (third i c)) i = 1 := (across_at c _ hi).trans (if_neg n₂.symm)
  have k₀ : pairAt c (across c (third i c)) (third i c) = 0 := (across_at c _ n₁).trans (if_pos rfl)
  obtain ⟨S, s, u, d, t, ha, fi, ke⟩ := revived_ends (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) hD hi k₀ k₁
    ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also (J := Whole.Witness.Keyed _)
      (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩)) (v₀ := v₀) (v₁ := v₁)
    (by simp [n₁]) (by simp [hi, n₂.symm])
  simp only [update_self] at d
  rw [serve_seq]
  refine support_then d ?_
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  have en : Ended c expandA (across c (third i c)) (S.1 c) s :=
    ⟨S.1, key, ha, rfl, hk, fun i hi => ⟨(fi i).1, (t.inst i hi).imp fun r x => ⟨x.1, x.2.party⟩⟩⟩
  obtain ⟨u', w', hw'', kw', e₂⟩ := after_ended' c e e' Fw D nm Mac prf expandA dg H C strong (out (S.1 c, S.1 (third i c))) en
  rw [serve_map, e₂]
  exact bad_sig H _
/-- The replayer's network with any output. -/
def replayerWith (i : Party) (ρ : Roles) (out : PState G κ × PState G κ → Nunatak.Key → Sig) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c (third i c), ·) <$> twoRuns ρ (replayed c D nm Mac prf expandA i ρ),
    fun u pk _ => pure ([], out u pk)⟩
/-- **The twin of `replay_wins`**: with a signature that sets every hint the bit is false, but for the failures of ML-KEM. -/
theorem replay_bad (δ : Str64) {i : Party} (hi : i ≠ c) (lt : third i c < i) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA (byFunction fun _ _ => δ) (fun y _ => ¬ y.2)
      (outside c e e' Fw expandA H C strong (replayerWith (κ := κ) c D nm Mac prf expandA H i ρ fun _ _ => ⟨[], 0, fun _ => true⟩)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := ⟨[], 0, fun _ => true⟩
  have e₁ : outside c e e' Fw expandA H C strong (replayerWith (κ := κ) c D nm Mac prf expandA H i ρ out) = twoRuns ρ fun f cs =>
      replayed c D nm Mac prf expandA i ρ f cs >>= fun u => (across c (third i c), ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c (third i c)) fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, replayerWith, via_map, via_guard (replay_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ => rfl) i ρ), bind_map_left]
    simp only [twoRuns, LawfulMonad.bind_assoc]
    rfl
  show _ ≤ Bind.chance c D nm Mac prf expandA _ _ (outside c e e' Fw expandA H C strong (replayerWith (κ := κ) c D nm Mac prf expandA H i ρ out))
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac _ prf expandA ρ (third i c) c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  obtain ⟨S, S₀, r₀, r, d, ha, j, sh, j₀, -, kp⟩ := replayed_ends (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (dg := byFunction fun _ _ => δ) (fun _ _ => rfl) hi lt (walks_of_leads (Keygen.Wire.Witness.leads hw)) (v₀ := v₀) (v₁ := v₁)
    (by simp [n₁]) (by simp [hi, n₂.symm])
  simp only [update_self] at d
  rw [serve_seq]
  refine support_then d ?_
  have k₁ : pairAt c (across c (third i c)) i = 1 := (across_at c _ hi).trans (if_neg n₂.symm)
  have k₀ : pairAt c (across c (third i c)) (third i c) = 0 := (across_at c _ n₁).trans (if_pos rfl)
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  obtain ⟨u, v, hu, hv, ag, w, hw', -, hp⟩ := Whole.Witness.agree_of c expandA ha
  obtain ⟨x, hx⟩ : ∃ x, (S.1 i).kept = some x := by
    rcases all i with rfl | rfl | rfl
    exacts [absurd rfl hi, ⟨u, hu⟩, ⟨v, hv⟩]
  rw [serve_map, after_alone c e e' Fw D nm Mac prf expandA _ H C strong _ hi (r := r) (r' := openAt r₀ (third i c)) (u := x)
    (by rw [k₁]; rfl) (by rw [k₀]; rfl) (j.party ▸ hx) ((congrArg PState.kept j₀.party).trans (kp _))]
  exact bad_sig H _
/-- Rounds 0 and 1 in run 0, ten rounds in run 1, then an opening of an instance of run 0 that formed its digest. -/
def usedNet (ρ : Roles) (f : Str32) (cs : Party → κ.Coins) : Bind.Adversary G κ (Raw L) Unit :=
  carried c D nm Mac prf expandA (fun _ => 0) 2 ρ f cs >>= fun _ =>
    carried c D nm Mac prf expandA (fun _ => 1) 10 ρ f cs >>= fun _ => (fun _ => ()) <$> ask (.opens 0 (c + 2))
/-- The forger on that network, which names the pair of run 1. -/
def besider (ρ : Roles) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨Unit, (across c c, ·) <$> twoRuns ρ (usedNet c D nm Mac prf expandA ρ),
    fun _ pk _ => pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ)⟩
/-- **A win counts beside an opened instance that formed its digest** in another pair. -/
theorem beside_used (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (ρ : Roles) :
    1 - 3 * κ.fails - 1 / 2 ^ 256 ≤ Bind.chance c D nm Mac prf expandA dg
      (fun y N => Wins c y N ∧ ∃ n, N[0]? = some n ∧ n.opened (c + 2) ∧ (n.digest (c + 2)).isSome)
      (outside c e e' Fw expandA H C strong (besider (κ := κ) c D nm Mac prf expandA H ρ)) := by
  obtain ⟨h1, h2, h21, t1, t2, all⟩ := Control.parties c
  let out (pk : Nunatak.Key) : Sig := epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ
  have cl : (twoRuns ρ (usedNet (κ := κ) (L := L) c D nm Mac prf expandA ρ)).Calls (· matches .inr (.share ..) | .inr (.batch ..)) 0 :=
    (twoRuns_calls ρ (m := 0) fun f cs => (carried_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) ..).bind_le (b := 0)
      (fun _ => (carried_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) ..).bind_le (b := 0)
        (fun _ => Prog.Calls.map (Prog.Calls.call_zero rfl 0)) (by omega)) (by omega))
  have e₁ : outside c e e' Fw expandA H C strong (besider (κ := κ) c D nm Mac prf expandA H ρ) = twoRuns ρ fun f cs =>
      usedNet c D nm Mac prf expandA ρ f cs >>= fun _ => (across c c, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c c) fun pk _ => pure ([], out pk) := by
    rw [outside_eq, besider, via_map, via_guard cl, bind_map_left]
    simp only [twoRuns, LawfulMonad.bind_assoc]
    rfl
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac dg prf expandA ρ c (c + 1) _ _ Eq (ε := (2 ^ 256)⁻¹) (by simp)
    (fun x => by rw [mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat])
    fun g f cs v₀ v₁ hw ne => ?_)
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  let w₀ : Honest.Setup G κ (Raw L × Keygen.Wire.Link L') := ⟨prf, expandA, g, update v₀.2.1 c cs, update v₀.1 c f, ρ⟩
  obtain ⟨S₀, s₀, u₀, d₀, a₀, -⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws) (dg := dg)
    (w := w₀) (K := fun _ => 0) hD (by omega : 2 ≤ 10) walks_two
    (fun j hj => ⟨_, rfl, inst_start (by simp [w₀, hj]) _⟩) (shut_start ρ v₀ v₁)
  simp only [w₀, update_self] at d₀
  obtain ⟨S, s, u, d, t, -, ha, fi, ke⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (K := fun _ => 1) (s := s₀) hD le_rfl ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also (J := Whole.Witness.Keyed _)
      (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩))
      (fun i hi => ⟨_, (a₀.rest 1 (by simp)).trans rfl, inst_start (by simp [hi]) _⟩) a₀.shut
  simp only [update_self] at d
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  obtain ⟨r₀, e₀, i₀⟩ := a₀.inst _ h2
  have e₀' : s[0]? = some r₀ := (t.rest 0 (by simp)).trans e₀
  have K1 (j) (hj : j ≠ c) : pairAt c (across c c) j = 1 := (across_at c c hj).trans (if_neg hj)
  have op : (ask (.opens 0 (c + 2)) : Bind.Adversary G κ (Raw L) _).serve (real c D nm Mac prf expandA dg) s =
      pure (some (r₀.run.party (c + 2), r₀.run.coins (c + 2)), s.set 0 (openAt r₀ (c + 2))) := by
    simp only [ask, serve_call, Bind.hostOn, e₀', if_neg h2]
    rfl
  have en : Ended c expandA (across c c) (S.1 c) (s.set 0 (openAt r₀ (c + 2))) :=
    ⟨S.1, key, ha, rfl, hk, fun i hi => ⟨(fi i).1, by
      obtain ⟨r, er, x⟩ := t.inst i hi
      exact ⟨r, by rw [K1 i hi]; exact (List.getElem?_set_ne zero_ne_one).trans er, x.party⟩⟩⟩
  obtain ⟨p, v, ag, e₂⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong out en
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H p.key.1 (s := keyOf (piecesOf c p v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  have dd : Honest.result g ((usedNet c D nm Mac prf expandA ρ f cs).serve (real c D nm Mac prf expandA dg)
      [⟨Bind.started ρ v₀, blank ρ⟩, ⟨Bind.started ρ v₁, blank ρ⟩]) = some ((), s.set 0 (openAt r₀ (c + 2))) := by
    rw [usedNet, serve_seq, Honest.result_seq]
    refine (congrArg (Option.bind · _) d₀).trans ?_
    rw [Option.bind_some, serve_seq, Honest.result_seq]
    refine (congrArg (Option.bind · _) d).trans ?_
    rw [Option.bind_some, serve_map, op]
    rfl
  rw [serve_seq]
  refine support_then dd ?_
  rw [serve_map, e₂]
  obtain ⟨r₁, er₁, x₁⟩ := t.inst _ h1
  have er₁' : (s.set 0 (openAt r₀ (c + 2)))[1]? = some r₁ := (List.getElem?_set_ne zero_ne_one).trans er₁
  refine ⟨⟨epsilon_spec (p := fun σ => verdict H (.of p.key.1 p.key.2) [] σ) ⟨σ, ?_⟩, c + 1, r₁.note, ?_, ?_, ?_, fun a n' pd y => ?_⟩,
    (openAt r₀ (c + 2)).note, at_note (set_self e₀' _), by simp [openAt], ?_⟩
  · rw [ag.2.2.2.2.2]
    exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
  · show _[pairAt c (across c c) (c + 1)]? = _
    rw [K1 _ h1]; exact at_note er₁'
  · show _ = some (pairAt c (across c c) (third (c + 1) c))
    rw [t1, K1 _ h2]; exact x₁.passed
  · simp [t.shut r₁ (List.mem_of_getElem? er₁)]
  · obtain ⟨u', eu, rfl⟩ := note_at y
    rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? eu) with x | rfl
    · simp [t.shut u' x]
    · exfalso
      obtain ⟨m, m', em, em', -, -, -, he⟩ := pd
      replace em : (List.map Bind.Run.note (s.set 0 (openAt r₀ (c + 2))))[pairAt c (across c c) (c + 1)]? = some m := em
      rw [K1 _ h1] at em
      obtain rfl := Option.some.inj ((at_note er₁').symm.trans em)
      obtain rfl := Option.some.inj (y.symm.trans em')
      rw [t1] at he
      have z := congrArg (fun hs => (hs (c + 1)).1) ((i₀.heard le_rfl).1.symm.trans (he.trans (x₁.heard (by omega)).1))
      simp [Honest.Setup.hello, w₀, h1] at z
      exact ne z.symm
  · show (r₀.note.digest (c + 2)).isSome = true
    rw [(i₀.heard le_rfl).2.1]; rfl
/-- **With a constant digest no opening is needed**: a forger that plays party 0 on draws of its own wins, for a scheme with no
failure. It signs under the pieces that it holds, and no twin with an invalid signature is shown. -/
theorem impostor_wins (hκ : ∀ a b, κ.decaps (κ.keygen a).2 (κ.encaps (κ.keygen a).1 b).1 = (κ.encaps (κ.keygen a).1 b).2)
    (δ : Str64) {i : Party} (hi : i ≠ c) (h0 : third i c = 0) (ρ : Roles) (f' : Str32) (ch : Party → κ.Coins) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA (byFunction fun _ _ => δ)
      (fun y N => Wins c y N ∧ ∀ n ∈ N, ∀ j, ¬ n.opened j)
      (outside c e e' Fw expandA H C strong (impostor (κ := κ) c D nm Mac prf expandA H i ρ f' ch)) := by
  obtain ⟨n₁, n₂, n₃⟩ := third_facts i c hi
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  let out (u : PState G κ × PState G κ) (pk : Nunatak.Key) : Sig := signHeld c H u pk
  have one (cs ch u) : (against (Yb := Raw L) (κ := κ) c D nm Mac prf expandA i cs ch u).Calls (· matches .inr (.share ..) | .inr (.batch ..)) 0 := by
    refine (give_calls c (b := 0) (fun _ _ _ _ _ _ _ => le_rfl) ..).bind_le (b := 0 * 216 + 0 * 216)
      (fun _ => (plays_calls D nm Mac prf expandA (l := 0) (fun _ => le_rfl) ..).bind fun _ => ?_) (by omega)
    exact (plays_calls D nm Mac prf expandA (l := 0) (fun _ => le_rfl) ..).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl
  have cl : (twoRuns ρ (posed (κ := κ) (L := L) c D nm Mac prf expandA i ρ f' ch)).Calls (· matches .inr (.share ..) | .inr (.batch ..)) 0 :=
    (twoRuns_calls ρ (m := 0) fun f cs => (carried_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) ..).bind_le (b := 0)
      (fun _ => (fold_calls (one cs ch) (List.range 10) _).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) (by simp)) (by omega))
  have e₁ : outside c e e' Fw expandA H C strong (impostor (κ := κ) c D nm Mac prf expandA H i ρ f' ch) = twoRuns ρ fun f cs =>
      posed c D nm Mac prf expandA i ρ f' ch f cs >>= fun u => (across c (third i c), ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c (third i c)) fun pk _ => pure ([], out u pk) := by
    rw [outside_eq, impostor, via_map, via_guard cl, bind_map_left]
    simp only [twoRuns, LawfulMonad.bind_assoc]
    rfl
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac _ prf expandA ρ c c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ _ _ => ?_)
  let w₀ : Honest.Setup G κ (Raw L × Keygen.Wire.Link L') := ⟨prf, expandA, g, update v₀.2.1 c cs, update v₀.1 c f, ρ⟩
  let w : Honest.Setup G κ (Raw L × Keygen.Wire.Link L') :=
    ⟨prf, expandA, g, update (update v₁.2.1 (third i c) ch) c cs, update (update v₁.1 (third i c) f') c f, ρ⟩
  have hw : w.Good := fun _ _ _ => hκ _ _
  obtain ⟨S₀, s, u, d, h, ea, -, fi, kp⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (dg := byFunction fun _ _ => δ) (w := w₀) (D := fun _ _ => δ) (K := fun _ => 0) (fun _ _ => rfl) (by omega : 2 ≤ 10)
    (walks_two.also (J := fun n S => n ≤ 2 → ∀ j, (S.1 j).kept = none) (fun n S S' k f e l j =>
      (Bind.post_early _ _ _ (by rw [(f j).1]; omega) _ _ (Control.ok_of_ev (e j))).1.trans (k (by omega) j)) Control.fine_start fun _ _ => rfl)
    (fun j hj => ⟨_, rfl, inst_start (by simp [w₀, hj]) _⟩) (shut_start ρ v₀ v₁)
  simp only [w₀, update_self] at d
  obtain ⟨r₀, e₀, i₀⟩ := h.inst _ n₁
  obtain rfl : s = [r₀, ⟨Bind.started ρ v₁, blank ρ⟩] := by
    have := h.rest 1 (by simp)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h.len
    exact congrArg₂ (fun x y => [x, y]) (Option.some.inj e₀) (Option.some.inj this)
  have sec : w₀.second (third i c) = w.second (third i c) := by
    rw [h0]; unfold Honest.Setup.second Honest.Setup.cts; simp
  obtain ⟨S, s, u', d', ⟨⟨r, rfl, j, sh⟩, own, other, -⟩, -, ha⟩ := against_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (dg := byFunction fun _ _ => δ) (w := w) (D := fun _ _ => δ) (r₀ := r₀) (r := ⟨Bind.started ρ v₁, blank ρ⟩) (fun _ _ => rfl) hi
    (walks_of_leads (Keygen.Wire.Witness.leads hw))
    ⟨(i₀.heard le_rfl).2.1, (i₀.heard le_rfl).2.2.trans sec⟩ (inst_start (by simp [w, hi, n₂.symm]) 0) rfl
  simp only [w, update_self, update_of_ne n₁] at d'
  have dd : Honest.result g ((posed c D nm Mac prf expandA i ρ f' ch f cs).serve (real c D nm Mac prf expandA (byFunction fun _ _ => δ))
      [⟨Bind.started ρ v₀, blank ρ⟩, ⟨Bind.started ρ v₁, blank ρ⟩]) = some ((S.1 c, S.1 (third i c)), [r₀, r]) := by
    rw [posed, serve_seq, Honest.result_seq]
    refine (congrArg (Option.bind · _) d).trans ?_
    rw [Option.bind_some, serve_seq, Honest.result_seq]
    refine (congrArg (Option.bind · _) d').trans ?_
    rw [Option.bind_some, serve_pure, own, other]
    rfl
  rw [serve_seq]
  refine support_then dd ?_
  have k₁ : pairAt c (across c (third i c)) i = 1 := (across_at c _ hi).trans (if_neg n₂.symm)
  have k₀ : pairAt c (across c (third i c)) (third i c) = 0 := (across_at c _ n₁).trans (if_pos rfl)
  obtain ⟨u, v, hu, hv, ag, w', hw', -, hp⟩ := Whole.Witness.agree_of c expandA ha
  obtain ⟨x, hx, kx, hc⟩ : ∃ x, (S.1 i).kept = some x ∧ x.key = u.key ∧
      ((S.1 (third i c)).kept.map (·.pieces c)).getD 0 = piecesOf c u v c := by
    have pc : piecesOf c u v c = u.pieces c := if_neg h1.symm
    rcases all i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨u, hu, rfl, by rw [t1, hv, pc]; exact ag.2.2.1.symm⟩
    · exact ⟨v, hv, ag.1.symm, by rw [t2, hu, pc]; rfl⟩
  have he : held c (S.1 c, S.1 (third i c)) = piecesOf c u v := funext fun p => by
    unfold held
    split
    · next y => rw [y]; exact hc
    · next y => rw [hw']; exact hp p y
  have s0 : r₀.note.opened = fun _ => false := h.shut r₀ (by simp)
  rw [serve_map, after_alone c e e' Fw D nm Mac prf expandA _ H C strong _ hi (r := r) (r' := r₀) (u := x)
    (by rw [k₁]; rfl) (by rw [k₀]; rfl) (j.party ▸ hx) ((congrArg PState.kept i₀.party).trans (kp le_rfl _))]
  have none (n) (hn : n ∈ [r₀, r].map Bind.Run.note) (p) : ¬ n.opened p := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · simp [s0]
    · simp [sh]
  refine ⟨⟨?_, i, r.note, by rw [k₁]; rfl, by rw [k₀]; exact j.passed, by simp [sh], fun a n' p y => none _ (List.mem_of_getElem? y) _⟩, none⟩
  simp only [out, kx]
  exact signHeld_valid c expandA H ag he
theorem later_valid {k : ℕ} {j : Party} (hj : j ≠ c) {own : PState G κ} {s : State G κ L L'}
    (h : Ended c expandA k own s) : Leaves (fun y => y.1 ∧ Marked (pairAt c k j) j y.2)
      ((after (X := paired G κ L c) c e e' Fw H expandA C strong k fun pk _ =>
        call (R := Two (BindReply G κ L) (BatchReply F M (.plain H expandA))) (.inl (.inr (.opens (pairAt c k j) j))) >>= fun _ =>
          pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ)).serve (real c D nm Mac prf expandA dg) s) := by
  have l : pairAt c k j < s.length := by
    obtain ⟨st, key, -, -, -, hr⟩ := h
    obtain ⟨-, r, er, -⟩ := hr j hj
    exact (List.getElem?_eq_some_iff.1 er).1
  obtain ⟨u, v, w, ag, -, -, -, r1, r2, ⟨keys, -, r3⟩, y, r4⟩ := ended_reads c D nm Mac prf expandA dg h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H u.key.1 (s := keyOf (piecesOf c u v)) ⟨ag.2.2.2.1, ag.2.2.2.2.1⟩ []
  have val : verdict H (.of u.key.1 u.key.2) [] (epsilon fun σ => verdict H (.of u.key.1 u.key.2) [] σ) := by
    refine epsilon_spec (p := fun σ => verdict H (.of u.key.1 u.key.2) [] σ) ⟨σ, ?_⟩
    rw [ag.2.2.2.2.2]
    exact of_eq_true (Prog.ret.inj ((accepts_pure H _ _ _).symm.trans hσ))
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, handed, r3, r4 _ h1, r4 _ h2, batches, aside,
    serve_call, keeps, pairRead, bind_map_left, _root_.map_bind, serve_pure, LawfulApplicative.map_pure, LawfulMonad.bind_assoc]
  refine leaves_bind (opens_marks c D nm Mac prf expandA dg hj l) fun _ m => ⟨.inl ⟨val, ?_⟩, m⟩
  cases strong
  · exact List.not_mem_nil
  · exact List.not_mem_nil
/-- **The twin of `later_lost`**: the forger that opens in its second stage passes the game's test, and the instance is opened. -/
theorem later_forges (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) {j : Party} (hj : j ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y N => y.2 ∧ ∃ n, N[pairAt c y.1 j]? = some n ∧ n.opened j)
      (outside c e e' Fw expandA H C strong (opensLater (κ := κ) c D nm Mac prf expandA H a j ρ)) := by
  have e₁ : outside c e e' Fw expandA H C strong (opensLater (κ := κ) c D nm Mac prf expandA H a j ρ) =
      follow c D nm Mac prf expandA a ρ >>= fun _ => (across c a, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ =>
          call (R := Two (BindReply G κ L) (BatchReply F M (.plain H expandA))) (.inl (.inr (.opens (pairAt c (across c a) j) j))) >>=
            fun _ => pure ([], epsilon fun σ => verdict H (.of pk.1 pk.2) [] σ) := by
    rw [outside_eq, opensLater, via_map, via_guard (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl) a ρ), bind_map_left]
    rfl
  rw [e₁]
  refine follow_then c D nm Mac prf expandA dg hd a ρ _ _ fun own s h _ => ?_
  rw [serve_map]
  exact leaves_map _ (leaves_mono (later_valid c e e' Fw D nm Mac prf expandA dg H C strong hj h)
    fun y ⟨g, r, er, o⟩ => ⟨g, _, at_note er, o⟩)
theorem pair_not (k : ℕ) (B : Forger (paired G κ L c) F M (.plain H expandA)) :
    Keygen.Wire.realPr D nm Mac prf c expandA (Keygen.Bind.onePair c D nm Mac prf expandA dg (pairAt c k)
      ((fun y => y.1 = k ∧ ¬ y.2) <$> outside c e e' Fw expandA H C strong B)) ≤
    1 - Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) := by
  have rhs : Prod.fst <$> (outer c e e' Fw H expandA C strong {0} (onPair c D nm Mac prf expandA dg k B)).serve
      (Bytes.realRuns c D nm Mac prf expandA) [] = (B.one.serve (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k))
        ([], fun _ => none)).serve (wireOn c D nm Mac prf expandA fun _ => draws) [] >>= fun r => Prod.fst <$>
          (restOf c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
            ((if r.1.1.1.1 = k then 0 else 1, r.1.1.1, r.1.2), [])).serve (Bytes.realRuns c D nm Mac prf expandA) r.2 := by
    have one := (congrArg (Prog.serve (Bytes.realRuns c D nm Mac prf expandA) · []) (onPair_one c D nm Mac prf expandA dg k H B)).trans
      ((serve_map ..).trans (congrArg _ (front_serve c D nm Mac prf expandA dg k ..)))
    exact (outer_serve c e e' Fw H expandA C strong (onPair c D nm Mac prf expandA dg k B) {0}
      (Bytes.realRuns c D nm Mac prf expandA) []).trans ((congrArg (· >>= _) one).trans (bind_map_left ..))
  rw [Keygen.Bind.wire_realPr_eq, Bytes.chance, Bytes.realPr, rhs, ← Env.pr_not, _root_.map_bind]
  refine Prog.Below.pr ?_ _
  rw [Keygen.Bind.onePair, serve_map, Functor.map_map]
  refine (Prog.Below.map _ (B := fun r => r.1.1) fun _ h => h.1).trans ?_
  have o : outside c e e' Fw expandA H C strong B = B.one >>= fun r =>
      (r.1.1, ·) <$> after c e e' Fw H expandA C strong r.1.1 (B.two r.1.1 r.1.2) := rfl
  rw [o, _root_.map_bind, serve_seq, serve_seq, _root_.map_bind]
  have inv : Leaves (fun r => Unkept c (pairAt c k) (r.1.2, r.2)) ((B.one.serve (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k))
      ([], fun _ => none)).serve (wireOn c D nm Mac prf expandA fun _ => draws) []) := by
    rw [serve_serve_pair]
    exact leaves_map _ (leaves_serve (others_unkept c D nm Mac prf expandA dg _) _ ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩)
  refine below_leaves inv fun r hr => ?_
  by_cases x : r.1.1.1.1 = k
  · rw [restOf, if_pos ⟨if_pos x, nofun⟩, if_pos x]
    have two := funext₂ (onPair_two c D nm Mac prf expandA dg k H B 0 (r.1.1.1, r.1.2))
    dsimp only at two ⊢
    rw [two, ← after_front c D nm Mac prf expandA dg k e e' Fw H C strong _ _ _ hr, ← front_serve, x]
    simp only [serve_map, Functor.map_map]
    exact Prog.Below.map _ fun _ h => h.2
  · refine (below_of_leaves.2 ?_).trans (false_below _)
    simp only [serve_map, Functor.map_map]
    exact leaves_map _ (leaves_all (fun _ h => x h.1) _)
theorem clean_loss (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun g N => g ∧ Bind.Clean c N (pairAt c (across c a)))
      ((fun y => y.1 = across c a ∧ ¬ y.2) <$> outside c e e' Fw expandA H C strong
        (follower (κ := κ) c D nm Mac prf expandA H a ρ fun _ => ⟨[], 0, fun _ => true⟩)) := by
  let out : Nunatak.Key → Sig := fun _ => ⟨[], 0, fun _ => true⟩
  have e₁ : ((fun y => y.1 = across c a ∧ ¬ y.2) <$> outside c e e' Fw expandA H C strong
        (follower (κ := κ) c D nm Mac prf expandA H a ρ out)) = twoRuns ρ fun f cs =>
      carried c D nm Mac prf expandA (pairAt c (across c a)) 10 ρ f cs >>= fun _ => (fun g => across c a = across c a ∧ ¬ g) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ => pure ([], out pk) := by
    rw [follower_outside]
    simp only [follow, twoRuns, LawfulMonad.bind_assoc, bind_map_left, _root_.map_bind, Functor.map_map]
  show _ ≤ Bind.chance c D nm Mac prf expandA dg _ (_ <$> outside c e e' Fw expandA H C strong (follower (κ := κ) c D nm Mac prf expandA H a ρ out))
  rw [e₁]
  refine le_trans (by simp) (chance_ge c D nm Mac dg prf expandA ρ a c _ _ (fun _ _ => False) (ε := 0) (by simp) (by simp)
    fun g f cs v₀ v₁ hw _ => ?_)
  obtain ⟨Dg, hD⟩ : ∃ Dg : Roles → (Party → Hello κ) → Str64, ∀ ρ hs, Honest.result g (dg ρ hs) = some (Dg ρ hs) := by
    rcases hd with rfl | ⟨f, rfl⟩
    exacts [⟨_, fun _ _ => rfl⟩, ⟨f, fun _ _ => rfl⟩]
  obtain ⟨S, s, u, d, t, -, ha, fi, ke⟩ := carry_rounds (c := c) (C := D) (nm := nm) (Mac := Mac) (new := fun _ => draws)
    (K := pairAt c (across c a)) hD le_rfl ((walks_of_leads (Keygen.Wire.Witness.leads hw)).also (J := Whole.Witness.Keyed _)
      (fun _ _ _ j f e => j.step hw f e) Control.fine_start (.inl ⟨rfl, rfl⟩)) (fun i hi => by
        rw [across_at c a hi]
        split
        · next x => exact ⟨_, rfl, inst_start (by simp [x ▸ hi, x]) _⟩
        · next x => exact ⟨_, rfl, inst_start (by simp [hi, x]) _⟩) (shut_start ρ v₀ v₁)
  simp only [update_self] at d
  rw [serve_seq]
  obtain ⟨key, hk⟩ : ∃ key : Party → PairKey, ∀ i, ∀ p ≠ i, (S.1 i).keys p = key p := by
    rcases ke with k | k | k | k
    exacts [absurd k.1 (by decide), absurd k.1 (by decide), absurd k.1 (by decide), ⟨_, k.2⟩]
  refine support_then d ?_
  obtain ⟨p, v, -, e₂⟩ := after_ended c e e' Fw D nm Mac prf expandA dg H C strong out (own := S.1 c) (s := s)
    ⟨S.1, key, ha, rfl, hk, fun i hi => ⟨(fi i).1, (t.inst i hi).imp fun r x => ⟨x.1, x.2.party⟩⟩⟩
  rw [serve_map, e₂]
  refine ⟨⟨rfl, bad_sig H _⟩, fun i hi n hn => ?_⟩
  obtain ⟨r, er, x⟩ := t.inst i hi
  obtain ⟨r', er', x'⟩ := t.inst _ (third_facts i c hi).1
  obtain rfl := Option.some.inj ((at_note er).symm.trans hn)
  refine ⟨by simp [t.shut r (List.mem_of_getElem? er)], fun y hy => ⟨_, at_note er', ?_⟩, fun a ha => (Option.some.inj (x.passed.symm.trans ha)).symm,
    fun n' hn' => ?_⟩
  · exact (x'.own (by omega)).trans (x.peer.symm.trans hy)
  · exact Option.some.inj ((at_note er').symm.trans hn') ▸ x'.roles.trans x.roles.symm
/-- **The twin of `one_term_large`**: for the forger of `losable` the one term is at most three times the rate of failure. -/
theorem one_term_small (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) (a : Party) (ρ : Roles) :
    Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0}
      (onPair c D nm Mac prf expandA dg (across c a) (follower (κ := κ) c D nm Mac prf expandA H a ρ fun _ => ⟨[], 0, fun _ => true⟩)) ≤
      3 * κ.fails := by
  have x := clean_loss c e e' Fw D nm Mac prf expandA dg H C strong hd a ρ
  rw [Bind.one_pair] at x
  have y := pair_not c e e' Fw D nm Mac prf expandA dg H C strong (across c a)
    (follower (κ := κ) c D nm Mac prf expandA H a ρ fun _ => ⟨[], 0, fun _ => true⟩)
  linarith
/-- The late forger that signs by out from its own state and the state that the opening shows. -/
def lateWith (a : Party) (ρ : Roles) (out : PState G κ × PState G κ → Nunatak.Key → Sig) : Forger (paired G κ L c) F M (.plain H expandA) :=
  ⟨PState G κ × PState G κ, (across c a, ·) <$> (follow c D nm Mac prf expandA a ρ >>= fun own =>
      (fun o => (own, (o.map Prod.fst).getD own)) <$> ask (.opens 0 a)), fun u pk _ => pure ([], out u pk)⟩
theorem lateWith_then (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) (out) (E : Prop → Prop)
    (hE : ∀ (st : Party → PState G κ) (x : Share), AgreeShares expandA (fun i => (st i).kept) →
      ((st c).kept.map (·.key)) = some x.key → E (verdict H (.of x.key.1 x.key.2) [] (out (st c, st a) x.key))) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y _ => E y.2)
      (outside c e e' Fw expandA H C strong (lateWith c D nm Mac prf expandA H a ρ out)) := by
  have cl : (follow (κ := κ) (L := L) c D nm Mac prf expandA a ρ >>= fun own =>
      (fun o => (own, (o.map Prod.fst).getD own)) <$> ask (.opens 0 a)).Calls (· matches .inr (.share ..) | .inr (.batch ..)) 0 :=
    (follow_calls c D nm Mac prf expandA (l := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl) a ρ).bind_le (b := 0)
      (fun _ => Prog.Calls.map (Prog.Calls.call_zero rfl 0)) (by simp)
  have e₁ : outside c e e' Fw expandA H C strong (lateWith (κ := κ) c D nm Mac prf expandA H a ρ out) =
      follow c D nm Mac prf expandA a ρ >>= fun own => ask (.opens 0 a) >>= fun o => (across c a, ·) <$>
        after (X := paired G κ L c) c e e' Fw H expandA C strong (across c a) fun pk _ => pure ([], out (own, (o.map Prod.fst).getD own) pk) := by
    rw [outside_eq, lateWith, via_map, via_guard cl, bind_map_left, LawfulMonad.bind_assoc]
    simp only [bind_map_left]
    rfl
  rw [e₁]
  refine follow_then c D nm Mac prf expandA dg hd a ρ _ _ fun own s hs w => ?_
  obtain ⟨st, key, hs, rfl, hk, hr⟩ := hs
  have k₀ : pairAt c (across c a) a = 0 := (across_at c a ha).trans (if_pos rfl)
  obtain ⟨-, r₀, e₀, p₀⟩ := hr a ha
  rw [k₀] at e₀
  have op : (ask (.opens 0 a) : Bind.Adversary G κ (Raw L) _).serve (real c D nm Mac prf expandA dg) s =
      pure (some (r₀.run.party a, r₀.run.coins a), s.set 0 (openAt r₀ a)) := by
    simp only [ask, serve_call, Bind.hostOn, e₀, if_neg ha]
    rfl
  have h' : Ended c expandA (across c a) (st c) (s.set 0 (openAt r₀ a)) :=
    ⟨st, key, hs, rfl, hk, fun i hi => ⟨(hr i hi).1,
      set_at (P := fun r => r.run.party i = st i) (r' := openAt r₀ a) e₀ id (hr i hi).2⟩⟩
  obtain ⟨u, x, hx, kx, e₂⟩ := after_ended' c e e' Fw D nm Mac prf expandA dg H C strong (out (st c, st a)) h'
  rw [serve_seq, op, pure_bind, serve_map]
  simp only [Option.map_some, Option.getD_some, p₀]
  rw [e₂]
  exact hE st u hs (by rw [hx, ← kx]; rfl)
/-- **The twin of `late_forges`**: with a signature that sets every hint the bit is false. -/
theorem late_bad (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y _ => ¬ y.2)
      (outside c e e' Fw expandA H C strong (lateWith (κ := κ) c D nm Mac prf expandA H a ρ fun _ _ => ⟨[], 0, fun _ => true⟩)) :=
  lateWith_then c e e' Fw D nm Mac prf expandA dg H C strong hd ha ρ _ Not fun _ _ _ _ => bad_sig H _
/-- **An opening of the pair gives the key**: the forger signs under the pieces of its own state and of the state shown, and passes the
game's test (`late_bad` is the control). -/
theorem late_holds (hd : dg = byOracle ∨ ∃ f, dg = byFunction f) {a : Party} (ha : a ≠ c) (ρ : Roles) :
    1 - 3 * κ.fails ≤ Bind.chance c D nm Mac prf expandA dg (fun y _ => y.2)
      (outside c e e' Fw expandA H C strong (lateWith (κ := κ) c D nm Mac prf expandA H a ρ (signHeld c H))) := by
  refine lateWith_then c e e' Fw D nm Mac prf expandA dg H C strong hd ha ρ _ id fun st x hs hx => ?_
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  obtain ⟨u, v, hu, hv, ag, w, hw, kw, hp⟩ := Whole.Witness.agree_of c expandA hs
  have hc : ((st a).kept.map (·.pieces c)).getD 0 = piecesOf c u v c := by
    have pc : piecesOf c u v c = u.pieces c := if_neg h1.symm
    rcases all a with rfl | rfl | rfl
    · exact absurd rfl ha
    · rw [hu, pc]; rfl
    · rw [hv, pc]; exact ag.2.2.1.symm
  have he : held c (st c, st a) = piecesOf c u v := funext fun p => by
    unfold held
    split
    · next y => rw [y]; exact hc
    · next y => rw [hw]; exact hp p y
  have kx : x.key = u.key := by
    rw [hw] at hx
    exact (Option.some.inj hx).symm.trans kw
  show verdict _ _ _ _
  rw [kx]
  exact signHeld_valid c expandA H ag he
end Nunatak.Whole.Bound.Witness
