import Common.Threshold.Proof.VotesMix
import Common.Threshold.Proof.List
/-! # The trusting coordinator: a bad vote leaves its session unexplained, and does not stall it -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes}
  {π : Policy N Γ}

/-- The step may run. -/
def MayTrust (w : Log (trusting code π)) (i : Fin N) (run : ℕ) (x : Input N Γ) : Prop :=
  ¬ w.Corrupt i ∧ (trustModel code π).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
/-- The game after a step of machine `i` that gave `o` and `n` and left the state `d`. -/
def afterTrust (c : Config (trusting code π)) (i : Fin N) (run : ℕ) (x : Input N Γ) (o : Option ((Fin N × ℕ) × Vote N Γ))
    (n : List (Note (VoteTypes N Γ))) (d : Desk N Γ) : Config (trusting code π) :=
  ⟨c.log.add (.step i run x o n), @update _ _ (fun a b => propDecidable (a = b)) c.state i d, ()⟩
theorem after_self (c : Config (trusting code π)) (i : Fin N) (run : ℕ) x o n d : (afterTrust c i run x o n d).state i = d :=
  @update_self _ (fun _ => Desk N Γ) (fun a b => propDecidable (a = b)) i d c.state
theorem after_ne (c : Config (trusting code π)) {i j : Fin N} (h : j ≠ i) (run : ℕ) x o n d :
    (afterTrust c i run x o n d).state j = c.state j :=
  @update_of_ne _ (fun _ => Desk N Γ) (fun a b => propDecidable (a = b)) _ _ h d c.state

/-- A step that draws and calls nothing. -/
theorem trust_pure {c : Config (trusting code π)} {i : Fin N} {run : ℕ} {x : Input N Γ} (h : MayTrust c.log i run x) {o n d}
    (e : (trusting code π).step i run x () (c.state i) = pure ((o, n), d)) :
    fixed g ((trustModel code π).answer (.step i run x) c) = .pure (some (o, n), afterTrust c i run x o n d) := by
  rw [Model.answer_step _ _ _ _ _ h, sample_bind, fixed_draw, PMF.pure_bind, e]
  rfl
/-- A step that signs. -/
theorem trust_sign {c : Config (trusting code π)} {i : Fin N} {run : ℕ} {r : Request (VoteTypes N Γ)}
    (h : MayTrust c.log i run (.inl (.sign r))) (hi : i ∈ r.signers ∧ Sound r) :
    fixed g ((trustModel code π).answer (.step i run (.inl (.sign r))) c) =
      (fixed g (Γ.sign (c.state i).sk (code (ballotOf r)))).map fun s =>
        (some (s.map fun s => (r.aux, i, ballotOf r, s), [.release ()]), afterTrust c i run (.inl (.sign r))
          (s.map fun s => (r.aux, i, ballotOf r, s)) [.release ()] (c.state i)) := by
  rw [Model.answer_step _ _ _ _ _ h, sample_bind, fixed_draw, PMF.pure_bind]
  simp only [if_pos hi]
  rw [serve_onOracles (S := trusting code π), Pg.bind_map, ← fixed_map]
  rfl

/-- The game at its start. -/
def trustStart (code : Ballot N → Bytes) (π : Policy N Γ) (C : Finset (Fin N)) (ks : Fin N → Γ.PK × Γ.SK) :
    Config (trusting code π) :=
  ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, fun i => ⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩, ()⟩
theorem trust_play {α : Type} (C : Finset (Fin N)) (A : Adversary (trusting code π) α) :
    ∃ input : (Fin N → Γ.PK × Γ.SK) → _, fixed g ((trustModel code π).play C A) =
      (fixed g (each N fun _ => Γ.keygen)).bind fun ks =>
        fixed g ((A (input ks)).serve (trustModel code π).answer (trustStart code π C ks)) := by
  rw [Model.play, fixed_bind]
  show ∃ _, (fixed g (_ <$> each N fun _ => Γ.keygen)).bind _ = _
  rw [fixed_map, PMF.bind_map]
  exact ⟨_, rfl⟩

/-- The signer gives up at most as often as it fails. -/
theorem some_bnd (m : Bytes) (k : Γ.PK × Γ.SK) : Bnd (fixed g (Γ.sign k.2 m)) (fun s => s.isSome) (failKey Γ g m k) := by
  unfold Bnd failKey
  rw [fixed_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  cases s with
  | none => simp [verifyOpt]
  | some s => simp

section Logs
variable {τ : Types} {S : Scheme τ Q R}
theorem notes_suffix (pub : τ.Pub) {u l : List (Event S)} (hu : u <:+ l) {i : τ.Id} {run : ℕ} {y}
    (h : y ∈ (Log.mk pub u).notes i run) : y ∈ (Log.mk pub l).notes i run := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
  exact List.mem_flatMap.2 ⟨e, hu.subset he, h⟩
theorem signed_refused (w : Log S) (p : Session τ) (r : Request τ) (hs : ∀ s, .signature s ∈ w.notes p.i p.run →
    ∀ b ∈ (fixed g (S.verify w.pub r.share.key r.msg s)).support, ¬ b) : ∀ b ∈ (fixed g (w.signed p r)).support, ¬ b := by
  intro b hb
  rw [Log.signed, mem_support_fixed_bind] at hb
  obtain ⟨ok, hok, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]; rintro ⟨v, hv, ht⟩
  obtain ⟨x, hx, hm⟩ := forall₂_right (support_mapM g _ _ _ hok) hv
  cases x with
  | signature s => exact hs s hx v hm ht
  | _ => simp at hm; exact hm ht
end Logs

section Bad
variable {code : Ballot 2 → Bytes} {m : Bytes} {s : Γ.Sig}
/-- At 2 of 2, a list that holds a refused vote of party 1 does not verify. -/
theorem pair_refused (hs : ∀ pk, Leaves Not (Γ.verify pk (code ((2, univ), m)) s)) (pub : Fin 2 → Γ.PK)
    (got : Fin 2 → Option Γ.Sig) (h : got 1 = some s) :
    ∀ b ∈ (fixed g ((trusting (Γ := Γ) code fair).verify pub (2, univ) m got)).support, ¬ b := by
  intro b hb
  change b ∈ (fixed g (each 2 (fun c => (got c).elim (pure False) (Γ.verify (pub c) (code ((2, univ), m)))) >>= fun ok =>
    pure (2 ≤ #{c ∈ (univ : Finset (Fin 2)) | ok c}))).support at hb
  rw [mem_support_fixed_bind] at hb
  obtain ⟨ok, hok, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  have one := mem_support_each g _ ok hok 1
  rw [h] at one
  have no : ¬ ok 1 := leaves_support g _ (hs _) _ one
  rw [hb]; intro h2
  have hu := Finset.eq_univ_of_card _ (le_antisymm (card_le_univ _) (show Fintype.card (Fin 2) ≤ _ from h2))
  exact no (Finset.mem_filter.1 (hu ▸ mem_univ 1)).2

/-- The log of the network with the bad vote: the session is live, its signature is refused, and nobody is blamed. -/
theorem bad_leaf (hs : ∀ pk, Leaves Not (Γ.verify pk (code ((2, univ), m)) s)) (c : Config (trusting (Γ := Γ) code fair))
    {pub : Fin 2 → Γ.PK} {got : Fin 2 → Option Γ.Sig} (h : got 1 = some s) {v₀ v₁ : Vote 2 Γ} {o}
    (l : c.log = ⟨pub, [.step 0 0 (.inr none) none [.signature got], .step 0 0 (.inr (some v₀)) none [.signature got],
      .step 0 1 (.inl (.sign (pairRequest m 0))) o [.release ()], .step 0 0 (.inr (some v₁)) none [],
      .step 0 0 (.inl (.coordinate (pairRequest m 0))) none [], .corrupt 1]⟩) :
    Sure g ((trustModel code fair).unexplained (trustWire code fair) 1 (⟨(pairRequest m 0).share, 0, 0⟩, pairRequest m 0) c) := by
  intro b hb
  simp only [Model.unexplained] at hb
  rw [l, first_last _ _ _ _ (.inr (by simp [Wire.ticks, Log.got, trustWire])) fun u hu h => h.elim
    (fun h => by simpa [Log.notes] using notes_suffix pub hu h) fun h => by
      have := h.trans (ticks_suffix pub _ (trustWire code fair) hu 0 0)
      simp [Wire.ticks, Log.got, trustWire] at this] at hb
  rw [← l] at hb
  simp only [] at hb
  rw [mem_support_fixed_bind] at hb
  obtain ⟨z, hz, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  have bad : ∀ i, c.log.Corrupt i ↔ i = 1 := fun i => by simp [l, Log.Corrupt]
  have cl : ∀ x, c.log.Clean x ↔ x ≠ 1 := fun x => by simp [Log.Clean, Log.Party, bad]
  have hon : ∀ h x, (trustModel code fair).Honest c.log h x ↔ x ≠ 1 := fun h x => by
    simp [Model.Honest, Log.Party, bad, trustModel, Model.over, Model.static]
  have tol : ∀ B : Finset (Fin 2), B = {1} → (trustModel (Γ := Γ) code fair).tolerates (pairRequest m 0).share.com B := by
    rintro B rfl; exact ⟨by simp [pairRequest], by simp [pairRequest]⟩
  rw [hb]
  refine ⟨⟨by simp [bad], ⟨none, [], by rw [l]; simp⟩, ⟨subset_rfl, by simp [pairRequest], fun x _ hx => ⟨.inl rfl, ?_, ?_, nofun⟩,
    .inl rfl⟩, tol _ ?_, ⟨.inl rfl, fun h hh => ?_⟩, .first⟩, signed_refused _ _ _ (fun s' hs' => ?_) z hz, fun x e hx => ?_⟩
  · rintro ⟨j, -, run, x, o, n, he, hn⟩
    rw [l] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he <;> cases he <;> simp at hn
  · obtain rfl : x = 0 := by have := (cl x).1 hx; fin_cases x <;> simp_all
    exact ⟨0, rfl, 1, o, [.release ()], by rw [l]; simp⟩
  · ext x; simp [cl, pairRequest]
  · have : h = (pairRequest (Γ := Γ) m 0).share := by
      induction hh with
      | first => rfl
      | next _ a _ => obtain ⟨aux, x, -, i, -, run, o, n, he⟩ := a; simp [l] at he
    subst this
    exact tol _ (by ext x; simp [hon, pairRequest])
  · obtain rfl : s' = got := by simpa [l, Log.notes] using hs'
    rw [l]; exact pair_refused hs pub _ h
  · simp [l, Log.notes] at hx

/-- At fixed oracles the bad vote leaves the session unexplained, unless the honest signer gives up. -/
theorem bad_bnd (hs : ∀ pk, Leaves Not (Γ.verify pk (code ((2, univ), m)) s)) :
    Bnd (fixed g ((trustModel (Γ := Γ) code fair).game {1} ((trustModel code fair).unexplained (trustWire code fair) 1)
      (badVote code m s))) (fun b => b) ((1 : ℕ) * ∑' k, fixed g Γ.keygen k * failKey Γ g (code ((2, univ), m)) k) := by
  obtain ⟨input, e⟩ := trust_play (g := g) {1} (badVote code m s)
  rw [Model.game, fixed_bind, e, PMF.bind_bind]
  refine (Bnd.bind_mean (ε := fun ks => failKey Γ g (code ((2, univ), m)) (ks 0)) fun ks _ => ?_).mono (fun _ _ h => h) ?_
  swap
  · rw [mean_each g _ 0 fun k => failKey Γ g (code ((2, univ), m)) k, Nat.cast_one, one_mul]
  have sound := pair_sound (Γ := Γ) (m := m) 0
  let r : Request (VoteTypes 2 Γ) := pairRequest m 0
  let d₁ : Desk 2 Γ := ⟨fun j => (ks j).1, (ks 0).2, update (fun _ => none) 0 (some r), fun _ _ _ => none⟩
  let d₂ := d₁.take 0 (1, ((2, univ), m), s)
  have l₀ : (trustStart code fair {1} ks).log = ⟨fun i => (ks i).1, [.corrupt 1]⟩ := by simp [trustStart]
  have n₁ : d₁.notes fair 0 false = [] := by simp [d₁, r, Desk.notes, sound, fair]; simp [pairRequest]
  have n₂ : d₂.notes fair 0 false = [] := by
    simp only [d₂, d₁, r, Desk.notes, Desk.take, update_self, if_pos sound, fair]
    rw [if_neg, if_neg Bool.false_ne_true]
    refine not_le.2 (lt_of_le_of_lt (card_le_card (t := {1}) fun x hx => ?_) (by simp [pairRequest]))
    simp at hx
    simp [hx.2.2]
  simp only [badVote]
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind, trust_pure (o := none) (n := []) (d := d₁)
    (by rw [l₀]; exact ⟨by simp [Log.Corrupt], ⟨fun _ e => by cases e; rfl, nofun⟩, by simp [Log.Started]⟩)
    (by rw [← n₁]; rfl), PMF.pure_bind]
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind, trust_pure (o := none) (n := []) (d := d₂)
    (by
      simp only [afterTrust, l₀, Log.add]
      refine ⟨by simp [Log.Corrupt], ⟨nofun, fun y e => ?_⟩, nofun⟩
      cases e
      refine ⟨⟨_, _, _, List.mem_cons_self⟩, ?_⟩
      rw [if_neg (by simp [trustWire])]
      exact .inr fun x hx cl => cl.2 ⟨1, by simpa [trustWire, voteWire] using hx, by simp [Log.Corrupt]⟩)
    (by rw [after_self, ← n₂]), PMF.pure_bind]
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind, trust_sign
    (by simp only [afterTrust, l₀, Log.add]; exact ⟨by simp [Log.Corrupt], ⟨nofun, nofun⟩, by simp [Log.Started]⟩)
    ⟨mem_univ _, sound⟩, after_self, PMF.bind_map, PMF.bind_bind]
  refine Bnd.then (some_bnd (code ((2, univ), m)) (ks 0)) fun o _ ho => ?_
  obtain ⟨s₀, rfl⟩ := Option.isSome_iff_exists.1 ho
  let d₃ := d₂.take 0 (0, ((2, univ), m), s₀)
  have n₃ (t : Bool) : d₃.notes fair 0 t = [.signature (d₃.votes 0 ((2, univ), m))] := by
    rw [Desk.notes, show d₃.request 0 = some r by simp [d₃, d₂, d₁, Desk.take]]
    refine (if_pos sound).trans (if_pos (le_trans (by simp [r, pairRequest]) (card_le_card (s := univ) fun x _ => ?_)))
    fin_cases x <;> simp [d₃, d₂, r, Desk.take, pairRequest, ballotOf]
  simp only [Function.comp_apply, Option.map_some, Option.bind_some, Option.elim_some]
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind, trust_pure (o := none) (n := [.signature (d₃.votes 0 ((2, univ), m))]) (d := d₃)
    (by
      simp only [afterTrust, l₀, Log.add]
      refine ⟨by simp [Log.Corrupt], ⟨nofun, fun y e => ?_⟩, nofun⟩
      cases e
      refine ⟨⟨.coordinate r, none, [], by simp [r]⟩, ?_⟩
      rw [if_neg (by simp [trustWire])]
      exact .inl ⟨0, by simp [Wire.sent, trustWire, voteWire, pairRequest]⟩)
    (by rw [after_self, ← n₃ false]; rfl), PMF.pure_bind]
  rw [Pg.serve_bind, Pg.serve_call, fixed_bind, trust_pure (o := none) (n := [.signature (d₃.votes 0 ((2, univ), m))]) (d := d₃)
    (by
      simp only [afterTrust, l₀, Log.add]
      refine ⟨by simp [Log.Corrupt], ⟨nofun, fun y e => ?_⟩, nofun⟩
      cases e
      refine ⟨⟨.coordinate r, none, [], by simp [r]⟩, ?_⟩
      rw [if_pos (show none = (trustWire (Γ := Γ) code fair).tick from rfl)]
      intro j k _ _ y hy
      simp [Wire.sent, trustWire, voteWire, pairRequest] at hy
      obtain ⟨rfl, h⟩ := hy
      obtain ⟨rfl, rfl, -⟩ := @of_decide_eq_true _ (_) h
      simp [Log.got, pairRequest])
    (by rw [after_self, ← n₃ true]), PMF.pure_bind, Pg.serve_pure, fixed_ret, PMF.pure_bind]
  exact bad_leaf hs _ (got := d₃.votes 0 ((2, univ), m)) (by simp [d₃, d₂, Desk.take]) (by simp only [afterTrust, l₀, Log.add]; rfl)

theorem trusting_loses : TrustingLoses := by
  intro Q R Γ code m s δ hs M
  refine (fixedAndRandom_fails 1 (M.game {1} (M.unexplained (trustWire code fair) 1) (badVote code m s)) _
    fun g => fails_le_of_bnd 1 (bad_bnd hs)).imp fun E h hδ => ?_
  unfold SignsExceptIn at hδ
  unfold Model.adv; push_cast at h; linarith
end Bad

/-! ## The trusting coordinator is not stalled

On the relay a bad vote fills only the place of its corrupt sender, so `T` valid votes still form a signature. -/
section Robust
variable {pub : Fin N → Γ.PK}
variable (g code) in
/-- What a step of the trusting list does, from the state `d` to the state `d'`. -/
structure Did (d : Desk N Γ) (i : Fin N) (run : ℕ) (z : Input N Γ) (o : Option ((Fin N × ℕ) × Vote N Γ))
    (n : List (Note (VoteTypes N Γ))) (d' : Desk N Γ) : Prop where
  key : d'.sk = d.sk
  request : ∀ k, d'.request k = d.request k ∨ k = run ∧ z.isLeft
  start : ∀ r, z = .inl (.coordinate r) → d'.request run = some r
  votes : ∀ k b x, d'.votes k b x = d.votes k b x ∨ ∃ s, z = .inr (some (x, b, s)) ∧ d'.votes k b x = some s
  take : ∀ b x s, z = .inr (some (x, b, s)) → d'.votes run b x = some s
  out : (o = none ∧ ∀ r, z = .inl (.sign r) → ¬ (i ∈ r.signers ∧ Sound r)) ∨ ∃ r s, z = .inl (.sign r) ∧
    o = s.map (fun s => (r.aux, i, ballotOf r, s)) ∧ s ∈ (fixed g (Γ.sign d.sk (code (ballotOf r)))).support
  notes : ∀ y ∈ n, (∀ k, y ≠ .key k) ∧ (y = .abort → z = .inr none)
  tick : z = .inr none → n = d.notes fair run true

theorem fair_notes (d : Desk N Γ) (run : ℕ) (t : Bool) : ∀ y ∈ d.notes fair run t, (∀ k, y ≠ .key k) ∧ (y = .abort → t = true) := by
  intro y hy; unfold Desk.notes at hy
  split at hy
  · split_ifs at hy
    · refine ⟨fun k e => calm_fair.1 _ _ _ k (e ▸ hy), fun e => ?_⟩
      cases t
      exacts [absurd (e ▸ hy) (calm_fair.2.1 _ _), rfl]
    · simp at hy
  · simp at hy
/-- A move leaves the game as it was, or is a step that may run. -/
theorem trust_cases {c : Config (trusting (Γ := Γ) code fair)} {x : Move (trusting (Γ := Γ) code fair)} {y}
    (hy : y ∈ (fixed g ((trustModel code fair).answer x c)).support) : y.2 = c ∨
    ∃ i run z o n d, MayTrust c.log i run z ∧ y.2 = afterTrust c i run z o n d ∧ Did g code (c.state i) i run z o n d := by
  cases x with
  | oracle o => simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, PMF.support_pure] at hy; exact .inl (hy ▸ rfl)
  | corrupt i =>
    simp only [Model.answer, if_neg (fun h : (trustModel code fair).corruptible c.log i ∧ ¬ c.log.Corrupt i => h.1)] at hy
    exact .inl (((PMF.mem_support_pure_iff _ _).1 hy) ▸ rfl)
  | ideal _ x => exact x.elim
  | step i run z =>
    by_cases h : MayTrust c.log i run z; swap
    · rw [Model.answer_step_no _ _ _ _ _ h] at hy; exact .inl (((PMF.mem_support_pure_iff _ _).1 hy) ▸ rfl)
    have plain {n d} (e : (trusting code fair).step i run z () (c.state i) = pure ((none, n), d))
        (D : Did g code (c.state i) i run z none n d) : ∃ i run z o n d, MayTrust c.log i run z ∧
        y.2 = afterTrust c i run z o n d ∧ Did g code (c.state i) i run z o n d := by
      rw [trust_pure h e, PMF.mem_support_pure_iff] at hy; exact ⟨i, run, z, _, _, _, h, hy ▸ rfl, D⟩
    refine .inr ?_
    rcases z with t | _ | v
    · cases t with
      | sign r =>
        by_cases hi : i ∈ r.signers ∧ Sound r
        · rw [trust_sign h hi, PMF.mem_support_map_iff] at hy
          obtain ⟨s, hs, rfl⟩ := hy
          exact ⟨i, run, _, _, _, _, h, rfl, rfl, fun _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, nofun,
            .inr ⟨r, s, rfl, rfl, hs⟩, by simp, nofun⟩
        · exact plain (if_neg hi) ⟨rfl, fun _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, nofun,
            .inl ⟨rfl, fun _ e => by cases e; exact hi⟩, nofun, nofun⟩
      | coordinate r =>
        refine plain rfl ⟨rfl, fun k => ?_, fun _ e => by cases e; simp, fun _ _ _ => .inl rfl, nofun, .inl ⟨rfl, nofun⟩,
          fun y hy => (fair_notes _ _ _ y hy).imp_right fun a e => by simpa using a e, nofun⟩
        by_cases e : k = run <;> simp [e]
      | _ => exact plain rfl ⟨rfl, fun _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, nofun, .inl ⟨rfl, nofun⟩, nofun, nofun⟩
    · exact plain rfl ⟨rfl, fun _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, nofun, .inl ⟨rfl, nofun⟩,
        fun y hy => (fair_notes _ _ _ y hy).imp_right fun _ _ => rfl, fun _ => rfl⟩
    · refine plain rfl ⟨rfl, fun _ => .inl rfl, nofun, fun k b x => ?_, fun b x s e => by cases e; simp [Desk.take], .inl ⟨rfl, nofun⟩,
        fun y hy => (fair_notes _ _ _ y hy).imp_right fun a e => by simpa using a e, nofun⟩
      by_cases e : k = run ∧ b = v.2.1 ∧ x = v.1
      · obtain ⟨rfl, rfl, rfl⟩ := e; exact .inr ⟨v.2.2, rfl, by simp [Desk.take]⟩
      · exact .inl (by simp only [Desk.take, if_neg e])

variable (g pub) in
/-- What holds of the log `l` and the states `st` throughout. -/
structure TrustInv (sk : Fin N → Γ.SK) (C : Finset (Fin N)) (l : List (Event (trusting (Γ := Γ) code fair)))
    (st : Fin N → Desk N Γ) : Prop where
  bad : ∀ i, (Log.mk pub l).Corrupt i ↔ i ∈ C
  key : ∀ i, (st i).sk = sk i
  request : ∀ i run r, (Log.mk pub l).Started i run (.coordinate r) → (st i).request run = some r ∧ r.aux = (i, run)
  valid : ∀ i run b x s, (st i).votes run b x = some s → x ∉ C → Valid g code pub (x, b, s)
  kept : ∀ i run b x s, some (x, b, s) ∈ (Log.mk pub l).got i run → ((st i).votes run b x).isSome
  sent : ∀ i run v, some v ∈ (trustWire code fair).sent ⟨pub, l⟩ i run → Valid g code pub v
  cast : ∀ x run r, (Log.mk pub l).Started x run (.sign r) → x ∈ r.signers → Sound r →
    ∃ s, some (x, ballotOf r, s) ∈ (trustWire code fair).sent ⟨pub, l⟩ r.aux.1 r.aux.2
  nokey : ∀ i run k, ¬ (Log.mk pub l).Noted i run (.key k)
  abort : ∀ i run, .abort ∈ (Log.mk pub l).notes i run → 1 ≤ (trustWire code fair).ticks ⟨pub, l⟩ i run
  safe : ∀ (p : Session (VoteTypes N Γ)) r v, (Log.mk pub l).first (fun v => (trustWire code fair).Over v 1 p.i p.run) = some v →
    (trustModel code fair).Live v false p r → Sure g (v.signed p r)

theorem trust_ticks (l : List (Event (trusting (Γ := Γ) code fair))) (j : Fin N) (k : ℕ) (x : Input N Γ) o n (i : Fin N) (run : ℕ) :
    (trustWire code fair).ticks ⟨pub, .step j k x o n :: l⟩ i run =
      (if j = i ∧ k = run ∧ x = .inr none then 1 else 0) + (trustWire code fair).ticks ⟨pub, l⟩ i run := by
  unfold Wire.ticks
  rcases x with t | y
  · rw [got_inl]; simp
  · rw [got_inr, @List.count_append _ (_)]; congr 1
    by_cases e : j = i ∧ k = run
    · cases y <;> simp [e, trustWire]
    · rw [if_neg e, if_neg (fun h => e ⟨h.1, h.2.1⟩)]; rfl

theorem TrustInv.step (hS : Signs Γ g) {sk : Fin N → Γ.SK} (hk : ∀ i, (pub i, sk i) ∈ (fixed g Γ.keygen).support)
    {C : Finset (Fin N)} {l st st'} (I : TrustInv g pub (code := code) sk C l st) {i run z o n}
    (hm : MayTrust ⟨pub, l⟩ i run z) (D : Did g code (st i) i run z o n (st' i)) (ne : ∀ j, j ≠ i → st' j = st j) :
    TrustInv g pub sk C (.step i run z o n :: l) st' := by
  have clean {l'} (b : ∀ i, (Log.mk (S := trusting (Γ := Γ) code fair) pub l').Corrupt i ↔ i ∈ C) x :
      (Log.mk pub l').Clean x ↔ x ∉ C := by simp [Log.Clean, Log.Party, b]
  have bad j : (Log.mk pub (.step i run z o n :: l)).Corrupt j ↔ j ∈ C := (corrupt_step ..).trans (I.bad j)
  have out : (o = none ∧ ∀ r, z = .inl (.sign r) → ¬ (i ∈ r.signers ∧ Sound r)) ∨ ∃ r s, z = .inl (.sign r) ∧
      o = some (r.aux, i, ballotOf r, s) ∧ Valid g code pub (i, ballotOf r, s) := D.out.imp_right fun ⟨r, s, a, b, c⟩ => by
    obtain ⟨s, rfl, hv⟩ := signs_some g hS _ (pub i, sk i) (hk i) s (I.key i ▸ c)
    exact ⟨r, s, a, b, hv⟩
  have nokey j k y : ¬ (Log.mk pub (.step i run z o n :: l)).Noted j k (.key y) := by
    rintro ⟨x, o', n', he, hn⟩
    rcases List.mem_cons.1 he with e | he
    · cases e; exact (D.notes _ hn).1 y rfl
    · exact I.nokey j k y ⟨x, o', n', he, hn⟩
  have abort j k (h : .abort ∈ (Log.mk pub (.step i run z o n :: l)).notes j k) :
      1 ≤ (trustWire code fair).ticks ⟨pub, .step i run z o n :: l⟩ j k := by
    rw [notes_step] at h; rw [trust_ticks]
    rcases List.mem_append.1 h with h | h
    · split_ifs at h with e
      · rw [if_pos ⟨e.1, e.2, (D.notes _ h).2 rfl⟩]; omega
      · simp at h
    · have := I.abort j k h; omega
  refine ⟨bad, fun j => ?_, fun j k r h => ?_, fun j k b x s h hx => ?_, fun j k b x s h => ?_, fun j k v h => ?_,
    fun x k r h hx hr => ?_, nokey, abort, fun p r v hv lv => ?_⟩
  · by_cases e : j = i
    · rw [e, D.key, I.key]
    · rw [ne j e, I.key]
  · rcases (started_step ..).1 h with ⟨rfl, rfl, e⟩ | h'
    · exact ⟨D.start r e, hm.2.1.1 r e⟩
    · refine ⟨?_, (I.request j k r h').2⟩
      by_cases e : j = i
      · subst e
        rcases D.request k with a | ⟨rfl, a⟩
        exacts [a ▸ (I.request j k r h').1, absurd h' (hm.2.2 a _)]
      · rw [ne j e]; exact (I.request j k r h').1
  · by_cases e : j = i; swap
    · exact I.valid j k b x s (ne j e ▸ h) hx
    subst e
    rcases D.votes k b x with a | ⟨s', rfl, a⟩
    · exact I.valid j k b x s (a ▸ h) hx
    · obtain rfl : s' = s := Option.some.inj (a.symm.trans h)
      have := (hm.2.1.2 _ rfl).2
      rw [if_neg (by simp [trustWire])] at this
      exact this.elim (fun ⟨k', a⟩ => I.sent _ k' _ a) fun a => absurd ((clean I.bad x).2 hx) (a x rfl)
  · have old (h' : some (x, b, s) ∈ (Log.mk pub l).got j k) : ((st' j).votes k b x).isSome := by
      by_cases e : j = i; swap
      · rw [ne j e]; exact I.kept j k b x s h'
      subst e
      rcases D.votes k b x with a | ⟨_, -, a⟩ <;> rw [a]
      exacts [I.kept j k b x s h', rfl]
    rcases z with t | y
    · exact old (got_inl .. ▸ h)
    · rw [got_inr] at h
      refine (List.mem_append.1 h).elim (fun h' => ?_) old
      split_ifs at h' with e
      · obtain ⟨rfl, rfl⟩ := e; rw [D.take b x s (congrArg _ (List.mem_singleton.1 h').symm)]; rfl
      · simp at h'
  · rw [sent_step] at h
    refine (List.mem_append.1 h).elim (fun h => ?_) (I.sent j k v)
    rcases out with ⟨rfl, -⟩ | ⟨r, s, -, rfl, hv⟩
    · simp [trustWire, voteWire] at h
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 h
      obtain rfl := List.mem_singleton.1 (List.mem_of_mem_filter ha)
      cases e; exact hv
  · rw [sent_step]
    rcases (started_step ..).1 h with ⟨rfl, rfl, e⟩ | h
    · rcases out with ⟨-, a⟩ | ⟨r', s, a, rfl, -⟩
      · exact absurd ⟨hx, hr⟩ (a r e)
      · cases e.symm.trans a; exact ⟨s, List.mem_append_left _ (by simp [trustWire, voteWire])⟩
    · exact (I.cast x k r h hx hr).imp fun _ => List.mem_append_right _
  · rw [first_cons] at hv
    cases hf : (Log.mk pub l).first fun v => (trustWire code fair).Over v 1 p.i p.run with
    | some v' => rw [hf] at hv; cases hv; exact I.safe p r _ hf lv
    | none =>
      rw [hf, Option.none_or] at hv
      split_ifs at hv with hP
      cases hv
      have quiet := fun h => (first_none pub l _).1 hf l List.suffix_rfl (.inr h)
      have one := hP.elim (abort _ _) id
      rw [trust_ticks] at one
      split_ifs at one with e; swap
      · exact absurd (by omega) quiet
      obtain ⟨org, i', run'⟩ := p
      obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ run = run' ∧ z = .inr none := e
      obtain ⟨hi, hs, ⟨sub, -, ap, hT⟩, -, pr, ln⟩ := lv
      obtain rfl : r.share = org := by
        generalize r.share = h at ln
        cases ln with
        | first => rfl
        | next _ _ _ hp => obtain ⟨j, -, k, aux, -, a⟩ := hp; exact absurd a (nokey _ _ _)
      have gv : r.share.com = ⟨r.share.key.1, r.share.key.2, ()⟩ :=
        pr.1.elim id fun ⟨_, _, j, _, k, _, _, a⟩ => absurd a (nokey _ _ _)
      have hT := hT.resolve_left (by simp)
      rw [gv] at sub hT
      have hs : (Log.mk pub l).Started i run (.coordinate r) := by simpa [started_step] using hs
      have relay := (hm.2.1.2 none rfl).2
      rw [if_pos (show none = (trustWire (Γ := Γ) code fair).tick from rfl)] at relay
      have held x (hx : x ∈ r.signers) (cl : (Log.mk pub (.step i run (.inr none) o n :: l)).Clean x) :
          ((st i).votes run (ballotOf r) x).isSome := by
        obtain ⟨j, rfl, k, a⟩ := (ap x hx cl).2.2.1
        obtain ⟨s, a⟩ := I.cast j k r (by simpa [started_step] using a) hx ⟨gv, sub⟩
        rw [(I.request _ _ _ hs).2] at a
        exact I.kept _ _ _ _ s (relay i run hm.1 ⟨_, hs⟩ _ a)
      refine signed_sure g _ _ _ ((st i).votes run (ballotOf r)) ?_ fun b hb => ?_
      · rw [notes_step, if_pos ⟨rfl, rfl⟩, D.tick rfl, Desk.notes, (I.request _ _ _ hs).1]
        simp only [if_pos (show Sound r from ⟨gv, sub⟩), fair]
        rw [if_pos (hT.trans (card_le_card fun x hx => mem_filter.2
          ⟨(mem_filter.1 hx).1, held x (mem_filter.1 hx).1 (mem_filter.1 hx).2⟩))]
        simp
      · change b ∈ (fixed g (each N (fun c => ((st i).votes run (ballotOf r) c).elim (pure False)
          (Γ.verify (pub c) (code (ballotOf r)))) >>= fun ok => pure (r.share.key.1 ≤ #{c ∈ r.share.key.2 | ok c}))).support at hb
        rw [mem_support_fixed_bind] at hb
        obtain ⟨ok, hok, hb⟩ := hb
        rw [(PMF.mem_support_pure_iff _ _).1 hb]
        refine hT.trans (card_le_card fun x hx => ?_)
        obtain ⟨hx, cl⟩ := mem_filter.1 hx
        obtain ⟨s, a⟩ := Option.isSome_iff_exists.1 (held x hx cl)
        have := mem_support_each g _ ok hok x
        rw [a] at this
        exact mem_filter.2 ⟨sub hx, I.valid _ _ _ _ s a ((clean bad x).1 cl) _ this⟩

/-- With a signer that always signs, no adversary stalls the trusting coordinator. -/
theorem trusting_not_stalled (hS : Signs Γ g) (C : Finset (Fin N)) (A) :
    (trustModel (Γ := Γ) code fair).adv (.fixed g) C ((trustModel code fair).stalled (trustWire code fair) 1) A = 0 := by
  rw [Model.adv, Env.Pr_fixed, fixed_false_of_support]
  · simp
  intro b hb
  obtain ⟨input, e⟩ := trust_play (g := g) C A
  rw [Model.game, mem_support_fixed_bind, e] at hb
  obtain ⟨⟨⟨p, r⟩, c⟩, hp, hb⟩ := hb
  obtain ⟨ks, hks, hp⟩ := (PMF.mem_support_bind_iff ..).1 hp
  have first (P) : ∀ v, (Log.mk (S := trusting (Γ := Γ) code fair) (fun i => (ks i).1) (C.toList.map .corrupt)).first P = some v →
      ∀ i run t, ¬ v.Started i run t := fun v hv i run t a => by
    obtain ⟨u, rfl, hu, -⟩ := first_some _ _ _ _ hv
    simpa [Log.Started] using started_suffix _ _ hu a
  obtain ⟨hpub, I⟩ := serve_keeps g _ (fun c => c.log.pub = (fun i => (ks i).1) ∧
      TrustInv g (fun i => (ks i).1) (code := code) (fun i => (ks i).2) C c.log.events c.state)
    (fun x c ⟨hp, I⟩ y hy => by
      rcases trust_cases hy with e | ⟨i, run, z, o, n, d, hm, e, D⟩ <;> rw [e]
      · exact ⟨hp, I⟩
      · exact ⟨hp, I.step hS (mem_support_each g _ ks hks) (hp ▸ hm) ((after_self c i run z o n d).symm ▸ D)
          fun j hj => after_ne c hj ..⟩)
    _ (trustStart code fair C ks) ⟨rfl, by simp [trustStart, Log.Corrupt], fun _ => rfl, by simp [trustStart, Log.Started],
      nofun, by simp [trustStart, Log.got], by simp [trustStart, Wire.sent], by simp [trustStart, Log.Started],
      by simp [trustStart, Log.Noted], by simp [trustStart, Log.notes], fun p r v hv lv => absurd lv.2.1 (first _ v hv _ _ _)⟩ _ hp
  simp only [Model.stalled] at hb
  split at hb
  · rename_i v hv
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    rw [(PMF.mem_support_pure_iff _ _).1 hb]
    exact fun ⟨lv, ns⟩ => ns (I.safe p r v (hpub ▸ hv) lv s hs)
  · rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact id
end Robust
end Common.Threshold.Witness
