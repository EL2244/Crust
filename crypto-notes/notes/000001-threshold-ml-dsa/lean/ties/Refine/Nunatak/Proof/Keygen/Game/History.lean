import Refine.Nunatak.Statement.KeygenGame
import Refine.Nunatak.Proof.Keygen.Valid
/-! # One step of the model's party, on fixed answers -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable {G : FieldQ} {κ : Kem} {Yb α β : Type}
/-- A program of a party on the answers A. -/
def ev (A : (x : PCall G κ) → x.Reply) (prog : PProg G κ α) : Option α := answered A prog.run
/-- The answers of the real game to a party with the coins cs, on the table T. -/
def ans (T : (x : Call G κ) → x.Reply) (F : Str32 → Name → Yb × KRec G) (cs : Party → κ.Coins) : (x : PCall G κ) → x.Reply
  | .oracle x => T x
  | .derive _ ss s => (F ss (.inr s)).2.pair
  | .seed _ k s => (F k (.inr s)).2
  | .keypair j => (κ.keygen (cs j)).1
  | .encaps j ek => κ.encaps ek (cs j)
  | .decaps j ct => κ.decaps (κ.keygen (cs j)).2 ct
section Ev
variable {A : (x : PCall G κ) → x.Reply}
@[simp] theorem ev_pure (a : α) : ev A (pure a) = some a := rfl
@[simp] theorem ev_failure : ev A (failure : PProg G κ α) = none := rfl
@[simp] theorem ev_bind (p : PProg G κ α) (f : α → PProg G κ β) : ev A (p >>= f) = (ev A p).bind fun a => ev A (f a) := by
  refine Eq.trans ?_ (answered_bind A p.run fun a => (f a).run)
  unfold ev
  congr 1
  show (p.run >>= _) = _
  congr 1
  funext o
  cases o <;> rfl
@[simp] theorem ev_map (f : α → β) (p : PProg G κ α) : ev A (f <$> p) = (ev A p).map f := by
  rw [← bind_pure_comp, ev_bind]; cases ev A p <;> rfl
@[simp] theorem ev_ask (x : Call G κ) : ev A (ask x) = some (A (.oracle x)) := rfl
@[simp] theorem ev_kem (x : PCall G κ) : ev A (Nunatak.Engine.Keygen.kem x) = some (A x) := rfl
@[simp] theorem ev_need (b : Prop) : ev A (need b) = if b then some () else none := by unfold need; split <;> rfl
theorem ev_ite (b : Prop) [Decidable b] (p p' : PProg G κ α) : ev A (if b then p else p') = if b then ev A p else ev A p' := by
  split <;> rfl
@[simp] theorem ev_valuesAt (st : PState G κ) (p : Party) : ev A (st.valuesAt p) = some (A (.seed p (st.keys p) st.sid)) := rfl
@[simp] theorem ev_values (st : PState G κ) (K : Piece) :
    ev A (st.values K) = some (A (.seed (st.lacker K) (st.keys (st.lacker K)) st.sid)) := rfl
@[simp] theorem ev_body (st : PState G κ) (r : ℕ) (j : Party) : ev A (st.body r j) = st.got r j := by
  unfold PState.body; split <;> simp [*]
theorem run_eq_ev {H : Hashes} (own : Bytes) (p : Program H α) : run H own p = ev (answers H own) p := rfl
end Ev

/-- The body of a message. -/
def bodyOf : Option (Msg G κ) → Option (Body G)
  | some (.body _ b) => some b
  | _ => none
/-- The digests that a first verifier takes from a body, and what a second verifier takes. -/
def digestsIn : Body G → Option (Fin 6 → Str64)
  | .digests g | .digestsFinal g _ => some g
  | _ => none
def madeIn : Body G → Option (Fin 3 × Str64 × (Dealt ⊕ ModPair) × Levels G)
  | .dealt o lv => some (0, 0, .inl o, lv)
  | .signer δ d lv => some (1, δ, .inr d, lv)
  | .signerFinal δ d lv _ => some (2, δ, .inr d, lv)
  | _ => none
/-- The round in which the party in role p proves, and the roles of its first and second verifier. -/
def provesAt (p : Role) : ℕ := if p = 2 then 3 else 2
def firstOf (p : Role) : Role := if p = 0 then 1 else 0
def secondOf (p : Role) : Role := if p = 2 then 1 else 2

/-- What one step does, on the answers A. -/
structure Stepped (A : (x : PCall G κ) → x.Reply) (st : PState G κ) (box out : Outbox G κ) (st' : PState G κ) : Prop where
  same : st'.me = st.me ∧ st'.roles = st.roles ∧ st'.fresh = st.fresh ∧ st'.stopped = st.stopped
  stage : st'.stage = st.stage + 1 ∧ st.stage ≤ 9
  keys : 3 ≤ st.stage → st'.sid = st.sid ∧ st'.keys = st.keys
  /-- Only bodies of the round before are kept, from the input, and only after their heads were as expected. -/
  got : ∀ r j, st'.got r j = st.got r j ∨ r + 1 = st.stage ∧ 3 ≤ st.stage ∧ st'.got r j = bodyOf (box j) ∧ st'.got r j ≠ none
  kept : st.stage ≤ 8 → st'.kept = st.kept
  own : out st.me = none ∧ (st.stage = 9 → out = fun _ => none) ∧ (st.stage < 2 → ∀ j ≠ st.me, out j = out (st.me + 1))
  heads : ∀ j hd b, out j = some (.body hd b) → ev A (st'.headsTo st.stage j) = some hd ∧
    (st.role ≠ 0 → j ≠ st.roles 0 → st.stage = st.role.val + 1 → b.head = hd.1)
  dealt : st.stage = 2 → st.role = 0 → ∃ o lv, bodyOf (out (st.roles 2)) = some (.dealt o lv) ∧ ev A st'.dealtTwoAtD = some o
  proved : st.stage = provesAt st.role → ∃ g δ stmt lv, (bodyOf (out (st.roles (firstOf st.role)))).bind digestsIn = some g ∧
    (bodyOf (out (st.roles (secondOf st.role)))).bind madeIn = some (st.role, δ, stmt, lv) ∧
    ev A (st'.digestsOf st.role δ stmt lv) = some g
section Steps
variable {A : (x : PCall G κ) → x.Reply} {st : PState G κ}
/-- Each result of the program on the answers A meets Q. -/
def Post (A : (x : PCall G κ) → x.Reply) (prog : PProg G κ α) (Q : α → Prop) : Prop := ∀ a, ev A prog = some a → Q a
theorem Post.bind {x : PProg G κ α} {f : α → PProg G κ β} {Q} (h : ∀ a, ev A x = some a → Post A (f a) Q) :
    Post A (x >>= f) Q := fun b e => by
  rw [ev_bind] at e
  obtain ⟨a, ea, eb⟩ := Option.bind_eq_some_iff.1 e
  exact h a ea b eb
theorem Post.pure {a : α} {Q : α → Prop} (h : Q a) : Post A (pure a : PProg G κ α) Q := fun _ e => Option.some.inj e ▸ h
theorem Post.failure {Q : α → Prop} : Post A (failure : PProg G κ α) Q := fun _ e => nomatch e
theorem Post.keys {f : Party → PProg G κ (Party × Body G)} (h : ∀ j, Post A (f j) (·.1 = j)) (l : List Party) :
    Post A (l.mapM f) fun ms => ms.map (·.1) = l := by
  induction l with
  | nil => exact .pure rfl
  | cons j l ih =>
    rw [List.mapM_cons]
    exact .bind fun m em => .bind fun ms es => .pure (by rw [List.map_cons, h j m em, ih ms es])
/-- The state after bodies of round r from the input box are kept. -/
def Took (box : Outbox G κ) (r : ℕ) (st st' : PState G κ) : Prop := st' = { st with got := st'.got } ∧
  ∀ s j, st'.got s j = st.got s j ∨ s = r ∧ st'.got s j = bodyOf (box j) ∧ st'.got s j ≠ none
theorem Took.refl (box : Outbox G κ) (r) (st : PState G κ) : Took box r st st := ⟨rfl, fun _ _ => .inl rfl⟩
theorem Took.trans {box : Outbox G κ} {r} {s₁ s₂ s₃ : PState G κ} (a : Took box r s₁ s₂) (b : Took box r s₂ s₃) :
    Took box r s₁ s₃ :=
  ⟨by rw [b.1, a.1], fun s j => (b.2 s j).elim (fun e => by rw [e]; exact a.2 s j) .inr⟩
theorem take_post (r j) (box : Outbox G κ) : Post A (st.take r j box) fun y => Took box r st y.2 := by
  unfold PState.take
  split
  · rename_i hd b e
    have k : Took box r st (st.keep r j b) := ⟨rfl, fun s i => by
      by_cases hs : s = r
      · by_cases hi : i = j
        · subst hs hi; simp [PState.keep, e, bodyOf]
        · subst hs; simp [PState.keep, hi]
      · simp [PState.keep, hs]⟩
    refine .bind fun _ _ => ?_
    dsimp only
    split <;> refine .bind fun _ _ => ?_ <;> split <;> exact .bind fun _ _ => .bind fun _ _ => .pure k
  · exact .failure
theorem takes_post (r) (box : Outbox G κ) (l : List Party) (st : PState G κ) :
    Post A (l.foldlM (fun st j => do pure (← st.take r j box).2) st) (Took box r st) := by
  induction l generalizing st with
  | nil => exact .pure (.refl ..)
  | cons j l ih =>
    rw [List.foldlM_cons]
    refine .bind fun s es a ea => ?_
    exact (Post.bind (fun y ey => .pure (take_post _ _ _ y ey)) s es : Took box r st s).trans (ih s a ea)
/-- The messages of round r for the bodies ms. -/
def Sent (A : (x : PCall G κ) → x.Reply) (st : PState G κ) (r : ℕ) (ms : List (Party × Body G)) (out : Outbox G κ) : Prop :=
  ∀ j, bodyOf (out j) = (ms.find? (·.1 = j)).map (·.2) ∧ (j ∉ ms.map (·.1) → out j = none) ∧
    ∀ hd b, out j = some (.body hd b) → ev A (st.headsTo r j) = some hd
theorem sendWith_post (r) (ms : List (Party × Body G)) : Post A (st.sendWith r ms) (Sent A st r ms) := by
  unfold PState.sendWith
  refine .bind fun hs e => .pure ?_
  induction ms generalizing hs with
  | nil => obtain rfl := Option.some.inj e; exact fun j => ⟨rfl, fun _ => rfl, fun _ _ e => nomatch e⟩
  | cons m ms ih =>
    rw [List.mapM_cons] at e
    simp only [ev_bind, ev_pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_, ⟨hd, eh, rfl⟩, hs, es, rfl⟩ := e
    intro j
    obtain ⟨a, b, c⟩ := ih hs es j
    by_cases hj : m.1 = j
    · subst hj
      refine ⟨by simp [bodyOf], fun n => absurd (List.mem_cons_self ..) n, fun hd' b' e => ?_⟩
      simp only [List.find?_cons, decide_true, Option.map_some, Option.some.injEq, Msg.body.injEq] at e
      exact e.1 ▸ eh
    · simp only [List.find?_cons, hj, decide_false, List.map_cons, List.mem_cons, not_or] at a b c ⊢
      exact ⟨a, fun n => b n.2, c⟩
theorem Sent.head {r ms} {out : Outbox G κ} (o : Sent A st r ms out) {j hd b δ} (x : out j = some (.body hd b)) (n : st.role ≠ 0)
    (d : ev A (st.delta st.role) = some δ) (hm : ∀ m ∈ ms, m.1 = j → m.2.head = some δ) : b.head = hd.1 := by
  have k := (o j).2.2 hd b x
  have l := (o j).1
  rw [x] at l
  obtain ⟨m, em, rfl⟩ := Option.map_eq_some_iff.1 l.symm
  simp only [PState.headsTo, n, if_false, ev_bind, ev_map, d, Option.map_some, Option.bind_some] at k
  split at k <;> simp only [ev_bind, ev_pure, Option.bind_eq_some_iff, Option.some.injEq] at k <;> obtain ⟨_, -, rfl⟩ := k <;>
    exact hm m (List.mem_of_find?_eq_some em) (by simpa using List.find?_some em)
theorem sent_nil (r) : Sent A st r [] fun _ => none := fun _ => ⟨rfl, fun _ => rfl, fun _ _ e => nomatch e⟩
theorem prove_post (p u l₁ v l₂ δ stmt) :
    Post A (st.prove p u l₁ v l₂ δ stmt) fun y => ev A (st.digestsOf p δ stmt y.1) = some y.2 := by
  unfold PState.prove
  refine .bind fun salt hs => .bind fun _ _ => .bind fun _ _ => .bind fun g₀ h₀ => .bind fun ⟨_, _, _⟩ _ => ?_
  refine .bind fun g₁ h₁ => .bind fun _ _ => .bind fun g₂ h₂ => .bind fun _ _ => .bind fun g₃ h₃ => .bind fun _ _ =>
    .bind fun g₄ h₄ => .bind fun _ _ => .bind fun g₅ h₅ => .pure ?_
  obtain rfl := Option.some.inj h₀
  obtain rfl := Option.some.inj h₁
  obtain rfl := Option.some.inj h₂
  obtain rfl := Option.some.inj h₃
  obtain rfl := Option.some.inj h₄
  obtain rfl := Option.some.inj h₅
  unfold PState.digestsOf
  rw [ev_bind, hs]
  rfl
theorem me_eq (st : PState G κ) {k : Role} (h : st.role = k) : st.me = st.roles k := by
  rw [← h, PState.role, Equiv.apply_symm_apply]
theorem role_two (a : ¬ st.role = 0) (b : ¬ st.role = 1) : st.role = 2 := by
  revert a b; generalize st.role = k; revert k; decide
theorem not_other (st : PState G κ) : st.me ∉ st.others := by simp [PState.others]
/-- A step from round 3 on in which the party does not prove. -/
theorem late {box out : Outbox G κ} {s₁ : PState G κ} {s ms} (e : st.stage = s + 1) (lo : 2 ≤ s) (hi : s ≤ 7)
    (t : Took box s st s₁) (o : Sent A s₁ (s + 1) ms out) (me : st.me ∉ ms.map (·.1)) (no : ¬ (s = 2 ∧ st.role = 2)) :
    Stepped A st box out { s₁ with stage := s + 2 } := by
  obtain ⟨t₁, t₂⟩ := t
  generalize s₁.got = got at t₁ t₂
  subst t₁
  have r : st.role.val ≤ 2 := Nat.le_of_lt_succ st.role.isLt
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [e], by omega⟩, fun _ => ⟨rfl, rfl⟩, fun r j => (t₂ r j).imp id fun a => ⟨by omega, by omega, a.2⟩,
    fun _ => rfl, ⟨(o _).2.1 me, by omega, by omega⟩, fun j hd b x => ⟨e ▸ (o j).2.2 hd b x, fun _ _ z => ?_⟩, by omega, fun z => ?_⟩
  · exact absurd ⟨by omega, Fin.ext (by show _ = 2; omega)⟩ no
  · unfold provesAt at z
    split at z
    · exact absurd ⟨by omega, ‹_›⟩ no
    · omega
theorem two_le (p : Role) : 2 ≤ provesAt p := by unfold provesAt; split <;> omega
theorem succ_ne (i : Party) : i + 1 ≠ i := by revert i; decide
theorem apart (ρ : Roles) : ρ 0 ≠ ρ 1 ∧ ρ 0 ≠ ρ 2 ∧ ρ 1 ≠ ρ 2 ∧ ρ 1 ≠ ρ 0 ∧ ρ 2 ≠ ρ 0 ∧ ρ 2 ≠ ρ 1 := by
  simp only [ne_eq, ρ.injective.eq_iff]; decide
/-- A step of round 0 or 1: one broadcast. -/
theorem stepped_early {box : Outbox G κ} {st' : PState G κ} {m : Msg G κ} (lo : st.stage < 2) (b : ∀ hd b, m ≠ .body hd b)
    (e : st' = { st with stage := st.stage + 1, heard₀ := st'.heard₀, heard₁ := st'.heard₁ }) :
    Stepped A st box (fun j => if j = st.me then none else some m) st' := by
  have := two_le st.role
  rw [e]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, by omega⟩, by omega, fun _ _ => .inl rfl, fun _ => rfl,
    ⟨if_pos rfl, by omega, fun _ j hj => by simp only [hj, succ_ne, if_false]⟩, fun j hd x y => ?_, by omega, by omega⟩
  split at y
  · exact nomatch y
  · exact absurd (Option.some.inj y) (b hd x)
variable {box : Outbox G κ} {X : Rho → Mat}
theorem round₂_post (s : st.stage = 2) : Post A (st.round₂ box) fun o => Stepped A st box o.1 o.2 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₂
  iterate 7 refine .bind fun _ _ => ?_
  dsimp only
  split <;> rename_i e
  · have e : st.role = 0 := e
    refine .bind fun _ hA => .bind fun _ hB => .bind fun _ h₁ => .bind fun ⟨lv, g⟩ z => .bind fun out eo => .pure ?_
    have o := sendWith_post _ _ _ eo
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [s], by omega⟩, by omega, fun _ _ => .inl rfl, fun _ => rfl,
      ⟨(o _).2.1 (by simp [me_eq st e, *]), by omega, by omega⟩, fun j hd b x => ⟨by rw [s]; exact (o j).2.2 hd b x, fun n => absurd e n⟩,
      fun _ _ => ⟨_, lv, by simpa [n₃] using (o (st.roles 2)).1, ?_⟩, fun _ => ?_⟩
    · simp only [PState.dealtTwoAtD, ev_bind, hA, hB, h₁, Option.bind_some, ev_pure]
    · rw [e]
      refine ⟨g, 0, _, lv, ?_, ?_, prove_post _ _ _ _ _ _ _ _ z⟩ <;> rw [(o _).1]
      · simp [firstOf, digestsIn]
      · simp [secondOf, madeIn, n₃]
  have e : ¬ st.role = 0 := e
  split <;> rename_i e'
  · have e' : st.role = 1 := e'
    refine .bind fun _ h₁ => .bind fun _ _ => .bind fun _ _ => .bind fun δ hδ => .bind fun ⟨lv, g⟩ z => .bind fun out eo => .pure ?_
    have o := sendWith_post _ _ _ eo
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [s], by omega⟩, by omega, fun _ _ => .inl rfl, fun _ => rfl,
      ⟨(o _).2.1 (by simp [me_eq st e', *]), by omega, by omega⟩, fun j hd b x => ⟨by rw [s]; exact (o j).2.2 hd b x, fun _ n _ => ?_⟩,
      fun _ n => absurd n e, fun _ => ?_⟩
    · refine o.head (δ := δ) x e ?_ fun m hm z => ?_
      · simp only [PState.delta, PState.role, show st.roles.symm st.me = 1 from e', or_true, if_true, ev_bind, h₁, hδ, Option.bind_some]
      · rcases List.mem_pair.1 hm with rfl | rfl
        · exact absurd z.symm n
        · rfl
    · rw [e']
      refine ⟨g, δ, _, lv, ?_, ?_, prove_post _ _ _ _ _ _ _ _ z⟩ <;> rw [(o _).1]
      · simp [firstOf, digestsIn]
      · simp [secondOf, madeIn, n₂]
  · have e₂ := role_two e e'
    exact .pure ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [s], by omega⟩, by omega, fun _ _ => .inl rfl, fun _ => rfl,
      ⟨rfl, by omega, by omega⟩, fun _ _ _ x => (nomatch x), fun _ n => absurd n e, fun z => by simp [s, e₂, provesAt] at z⟩
theorem round₃_post (s : st.stage = 3) : Post A (st.round₃ box) fun o => Stepped A st box o.1 o.2 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₃
  dsimp only
  split <;> rename_i e
  · exact .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => .bind fun _ eo => .pure
      (late (s := 2) s le_rfl (by omega) (take_post _ _ _ _ t) (sendWith_post _ _ _ eo) (by simp [me_eq st e, *]) (by simp [e]))
  split <;> rename_i e'
  · exact .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => .bind fun _ eo => .pure
      (late (s := 2) s le_rfl (by omega) (take_post _ _ _ _ t) (sendWith_post _ _ _ eo) (by simp [me_eq st e', *]) (by simp [e']))
  have e₂ := role_two e e'
  refine .bind fun _ _ => .bind fun ⟨_, s₁⟩ t₁ => .bind fun ⟨_, s₂⟩ t₂ => ?_
  obtain ⟨t, t'⟩ : Took box 2 st s₂ := (take_post _ _ _ _ t₁).trans (take_post _ _ _ _ t₂)
  generalize s₂.got = got at t t'
  subst t
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ h₂ => .bind fun _ _ => .bind fun _ _ => .bind fun δ hδ =>
    .bind fun ⟨lv, g⟩ z => .bind fun out eo => .pure ?_
  have o := sendWith_post _ _ _ eo
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [s], by omega⟩, fun _ => ⟨rfl, rfl⟩,
    fun r j => (t' r j).imp id fun a => ⟨by omega, by omega, a.2⟩, fun _ => rfl,
    ⟨(o _).2.1 (by simp [me_eq st e₂, *]), by omega, by omega⟩, fun j hd b x => ⟨by rw [s]; exact (o j).2.2 hd b x, fun _ n _ => ?_⟩,
    by omega, fun _ => ?_⟩
  · refine o.head (δ := δ) x e ?_ fun m hm z => ?_
    · simp only [PState.delta, PState.role, show st.roles.symm st.me = 2 from e₂, show (2 : Role) ≠ 0 by decide,
        show (2 : Role) ≠ 1 by decide, or_true, if_true, if_false, ev_bind]
      exact Option.bind_eq_some_iff.2 ⟨_, h₂, hδ⟩
    · rcases List.mem_pair.1 hm with rfl | rfl
      · exact absurd z.symm n
      · rfl
  · rw [e₂]
    refine ⟨g, δ, _, lv, ?_, ?_, prove_post _ _ _ _ _ _ _ _ z⟩ <;> rw [(o _).1]
    · simp [firstOf, digestsIn]
    · simp [secondOf, madeIn, n₁]
theorem round₄_post (s : st.stage = 4) : Post A (st.round₄ box) fun o => Stepped A st box o.1 o.2 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₄
  dsimp only
  split <;> rename_i e
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => ?_
    split
    swap; exact .failure
    exact .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ eo => .pure
      (late (s := 3) s (by omega) (by omega) (take_post _ _ _ _ t) (sendWith_post _ _ _ eo) (by simp [me_eq st e, *]) (by simp))
  split <;> rename_i e'
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => ?_
    split
    swap; exact .failure
    exact .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ eo => .pure
      (late (s := 3) s (by omega) (by omega) (take_post _ _ _ _ t) (sendWith_post _ _ _ eo) (by simp [me_eq st e', *]) (by simp))
  refine .bind fun _ _ => .bind fun ⟨_, _⟩ t₁ => .bind fun ⟨_, _⟩ t₂ => .bind fun _ _ => ?_
  split
  swap; exact .failure
  refine .bind fun _ _ => ?_
  split
  swap; exact .failure
  iterate 4 refine .bind fun _ _ => ?_
  exact .pure (late (s := 3) s (by omega) (by omega) ((take_post _ _ _ _ t₁).trans (take_post _ _ _ _ t₂)) (sent_nil _)
    (by simp) (by simp))
theorem Took.me {box : Outbox G κ} {r} {s₁ s₂ : PState G κ} (t : Took box r s₁ s₂) : s₂.me = s₁.me := by rw [t.1]
theorem rho_send {s₁ : PState G κ} (s : st.stage = 5) (t : Took box 4 st s₁) : Post A (do
    let ms ← s₁.others.mapM fun j => do pure (j, Body.rho (← s₁.rhoOpening (fun _ => none) j))
    pure (← s₁.sendWith 5 ms, { s₁ with stage := 6 })) fun o => Stepped A st box o.1 o.2 :=
  .bind fun ms em => .bind fun _ eo => .pure (late (s := 4) s (by omega) (by omega) t (sendWith_post _ _ _ eo)
    (by rw [Post.keys (fun j => .bind fun _ _ => .pure rfl) _ ms em, ← t.me]; exact not_other _) (by simp))
theorem round₅_post (s : st.stage = 5) : Post A (st.round₅ (fun _ => none) box) fun o => Stepped A st box o.1 o.2 := by
  unfold PState.round₅
  dsimp only
  split
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => ?_
    split
    swap; exact .failure
    exact .bind fun _ _ => .bind fun _ _ => .pure
      (late (s := 4) s (by omega) (by omega) (take_post _ _ _ _ t) (sent_nil _) (by simp) (by simp))
  split
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => ?_
    split
    swap; exact .failure
    refine .bind fun _ _ => .bind fun _ _ => .bind fun _ e => ?_
    obtain rfl := Option.some.inj e
    exact rho_send s (take_post _ _ _ _ t)
  · refine .bind fun _ _ => .bind fun _ e => ?_
    obtain rfl := Option.some.inj e
    exact rho_send s (.refl ..)
theorem round₆_post (s : st.stage = 6) : Post A (st.round₆ (fun _ => none) X box) fun o => Stepped A st box o.1 o.2 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := apart st.roles
  unfold PState.round₆
  dsimp only
  split <;> rename_i e
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t₁ => .bind fun ⟨_, _⟩ t₂ => .bind fun _ _ => .bind fun ms em => .bind fun _ eo => .pure
      (late (s := 5) s (by omega) (by omega) ((take_post _ _ _ _ t₁).trans (take_post _ _ _ _ t₂)) (sendWith_post _ _ _ eo) ?_ (by simp))
    rw [Post.keys (fun j => .bind fun _ _ => .bind fun _ _ => .pure rfl) _ ms em]
    simp [me_eq st e, *]
  · exact .bind fun _ _ => .bind fun ⟨_, _⟩ t => .pure
      (late (s := 5) s (by omega) (by omega) (take_post _ _ _ _ t) (sent_nil _) (by simp) (by simp))
theorem round₇_post (s : st.stage = 7) : Post A (st.round₇ (fun _ => none) X box) fun o => Stepped A st box o.1 o.2 := by
  unfold PState.round₇
  split
  · exact .bind fun _ _ => .pure (late (s := 6) s (by omega) (by omega) (.refl ..) (sent_nil _) (by simp) (by simp))
  · refine .bind fun _ _ => .bind fun ⟨_, _⟩ t => .bind fun _ _ => .bind fun ms em => .bind fun _ eo => .pure
      (late (s := 6) s (by omega) (by omega) (take_post _ _ _ _ t) (sendWith_post _ _ _ eo) ?_ (by simp))
    rw [Post.keys (fun j => .bind fun _ _ => .pure rfl) _ ms em, ← (take_post _ _ _ _ t).me]
    exact not_other _
theorem round₈_post (s : st.stage = 8) : Post A (st.round₈ (fun _ => none) X box) fun o => Stepped A st box o.1 o.2 := by
  unfold PState.round₈
  refine .bind fun _ _ => .bind fun s₁ t => .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => .bind fun ms em =>
    .bind fun _ eo => .pure (late (s := 7) s (by omega) le_rfl (takes_post _ _ _ _ _ t) (sendWith_post _ _ _ eo) ?_ (by simp))
  rw [Post.keys (fun j => .bind fun _ _ => .bind fun _ _ => .pure rfl) _ ms em, ← (takes_post _ _ _ _ _ t).me]
  exact not_other _
theorem last_post (s : st.stage = 9) : Post A (st.last (fun _ => none) X box) fun o => Stepped A st box o.1 o.2 := by
  unfold PState.last
  refine .bind fun _ _ => .bind fun s₁ t => .bind fun _ _ => .bind fun ⟨_, _⟩ _ => .bind fun _ _ => .bind fun ⟨_, _⟩ _ =>
    .bind fun ⟨_, _⟩ _ => ?_
  iterate 7 refine .bind fun _ _ => ?_
  obtain ⟨t, t'⟩ := takes_post _ _ _ _ _ t
  generalize s₁.got = got at t t'
  subst t
  have : provesAt st.role ≤ 3 := by unfold provesAt; split <;> omega
  exact .pure ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨by simp [s], by omega⟩, fun _ => ⟨rfl, rfl⟩,
    fun r j => (t' r j).imp id fun a => ⟨by omega, by omega, a.2⟩, by omega, ⟨rfl, fun _ => rfl, by omega⟩,
    fun _ _ _ x => (nomatch x), by omega, by omega⟩
end Steps
theorem stepped {A : (x : PCall G κ) → x.Reply} {st st' : PState G κ} {box out} (expandA : Rho → Mat)
    (h : ev A (st.step (fun _ => none) expandA box) = some (out, st')) : Stepped A st box out st' := by
  unfold PState.step at h
  split at h <;> rename_i s
  · refine (?_ : Post A st.round₀ fun o => Stepped A st box o.1 o.2) _ h
    unfold PState.round₀
    exact .bind fun _ _ => .pure (stepped_early (by omega) (fun _ _ e => nomatch e) (by rw [s]))
  · refine (?_ : Post A (st.round₁ box) fun o => Stepped A st box o.1 o.2) _ h
    unfold PState.round₁
    exact .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .pure (stepped_early (by omega) (fun _ _ e => nomatch e) (by rw [s]))
  · exact round₂_post s _ h
  · exact round₃_post s _ h
  · exact round₄_post s _ h
  · exact round₅_post s _ h
  · exact round₆_post s _ h
  · exact round₇_post s _ h
  · exact round₈_post s _ h
  · exact last_post s _ h
  · exact nomatch h

theorem third_ne {i c : Party} (h : i ≠ c) : third i c ≠ i ∧ third i c ≠ c ∧ third (third i c) c = i ∧ third (third i c) i = c ∧
    third c i = third i c := by revert i c; decide
theorem honest_cases {i j c : Party} (h : i ≠ c) (hj : j ≠ c) : j = i ∨ j = third i c := by revert i j c; decide

end Refine.Nunatak.Keygen.Game
