import Nunatak.Engine.Keygen.Proof.Coupling.Next
/-! # What holds of every run

`Good` lists facts on a run that each step keeps: a body from the other honest party is one that it sent, at one name
`sid`; a party holds the bodies of the rounds that it passed; and the honest pair's record is drawn once a party has read
it. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

/-! ## Parties and roles -/

theorem third_ne {i c : Party} (h : i ≠ c) : third i c ≠ i ∧ third i c ≠ c ∧ third (third i c) c = i := by
  revert i c; decide
theorem honest_cases {i c : Party} (h : i ≠ c) : i = c + 1 ∧ third i c = c + 2 ∨ i = c + 2 ∧ third i c = c + 1 := by
  revert i c; decide
theorem eq_third {i c j : Party} (h : i ≠ c) (h1 : j ≠ i) (h2 : j ≠ c) : j = third i c := by
  revert i c j; decide
theorem succ_ne (c : Party) : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 1 ≠ c + 2 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 := by
  revert c; decide
theorem role_cases (a : Role) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

variable (c : Party)

/-- The facts that hold of every run `r` with the index `k`, beside the table `T`. -/
structure Good (T : Table G κ Yb) (k : ℕ) (r : Run G κ Yb) : Prop where
  me : ∀ i, (r.party i).me = i
  roles : ∀ i, (r.party i).roles = r.roles
  sent_lt : ∀ ρ h j, r.sent ρ h j ≠ none → ρ < (r.party h).stage
  got_lt : ∀ i ρ j, (r.party i).got ρ j ≠ none → ρ + 1 < (r.party i).stage ∧ 2 ≤ ρ
  got_sent : ∀ i, i ≠ c → ∀ ρ b, (r.party i).got ρ (third i c) = some b →
    (∃ hd, r.sent ρ (third i c) i = some (.body hd b)) ∧ (r.party i).sid = (r.party (third i c)).sid
  got_some : ∀ i ρ, ρ + 1 < (r.party i).stage → ∀ j ∈ sendersAt (r.party i) (ρ + 1), (r.party i).got ρ j ≠ none
  drawn : ∀ i, 3 ≤ (r.party i).stage → (r.roles.symm i ≠ 2 ∨ 4 ≤ (r.party i).stage) → T (.vals k (r.party i).sid) ≠ none
  le : ∀ i, (r.party i).stage ≤ 10
  kept : ∀ i, (r.party i).kept.isSome ↔ (r.party i).stage = 10
  second : ∀ i, r.roles.symm i = 2 → 4 ≤ (r.party i).stage →
    (A.dealtTwoAtE₂ (r.party i)).isSome ∧ (A.dOneAtE₂ (r.party i)).isSome
  first : ∀ i, r.roles.symm i = 1 → 5 ≤ (r.party i).stage → (A.dTwoAtE₁ (r.party i)).isSome

variable {c}
theorem Good.role {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) (i : Party) :
    (r.party i).role = r.roles.symm i := by rw [PState.role, g.roles, g.me]
theorem Good.mono {T T' : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) (e : Extends T T') : Good c T' k r :=
  { g with
    drawn := fun i h h' => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (g.drawn i h h'); rw [e _ _ hv]; simp }
theorem Good.init (T : Table G κ Yb) (k : ℕ) (roles : Roles) (coins : Party → Party → κ.Coins) (fresh : Party → Str32)
    (key : Str32) (tb : Tables G Yb) :
    Good c T k (⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, tb⟩ : Run G κ Yb) := by
  constructor <;> simp [PState.init]

theorem sendersAt_congr {st st' : PState G κ} (h1 : st'.me = st.me) (h2 : st'.roles = st.roles) (n : ℕ) :
    sendersAt st' n = sendersAt st n := by
  unfold sendersAt A.signers PState.others PState.role; simp only [h1, h2]
theorem me_not_mem_senders (st : PState G κ) (n : ℕ) : st.me ∉ sendersAt st n := by
  have h : ∀ a, st.me = st.roles a → st.role = a := fun a e => by rw [PState.role, e]; simp
  have h2 := role_cases st.role
  unfold sendersAt A.signers PState.others
  split <;> (try split_ifs) <;> simp <;> (try refine ⟨fun e => ?_, fun e => ?_⟩) <;> (try intro e) <;>
    have := h _ e <;> simp_all

theorem inboxOf_third {r : Run G κ Yb} {i : Party} (hi : i ≠ c) {bad : Option (Msg G κ)} {honest : Bool} {m : Msg G κ}
    (h : inboxOf c r i bad honest (third i c) = some m) :
    r.sent ((r.party i).stage - 1) (third i c) i = some m ∧
      ((r.party i).stage ≤ 2 ∨ (r.party i).sid = (r.party (third i c)).sid) := by
  simp only [inboxOf, if_neg (third_ne hi).2.1, if_true] at h
  split_ifs at h with e
  exact ⟨h, e.2.2⟩

/-- A stop keeps the facts. -/
theorem Good.stop {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) (i : Party) (s : ℕ) :
    Good c T k (r.after i s none) := by
  have e : ∀ j, ((r.after i s none).party j) = { r.party j with stopped := ((r.after i s none).party j).stopped } := fun j => by
    by_cases h : j = i
    · subst h; simp [Run.after, PState.stop]
    · simp [Run.after, update_of_ne h]
  have es : ∀ j n, sendersAt ((r.after i s none).party j) n = sendersAt (r.party j) n := fun j n =>
    sendersAt_congr (by rw [e]) (by rw [e]) n
  refine ⟨fun j => by rw [e]; exact g.me j, fun j => by rw [e]; exact g.roles j, fun ρ h j => by rw [e]; exact g.sent_lt ρ h j,
    fun j => by rw [e]; exact g.got_lt j, fun j hj ρ b => by rw [e j, e (third j c)]; exact g.got_sent j hj ρ b,
    fun j ρ h => by rw [es]; rw [e] at h ⊢; exact g.got_some j ρ h, fun j => by rw [e]; exact g.drawn j,
    fun j => by rw [e]; exact g.le j, fun j => by rw [e]; exact g.kept j, fun j => by rw [e]; exact g.second j,
    fun j => by rw [e]; exact g.first j⟩

/-- A step keeps the facts. -/
theorem Good.next {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c)
    {bad : Option (Msg G κ)} {honest : Bool} {out : Outbox G κ} {st' : PState G κ}
    (n : Next (r.party i) (inboxOf c r i bad honest) st')
    (hd : 3 ≤ st'.stage → (r.roles.symm i ≠ 2 ∨ 4 ≤ st'.stage) → T (.vals k st'.sid) ≠ none) :
    Good c T k (r.after i (r.party i).stage (some (out, st'))) := by
  set r' := r.after i (r.party i).stage (some (out, st'))
  have ei : r'.party i = st' := by simp [r', Run.after]
  have eo : ∀ j, j ≠ i → r'.party j = r.party j := fun j h => by simp [r', Run.after, update_of_ne h]
  have er : r'.roles = r.roles := rfl
  have es : ∀ ρ h j, ρ ≠ (r.party i).stage ∨ h ≠ i → r'.sent ρ h j = r.sent ρ h j := fun ρ h j e => by
    by_cases hρ : ρ = (r.party i).stage
    · subst hρ; simp [r', Run.after, update_of_ne (e.resolve_left fun x => x rfl)]
    · simp [r', Run.after, update_of_ne hρ]
  have hst : ∀ j, (r.party j).stage ≤ (r'.party j).stage := fun j => by
    by_cases h : j = i
    · subst h; rw [ei, n.stage]; omega
    · rw [eo j h]
  have hsid : ∀ j, 3 ≤ (r.party j).stage → (r'.party j).sid = (r.party j).sid := fun j h3 => by
    by_cases h : j = i
    · subst h; rw [ei]; exact (n.sid h3).1
    · rw [eo j h]
  have hgot : ∀ ρ j, (r.party i).got ρ j ≠ none → st'.got ρ j = (r.party i).got ρ j := fun ρ j h =>
    n.old ρ j (Or.inl (by have := (g.got_lt i ρ j h).1; omega))
  have hnew : ∀ ρ j, st'.got ρ j ≠ none → (r.party i).got ρ j = none →
      ρ + 1 = (r.party i).stage ∧ j ∈ sendersAt (r.party i) (r.party i).stage := fun ρ j h h' => by
    by_contra hn; rw [n.old ρ j (by tauto)] at h; exact h h'
  have h3 : ∀ j, j ∈ sendersAt (r.party i) (r.party i).stage → 3 ≤ (r.party i).stage := fun j h => by
    unfold sendersAt at h; split at h <;> first | omega | simp at h
  have hold : ∀ j ρ b, (r.party j).got ρ (third j c) = some b → j ≠ c →
      (∃ hd, r'.sent ρ (third j c) j = some (.body hd b)) ∧ (r'.party j).sid = (r'.party (third j c)).sid :=
    fun j ρ b h hj => by
      obtain ⟨⟨hd, e1⟩, e2⟩ := g.got_sent j hj ρ b h
      have l1 := g.got_lt j ρ _ (by rw [h]; simp)
      have l2 := g.sent_lt ρ _ j (by rw [e1]; simp)
      refine ⟨⟨hd, by rw [es, e1]; by_cases e : third j c = i; exacts [Or.inl (by rw [← e]; omega), Or.inr e]⟩, ?_⟩
      rw [hsid j (by omega), hsid _ (by omega), e2]
  refine ⟨fun j => ?_, fun j => ?_, fun ρ h j e => ?_, fun j ρ j' e => ?_, fun j hj ρ b e => ?_, fun j ρ h j' hj' => ?_,
    fun j h h' => ?_, fun j => ?_, fun j => ?_, fun j h h' => ?_, fun j h h' => ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei, n.me, g.me]
    · rw [eo j hji, g.me]
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei, n.roles, g.roles, er]
    · rw [eo j hji, g.roles, er]
  · by_cases e' : ρ = (r.party i).stage ∧ h = i
    · rw [e'.1, e'.2, ei, n.stage]; omega
    · rw [es ρ h j (by tauto)] at e; exact (g.sent_lt ρ h j e).trans_le (hst h)
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei] at e ⊢
      by_cases e' : (r.party j).got ρ j' = none
      · obtain ⟨a, b⟩ := hnew ρ j' e e'; have := h3 _ b; rw [n.stage]; omega
      · have := g.got_lt j ρ j' e'; rw [n.stage]; omega
    · rw [eo j hji] at e ⊢; exact g.got_lt j ρ j' e
  · rcases eq_or_ne j i with rfl | hji
    · by_cases e' : (r.party j).got ρ (third j c) = none
      · rw [ei] at e
        obtain ⟨a, b'⟩ := hnew ρ _ (by rw [e]; simp) e'
        have l3 := h3 _ b'
        obtain ⟨hd', b'', e1, e2⟩ := n.new _ b'
        obtain ⟨e3, e4⟩ := inboxOf_third hj e1
        rw [← a, Nat.add_sub_cancel] at e2 e3
        rw [e] at e2; cases e2
        have l2 := g.sent_lt _ _ _ (by rw [e3]; simp)
        refine ⟨⟨hd', by rw [es _ _ _ (Or.inr (third_ne hj).1), e3]⟩, ?_⟩
        rw [hsid j l3, eo _ (third_ne hj).1]; exact e4.resolve_left (by omega)
      · refine hold j ρ b ?_ hj
        rw [ei, hgot _ _ e'] at e; exact e
    · rw [eo j hji] at e; exact hold j ρ b e hj
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei] at h hj' ⊢
      rw [sendersAt_congr n.me n.roles] at hj'
      rw [n.stage] at h
      by_cases e : ρ + 1 = (r.party j).stage
      · rw [e] at hj'; obtain ⟨hd, b, -, e2⟩ := n.new j' hj'
        rw [show ρ = (r.party j).stage - 1 by omega, e2]; simp
      · have := g.got_some j ρ (by omega) j' hj'; rw [hgot ρ j' this]; exact this
    · rw [eo j hji] at h hj' ⊢; exact g.got_some j ρ h j' hj'
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei] at h h' ⊢; exact hd h h'
    · rw [eo j hji] at h h' ⊢; exact g.drawn j h h'
  · rcases eq_or_ne j i with rfl | hji
    · have := n.lt; rw [ei, n.stage]; omega
    · rw [eo j hji]; exact g.le j
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei]
      by_cases e : (r.party j).stage = 9
      · simp [n.keeps e, n.stage, e]
      · have := n.lt; have := (g.kept j); rw [n.kept (by omega), n.stage, this]; omega
    · rw [eo j hji]; exact g.kept j
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei] at h' ⊢
      by_cases e : (r.party j).stage = 3
      · exact n.second e ((g.role j).trans h)
      · rw [n.stage] at h'
        have := g.second j h (by omega)
        unfold A.dealtTwoAtE₂ A.dOneAtE₂ at this ⊢
        rw [n.roles, n.old 2 _ (Or.inl (by omega)), n.old 2 _ (Or.inl (by omega))]; exact this
    · rw [eo j hji] at h' ⊢; exact g.second j h h'
  · rcases eq_or_ne j i with rfl | hji
    · rw [ei] at h' ⊢
      by_cases e : (r.party j).stage = 4
      · exact n.first e ((g.role j).trans h)
      · rw [n.stage] at h'
        have := g.first j h (by omega)
        unfold A.dTwoAtE₁ at this ⊢
        rw [n.roles, n.old 3 _ (Or.inl (by omega))]; exact this
    · rw [eo j hji] at h' ⊢; exact g.first j h h'

/-- A party that took a body from the other honest party shares its name, and both have formed their keys. -/
theorem Good.linked_of_got {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c) {ρ : ℕ}
    (h : (r.party i).got ρ (third i c) ≠ none) :
    (r.party i).sid = (r.party (third i c)).sid ∧ ρ < (r.party (third i c)).stage ∧ 2 ≤ ρ := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨⟨hd, e⟩, e'⟩ := g.got_sent i hi ρ b hb
  exact ⟨e', g.sent_lt ρ _ i (by rw [e]; simp), (g.got_lt i ρ _ h).2⟩

theorem roles_third {roles : Roles} {i c : Party} (hi : i ≠ c) (a : Role) (h1 : roles.symm i ≠ a) (h2 : roles.symm c ≠ a) :
    roles a = third i c :=
  eq_third hi (fun e => h1 (by rw [← e]; simp)) (fun e => h2 (by rw [← e]; simp))

/-- From stage 5 on, an honest party has taken a body from the other honest party. -/
theorem Good.got_third {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c)
    (h5 : 5 ≤ (r.party i).stage) : ∃ ρ ≤ 3, (r.party i).got ρ (third i c) ≠ none := by
  have hne : r.roles.symm i ≠ r.roles.symm c := fun e => hi (r.roles.symm.injective e)
  have h2 := g.got_some i 2 (by omega)
  have h3 := g.got_some i 3 (by omega)
  simp only [sendersAt, g.role, g.roles] at h2 h3
  rcases role_cases (r.roles.symm i) with a | a | a <;> rcases role_cases (r.roles.symm c) with b | b | b <;>
    try exact absurd (a.trans b.symm) hne
  · exact ⟨3, le_rfl, h3 _ (by simp [a, ← roles_third (roles := r.roles) hi 2 (by simp [a]) (by simp [b])])⟩
  · exact ⟨2, by omega, h2 _ (by simp [a, ← roles_third (roles := r.roles) hi 1 (by simp [a]) (by simp [b])])⟩
  · exact ⟨3, le_rfl, h3 _ (by simp [a, ← roles_third (roles := r.roles) hi 2 (by simp [a]) (by simp [b])])⟩
  · exact ⟨2, by omega, h2 _ (by simp [a, ← roles_third (roles := r.roles) hi 0 (by simp [a]) (by simp [b])])⟩
  · exact ⟨2, by omega, h2 _ (by simp [a, ← roles_third (roles := r.roles) hi 1 (by simp [a]) (by simp [b])])⟩
  · exact ⟨2, by omega, h2 _ (by simp [a, ← roles_third (roles := r.roles) hi 0 (by simp [a]) (by simp [b])])⟩

/-- From stage 5 of an honest party on, both honest parties hold one name and their keys, and the record is drawn. -/
theorem Good.linked {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c)
    (h5 : 5 ≤ (r.party i).stage) : (r.party (c + 1)).sid = (r.party (c + 2)).sid ∧ (r.party i).sid = (r.party (c + 1)).sid ∧
      3 ≤ (r.party (c + 1)).stage ∧ 3 ≤ (r.party (c + 2)).stage ∧ T (.vals k (r.party (c + 1)).sid) ≠ none := by
  obtain ⟨ρ, -, h⟩ := g.got_third hi h5
  obtain ⟨e1, e2, e3⟩ := g.linked_of_got hi h
  have := g.drawn i (by omega) (Or.inr (by omega))
  rcases honest_cases hi with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at e1 e2
  · exact ⟨e1, rfl, by omega, by omega, this⟩
  · exact ⟨e1.symm, e1, by omega, by omega, e1 ▸ this⟩

variable [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (expandA : Rho → Mat)

theorem defined_after {z : Pt G κ} {f : z.Seen Yb → TProg G κ Yb α} {T : Table G κ Yb} :
    ∀ r ∈ (lawWith table (at' z >>= f) T).support, r.2 z ≠ none := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [at', lawWith_call] at hx
  obtain ⟨v, rfl, -⟩ := mem_seen _ _ hx
  rw [run_extends _ _ _ _ r hr z v (by simp)]; simp

/-- A step that does not stop leaves the record drawn where `Good` asks for it. -/
theorem pStep_drawn {early : Bool} {k : ℕ} {r : Run G κ Yb} {i : Party} {ext : Over} {inbox : Outbox G κ}
    {T : Table G κ Yb} (hr : (r.party i).role = r.roles.symm i) :
    ∀ x ∈ (lawWith table (pStep F c expandA early k r i ext inbox) T).support, ∀ a, x.1 = some a →
      3 ≤ a.2.stage → (r.roles.symm i ≠ 2 ∨ 4 ≤ a.2.stage) → x.2 (.vals k a.2.sid) ≠ none := by
  intro x hx a ha h3 h4
  have n := lawWith_leaves (leaves_pStep F c expandA early k r i ext inbox) T x hx a ha
  unfold pStep at hx; dsimp only at hx
  split_ifs at hx with h0 h1 h2 h3'
  · have := n.stage; omega
  · have := n.stage; omega
  · unfold step₂ at hx; dsimp only at hx; split at hx
    · rw [mem_lawWith_pure.1 hx] at ha; cases ha
    obtain ⟨y₁, -, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y₂, -, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨y₃, -, hx⟩ := mem_lawWith_seq.1 hx
    split_ifs at hx with e
    · have := n.stage; rw [hr] at e; exact absurd (h4.resolve_left fun h => h e) (by omega)
    have hs : a.2.sid = y₁.1 := by
      obtain ⟨y₄, -, hx⟩ := mem_lawWith_seq.1 hx
      refine lawWith_leaves (P := fun o => ∀ a : Outbox G κ × PState G κ, o = some a → a.2.sid = y₁.1)
        (leaves_via ?_ _) _ x hx a ha
      unfold deal; rw [← bind_pure_comp]
      exact Ends.skip fun _ => Ends.pure rfl
    rw [hs]
    simp only [readRec, bind_assoc] at hx
    exact defined_after x hx
  · rw [mem_lawWith_pure.1 hx] at ha; cases ha
  · rw [(n.sid (by omega)).1]; exact defined_after x hx

/-- A delivery keeps the facts of its run. -/
theorem Good.step {T : Table G κ Yb} {k : ℕ} {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c) (early : Bool)
    (ext : Over) (bad : Option (Msg G κ)) (honest : Bool) :
    ∀ x ∈ (lawWith table (pStep F c expandA early k r i ext (inboxOf c r i bad honest)) T).support,
      Good c x.2 k (r.after i (r.party i).stage x.1) := by
  intro x hx
  have g' := g.mono (run_extends _ _ _ _ x hx)
  rcases e : x.1 with _ | ⟨out, st'⟩
  · exact g'.stop i _
  · exact g'.next hi (lawWith_leaves (leaves_pStep F c expandA early k r i ext _) T x hx _ e)
      (pStep_drawn F expandA (g.role i) x hx _ e)

end Nunatak.Engine.Keygen.Couple
