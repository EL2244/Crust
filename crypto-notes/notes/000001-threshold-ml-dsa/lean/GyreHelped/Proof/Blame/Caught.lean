import GyreHelped.Statement.BlameCaught
import GyreHelped.Proof.Blame.LazyFinal
import Common.Tools.Prog
/-! # Public blame: a false value is caught in the run

A checker that waits for a value accepts it or publishes a statement of the same ask. Later steps keep what a checker accepted,
with its challenge and the hidden rows, and keep what it published. So at the end of a run a false value that reached a waiting
checker has left a certificate, or some accepted value is false, and `Completeness` bounds the chance of that. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)

variable {N r : ℕ}

/-! ## The record changes nothing -/

theorem serve_recorded {Q₀ Q σ α β : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
    (Γ : Setting N) (E : Engine Q R N r σ) (p : Prog (Q₀ ⊕ Ask N r) (Two R₀ Ask.Reply) α) (z : State N r × σ)
    (past : Record N r) (k : α × (State N r × σ) → Prog Q R β) :
    (p.serve (recorded up Γ E) (z, past)).bind (fun v => k (v.1, v.2.1)) = (p.serve (parties up Γ E) z).bind k := by
  induction p generalizing z past with
  | ret a => rfl
  | draw d c ih => exact congrArg (Prog.draw d) (funext fun b => ih b z past)
  | ask x c ih =>
    change (((parties up Γ E x z).bind _).bind _).bind _ = ((parties up Γ E x z).bind _).bind _
    rw [Prog.bind_assoc, Prog.bind_assoc, Prog.bind_assoc]
    exact congrArg _ (funext fun y => ih y.1 y.2 _)

theorem playRecorded_eq {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r)
    (goal : Final N r → Prop) : playRecorded T F (fun f _ => goal f) = play T F goal := by
  unfold playRecorded play
  refine congrArg _ (funext fun a => congrArg _ (funext fun s => congrArg _ (funext fun Cx => ?_)))
  obtain ⟨C, x⟩ := Cx
  dsimp only
  split
  · rfl
  · refine congrArg _ (funext fun coef => ?_)
    exact serve_recorded _ _ _ _ _ _ fun v => pure (goal ⟨_, s, _, v.1, v.2.1, v.2.2⟩)

/-- **The record changes nothing.** -/
theorem sameRun : SameRun := fun _ _ _ _ T F goal => by rw [playRecorded_eq]

/-! ## What a step keeps -/

/-- The batch `B'` keeps the fixed parts and the certificates of `B`. -/
structure BStays (B B' : Batch N r) : Prop where
  S : B'.S = B.S
  honest : B'.honest = B.honest
  sg : B'.sg = B.sg
  pub : B'.pub = B.pub
  cert : ∀ v x, B.cert v = some x → B'.cert v = some x

/-- The attempt `t'` keeps the fixed parts of `t`, its bindings and each value that a checker accepted. -/
structure AStays (t t' : Attempt N r) : Prop where
  grows : AGrows t { t' with sent := t.sent }
  took : ∀ i row M, t.took i row = some M → t'.took i row = some M

theorem BStays.refl (B : Batch N r) : BStays B B := ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩
theorem AStays.refl (t : Attempt N r) : AStays t t := ⟨AGrows.refl t, fun _ _ _ h => h⟩

/-- The state `z'` keeps each attempt of `z` with its hidden rows. -/
def Stays (z z' : State N r × Hidden) : Prop := ∀ b a B t, find z.1 b a = some (B, t) →
  ∃ B' t', find z'.1 b a = some (B', t') ∧ z'.2 (b, a) = z.2 (b, a) ∧ BStays B B' ∧ AStays t t'

theorem Stays.refl (z : State N r × Hidden) : Stays z z := fun _ _ B t h => ⟨B, t, h, rfl, .refl B, .refl t⟩

theorem stays_set {st : State N r} {X X' : Hidden} {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hB : BStays B B')
    (hatt : ∀ (a : ℕ) t, B.attempts[a]? = some t → ∃ t', B'.attempts[a]? = some t' ∧ AStays t t')
    (hX : ∀ b' (a : ℕ), (b' = b → a < B.attempts.length) → X' (b', a) = X (b', a)) : Stays (st, X) (st.set b B', X') := by
  intro b₀ a B₀ t hf
  obtain ⟨hb₀, ha⟩ := find_some hf
  by_cases e : b₀ = b
  · subst e
    rw [hb] at hb₀; cases hb₀
    obtain ⟨t', ha', hk⟩ := hatt a t ha
    exact ⟨B', t', find_of (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1) ha',
      hX _ a fun _ => (List.getElem?_eq_some_iff.1 ha).1, hB, hk⟩
  · exact ⟨B₀, t, find_of (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hb₀) ha, hX _ a fun h => absurd h e,
      .refl _, .refl _⟩

theorem stays_same {st : State N r} {X : Hidden} {b : ℕ} {B B' : Batch N r} (hb : st[b]? = some B) (hB : BStays B B')
    (hatt : B'.attempts = B.attempts) : Stays (st, X) (st.set b B', X) :=
  stays_set hb hB (fun _ t h => ⟨t, hatt ▸ h, .refl t⟩) fun _ _ _ => rfl

theorem stays_put {st : State N r} {X : Hidden} {b a : ℕ} {B B' : Batch N r} {t t' : Attempt N r}
    (hf : find st b a = some (B, t)) (hB : BStays B B') (hatt : B'.attempts = B.attempts.set a t') (hk : AStays t t') :
    Stays (st, X) (st.set b B', X) := by
  obtain ⟨hb, ha⟩ := find_some hf
  refine stays_set hb hB (fun a₀ t₀ h₀ => ?_) fun _ _ _ => rfl
  rw [hatt]
  by_cases e : a = a₀
  · subst e; rw [ha] at h₀; cases h₀
    exact ⟨t', List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, hk⟩
  · exact ⟨t₀, by rw [List.getElem?_set_ne e]; exact h₀, .refl _⟩

theorem bstays_cert {B : Batch N r} {v : Party N} (hc : B.cert v = none) (x : Stmt N r) :
    BStays B { B with cert := update B.cert v (some x) } :=
  ⟨rfl, rfl, rfl, rfl, fun v' y h => by
    have e : v' ≠ v := by rintro rfl; rw [hc] at h; cases h
    simpa only [update_of_ne e] using h⟩

theorem bstays_put (B : Batch N r) (a : ℕ) (t : Attempt N r) : BStays B (B.put a t) := ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩

/-- A step of a signer that changes only what it sent and, where it had none, the sums that it accepted. -/
theorem astays_took {t t' : Attempt N r} (e : { t' with sent := t.sent, took := t.took } = t)
    (h : ∀ i row M, t.took i row = some M → t'.took i row = some M) : AStays t t' :=
  ⟨⟨(congrArg Attempt.d e :), (congrArg Attempt.sg e :), (congrArg Attempt.co e :), (congrArg Attempt.pub e :),
    fun _ k => (congrArg Attempt.started e).trans k, fun i _ k => (congrFun (congrArg Attempt.under e) i).trans k,
    fun _ _ _ k => k, fun i M k => h i _ M k,
    fun i row _ k => (congrFun (congrFun (congrArg Attempt.got e) i) row).trans k⟩, h⟩

theorem take_keeps {t : Attempt N r} {i : Fin N} {row : Row} (h : t.took i row = none) (M : Vec 6 Fq) (k : Fin N)
    (row' : Row) (M' : Vec 6 Fq) (e : t.took k row' = some M') : (t.take i row M).took k row' = some M' := by
  rw [take_took, if_neg, e]
  rintro ⟨rfl, rfl⟩
  rw [h] at e; cases e

section Steps
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}

/-- **Each step of the game keeps what earlier steps recorded.** -/
theorem parties_stays (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (x : Q₀ ⊕ Ask N r) (z : State N r × Hidden)
    (hz : Real Γ sh z.1) : Always (fun v => Stays z v.2) (parties up Γ (trueEngine A sh) x z) := by
  obtain ⟨st, X⟩ := z
  rcases x with y | x
  · exact .of_leaves (leaves_map_all _ _ fun _ => .refl _)
  cases x with
  | batch S honest sg co =>
    simp only [parties, trueEngine]
    split
    · exact .refl _
    · refine (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ => ?_
      intro b a B t hf
      obtain ⟨hb, ha⟩ := find_some hf
      exact ⟨B, t, find_of (by
        dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb) ha, rfl, .refl _, .refl _⟩
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · refine (Always.any _).bind fun sg₀ _ => (Always.any _).bind fun co₀ _ => ?_
        refine (prepare_always A _ _ _ _ _ _).bind fun pe hpe => ?_
        obtain ⟨xi, u, e, he, rfl⟩ := hpe
        refine stays_set hB ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩ (fun a t h => ⟨t, ?_, .refl t⟩) fun b' a h => ?_
        · dsimp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
        · refine update_of_ne (fun e => ?_) _ _
          cases e
          exact absurd (h rfl) (lt_irrefl _)
      · exact .refl _
    · exact .refl _
  | request b β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · exact stays_same hB ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩ rfl
      · exact .refl _
    · exact .refl _
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · exact stays_same hB ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩ rfl
      · exact .refl _
    · exact .refl _
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i hc
        exact stays_put hfd (bstays_put ..) rfl ⟨⟨rfl, rfl, rfl, rfl, fun β₀ h => by simp [hc.2.2.1] at h,
          fun _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩, fun _ _ _ h => h⟩
      · exact .refl _
    · exact .refl _
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · split
        · rename_i hc
          refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
          subst hme
          refine stays_put hfd ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩ rfl ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h,
            fun i β₀ h => ?_, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩, fun _ _ _ h => h⟩
          have e : i ≠ j := by rintro rfl; rw [hc.2.2.1] at h; cases h
          simpa only [update_of_ne e] using h
        · exact .refl _
      · exact .refl _
    · exact .refl _
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · split
        · rename_i hc
          split
          · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
            subst hme
            refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
            subst hme
            exact stays_put hfd (bstays_put ..) rfl (astays_took rfl (take_keeps hc.2 _))
          · exact stays_same (find_some hfd).1 (bstays_cert hc.1 _) rfl
        · exact .refl _
      · exact .refl _
    · exact .refl _
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · rename_i B t hfd
      have hA := (hz b B (find_some hfd).1).att t (List.mem_of_getElem? (find_some hfd).2)
      split
      · rename_i β E s₂' s₃' hu hE hr₂ hr₃
        split
        · rename_i hc
          have h₃ : (t.take i .nonce s₂'.1).took i .rounding = none := by
            rw [take_took, if_neg (by simp)]
            cases h : t.took i .rounding with
            | none => rfl
            | some M => have := (hA.tookOrder i .rounding (by simp [h])).2 (by decide); simp [hc.2] at this
          have two : ∀ k row M, t.took k row = some M →
              ((t.take i .nonce s₂'.1).take i .rounding s₃'.1).took k row = some M :=
            fun k row M e => take_keeps h₃ _ k row M (take_keeps hc.2 _ k row M e)
          split
          · split
            · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
              subst hme
              exact stays_put hfd (bstays_put ..) rfl (astays_took rfl two)
            · exact stays_put hfd (bstays_put ..) rfl (astays_took rfl two)
          · exact stays_same (find_some hfd).1 (bstays_cert hc.1 _) rfl
        · exact .refl _
      · exact .refl _
    · exact .refl _
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · split
        · rename_i hc
          split
          · exact stays_put hfd (bstays_put ..) rfl (astays_took rfl (take_keeps hc.2 _))
          · exact stays_same (find_some hfd).1 (bstays_cert hc.1 _) rfl
        · exact .refl _
      · exact .refl _
    · exact .refl _
  | deliver b a row j m =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i m' hm'
        split
        · rename_i hc
          split
          · refine stays_put hfd (bstays_put ..) rfl ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h,
              fun _ _ _ h => h, fun _ _ h => h, fun k row' m₀ h => ?_⟩, fun _ _ _ h => h⟩
            by_cases e : k = j
            · subst e
              have er : row' ≠ row := by rintro rfl; rw [hc.2.2.2.2] at h; cases h
              simpa only [update_self, update_of_ne er] using h
            · simpa only [update_of_ne e] using h
          · exact stays_same (find_some hfd).1 (bstays_cert hc.2.1 _) rfl
        · exact .refl _
      · exact .refl _
    · exact .refl _
end Steps

/-! ## A false value that a checker accepted stays false -/

theorem Always.all {Q α : Type} {R : Q → Type} {ι : Sort*} {P : ι → α → Prop} {p : Prog Q R α} (h : ∀ i, Always (P i) p) :
    Always (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b hb => ih b fun i => h i b hb
  | ask x k ih => exact fun v => ih v fun i => h i v

/-- The true sum of a row, from the hidden rows and the key. -/
def truthAt (s : Pair) (X : Hidden) (b a : ℕ) (row : Row) (c : Fin 256 → ℤ) : Vec 6 Fq :=
  X (b, a) row + toRow (8 • scale (rowChal row c) (modq s.1))
/-- Each sum that an honest signer accepted is true. -/
def TookAll (Γ : Setting N) (s : Pair) (z : State N r × Hidden) : Prop := ∀ b a B t, find z.1 b a = some (B, t) →
  ∀ i row M, t.took i row = some M → M = truthAt s z.2 b a row (t.chalOf Γ i)
/-- The message is the true one on its share and on its tag shares for the signers, under the coordinator's challenge. -/
def TrueAt (Γ : Setting N) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (m : Msg N r) : Prop :=
  m.1 = (message B t j row (t.chal0 Γ B.S)).1 ∧ ∀ i ∈ B.S, m.2.1 i = (message B t j row (t.chal0 Γ B.S)).2.1 i
/-- Each message that an honest coordinator accepted is true. -/
def GotAll (Γ : Setting N) (st : State N r) : Prop := ∀ b a B t, find st b a = some (B, t) → B.honest = true →
  ∀ j row m, t.got j row = some m → TrueAt Γ B t j row m

variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {s : Pair} {z z' : State N r × Hidden}

theorem truthAt_keeps {X X' : Hidden} {b a : ℕ} (hX : X' (b, a) = X (b, a)) {t t' : Attempt N r} (hk : AStays t t')
    {i : Fin N} {row : Row} (hu : (t.under i).isSome) (hd : row = .nonce → (t.took i .digits).isSome) :
    truthAt s X' b a row (t'.chalOf Γ i) = truthAt s X b a row (t.chalOf Γ i) := by
  unfold truthAt
  rw [hX]
  by_cases e : row = .nonce
  · have : t'.chalOf Γ i = t.chalOf Γ i := hk.grows.chalOf Γ hu (hd e)
    rw [this]
  · rw [rowChal_ne e, rowChal_ne e]

theorem TookAll.back (hR : Real Γ sh z.1) (hk : Stays z z') (h : TookAll Γ s z') : TookAll Γ s z := by
  intro b a B t hf i row M e
  obtain ⟨B', t', hf', hX, -, k⟩ := hk b a B t hf
  have hA := (hR b B (find_some hf).1).att t (List.mem_of_getElem? (find_some hf).2)
  have hs : (t.took i row).isSome := by rw [e]; rfl
  rw [h b a B' t' hf' i row M (k.took i row M e), truthAt_keeps hX k (hA.tookUnder i row hs) fun _ => (hA.tookOrder i row hs).1]

theorem trueAt_keeps {B B' : Batch N r} {t t' : Attempt N r} (hA : AttOk Γ B t) (hh : B.honest = true) (hne : B.S.Nonempty)
    (hB : BStays B B') (hk : AStays t t') {j : Fin N} {row : Row} (hd : t.Due Γ B.S row) {m : Msg N r}
    (h : TrueAt Γ B' t' j row m) : TrueAt Γ B t j row m := by
  have e : message B' t' j row (t'.chal0 Γ B'.S) = message B t j row (t.chal0 Γ B.S) := by
    rw [message_congr (t := t) (t' := t') hB.S hB.sg hB.pub hk.grows.sg, hB.S]
    by_cases er : row = .nonce
    · subst er
      have : t'.chal0 Γ B.S = t.chal0 Γ B.S := hk.grows.chal0 Γ (started_of_sum hA hh hne hd) hd
      rw [this]
    · rw [message_ne_nonce B t j er, message_ne_nonce B t j er (t.chal0 Γ B.S)]
  unfold TrueAt at h ⊢
  rwa [e, hB.S] at h

theorem GotAll.back (hT : Γ.C.card < Γ.T) (hR : Real Γ sh z.1) (hk : Stays z z') (h : GotAll Γ z'.1) : GotAll Γ z.1 := by
  intro b a B t hf hh j row m e
  obtain ⟨B', t', hf', -, kB, k⟩ := hk b a B t hf
  have hB := hR b B (find_some hf).1
  have hA := hB.att t (List.mem_of_getElem? (find_some hf).2)
  exact trueAt_keeps hA hh (hB.nonempty hT) kB k (hA.got hh j row (by rw [e]; rfl)).2
    (h b a B' t' hf' (kB.honest.trans hh) j row m (k.grows.got j row m e))

/-! ## What holds of each entry of the record -/

/-- The checker `v` of batch `b` has published `x`. -/
def Shown (st : State N r) (b : ℕ) (v : Party N) (x : Stmt N r) : Prop := ∃ B, st[b]? = some B ∧ B.cert v = some x

/-- For the ask `x`, made in the state `st`, and a later state `z`: the attempts of `st` are still there, and a false value
that the ask handed to a waiting checker was accepted or led to a published statement. -/
structure Old (Γ : Setting N) (s : Pair) (x : Ask N r) (st : State N r) (z : State N r × Hidden) : Prop where
  found : ∀ b a B t, find st b a = some (B, t) → ∃ B' t', find z.1 b a = some (B', t')
  sum : ∀ b a B t i row sm, find st b a = some (B, t) → B.honest = false → (t.sent i row).isSome → t.took i row = none →
    B.cert (some i) = none → Hands b a i x row sm → sm.1 ≠ truthAt s z.2 b a row (t.chalOf Γ i) →
    ¬ TookAll Γ s z ∨ ∃ row' s', Hands b a i x row' s' ∧
      Shown z.1 b (some i) (.sum b a row' (rowChal row' (t.chalOf Γ i)) i s'.1 s'.2)
  share : ∀ b a row j m B t, x = .deliver b a row j m → find st b a = some (B, t) → B.honest = true → j ∈ B.S ∩ Γ.C →
    t.Due Γ B.S row → t.got j row = none → B.cert none = none → ¬ TrueAt Γ B t j row m →
    ¬ GotAll Γ z.1 ∨ Shown z.1 b none (.share b a row (rowChal row (t.chal0 Γ B.S)) j m)

theorem Shown.keeps (hk : Stays z z') {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find z.1 b a = some (B, t))
    {v : Party N} {x : Stmt N r} (h : Shown z.1 b v x) : Shown z'.1 b v x := by
  obtain ⟨B₁, hb, hc⟩ := h
  rw [(find_some hf).1] at hb; cases hb
  obtain ⟨B', t', hf', -, kB, -⟩ := hk b a B t hf
  exact ⟨B', (find_some hf').1, kB.cert v x hc⟩

theorem Old.keeps (hT : Γ.C.card < Γ.T) (hR : Real Γ sh z.1) (hk : Stays z z') {x : Ask N r} {st : State N r}
    (h : Old Γ s x st z) : Old Γ s x st z' where
  found := fun b a B t hf => by
    obtain ⟨B₁, t₁, hf₁⟩ := h.found b a B t hf
    obtain ⟨B', t', hf', -⟩ := hk b a B₁ t₁ hf₁
    exact ⟨B', t', hf'⟩
  sum := fun b a B t i row sm hf hh hs ht hc hx hne => by
    obtain ⟨B₁, t₁, hf₁⟩ := h.found b a B t hf
    obtain ⟨B', t', -, hX, -⟩ := hk b a B₁ t₁ hf₁
    refine (h.sum b a B t i row sm hf hh hs ht hc hx fun e => hne ?_).imp (fun k k' => k (k'.back hR hk))
      fun ⟨row', s', k, k'⟩ => ⟨row', s', k, k'.keeps hk hf₁⟩
    rw [e]; unfold truthAt; rw [hX]
  share := fun b a row j m B t hx hf hh hj hd hg hc hne => by
    obtain ⟨B₁, t₁, hf₁⟩ := h.found b a B t hf
    exact (h.share b a row j m B t hx hf hh hj hd hg hc hne).imp (fun k k' => k (k'.back hT hR hk)) fun k => k.keeps hk hf₁

theorem find_put' {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    (t' : Attempt N r) : find (st.set b (B.put a t')) b a = some (B.put a t', t') :=
  find_of (List.getElem?_set_self (List.getElem?_eq_some_iff.1 (find_some hf).1).1)
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 (find_some hf).2).1)

theorem shown_set {st : State N r} {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (v : Party N) (x : Stmt N r) :
    Shown (st.set b { B with cert := update B.cert v (some x) }) b v x :=
  ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1, update_self ..⟩

section Steps
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) {A : Mat} {st : State N r}
  {X : Hidden} {b a : ℕ} {B : Batch N r} {t : Attempt N r}

/-- A signer that waits for a sum of a corrupt coordinator accepts it, or publishes a sum of the same ask. -/
theorem sum_step (hz : Real Γ sh st) (hm : More Γ A (st, X)) (hf : find st b a = some (B, t)) (hh : B.honest = false)
    {i : Fin N} {row : Row} (hs : (t.sent i row).isSome) (ht : t.took i row = none) (hc : B.cert (some i) = none)
    {x : Ask N r} {sm : Vec 6 Fq × Tag r} (hx : Hands b a i x row sm) :
    Always (fun v => (∃ B' t', find v.2.1 b a = some (B', t') ∧ t'.took i row = some sm.1) ∨
      ∃ row' s', Hands b a i x row' s' ∧ Shown v.2.1 b (some i) (.sum b a row' (rowChal row' (t.chalOf Γ i)) i s'.1 s'.2))
      (parties up Γ (trueEngine A sh) (.inr x) (st, X)) := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hA := (hz b B hb).att t (List.mem_of_getElem? ha)
  have k := (hm b B hb).att a t ha
  obtain ⟨m, hsm⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨-, -, hu, hd, hn⟩ := hA.sent i row m hsm
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hu
  have hr : ∀ row s, received B t row i s = some s := fun row s => by simp [received, hh]
  have third : ∀ s₂ s₃ : Vec 6 Fq × Tag r, (t.took i .digits).isSome → t.took i .nonce = none →
      Always (fun v => (∃ B' t', find v.2.1 b a = some (B', t') ∧ t'.took i .nonce = some s₂.1 ∧
          t'.took i .rounding = some s₃.1) ∨ ∃ row' s', Hands b a i (.third b a i s₂ s₃) row' s' ∧
            Shown v.2.1 b (some i) (.sum b a row' (rowChal row' (t.chalOf Γ i)) i s'.1 s'.2))
        (parties up Γ (trueEngine A sh) (.inr (.third b a i s₂ s₃)) (st, X)) := fun s₂ s₃ hE hn0 => by
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hE
    simp only [parties, hf, hβ, hE, hr]
    rw [if_pos ⟨hc, hn0⟩]
    split
    · split
      · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
        subst hme
        exact Or.inl ⟨_, _, find_put' hf _, by simp [send_took, take_took], by simp [send_took, take_took]⟩
      · exact Or.inl ⟨_, _, find_put' hf _, by simp [take_took], by simp [take_took]⟩
    · refine Or.inr ?_
      split
      · exact ⟨.rounding, s₃, .rounding s₂ s₃, shown_set hb _ _⟩
      · exact ⟨.nonce, s₂, .nonce s₂ s₃, shown_set hb _ _⟩
  cases hx with
  | digits =>
    simp only [parties, hf, hβ, hr]
    rw [if_pos ⟨hc, ht⟩]
    split
    · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
      subst hme
      refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
      subst hme
      exact Or.inl ⟨_, _, find_put' hf _, by simp [send_took, take_took]⟩
    · exact Or.inr ⟨.digits, sm, .digits sm, shown_set hb _ _⟩
  | nonce _ s' =>
    exact (third sm s' (hd (by decide)) ht).mono fun v h => h.imp (fun ⟨B', t', h1, h2, _⟩ => ⟨B', t', h1, h2⟩) id
  | rounding s₂ _ =>
    have hn0 : t.took i .nonce = none := by
      cases e : t.took i .nonce with
      | none => rfl
      | some M => have := (k.three i (by rw [e]; rfl)).2.1; simp [ht] at this
    exact (third s₂ sm (hd (by decide)) hn0).mono fun v h => h.imp (fun ⟨B', t', h1, _, h2⟩ => ⟨B', t', h1, h2⟩) id
  | mask =>
    obtain ⟨k1, k2, -⟩ := k.three i (hn rfl)
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 k1
    obtain ⟨M₂, h₂⟩ := Option.isSome_iff_exists.1 (hn rfl)
    obtain ⟨M₃, h₃⟩ := Option.isSome_iff_exists.1 k2
    have hv : t.viewOf Γ i = some (Γ.view t.d (t.chalOf Γ i) E M₂ M₃) := by simp [Attempt.viewOf, hE, h₂, h₃]
    simp only [parties, hf, hβ, hsm, hv, hr]
    rw [if_pos ⟨hc, ht⟩]
    split
    · exact Or.inl ⟨_, _, find_put' hf _, by simp [take_took]⟩
    · exact Or.inr ⟨.mask, sm, .mask sm, shown_set hb _ _⟩

/-- An honest coordinator that waits for a message of a corrupt signer accepts it, or publishes it. -/
theorem share_step (hf : find st b a = some (B, t)) (hh : B.honest = true) {j : Fin N} (hj : j ∈ B.S ∩ Γ.C) {row : Row}
    (hd : t.Due Γ B.S row) (hg : t.got j row = none) (hc : B.cert none = none) (m : Msg N r) :
    Always (fun v => (∃ B' t', find v.2.1 b a = some (B', t') ∧ t'.got j row = some m) ∨
      Shown v.2.1 b none (.share b a row (rowChal row (t.chal0 Γ B.S)) j m))
      (parties up Γ (trueEngine A sh) (.inr (.deliver b a row j m)) (st, X)) := by
  simp only [parties, hf, (mem_inter.1 hj).2, if_true]
  rw [if_pos ⟨hh, hc, (mem_inter.1 hj).1, hd, hg⟩]
  split
  · exact Or.inl ⟨_, _, find_put' hf _, by simp⟩
  · exact Or.inr (shown_set (find_some hf).1 _ _)

/-- **The newest entry of the record.** -/
theorem old_new (hT : Γ.C.card < Γ.T) (hz : Real Γ sh st) (hm : More Γ A (st, X)) (x : Ask N r) :
    Always (fun v => Old Γ s x st v.2) (parties up Γ (trueEngine A sh) (.inr x) (st, X)) := by
  have hk := parties_stays up A (.inr x) (st, X) hz
  have h1 : Always (fun v => ∀ b a B t i row sm, find st b a = some (B, t) → B.honest = false → (t.sent i row).isSome →
      t.took i row = none → B.cert (some i) = none → Hands b a i x row sm →
      (∃ B' t', find v.2.1 b a = some (B', t') ∧ t'.took i row = some sm.1) ∨ ∃ row' s', Hands b a i x row' s' ∧
        Shown v.2.1 b (some i) (.sum b a row' (rowChal row' (t.chalOf Γ i)) i s'.1 s'.2))
      (parties up Γ (trueEngine A sh) (.inr x) (st, X)) :=
    .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun hf =>
      .all fun hh => .all fun hs => .all fun ht => .all fun hc => .all fun hx => sum_step up hz hm hf hh hs ht hc hx
  have h2 : Always (fun v => ∀ b a row j m B t, x = .deliver b a row j m → find st b a = some (B, t) → B.honest = true →
      j ∈ B.S ∩ Γ.C → t.Due Γ B.S row → t.got j row = none → B.cert none = none →
      (∃ B' t', find v.2.1 b a = some (B', t') ∧ t'.got j row = some m) ∨
        Shown v.2.1 b none (.share b a row (rowChal row (t.chal0 Γ B.S)) j m))
      (parties up Γ (trueEngine A sh) (.inr x) (st, X)) :=
    .all fun _ => .all fun _ => .all fun _ => .all fun _ => .all fun m => .all fun _ => .all fun _ => .all fun hx =>
      .all fun hf => .all fun hh => .all fun hj => .all fun hd => .all fun hg => .all fun hc => by
        subst hx; exact share_step up hf hh hj hd hg hc m
  refine (hk.and (h1.and h2)).mono fun v ⟨k, k1, k2⟩ => ⟨fun b a B t hf => ?_,
    fun b a B t i row sm hf hh hs ht hc hx hne => ?_, fun b a row j m B t hx hf hh hj hd hg hc hne => ?_⟩
  · obtain ⟨B', t', hf', -⟩ := k b a B t hf
    exact ⟨B', t', hf'⟩
  · refine (k1 b a B t i row sm hf hh hs ht hc hx).imp (fun ⟨B', t', hf', e⟩ all => hne ?_) id
    obtain ⟨B'', t'', hf'', -, -, kt⟩ := k b a B t hf
    rw [hf'] at hf''; cases hf''
    obtain ⟨m, hsm⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨-, -, hu, hd, -⟩ := ((hz b B (find_some hf).1).att t (List.mem_of_getElem? (find_some hf).2)).sent i row m hsm
    rw [all b a B' t' hf' i row _ e, truthAt_keeps rfl kt hu fun er => hd (by rw [er]; decide)]
  · refine (k2 b a row j m B t hx hf hh hj hd hg hc).imp (fun ⟨B', t', hf', e⟩ all => hne ?_) id
    obtain ⟨B'', t'', hf'', -, kB, kt⟩ := k b a B t hf
    rw [hf'] at hf''; cases hf''
    have hB := hz b B (find_some hf).1
    exact trueAt_keeps (hB.att t (List.mem_of_getElem? (find_some hf).2)) hh (hB.nonempty hT) kB kt hd
      (all b a B' t' hf' (kB.honest.trans hh) j row m e)

/-- Each step of the game with a record keeps the two invariants of runs and what holds of each entry. -/
theorem recorded_old (hT : Γ.C.card < Γ.T) (x : Q₀ ⊕ Ask N r) (w : (State N r × Hidden) × Record N r)
    (hw : Real Γ sh w.1.1 ∧ More Γ A w.1 ∧ ∀ e ∈ w.2, Old Γ s e.1 e.2 w.1) :
    Always (fun v => Real Γ sh v.2.1.1 ∧ More Γ A v.2.1 ∧ ∀ e ∈ v.2.2, Old Γ s e.1 e.2 v.2.1)
      (recorded up Γ (trueEngine A sh) x w) := by
  obtain ⟨⟨st, X⟩, past⟩ := w
  obtain ⟨hR, hM, hO⟩ := hw
  have base := (Always.of_leaves (parties_real up A hT x (st, X) hR)).and
    ((parties_move (Γ := Γ) (sh := sh) up A x (st, X)).and (parties_stays up A x (st, X) hR))
  rcases x with y | x
  · exact base.bind fun v ⟨k1, k2, k3⟩ => ⟨k1, hM.move hR k2, fun e he => (hO e he).keeps hT hR k3⟩
  · refine (base.and (old_new (s := s) up hT hR hM x)).bind fun v ⟨⟨k1, k2, k3⟩, k4⟩ => ⟨k1, hM.move hR k2, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact k4
    · exact (hO e he).keeps hT hR k3
end Steps

/-! ## The two bounds -/

/-- An event of the game with a record that implies an event of the game is no more likely. -/
theorem playRecorded_le {H : Bytes → Out} {expandA : Rho → Mat} (T : ℕ) (F : Forger H expandA N r)
    {goal : Final N r → Record N r → Prop} {goal' : Final N r → Prop}
    (hg : ∀ (f : Final N r) past, Real f.Γ f.share f.st → (∀ e ∈ past, Old f.Γ f.s e.1 e.2 (f.st, f.X)) →
      goal f past → goal' f) :
    (W H expandA).Pr (playRecorded T F goal) ≤ (W H expandA).Pr (play T F goal') := by
  rw [← playRecorded_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  change law (playRecorded T F goal) True ≤ law (playRecorded T F fun f _ => goal' f) True
  unfold playRecorded
  refine law_bind_le (Always.any _) fun a _ => law_bind_le (Always.any _) fun s _ => ?_
  refine law_bind_le (Always.any _) fun Cx _ => ?_
  obtain ⟨C, x⟩ := Cx
  dsimp only
  by_cases hT : T ≤ C.card
  · rw [if_pos hT, if_pos hT]
  · rw [if_neg hT, if_neg hT]
    have hT' : (⟨H, a, image a.2 s, T, C⟩ : Setting N).C.card < (⟨H, a, image a.2 s, T, C⟩ : Setting N).T := not_le.1 hT
    refine law_bind_le (Always.any _) fun coef _ => ?_
    refine law_bind_le (Always.serve (I := fun w : (State N r × Hidden) × Record N r =>
        Real ⟨H, a, image a.2 s, T, C⟩ (Layer.shamir (modq s.1) coef) w.1.1 ∧ More ⟨H, a, image a.2 s, T, C⟩ a.2 w.1 ∧
          ∀ e ∈ w.2, Old ⟨H, a, image a.2 s, T, C⟩ s e.1 e.2 w.1) _ (fun y w hw => recorded_old _ hT' y w hw) _ _
        ⟨fun b B h => by simp at h, fun b B h => by simp at h, fun e h => by simp at h⟩) fun res hres => ?_
    obtain ⟨out, ⟨st, X⟩, past⟩ := res
    exact law_pure_le (hg _ _ hres.1 hres.2.2)

theorem holds_of_shown {f : Final N r} (hR : Real f.Γ f.share f.st) {b : ℕ} {v : Party N} {x : Stmt N r}
    (h : Shown f.st b v x) : f.Holds b v x x.author := by
  obtain ⟨B, hb, hc⟩ := h
  exact ⟨B, hb, hc, convicts_of hR B (List.mem_of_getElem? hb) v x hc⟩

/-- **A false sum is caught.** -/
theorem falseSumCaught : FalseSumCaught := fun H expandA N r T nb n F hF hN => by
  refine (playRecorded_le T F fun f past hR hO h all => ?_).trans (completeness H expandA N r T nb n F hF hN).2.2.1
  obtain ⟨x, st, he, b, a, B, t, i, row, sm, hf, hh, hs, ht, hc, hx, hne, miss⟩ := h
  rcases (hO _ he).sum b a B t i row sm hf hh hs ht hc hx hne with k | ⟨row', s', k, k'⟩
  · exact k all
  · exact miss ⟨row', s', k, holds_of_shown hR k'⟩

/-- **A false message is caught.** -/
theorem falseShareCaught : FalseShareCaught := fun H expandA N r T nb n F hF hN => by
  refine (playRecorded_le T F fun f past hR hO h good => ?_).trans (completeness H expandA N r T nb n F hF hN).1
  obtain ⟨b, a, row, j, m, st, he, B, t, hf, hh, hj, hd, hg, hc, hne, miss⟩ := h
  rcases (hO _ he).share b a row j m B t rfl hf hh hj hd hg hc hne with k | k
  · exact k fun b a B t hf hh => ((good b B (find_some hf).1 hh).2.2.2 a t (find_some hf).2).1
  · exact miss (holds_of_shown hR k)
end GyreHelped.Blame
