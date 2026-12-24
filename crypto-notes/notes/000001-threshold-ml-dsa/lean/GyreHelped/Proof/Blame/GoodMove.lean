import GyreHelped.Proof.Blame.Sure
import LowerBounds.Exact.Proof.Law
/-! # Public blame: the moves of the game

Each step of the game changes the state in one of a few ways, listed here with what the step tested before it made the
change. An invariant of runs is then proved move by move. A new attempt draws its masks from their law, so the list follows
draws inside their supports alone. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)

section Sure
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each result that the program can return, on draws inside their supports and on any answers, meets `P`. -/
def Always (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Always P (k b)
  | .ask _ k => ∀ v, Always P (k v)

theorem Always.of_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Always P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)

theorem Always.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Always P p)
    (hf : ∀ a, P a → Always P' (f a)) : Always P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact fun v => ih v (hp v)

theorem Always.mono {P P' : α → Prop} {p : Prog Q R α} (hp : Always P p) (h : ∀ a, P a → P' a) : Always P' p := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact fun v => ih v (hp v)

theorem Always.and {P P' : α → Prop} {p : Prog Q R α} (h : Always P p) (h' : Always P' p) :
    Always (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact fun v => ih v (h v) (h' v)

theorem Always.sample (p : PMF α) : Always (fun a => a ∈ p.support) (Common.sample p : Prog Q R α) := fun _ h => h

theorem Always.any (p : Prog Q R α) : Always (fun _ => True) p := .of_leaves (leaves_all' (fun _ => trivial) p)

/-- A property of the host's state that each answer keeps holds when the program ends. -/
theorem Always.serve {I : σ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (stay : ∀ x s, I s → Always (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Always (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b _ => ih b s hs
  | ask x k ih => exact (stay x s hs).bind fun r hr => ih r.1 r.2 hr

theorem Always.law {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (h : Always P p) : ∀ a ∈ (law p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [LowerBounds.Exact.law_ret, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
  | draw q k ih =>
    intro b hb
    rw [LowerBounds.Exact.law_draw, PMF.mem_support_bind_iff] at hb
    obtain ⟨c, hc, hb⟩ := hb
    exact ih c (h c hc) b hb
  | ask x k ih => exact x.elim
end Sure

variable {N r : ℕ}

/-- The four rows of an attempt after `D`, from its nonce `ξ`, its dither `u` and its masks. -/
def drawnRows (A : Mat) (d : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (e : Pair) : Row → Vec 6 Fq
  | .digits => digits d (rounded d (scaled A xi (image A e) u) u)
  | .nonce => toRow xi
  | .rounding => scaled A xi (image A e) u - 2 • A.app xi
  | .mask => toRow (modq e.1)

/-- The ways in which a step of the game changes the state and the hidden rows. -/
inductive Move (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) : State N r × Hidden → State N r × Hidden → Prop
  | stay (z) : Move Γ A sh z z
  | batch (st X) (S : Finset (Fin N)) (honest sg co) (hS : S.card = Γ.T) :
      Move Γ A sh (st, X) (st ++ [⟨S, honest, sg, co, loadPub S sg co sh, [], [], fun _ => [], 0, fun _ => none⟩], X)
  | prepare (st X) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (hn : ∀ j, B.bindings j = []) (d sg co xi u e)
      (he : e ∈ maskKey.support) :
      Move Γ A sh (st, X) (st.set b { B with attempts := B.attempts ++ [⟨d, sg, co, attPub B sg co (drawnRows A d xi u e),
        none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] },
        update X (b, B.attempts.length) (drawnRows A d xi u e))
  | request (st X) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (β : Binding) (hh : B.honest = true)
      (hc : ∀ β' ∈ B.requests, β'.counter < β.counter)
      (hf : ∀ (a : ℕ) t, B.attempts[a]? = some t → t.started.isSome → a < β.first) :
      Move Γ A sh (st, X) (st.set b { B with requests := β :: B.requests }, X)
  | bind (st X) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (j : Fin N) (β : Binding)
      (hq : B.honest = true → β ∈ B.requests) :
      Move Γ A sh (st, X) (st.set b { B with bindings := update B.bindings j (β :: B.bindings j) }, X)
  | start (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (β : Binding)
      (hh : B.honest = true) (hs : t.started = none) (hq : B.requests.head? = some β) (hbd : B.Bound Γ β)
      (hf : β.first ≤ a) : Move Γ A sh (st, X) (st.set b (B.put a { t with started := some β }), X)
  | first (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (j : Fin N) (β : Binding)
      (hu : t.under j = none) (m : Msg N r) :
      Move Γ A sh (st, X) (st.set b { B.put a { t.send j .digits m with under := update t.under j (some β) }
        with top := update B.top j (max (B.top j) (a + 1)) }, X)
  | second (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (i : Fin N)
      {s₀ s : Vec 6 Fq × Tag r} (hr : received B t .digits i s₀ = some s) (htk : t.took i .digits = none)
      (m₂ m₃ : Msg N r) :
      Move Γ A sh (st, X) (st.set b (B.put a (((t.take i .digits s.1).send i .nonce m₂).send i .rounding m₃)), X)
  | third (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (i : Fin N)
      {E : Vec 6 Fq} (hE : t.took i .digits = some E) {n₀ s₂ r₀ s₃ : Vec 6 Fq × Tag r}
      (hr₂ : received B t .nonce i n₀ = some s₂) (hr₃ : received B t .rounding i r₀ = some s₃)
      (htk : t.took i .nonce = none) (m₄ : Msg N r) :
      Move Γ A sh (st, X) (st.set b (B.put a (((t.take i .nonce s₂.1).take i .rounding s₃.1).send i .mask m₄)), X)
  | reject (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (i : Fin N)
      {E : Vec 6 Fq} (hE : t.took i .digits = some E) {n₀ s₂ r₀ s₃ : Vec 6 Fq × Tag r}
      (hr₂ : received B t .nonce i n₀ = some s₂) (hr₃ : received B t .rounding i r₀ = some s₃)
      (htk : t.took i .nonce = none)
      (hp : ¬ Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)) :
      Move Γ A sh (st, X) (st.set b (B.put a ((t.take i .nonce s₂.1).take i .rounding s₃.1)), X)
  | fourth (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (i : Fin N)
      {s₀ s : Vec 6 Fq × Tag r} (hr : received B t .mask i s₀ = some s) :
      Move Γ A sh (st, X) (st.set b (B.put a (t.take i .mask s.1)), X)
  | deliver (st X) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hfd : find st b a = some (B, t)) (j : Fin N) (row : Row)
      (m : Msg N r) (hg : t.got j row = none) (hm : j ∉ Γ.C → t.sent j row = some m) :
      Move Γ A sh (st, X) (st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), X)
  | drop (st X) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (i : Fin N) (x : Stmt N r) (hx : x.author = none) :
      Move Γ A sh (st, X) (st.set b { B with cert := update B.cert (some i) (some x) }, X)
  | close (st X) {b : ℕ} {B : Batch N r} (hb : st[b]? = some B) (x : Stmt N r) (hx : x.author ≠ none) :
      Move Γ A sh (st, X) (st.set b { B with cert := update B.cert none (some x) }, X)

section Steps
variable {Γ : Setting N} {sh : Fin N → Vec 5 Fq} {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}

theorem send_always (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N)
    (row : Row) (msg : Bytes) (c : Fin 256 → ℤ) (X : Hidden) :
    Always (fun me : Msg N r × Hidden => me = (message B t j row c, X))
      ((trueEngine (Q := Q) (R := R) A sh).send id B t j row msg c X) := rfl

theorem prepare_always (A : Mat) (id : ℕ × ℕ) (B : Batch N r) (d : Vec 6 Fq)
    (sg : Fin N → SignerAtt N r) (co : CoordAtt N r) (X : Hidden) :
    Always (fun pe : AttPub N r × Hidden => ∃ xi u, ∃ e ∈ maskKey.support,
        pe = (attPub B sg co (drawnRows A d xi u e), update X id (drawnRows A d xi u e)))
      ((trueEngine (Q := Q) (R := R) A sh).prepare id B d sg co X) := by
  simp only [trueEngine]
  refine (Always.any _).bind fun xi _ => (Always.any _).bind fun u _ => (Always.sample _).bind fun e he => ?_
  refine ⟨xi, u, e, he, ?_⟩
  congr 2

/-- **Each step of the game is a move.** -/
theorem parties_move (up : (y : Q₀) → Prog Q R (R₀ y)) (A : Mat) (x : Q₀ ⊕ Ask N r) (z : State N r × Hidden) :
    Always (fun r => Move Γ A sh z r.2) (parties up Γ (trueEngine A sh) x z) := by
  obtain ⟨st, X⟩ := z
  rcases x with y | x
  · exact .of_leaves (leaves_map_all _ _ fun _ => .stay _)
  cases x with
  | batch S honest sg co =>
    simp only [parties, trueEngine]
    split
    · exact .stay _
    · rename_i hS
      exact (Always.any _).bind fun _ _ => (Always.any _).bind fun _ _ => .batch st X S _ _ _ (not_not.1 hS)
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · rename_i hn
        refine (Always.any _).bind fun sg₀ _ => (Always.any _).bind fun co₀ _ => ?_
        refine (prepare_always A _ _ _ _ _ _).bind fun pe hpe => ?_
        obtain ⟨xi, u, e, he, rfl⟩ := hpe
        exact .prepare st X hB hn d _ _ xi u e he
      · exact .stay _
    · exact .stay _
  | request b β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · rename_i hc; exact .request st X hB β hc.1 hc.2.2.1 hc.2.2.2
      · exact .stay _
    · exact .stay _
  | bind b j β =>
    simp only [parties]
    split
    · rename_i B hB
      split
      · rename_i hc; exact Move.bind st X hB j β hc.2.2.1
      · exact .stay _
    · exact .stay _
  | start b a β =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i hc; exact .start st X hfd β hc.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
      · exact .stay _
    · exact .stay _
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i β hhead
        split
        · rename_i hc
          refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
          subst hme
          exact .first st X hfd j β hc.2.2.1 _
        · exact .stay _
      · exact .stay _
    · exact .stay _
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i β s hu hr
        split
        · rename_i hc
          split
          · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
            subst hme
            refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
            subst hme
            exact .second st X hfd i hr hc.2 _ _
          · exact .drop st X (find_some hfd).1 i _ rfl
        · exact .stay _
      · exact .stay _
    · exact .stay _
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i β E s₂' s₃' hu hE hr₂ hr₃
        split
        · rename_i hc
          split
          · split
            · refine (send_always A _ _ _ _ _ _ _ _).bind fun me hme => ?_
              subst hme
              exact .third st X hfd i hE hr₂ hr₃ hc.2 _
            · rename_i hp; exact .reject st X hfd i hE hr₂ hr₃ hc.2 hp
          · refine .drop st X (find_some hfd).1 i _ ?_
            split <;> rfl
        · exact .stay _
      · exact .stay _
    · exact .stay _
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i β m₀ v s hu hsm hv hr
        split
        · split
          · exact .fourth st X hfd i hr
          · exact .drop st X (find_some hfd).1 i _ rfl
        · exact .stay _
      · exact .stay _
    · exact .stay _
  | deliver b a row j m =>
    simp only [parties]
    split
    · rename_i B t hfd
      split
      · rename_i m' hm'
        split
        · rename_i hc
          split
          · refine .deliver st X hfd j row m' hc.2.2.2.2 fun hj => ?_
            rw [if_neg hj] at hm'
            split at hm'
            · exact hm'
            · cases hm'
          · exact .close st X (find_some hfd).1 _ (by simp [Stmt.author])
        · exact .stay _
      · exact .stay _
    · exact .stay _
end Steps
end GyreHelped.Blame
