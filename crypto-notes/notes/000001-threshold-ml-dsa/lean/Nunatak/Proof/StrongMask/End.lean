import Nunatak.Proof.StrongMask.Hop
import Nunatak.Proof.Mask.Inside
import Common.Tools.Calls
/-! # The end of the strong hybrid

With every attempt simulated, the forgery must avoid the triple of every attempt that showed a fitting answer and is never
opened, and the log holds the triples of those opened. An answer of the signer that did not fit is discarded: the
simulation shows a failing view in its place, drawn afresh, so the forgery is that answer with chance at most
`L/2^25600` for each attempt (`bad_le`). Apart from those, a forgery that wins is one that the stock game's log misses. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## A discarded answer -/

theorem callOnce_dropped {V Rl : Type} (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes)
    (fitK : Sig → Closed (Option (V × Option Rl))) (fail : Closed (V × Option Rl)) (h : V × Option Rl → Sig → ℝ≥0∞)
    (hh : ∀ x, ∑' σ, h x σ ≤ 1)
    (hfit : ∀ σ, ∀ x ∈ (law (fitK σ)).support, ∀ y, x = some y → y.2.isSome) :
    mean (Gyre.Online.callOnce H L A s mu fitK fail) (fun r => if r.1.2 = none then r.2.elim 0 (h r.1) else 0) ≤
      L * 2⁻¹ ^ 25600 := by
  rw [Gyre.Online.callOnce_eq]
  set φ : (V × Option Rl) × Option Sig → ℝ≥0∞ := fun r => if r.1.2 = none then r.2.elim 0 (h r.1) else 0 with hφ
  have e0 : Gyre.Online.afterK fitK fail φ none = 0 := by
    simp only [Gyre.Online.afterK, Option.elim_none, hφ]
    rw [Gyre.Online.law_pure, mean_pure]
    simp
  have e1 (σ : Sig) : Gyre.Online.afterK fitK fail φ (some σ) ≤ mean (law fail) fun y => h y σ := by
    simp only [Gyre.Online.afterK, Option.elim_some]
    refine (mean_mono _ fun x hx => ?_).trans_eq (mean_const _ _)
    cases x with
    | none =>
      simp only [Option.elim_none]
      refine mean_mono _ fun y _ => ?_
      simp only [hφ, Option.elim_some]
      split_ifs <;> simp
    | some y =>
      simp only [Option.elim_some, hφ]
      have := hfit σ _ hx y rfl
      rw [if_neg (by simpa [Option.isSome_iff_ne_none] using this)]
      exact bot_le
  have hγ : ∑' σ, mean (law fail) (fun y => h y σ) ≤ 1 := by
    rw [Gyre.Online.tsum_mean]; exact mean_le_one _ fun y => hh y
  calc _ ≤ mean (law (Gyre.Online.asks (fixedHash H) L (image A s) mu)) fun _ =>
          mean (law (firstSome (Stock.attempt (fixedHash H) 55 A s mu) L)) fun o => o.elim 0 fun σ => mean (law fail) fun y => h y σ := by
        refine mean_mono _ fun b _ => ?_
        split_ifs
        · refine mean_mono _ fun o _ => ?_
          cases o with
          | none => rw [e0]; exact bot_le
          | some σ => exact e1 σ
        · rw [e0]; exact bot_le
    _ ≤ 1 * (L * 2⁻¹ ^ 25600) := by
        rw [mean_const]
        exact Gyre.Online.discarded Gyre.Online.firstLaw Gyre.Online.passMass H L A s mu _ 1 hγ
    _ = L * 2⁻¹ ^ 25600 := one_mul _

/-! ## The chance that the forgery is a discarded answer -/

/-- The forgery is the answer of the signer at attempt `j`, which did not fit. -/
def badAt (j : ℕ) (o : Bytes × Sig) (st : State) : ℝ≥0∞ := match st.attempts[j]? with
  | some r => ind (r.rel = none ∧ r.msg = o.1 ∧ r.sig = some o.2)
  | none => 0

theorem tsum_val_eq_le (H : Bytes → Out) (pk : PK) (ans : Ans) (m : Bytes) (p : Run) (st : State) :
    ∑' σ : Sig, val H pk ans (fun o _ => ind (o = (m, σ))) p st ≤ 1 := by
  unfold val
  rw [Gyre.Online.tsum_mean]
  refine mean_le_one _ fun r => ?_
  rw [tsum_eq_single r.1.2 fun σ hσ => ind_neg fun e => hσ (by rw [e])]
  exact ind_le_one _

theorem simBody_stops (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) {j : ℕ} {J : Piece} {X : Piece → NoncePiece}
    {prev : Option ℕ} {P : Piece → AttemptPiece} {msg mu : Bytes}
    {res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h : res ∈ (law (lazy (simBody H L a s) j J X prev P msg mu)).support) : res.2.2.2 = false := by
  rw [law_lazy, PMF.mem_support_bind_iff] at h
  obtain ⟨x, -, h⟩ := h
  refine support_law_of_leaves (P := fun r : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool =>
    r.2.2.2 = false) (p := simBody H L a s j J (update X J x) P msg mu) ?_ res h
  unfold simBody
  exact leaves_bind_all _ fun _ => rfl

theorem ite_some_rel {c : Prop} [Decidable c] {a y : Shown} (ha : a.2.isSome) (h : (if c then some a else none) = some y) :
    y.2.isSome := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h; exact ha
  · rw [if_neg hc] at h; cases h

theorem fit_rel (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (σ : Sig) :
    ∀ x ∈ (law (fit (fixedHash H) A t J X g P σ)).support, ∀ y, x = some y → y.2.isSome := by
  intro x hx
  refine support_law_of_leaves (P := fun x : Option Shown => ∀ y, x = some y → y.2.isSome) ?_ x hx
  refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => ?_
  exact fun y hy => ite_some_rel rfl hy

theorem failing_rel (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) :
    ∀ y ∈ (law ((·, none) <$> failing (fixedHash H) t mu 128 : Closed Shown)).support, y.2 = none := by
  intro y hy
  rw [Gyre.Online.law_map, PMF.mem_support_map_iff] at hy
  obtain ⟨v, -, rfl⟩ := hy
  rfl

section Bad
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair)

theorem bad_le (j : ℕ) (p : Run) (st : State) (hst : st.attempts.length ≤ j) :
    val H (pkOf a s) (lazy (simBody H L a s)) (badAt j) p st ≤ L * 2⁻¹ ^ 25600 := by
  set pk := pkOf a s
  set F := simBody H L a s
  induction p generalizing st with
  | ret o =>
    simp only [val, lawWith, mean_pure, badAt, List.getElem?_eq_none hst]
    exact bot_le
  | draw q k ih =>
    rw [val_draw]
    exact mean_le _ fun b _ => ih b st hst
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    rw [val_ask]
    have other (hlen : ∀ r ∈ (host H pk (lazy F) (.inr x) st).support, r.2.attempts.length ≤ j) :
        (mean (host H pk (lazy F) (.inr x) st) fun r => val H pk (lazy F) (badAt j) (k r.1) r.2) ≤ L * 2⁻¹ ^ 25600 :=
      mean_le _ fun r hr => ih r.1 r.2 (hlen r hr)
    by_cases hτ : st.attempts.length = j
    swap
    · refine other fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      have : (Sum.elim (fun _ => false) Ask.isAttempt (Sum.inr x : Empty ⊕ Ask)).toNat ≤ 1 := Bool.toNat_le _
      omega
    cases x with
    | nonce J X =>
      refine other fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, add_zero] at this
      omega
    | reveal a' =>
      refine other fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, add_zero] at this
      omega
    | attempt m P msg =>
      rw [host_attempt]
      rcases hr : st.nonces[m]? with _ | r
      · simp only [mean_pure]; exact ih _ st hst
      dsimp only
      by_cases hsp : r.spent = true
      · simp only [hsp, if_true, mean_pure]; exact ih _ st hst
      simp only [if_neg hsp, mean_map]
      set mu := Gyre.Online.muOf H pk msg
      set hσ : Shown → Sig → ℝ≥0∞ := fun x σ0 => val H pk (lazy F) (fun o _ => ind (o = (msg, σ0)))
        (k (some (x.1.1, x.1.2.1)))
        ((st.afterAttempt m r msg (canon r.J r.X, (fun _ => Classical.ofNonempty), (x, none), false)).eraseAt j) with hhσ
      set ψ : (Shown × Option Sig) × Bool → ℝ≥0∞ := fun z => if z.1.1.2 = none then z.1.2.elim 0 (hσ z.1.1) else 0
        with hψ
      have key : ∀ res ∈ (law (lazy F st.attempts.length r.J r.X r.last P msg mu)).support,
          val H pk (lazy F) (badAt j) (k (some (replyOf res))) (st.afterAttempt m r msg res) = ψ (keyS res) := by
        intro res hres
        have hc := lazy_canon (simBody_keeps H L a s) hres
        have hstop := simBody_stops H L a s hres
        set rec : AttemptRec := ⟨m, msg, res.1, res.2.1, res.2.2.1.1.1, res.2.2.1.1.2, res.2.2.1.2, res.2.2.2⟩
        have h0 : (st.afterAttempt m r msg res).attempts[j]? = some rec := by
          simp only [State.afterAttempt]
          rw [List.getElem?_append_right (by omega), show j - st.attempts.length = 0 by omega]
          rfl
        -- the test reads attempt j alone, which stays as made
        have inv : ∀ x t, t.attempts[j]? = some rec → ∀ r' ∈ (host H pk (lazy F) x t).support, r'.2.attempts[j]? = some rec :=
          fun x t ht r' hr' => (host_keeps H pk _ x t r' hr').1 j rec ht
        have hrw : val H pk (lazy F) (badAt j) (k (some (replyOf res))) (st.afterAttempt m r msg res) =
            val H pk (lazy F) (fun o _ => ind (rec.rel = none ∧ rec.msg = o.1 ∧ rec.sig = some o.2))
              (k (some (replyOf res))) (st.afterAttempt m r msg res) := by
          unfold val
          refine mean_congr _ fun r' hr' => ?_
          have := lawWith_inv (Inv := fun t => t.attempts[j]? = some rec) inv _ h0 r' hr'
          simp only [badAt, this]
        rw [hrw]
        simp only [hψ, keyS]
        rcases hrel : res.2.2.1.1.2 with _ | rl
        · simp only [if_true]
          rcases hsig : res.2.2.1.2 with _ | σ0
          · simp only [Option.elim_none]
            unfold val
            refine (mean_congr _ fun r' _ => ?_).trans (mean_const _ _)
            simp [rec, hsig]
          · simp only [Option.elim_some, hhσ]
            have e1 : val H pk (lazy F) (fun o _ => ind (rec.rel = none ∧ rec.msg = o.1 ∧ rec.sig = some o.2))
                (k (some (replyOf res))) (st.afterAttempt m r msg res) =
                val H pk (lazy F) (fun o _ => ind (o = (msg, σ0))) (k (some (replyOf res))) (st.afterAttempt m r msg res) := by
              unfold val
              refine mean_congr _ fun r' _ => ind_congr ?_
              simp only [rec, hrel, hsig, true_and, Option.some.injEq]
              constructor
              · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
              · intro h; exact ⟨by rw [h], by rw [h]⟩
            rw [e1, val_eraseAt H pk F j (fun _ _ => rfl)]
            congr 1
            refine afterAttempt_eraseAt_eq j st hτ m r msg (by rw [hc, canon_canon]) rfl hstop ?_
            simp [hrel]
        · simp only [reduceCtorEq, if_false]
          unfold val
          refine (mean_congr _ fun r' _ => ?_).trans (mean_const _ _)
          simp [rec, hrel]
      rw [hτ] at key ⊢
      rw [mean_congr _ key]
      rw [simS_eq H L a s r.J r.X P j r.last msg ψ]
      simp only [hψ]
      refine callOnce_dropped H L a.2 s mu _ _ hσ (fun x => tsum_val_eq_le H pk (lazy F) msg _ _) ?_
      exact fit_rel H a.2 (image a.2 s) r.J r.X (gOf r.X) P
end Bad

/-! ## The reduction's run: the signer's log holds only answers that attempts recorded -/
section StockS
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

theorem serve_via_closed {α : Type} (p : Closed α) (log : List (Bytes × Option Sig)) :
    Leaves (fun r : α × List (Bytes × Option Sig) => r.2 = log) ((p.via upS).serve (orc H expandA L a s) log) := by
  induction p with
  | ret x => exact rfl
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact x.elim

theorem serve_sim (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg mu : Bytes)
    (log : List (Bytes × Option Sig)) :
    Leaves (fun r : (Shown × Option Sig) × List (Bytes × Option Sig) => (r.2 = log ∧ r.1.2 = none) ∨ r.2 = (msg, r.1.2) :: log)
      ((simulated (hashS H expandA) L A t J X P (call (Sum.inr msg)) mu).serve (orc H expandA L a s) log) := by
  rw [simulated_eqG, bind_eq, Law.serve_bind]
  refine leaves_bind (P' := fun r => r.2 = log) ?_ fun r1 h1 => ?_
  · rw [hashS_eq, ← Gyre.Online.via_asks]
    exact serve_via_closed H expandA L a s _ _
  rw [bind_eq, Law.serve_bind]
  refine leaves_bind (P' := fun r => (r.2 = r1.2 ∧ r.1 = none) ∨ r.2 = (msg, r.1) :: r1.2) ?_ fun r2 h2 => ?_
  · split_ifs
    · show Leaves _ ((Prog.ask (Sum.inr msg) Prog.ret).serve (orc H expandA L a s) r1.2)
      simp only [Prog.serve]
      rw [orc_eq]
      refine leaves_bind (P' := fun r => r.2 = (msg, r.1) :: r1.2) ?_ fun σ hσ => Or.inr hσ
      exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure rfl
    · exact Or.inl ⟨rfl, rfl⟩
  have rest : Leaves (fun r : (Shown × Option Sig) × List (Bytes × Option Sig) => r.2 = r2.2 ∧ r.1.2 = r2.1)
      ((r2.1.elim (pure none) (fit (hashS H expandA) A t J X (gOf X) P) >>= fun sh =>
        sh.elim ((·, none) <$> failing (hashS H expandA) t mu 128) pure >>= fun v => pure (v, r2.1)).serve
        (orc H expandA L a s) r2.2) := by
    rw [bind_eq, Law.serve_bind]
    refine leaves_bind (P' := fun r => r.2 = r2.2) ?_ fun r3 h3 => ?_
    · cases r2.1 with
      | none => exact rfl
      | some sg =>
        simp only [Option.elim_some]
        rw [hashS_eq, ← via_fitG]
        exact serve_via_closed H expandA L a s _ _
    rw [bind_eq, Law.serve_bind]
    refine leaves_bind (P' := fun r => r.2 = r3.2) ?_ fun r4 h4 => ?_
    · cases r3.1 with
      | none =>
        simp only [Option.elim_none]
        rw [hashS_eq, ← via_failingG, ← via_map]
        exact serve_via_closed H expandA L a s _ _
      | some x => exact rfl
    exact ⟨h4.trans h3, rfl⟩
  refine leaves_mono rest fun r ⟨hr1, hr2⟩ => ?_
  rw [hr1, hr2, ← h1]
  rcases h2 with ⟨e1, e2⟩ | e
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr e
end StockS

section StockS2
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- Every answer in the signer's log that is a signature is the signature that some attempt recorded. -/
def Recorded (u : State × List (Bytes × Option Sig)) : Prop :=
  ∀ e ∈ u.2, ∀ σ : Sig, e.2 = some σ → ∃ (j : ℕ) (rc : AttemptRec), u.1.attempts[j]? = some rc ∧ rc.msg = e.1 ∧ rc.sig = some σ

theorem leaves_serve_ret {α : Type} {P : α × List (Bytes × Option Sig) → Prop} {v : α} {log : List (Bytes × Option Sig)}
    (h : P (v, log)) : Leaves P ((pure v : Asker α).serve (orc H expandA L a s) log) := h

theorem parties_recorded (pk : PK) (x : Empty ⊕ Ask) (st : State) (log : List (Bytes × Option Sig))
    (h : Recorded (st, log)) :
    Leaves (fun r => Recorded (r.1.2, r.2)) ((partiesS H expandA L a s pk x st).serve (orc H expandA L a s) log) := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X => exact fun _ => leaves_serve_ret H expandA L a s h
  | reveal b =>
    simp only [partiesS, parties]
    split <;> (try split) <;> (try split_ifs) <;> exact leaves_serve_ret H expandA L a s h
  | attempt n P msg =>
    rcases hr : st.nonces[n]? with _ | r
    · simp only [partiesS, parties, hr]; exact leaves_serve_ret H expandA L a s h
    rcases hs : r.spent with _ | _
    swap
    · simp only [partiesS, parties, hr, hs, if_true]; exact leaves_serve_ret H expandA L a s h
    rw [partiesS, parties_attempt _ _ _ _ n P msg st r hr hs, bind_eq, Law.serve_bind]
    refine leaves_bind (P' := fun r => r.2 = log) ?_ fun r1 h1 => ?_
    · rw [hashS_eq, ← via_digest']
      exact serve_via_closed H expandA L a s _ _
    rw [bind_eq, Law.serve_bind]
    refine leaves_bind (P' := fun r => (r.2 = log ∧ r.1.2.2.1.2 = none) ∨ r.2 = (msg, r.1.2.2.1.2) :: log) ?_
      fun r2 h2 => ?_
    · simp only [ansS]
      rw [bind_eq, Law.serve_bind]
      refine leaves_bind (P' := fun r : (Shown × Option Sig) × List (Bytes × Option Sig) =>
        (r.2 = log ∧ r.1.2 = none) ∨ r.2 = (msg, r.1.2) :: log) ?_ fun r3 h3 => h3
      rw [← h1]
      exact serve_sim H expandA L a s _ _ _ _ _ _ _ _
    refine leaves_serve_ret H expandA L a s ?_
    intro e he σ hσ
    simp only at he
    have hlen : ∀ j rc, st.attempts[j]? = some rc →
        (st.attempts ++ [(⟨n, msg, r2.1.1, r2.1.2.1, r2.1.2.2.1.1.1, r2.1.2.2.1.1.2, r2.1.2.2.1.2, r2.1.2.2.2⟩ : AttemptRec)])[j]? =
          some rc := fun j rc hj => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
    rcases h2 with ⟨e1, -⟩ | e1
    · rw [e1] at he
      obtain ⟨j, rc, hj, hm, hsg⟩ := h e he σ hσ
      exact ⟨j, rc, hlen j rc hj, hm, hsg⟩
    · rw [e1] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨st.attempts.length, ⟨n, msg, r2.1.1, r2.1.2.1, r2.1.2.2.1.1.1, r2.1.2.2.1.1.2, r2.1.2.2.1.2, r2.1.2.2.2⟩,
          by simp, rfl, hσ⟩
      · obtain ⟨j, rc, hj, hm, hsg⟩ := h e he σ hσ
        exact ⟨j, rc, hlen j rc hj, hm, hsg⟩

theorem comb_recorded (pk : PK) (x : Empty ⊕ Ask) (u : State × List (Bytes × Option Sig)) (hu : Recorded u) :
    ∀ r ∈ (law (combS H expandA L a s pk x u)).support, Recorded r.2 := by
  intro r hr
  refine mem_law_leaves (P := fun r => Recorded r.2) ?_ hr
  unfold combS
  rw [map_eq_bind_pure_comp]
  exact leaves_bind (parties_recorded H expandA L a s pk x u.1 u.2 hu) fun r hr' => leaves_pure hr'
end StockS2

/-! ## An opened accepted attempt is in the log -/

/-- Every opened attempt that showed an accepted outcome has its message and signature in the log. -/
def OpenLogged (st : State) : Prop :=
  ∀ (j : ℕ) (r : AttemptRec) (n : NonceRec), st.attempts[j]? = some r → st.nonces[r.nonce]? = some n → n.spent = true →
    n.last = some j → r.rel.isSome → (r.msg, r.sig) ∈ st.log

theorem host_openLogged (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) (h : OpenLogged st) :
    ∀ r ∈ (host H pk ans x st).support, OpenLogged r.2 := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    intro r hr
    rw [host_nonce, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    intro j rc n hj hn hs hl hrel
    simp only [List.getElem?_append] at hn
    split_ifs at hn with hlt
    · exact h j rc n hj hn hs hl hrel
    · simp only [List.getElem?_singleton] at hn
      split_ifs at hn
      · cases hn; cases hs
  | attempt m P msg =>
    intro r hr
    rw [host_attempt] at hr
    rcases e : st.nonces[m]? with _ | rN
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
    rw [e] at hr; dsimp only at hr
    split_ifs at hr with hsp
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h
    obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    intro j rc n hj hn hs hl hrel
    simp only [State.afterAttempt] at hj hn ⊢
    rw [List.getElem?_append] at hj
    split_ifs at hj with hlt
    · rw [List.getElem?_set] at hn
      split_ifs at hn with hm
      · obtain rfl := Option.some.inj hn; exact absurd hs hsp
      · exact List.mem_cons_of_mem _ (h j rc n hj hn hs hl hrel)
    · simp only [List.getElem?_singleton] at hj
      split_ifs at hj
      · cases hj
        simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, Option.some.injEq] at hn
        cases hn; simp at hs; exact absurd hs hsp
  | reveal b =>
    intro r hr
    rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    unfold State.reveal
    rcases s1 : st.attempts[b]? with _ | t
    · exact h
    dsimp only
    rcases s2 : st.nonces[t.nonce]? with _ | tN
    · exact h
    dsimp only
    by_cases hc : tN.spent = false ∧ tN.last = some b
    · rw [if_pos hc]
      intro j rc n hj hn hs hl hrel
      simp only at hj hn ⊢
      rw [List.getElem?_set] at hn
      split_ifs at hn with hm
      · obtain rfl := Option.some.inj hn
        simp only at hl
        rw [hc.2] at hl
        cases hl
        rw [s1] at hj; cases hj
        simp only [hrel, if_true]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      · exact List.mem_append_right _ (h j rc n hj hn hs hl hrel)
    · rw [if_neg hc]; exact h

/-! ## The last test against the stock game's log -/

theorem last_le_stock (H : Bytes → Out) (pk : PK) (N : ℕ) (o : Bytes × Sig) (st : State) (slog : List (Bytes × Option Sig))
    (hrec : Recorded (st, slog)) (hop : OpenLogged st) (hlen : st.attempts.length ≤ N) :
    lastC H pk (fun _ => cTriple) o st ≤ valid H pk o * ind ((o.1, some o.2) ∉ slog) + ∑ j ∈ range N, badAt j o st := by
  by_cases hin : (o.1, some o.2) ∈ slog
  · obtain ⟨j, rc, hj, hm, hsg⟩ := hrec _ hin o.2 rfl
    have hjN : j < N := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hj).1 hlen
    rcases hrel : rc.rel with _ | rl
    · have hb : badAt j o st = 1 := by
        simp only [badAt, hj]
        exact ind_pos ⟨hrel, hm, hsg⟩
      calc lastC H pk (fun _ => cTriple) o st ≤ 1 := lastC_le_one H pk _ o st
        _ = badAt j o st := hb.symm
        _ ≤ ∑ j ∈ range N, badAt j o st := single_le_sum (f := fun j => badAt j o st) (fun _ _ => bot_le) (mem_range.2 hjN)
        _ ≤ _ := le_add_self
    · have h0 : lastC H pk (fun _ => cTriple) o st = 0 := by
        unfold lastC
        rw [ind_neg, mul_zero]
        rintro ⟨hlog, -, hcl⟩
        rw [clearAll_iff] at hcl
        rcases hcl j rc hj with ⟨r', hr', n, hn, hs, hl⟩ | hc
        · have hr'' : st.attempts[j]? = some r' := hr'
          rw [hj] at hr''
          obtain rfl := Option.some.inj hr''
          have := hop j rc n hj hn hs hl (by simp [hrel])
          rw [hm, hsg] at this
          exact hlog this
        · exact hc ⟨by simp [hrel], hm, hsg⟩
      rw [h0]; exact bot_le
  · calc lastC H pk (fun _ => cTriple) o st ≤ valid H pk o * ind ((o.1, some o.2) ∉ slog) := by
          unfold lastC
          exact mul_le_mul' le_rfl (by rw [ind_pos hin]; exact ind_le_one _)
      _ ≤ _ := le_self_add

theorem lastC_absSt (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (st : State) :
    lastC H pk (fun _ => cTriple) o (absSt st) = lastC H pk (fun _ => cTriple) o st := by
  unfold lastC
  refine congrArg _ (ind_congr (and_congr_right fun _ => and_congr_right fun _ => ?_))
  have ha (j : ℕ) : (absSt st).attempts[j]? = st.attempts[j]?.map absAtt := List.getElem?_map ..
  have hn (i : ℕ) : (absSt st).nonces[i]? = st.nonces[i]?.map absRec := List.getElem?_map ..
  have op (j : ℕ) : (absSt st).Opened j ↔ st.Opened j := by
    unfold State.Opened
    constructor
    · rintro ⟨r, hr, n, hn', hs, hl⟩
      have hr2 : (absSt st).attempts[j]? = some r := hr
      rw [ha] at hr2
      rcases e : st.attempts[j]? with _ | r0
      · rw [e] at hr2; cases hr2
      rw [e] at hr2; obtain rfl := Option.some.inj hr2
      have hn2 : (absSt st).nonces[(absAtt r0).nonce]? = some n := hn'
      rw [hn] at hn2
      rcases e' : st.nonces[r0.nonce]? with _ | n0
      · simp only [absAtt] at hn2; rw [e'] at hn2; cases hn2
      simp only [absAtt] at hn2; rw [e'] at hn2; obtain rfl := Option.some.inj hn2
      exact ⟨r0, by simp, n0, by simp [e'], hs, hl⟩
    · rintro ⟨r, hr, n, hn', hs, hl⟩
      have hr2 : st.attempts[j]? = some r := hr
      have hn2 : st.nonces[r.nonce]? = some n := hn'
      refine ⟨absAtt r, by rw [ha, hr2]; rfl, absRec n, ?_, hs, hl⟩
      show (absSt st).nonces[(absAtt r).nonce]? = some (absRec n)
      rw [hn]; simp only [absAtt, hn2]; rfl
  simp only [clearAll_iff]
  constructor
  · intro h j r hr
    have := h j (absAtt r) (by rw [ha, hr]; rfl)
    rw [op] at this
    exact this.imp id fun hc => by simpa [cTriple, triple, absAtt] using hc
  · intro h j r hr
    rw [ha] at hr
    rcases e : st.attempts[j]? with _ | r0
    · rw [e] at hr; cases hr
    rw [e] at hr; obtain rfl := Option.some.inj hr
    rw [op]
    exact (h j r0 e).imp id fun hc => by simpa [cTriple, triple, absAtt] using hc

theorem badAt_absSt (j : ℕ) (o : Bytes × Sig) (st : State) : badAt j o (absSt st) = badAt j o st := by
  unfold badAt
  rw [show (absSt st).attempts[j]? = st.attempts[j]?.map absAtt from List.getElem?_map ..]
  rcases st.attempts[j]? with _ | r
  · rfl
  · rfl

/-! ## The reduction wins the strong stock game, but for discarded answers -/
section StockTopS
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ) (a : Rho × Mat) (s : Pair)

theorem run_len_le (pk : PK) (ans : Ans) (p : Run) (N : ℕ) (hp : p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) :
    ∀ r ∈ (lawWith (host H pk ans) p State.empty).support, r.2.attempts.length ≤ N := by
  intro r hr
  have := lawWith_grows (μ := fun st : State => (st.attempts.length : ℕ∞)) (k := 1)
    (o := Sum.elim (fun _ => false) Ask.isAttempt) (fun x st r hr => by
      have := (host_keeps H pk ans x st r hr).2.2
      simp only [one_mul]
      exact_mod_cast this) (Prog.Calls.law hp) State.empty r hr
  simp only [State.empty, List.length_nil, Nat.cast_zero, zero_add, one_mul] at this
  exact_mod_cast this

theorem stockS_le (pk : PK) (N : ℕ) (p : Run) (hp : p.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N) :
    val H pk (stockAns H L a s) (lastC H pk fun _ => cTriple) p State.empty ≤
      mean (law ((Prod.fst <$> p.serve (partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) []))
        (fun r => valid H pk r.1 * ind ((r.1.1, some r.1.2) ∉ r.2)) +
      ∑ j ∈ range N, val H pk (stockAns H L a s) (badAt j) p State.empty := by
  have e1 : (Prod.fst <$> p.serve (partiesS H expandA L a s pk) State.empty).serve (orc H expandA L a s) [] =
      (fun r => (r.1, r.2.2)) <$> p.serve (combS H expandA L a s pk) (State.empty, []) := by
    rw [serve_map, serve_serve_pair, Functor.map_map]
    rfl
  rw [e1, Gyre.Online.law_map, mean_map, serve_mean_closed]
  have habs := lawWith_abs Prod.fst (h := fun x u => law (combS H expandA L a s pk x u))
    (h' := host H pk (stockAns H L a s)) (fun x u => combS_fst H expandA L a s pk x u) p (State.empty, [])
  have hv (f : Bytes × Sig → State → ℝ≥0∞) : val H pk (stockAns H L a s) f p State.empty =
      mean (lawWith (fun x u => law (combS H expandA L a s pk x u)) p (State.empty, [])) (fun r => f r.1 r.2.1) := by
    unfold val
    rw [show State.empty = (State.empty, ([] : List (Bytes × Option Sig))).1 from rfl, ← habs, mean_map]
  rw [hv, Finset.sum_congr rfl fun j _ => hv (badAt j), ← mean_sum, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  have hsupp : ∀ x u, ∀ r ∈ (law (combS H expandA L a s pk x u)).support,
      (r.1, r.2.1) ∈ (host H pk (stockAns H L a s) x u.1).support := by
    intro x u r hr
    rw [← combS_fst]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
  have hinv := lawWith_inv (h := fun x u => law (combS H expandA L a s pk x u))
    (Inv := fun u => Recorded u ∧ OpenLogged u.1)
    (fun x u hu r hr => ⟨comb_recorded H expandA L a s pk x u hu.1 r hr,
      host_openLogged H pk _ x u.1 hu.2 _ (hsupp x u r hr)⟩) p (s := (State.empty, []))
    ⟨fun e he => by simp at he, fun j r n hj => by simp [State.empty] at hj⟩ r hr
  have hlen : r.2.1.attempts.length ≤ N := by
    have := lawWith_grows (h := fun x u => law (combS H expandA L a s pk x u))
      (μ := fun u : State × List (Bytes × Option Sig) => (u.1.attempts.length : ℕ∞)) (k := 1)
      (o := Sum.elim (fun _ => false) Ask.isAttempt) (fun x u r hr => by
        have := (host_keeps H pk _ x u.1 _ (hsupp x u r hr)).2.2
        simp only [one_mul]
        exact_mod_cast this) (Prog.Calls.law hp) (State.empty, []) r hr
    simp only [State.empty, List.length_nil, Nat.cast_zero, zero_add, one_mul] at this
    exact_mod_cast this
  exact last_le_stock H pk N r.1 r.2.1 r.2.2 hinv.1 hinv.2 hlen

/-- The strong stock game that the reduction plays, for one seed and key. -/
def stockRunS (B : Forger (.plain H expandA)) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  mean (law ((toStock (.plain H expandA) L B (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    valid H (pkOf a s) r.1 * ind ((r.1.1, some r.1.2) ∉ r.2)

/-- **The end of the strong hybrid.** -/
theorem endS (B : Forger (.plain H expandA)) {N : ℕ} (hN : Starts _ B N) :
    runWinS H expandA B (hybBody H L N a s) (cHyb H (pkOf a s) a.2 N) a s ≤
      stockRunS H expandA L B a s + N * (L * 2⁻¹ ^ 25600) := by
  set pk := pkOf a s
  have e1 : runWinS H expandA B (hybBody H L N a s) (cHyb H pk a.2 N) a s =
      val H pk (lazy (hybBody H L N a s)) (lastC H pk fun _ => cTriple) (B (a, image a.2 s)) State.empty := by
    unfold runWinS val
    refine mean_congr _ fun r hr => lastC_congr H pk r.1 r.2 fun j hj => ?_
    have := run_len_le H pk _ _ N (hN _) r hr
    simp only [cHyb, show j < N by omega, if_true]
  rw [e1, val_hyb_cap H L a s pk N _ _ (hN _)]
  refine (val_lazy_sim H L a s pk _ (fun o st => lastC_absSt H pk o st) (B (a, image a.2 s)) State.empty).trans_le ?_
  refine (stockS_le H expandA L a s pk N _ (hN _)).trans (add_le_add le_rfl ?_)
  calc ∑ j ∈ range N, val H pk (stockAns H L a s) (badAt j) (B (a, image a.2 s)) State.empty
      = ∑ j ∈ range N, val H pk (lazy (simBody H L a s)) (badAt j) (B (a, image a.2 s)) State.empty :=
        Finset.sum_congr rfl fun j _ => (val_lazy_sim H L a s pk _ (fun o st => badAt_absSt j o st) _ _).symm
    _ ≤ ∑ _j ∈ range N, (L : ℝ≥0∞) * 2⁻¹ ^ 25600 :=
        Finset.sum_le_sum fun j _ => bad_le H L a s j _ State.empty (by simp [State.empty])
    _ = N * (L * 2⁻¹ ^ 25600) := by rw [sum_const, card_range, nsmul_eq_mul]
end StockTopS

end Nunatak
