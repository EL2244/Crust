import Ml87.Nilas.Proof.UHandsReveal
import Ml87.Nilas.Proof.UHandsOffGrow
import Ml87.Nilas.Proof.UCloses
-- A copy of `Nilas.Proof.UHandsOffKeep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D, moves off run `u`: run `u` stays live, and the targets keep their signers' keys -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Finset Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {g : Table P I}
  {n u : ℕ} {dL dR : Desk P I U} {tL tR : Signers P} {α : Type}

/-! ## What keeps a run live -/
/-- The labels of the other places of run `r`'s key and sessions. -/
def Away (r : Run I.PK P.b) (x : Label) : Prop := ∃ j ≠ r.i, x = .share r.h j ∨ ∃ o, r.opened = some o ∧ x = .nonce o.kid j
theorem LiveU.grow {a r b b' key slots mus st D} (lv : LiveU (U := U) g u a r b key slots mus st D) (k : Grows (Away r) u b b')
    (nl : ¬ b'.lost) : LiveU g u a r b' key slots mus st D := by
  have holds {j v} (h : Steps.Holds b u j v) : Steps.Holds b' u j v :=
    let ⟨x, e, m⟩ := h; ⟨x, e, (k.mine x (handle_eq.1 e).1).trans m⟩
  have same (j) : (handle P U u j).bind b'.made = (handle P U u j).bind b.made := by
    cases e : handle P U u j with
    | none => rfl
    | some h => exact k.mine h (handle_eq.1 e).1
  have pad {x d p} (h : PadOK g b x d p) (aw : Away r x) (nt : (x, d) ∈ b.noted) : PadOK g b' x d p :=
    h.imp (k.known _) fun c => ⟨k.fresh nl x d aw nt c.1, c.2⟩
  refine ⟨fun c => ?_, fun o ho => ?_, fun j e c => ?_, lv.inj, lv.unused, lv.light, lv.ledger, lv.early, lv.recorded⟩
  · rw [shareBody, same]; exact ⟨holds (lv.closed c).1, (lv.closed c).2⟩
  · obtain ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7⟩ := lv.opened o ho
    exact ⟨a1, a2, a3, fun x m => k.noted _ (a4 x m), pd, pads, k.known _ a5,
      fun x m ne => pad (a6 x m ne) ⟨_, ne, .inl rfl⟩ (a4 x m), a7⟩
  · obtain ⟨l, o, ho, n1, n2⟩ := lv.nonces j e c
    refine ⟨l, o, ho, fun f => by rw [nonceBody, same]; exact holds (n1 f), fun β hβ => ?_⟩
    obtain ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7⟩ := n2 β hβ
    exact ⟨a1, a2, a3, fun x m => k.noted _ (a4 x m), pd, pads, k.known _ a5,
      fun x m ne => pad (a6 x m ne) ⟨_, ne, .inr ⟨o, ho, rfl⟩⟩ (a4 x m), a7⟩
theorem chAt_set (T : Bytes → Option Out) {mu mu' : Bytes} (ne : mu ≠ mu') (w w' v) :
    chAt (bare (tableOf γ (update T (mu' ++ w1Encode w') v))) mu w = chAt (bare (tableOf γ T)) mu w := by
  have a : mu ++ w1Encode w ≠ mu' ++ w1Encode w' := fun e =>
    ne (List.append_inj_left' e (by rw [length_w1Encode, length_w1Encode]))
  have b (o : Out) : take 64 o ≠ mu' ++ w1Encode w' := fun e => by
    have := congrArg List.length e
    rw [length_takeHash, List.length_append, length_w1Encode] at this; omega
  have e {x : Bytes} (h : x ≠ mu' ++ w1Encode w') : bare (tableOf γ (update T (mu' ++ w1Encode w') v)) (.h x) = bare (tableOf γ T) (.h x) := by
    show (update T _ v x).getD _ = _
    rw [update_of_ne h]; rfl
  rw [chAt, chAt, e a, e (b _)]
/-- A point set on another digest leaves each session's challenge. -/
theorem LiveU.set {T a r} {b : Box P U} {key slots mus st D} (lv : LiveU (tableOf γ T) u a r b key slots mus st D) {mu : Bytes}
    (far : ∀ k, mus k ≠ some mu) (w v) : LiveU (tableOf γ (update T (mu ++ w1Encode w) v)) u a r b key slots mus st D := by
  refine ⟨lv.closed, lv.opened, fun j e c => ?_, lv.inj, lv.unused, lv.light, lv.ledger, lv.early, lv.recorded⟩
  obtain ⟨l, o, ho, n1, n2⟩ := lv.nonces j e c
  refine ⟨l, o, ho, n1, fun β hβ => ?_⟩
  obtain ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7⟩ := n2 β hβ
  refine ⟨a1, a2, a3, a4, pd, pads, a5, a6, a7.trans ?_⟩
  rw [chWith, chWith, chAt_set T fun q => far _ (q ▸ lv.recorded j e β c hβ)]
/-- Two runs of the group with one hash or one key id stand at one place. -/
theorem not_away (R : Same n u γ dL dR tL tR) {r q : Run I.PK P.b} {ℓ} (hr : dL.s.2.runs u = some r) (hq : dL.s.2.runs ℓ = some q)
    (gq : dL.grp = some (q.p, rank q.L q.i)) : ¬ Away r (.share q.h q.i) ∧ ∀ o, q.opened = some o → ¬ Away r (.nonce o.kid q.i) := by
  obtain ⟨-, r', hr', e⟩ := R.group _ gq
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  have place (h : q.h = r.h) : q.i = r.i := by
    have L : q.L = r.L := not_not.1 fun c => R.twins ⟨ℓ, u, q, r, hq, hr, .inl ⟨h, c⟩⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine rank_inj (L := r.L) ?_ (L ▸ e2)
    rw [R.keyed u r hr, ← e1, ← R.keyed ℓ q hq, L]
  refine ⟨?_, fun o ho => ?_⟩
  · rintro ⟨j, ne, c | ⟨_, -, c⟩⟩
    · obtain ⟨c1, rfl⟩ := Label.share.inj c
      exact ne (place c1)
    · cases c
  · rintro ⟨j, ne, c | ⟨o', ho', c⟩⟩
    · cases c
    · obtain ⟨c1, rfl⟩ := Label.nonce.inj c
      exact ne (place (not_not.1 fun z => R.twins ⟨ℓ, u, q, r, hq, hr, .inr ⟨o, o', ho, ho', c1, z⟩⟩))
theorem madeOff (R : Same n u γ dL dR tL tR) {r} (hr : dL.s.2.runs u = some r) : MadeOff (Away r) dL.b := fun h x d body p f m =>
  (R.made h x d body p f m).imp_left fun ⟨q, hq, ⟨q', hq', gq⟩, lab⟩ => by
    obtain rfl := Option.some.inj (hq.symm.trans hq')
    rcases lab with rfl | ⟨o, ho, rfl⟩
    exacts [(not_away R hr hq gq).1, (not_away R hr hq gq).2 o ho]

/-! ## The box's calls of a move off run `u` -/
section Calls
variable {away : Label → Prop}
theorem ok_ite {J} {c : Prop} [Decidable c] {p q : Steps.Boxed P I U α} (h : CallsOK away u J p) (h' : CallsOK away u J q) :
    CallsOK away u J (if c then p else q) := by split_ifs <;> assumption
theorem ok_via (J) (p : Code I.PK P.b α) : CallsOK away u J (p.via (routeOwn P I U)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact CallsOK.bind (p := routeOwn P I U x) (by cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial) ih
theorem ok_notes (J) (label S ds) : CallsOK away u J (notes P I U label S ds) := by
  unfold notes
  induction S.zip ds with
  | nil => trivial
  | cons x l ih => exact ⟨trivial, fun _ => ih⟩
theorem ok_show (J) {ℓ} (ne : ℓ ≠ u) (k) : CallsOK away u J (showAt P I U ℓ k) := by
  unfold showAt; split
  next h e => exact ⟨fun c => ne ((handle_eq.1 e).1.symm.trans c), fun _ => trivial⟩
  · trivial
theorem ok_commit {ℓ} (ne : ℓ ≠ u) (k x p f) : CallsOK away u (ofRun P U u) (commitAt P I U ℓ k x p f) := by
  unfold commitAt; split
  next h e => exact ⟨⟨fun c => ne ((handle_eq.1 e).1.symm.trans c), fun c => (ne ((handle_eq.1 e).1.symm.trans c)).elim⟩, fun _ => trivial⟩
  · trivial
theorem ok_fold {σ : Type} {J} {f : σ → ℕ → Steps.Boxed P I U σ} (l : List ℕ) (h : ∀ s, ∀ k ∈ l, CallsOK away u J (f s k)) (s) :
    CallsOK away u J (l.foldlM f s) := by
  induction l generalizing s with
  | nil => trivial
  | cons k l ih => exact (h s k (.head _)).bind fun s => ih (fun s k m => h s k (.tail _ m)) s
theorem ok_boxHost (x : Move P I) {d : Desk P I U} (off : Off u x d) : CallsOK away u (ofRun P U u) (boxHost P I U x d.s) := by
  cases x with
  | point x => exact CallsOK.map _ (by cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact fun _ => trivial)
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs
      · exact fun _ => (ok_commit off ..).bind fun _ => by split <;> trivial
      · trivial
    · trivial
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (ok_via _ _).bind fun _ => ?_
        split
        · exact (ok_notes ..).bind fun _ => CallsOK.map _ ((ok_show _ off _).bind fun _ => trivial)
        · trivial
    · trivial
  | commit ℓ =>
    simp only [boxHost]
    split
    · refine ok_ite trivial ?_
      split
      · exact ok_ite ((ok_commit off ..).bind fun _ => by split <;> trivial) trivial
      · trivial
    · trivial
  | reveal ℓ k salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (ok_via _ _).bind fun _ => ?_
        split
        · exact (ok_notes ..).bind fun _ => CallsOK.map _ ((ok_show _ off _).bind fun _ => trivial)
        · trivial
    · trivial
  | corrupt p =>
    refine (ok_fold _ (fun s ℓ m => ?_) _).bind fun _ => ok_via _ _
    have ne : ℓ ≠ u := fun c => by
      obtain ⟨-, r, e, rp⟩ := of_decide_eq_true (List.mem_filter.1 m).2
      exact off r (c ▸ e) rp
    unfold showRunBox
    split
    · trivial
    split
    · exact CallsOK.map _ ((ok_show _ ne _).bind fun _ => trivial)
    · refine ok_fold _ (fun s k _ => ?_) _
      split
      · split
        · split_ifs
          · trivial
          · exact CallsOK.map _ ((ok_show _ ne _).bind fun _ => trivial)
        · trivial
      · trivial
  | finish ℓ ops => exact ok_via _ _
  | answer ℓ k ops => exact ok_via _ _
  | other p ctx M => exact ok_via _ _
/-- A deferred commitment of another run adds nothing to what the box knows. -/
theorem grows_deferred {ℓ} (ne : ℓ ≠ u) (k x p f) (b : Box P U) :
    ∀ y ∈ (leftAt g Set.univ (commitAt P I U ℓ k x p f) b).support, Grows away u b y.2 := by
  unfold commitAt; split
  swap
  · intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .refl b
  next h e =>
  rw [leftAt_call]
  refine leaves_fixed _ (X := fun y : Option (Dig × x.Pd P.b) × Box P U => Grows away u b y.2) ?_
  simp only [Veiled.lateHost, Set.mem_univ, if_true]
  exact leaves_ite (fun _ => .refl b) fun _ => leaves_seq _ fun _ => ⟨fun _ m => .tail _ m, fun _ m => m, fun _ m => m, .inl,
    fun k c => dif_neg fun q : k = h => ne ((handle_eq.1 e).1.symm.trans (q ▸ c)), fun _ _ _ _ _ c => c⟩
theorem grows_univ (x : Move P I) {d : Desk P I U} (off : Off u x d) (hx : (∃ p L i, x = .offer p L i) ∨ ∃ ℓ, x = .commit ℓ) :
    ∀ y ∈ (leftAt g Set.univ (boxHost P I U x d.s) d.b).support, Grows away u d.b y.2 := by
  have stay {β : Type} {v : β} {b : Box P U} (k : Grows away u d.b b) :
      ∀ y ∈ (leftAt g Set.univ (pure v : Steps.Boxed P I U β) b).support, Grows away u d.b y.2 := fun y hy => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact k
  rcases hx with ⟨p, L, i, rfl⟩ | ⟨ℓ, rfl⟩ <;> simp only [boxHost]
  · split
    · split_ifs
      · intro y hy
        rw [leftAt_bind, show leftAt g Set.univ (routeOwn P I U (.list L)) d.b = .pure (g (.inl (.list L)), d.b) from rfl,
          PMF.pure_bind, leftAt_bind, PMF.mem_support_bind_iff] at hy
        obtain ⟨z, hz, hy⟩ := hy
        revert y
        split <;> exact stay (grows_deferred off _ _ _ _ _ z hz)
      · exact stay (.refl _)
    · exact stay (.refl _)
  · split
    next r _ =>
      by_cases c : r.p ∈ d.s.2.corrupt
      · rw [if_pos c]; exact stay (.refl _)
      rw [if_neg c]
      split
      · split_ifs
        · intro y hy
          rw [leftAt_bind, PMF.mem_support_bind_iff] at hy
          obtain ⟨z, hz, hy⟩ := hy
          revert y
          split <;> exact stay (grows_deferred off _ _ _ _ _ z hz)
        · exact stay (.refl _)
      · exact stay (.refl _)
    · exact stay (.refl _)
end Calls
end Nilas.U.Hands
