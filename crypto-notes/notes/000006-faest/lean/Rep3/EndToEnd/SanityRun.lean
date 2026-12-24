import Rep3.Spec.RealSanity
import Rep3.EndToEnd.Defs
/-! What holds on every path of an honest run, and one honest instance. -/
namespace Faest.Rep3.E2E.Sanity
open Prog hiding pure bind
open List (range finRange)
variable {α β σ : Type} {D : Scenario}

theorem all_keys (h : Handler (Boxes D.C) Sig.empty σ) (Q : α → σ → Prop) (p : Prog (Needs D.C) α) (ring : Static.Keyring (trio D.C)) (s)
    (hp : ∀ κ : KeyFn D.C, (∀ n v, ring.lookup n = some v → κ n = v) → All (fun r => Q r.1 r.2) ((p.lift (D.fixKeys κ)).simulate h s)) :
    All (fun r => Q r.1.1 r.2) ((p.simulate (keys D.C) ring).simulate h s) := by
  have all_forall {γ ι : Type} (P : ι → Prop) (R : ι → γ → Prop) (x : Prog Sig.empty γ) (H : ∀ i, P i → All (R i) x) :
      All (fun a => ∀ i, P i → R i a) x := by
    induction x with
    | pure a => exact H
    | unif n k ih => exact fun j => ih j fun i e => H i e j
    | query q => exact nomatch q
  induction p generalizing ring s with
  | pure a => exact hp (fun n => (ring.lookup n).getD 0) fun n v e => by rw [e]; rfl
  | unif n k ih => exact fun i => ih i ring s fun κ e => hp κ e i
  | query q k ih =>
    cases q with
    | box m => exact all_bind.2 ((all_forall _ _ (h m s) fun κ e => all_bind.1 (hp κ e)).mono fun r H => ih r.1 ring r.2 H)
    | key name =>
      rw [simulate_query]
      simp only [keys, Group.lazily]
      split
      next v e => exact ih v ring s fun κ H => H _ _ e ▸ hp κ H
      next e =>
        refine fun i => ih _ _ s fun κ H => ?_
        have := hp κ fun n v e' => H n v (by
          rw [List.lookup_cons]; split
          next b => rw [eq_of_beq b, e] at e'; cases e'
          next => exact e')
        exact H name _ List.lookup_cons_self ▸ this

abbrev Nets := Job → Net Result

def W (D : Scenario) (κ : KeyFn D.C) (owner : Option (Owner D.C)) (p : Prog (Api D.C) α) (s : Memory D.C) (n : Nets)
    (Q : α → Memory D.C → Nets → Prop) : Prop :=
  All (fun r => Q r.1.1 r.1.2 r.2) (((p.simulate (D.parties owner) s).lift (S := Needs D.C) (D.fixKeys κ)).simulate (realBoxes D) n)

variable {κ : KeyFn D.C} {owner : Option (Owner D.C)} {s : Memory D.C} {n : Nets}

theorem W.pure {a : α} {Q} (h : Q a s n) : W D κ owner (.pure a) s n Q := h
theorem W.mono {p : Prog (Api D.C) α} {P Q : α → Memory D.C → Nets → Prop} (h : W D κ owner p s n P) (k : ∀ a s n, P a s n → Q a s n) : W D κ owner p s n Q :=
  All.mono h fun _ => k _ _ _
theorem W.bind {p : Prog (Api D.C) α} {f : α → Prog (Api D.C) β} {Q} (h : W D κ owner p s n fun a s n => W D κ owner (f a) s n Q) :
    W D κ owner (p.bind f) s n Q := by
  unfold W; rw [simulate_bind, lift_bind, simulate_bind]; exact all_bind.2 h
theorem W.ask {q : Call D.C} {Q x} (e : (D.parties owner q s).lift (S := Needs D.C) (D.fixKeys κ) = x)
    (h : All (fun r => Q r.1.1 r.1.2 r.2) (x.simulate (realBoxes D) n)) : W D κ owner (ask (S := Api D.C) q) s n Q := by
  unfold W; rw [simulate_ask, e]; exact h

theorem W.all {p : Prog (Api D.C) α} {Q : α → Memory D.C → Prop} (h : ∀ κ, W D κ owner p s n fun a s _ => Q a s) :
    All (fun r => Q r.1.1.1 r.1.1.2) (((p.simulate (D.parties owner) s).simulate (keys D.C) []).simulate (realBoxes D) n) :=
  all_keys _ (fun (r : α × Memory D.C) _ => Q r.1 r.2) _ _ _ fun κ _ => h κ

theorem mapList_pure {S : Sig} (f : α → β) (l : List α) : mapList (S := S) (fun a => .pure (f a)) l = .pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mapList, ih]; rfl

/-- While `I` holds, every party is willing to join with this `pk` and input. -/
structure Willing (D : Scenario) (κ : KeyFn D.C) (owner : Option (Owner D.C)) (job : Job) (pk : PK D.C.P) (input : Party → Bits)
    (I : Memory D.C → Prop) : Prop where
  keeps : ∀ s x, I s → I { s with output := update s.output job x }
  join : ∀ s i ident, I s → ∃ s', I s' ∧ (D.parties owner (.join job i ident) s).lift (S := Needs D.C) (D.fixKeys κ) =
    .query (S := Boxes D.C) ⟨job, .join i ident (input i), pk⟩ fun v =>
      .pure (some (shown v), { s' with output := update s'.output job (outputs v) })

theorem update_update (f : Job → α) (j a b) : update (update f j a) j b = update f j b := by
  funext x; unfold update; split <;> rfl

theorem w_runJob (hc : D.corrupt = none) {job pk input I} (w : Willing D κ owner job pk input I) (ident schedule) (hs : I s) (hn : n job = {}) :
    W D κ owner (runJob D.C job ident schedule) s n fun v s' n' => I s' ∧ (∀ j, j ≠ job → n' j = n j) ∧ ∃ fresh u,
      u.status = honestStatus (D.protocol job pk) ident schedule (fun _ => ctrStream D.counter) fresh input ∧
      v = shown u ∧ s'.output job = outputs u := by
  have join (i s N) (hs : I s) {Q : Option (View Bits) → Memory D.C → Nets → Prop} (h : ∀ v s fresh, I s →
      Q v s (update n job (Net.join N none i ((D.protocol job pk).start (fun _ => ctrStream D.counter) fresh i ident (input i))))) :
      W D κ owner (ask (S := Api D.C) (.join job i ident)) s (update n job N) Q := by
    obtain ⟨s', hs', e⟩ := w.join s i ident hs
    refine W.ask e ?_
    simp only [simulate_query, realBoxes, bind_eq, pure_eq, all_bind, all_pure, simulate_pure, update_same, update_update, hc]
    exact all_of_forall (fun a => all_of_forall (fun b => h _ _ _ (w.keeps _ _ hs')) _) _
  have deliver (l : Schedule) : ∀ s N, I s →
      W D κ owner (mapList (β := View Bits) (fun c : Party × Party => ask (S := Api D.C) (.deliver job c.1 c.2)) l) s (update n job N)
        fun _ s n' => I s ∧ n' = update n job (l.foldl (fun N c => N.deliver c.1 c.2) N) := by
    induction l with
    | nil => exact fun s N h => ⟨h, rfl⟩
    | cons c l ih =>
      refine fun s N h => W.bind (W.ask rfl ?_)
      refine all_pure.2 ?_
      simp only [update_same, update_update]
      exact W.bind (ih _ _ (w.keeps _ _ h))
  have e : n = update n job {} := by funext j; unfold update; split <;> simp [*]
  conv in (occs := 1) n => rw [e]
  refine W.bind ?_
  rw [show finRange 3 = [0, 1, 2] from rfl]
  refine W.bind (join _ _ _ hs fun _ s f0 hs => W.bind <| W.bind (join _ _ _ hs fun _ s f1 hs => W.bind <| W.bind
    (join _ _ _ hs fun _ s f2 hs => W.bind <| W.pure <| W.pure <| W.pure <| W.pure <| W.bind ((deliver _ _ _ hs).mono ?_))))
  rintro _ s _ ⟨hs, rfl⟩
  refine W.ask rfl ⟨w.keeps _ _ hs, fun j h => (update_other _ _ h).trans (update_other _ _ h),
    fun i => if i = 0 then f0 else if i = 1 then f1 else f2, _, ?_, rfl, update_same ..⟩
  simp only [honestStatus, netAfter, update_same, hc, List.foldl_append, List.foldl_map]
  rfl

def quiet (s : Memory D.C) : Prop := s.votes = [] ∧ s.signed = []

theorem willing_keyGen (hc : D.corrupt = none) :
    Willing D κ none .keyGen ⟨0, 0⟩ (fun _ => []) fun s => quiet s ∧ s.started = [] :=
  ⟨fun _ _ h => h, fun s i ident h => ⟨s, h, by simp only [Scenario.parties, hc]; rfl⟩⟩

def HasKey (owner : Option (Owner D.C)) (o : Owner D.C) (s : Memory D.C) : Prop := ∀ i, D.holding owner s i = some (o.pk, o.share i)

theorem lift_expand (o : Owner D.C) (ses i) : (D.expand o.pk ses i).lift (S := Needs D.C) (D.fixKeys κ) = .pure (D.coinsOf κ o ses i) := rfl

theorem willing_presign (o : Owner D.C) {b : Batch} (nonce) (h1 : 1 ≤ b.size) (hq : b.size ≤ D.qp) (hh : D.helper = none) :
    Willing D κ owner (.presign b nonce) o.pk (D.honestInput κ o b nonce) fun s =>
      quiet s ∧ HasKey owner o s ∧ (s.started = [] ∨ s.started = [(b, nonce)]) := by
  refine ⟨fun _ _ h => h, fun s i ident h => ?_⟩
  obtain ⟨l, hl, e⟩ : ∃ l, (l = [] ∨ l = [(b, nonce)]) ∧ D.starting s.started b nonce i = some l := by
    rcases h.2.2 with e | e <;> by_cases hi : i ∈ b.signers <;> simp [Scenario.starting, e, hi, h1, hq, hh]
  refine ⟨{ s with started := l }, ⟨h.1, h.2.1, hl⟩, ?_⟩
  simp only [Scenario.parties, h.2.1 i, e, bind_eq, lift_bind, lift_mapList, lift_expand, mapList_pure]
  rfl

theorem simulate_owner {S S' : Sig} (h : Handler S S' σ) (t) : D.drawOwner.simulate h t = D.drawOwner.bind fun a => .pure (a, t) := by
  unfold Scenario.drawOwner; split <;> rfl

theorem playIsTheGame : PlayIsTheGame := fun D strong A => by
  simp only [Scenario.advantage, Scenario.experiment, play, bind_eq, pure_eq, simulate_bind, simulate_owner, simulate_pure, bind_assoc', pure_bind']

end Faest.Rep3.E2E.Sanity
