import Common.Threshold.Statement.Rounds.Roast
import Common.Threshold.Proof.Serve
import Common.Tools.Calls
/-! # The book-keeping of the ROAST-shaped coordinator, and its counts of rounds and attempts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Roast
open Classical Finset Function Common Common.Threshold.Witness Frost
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N}
variable {h : Holding (types F G N)} {P : Finset (Fin N)} {m T : ℕ} {d : Desk F G N}

/-- The parties that owe a reply. -/
def Desk.owing (d : Desk F G N) : Finset (Fin N) := univ.filter fun c => (d.owes c).isSome
/-- The request of the next attempt. -/
def Desk.request (d : Desk F G N) (h : Holding (types F G N)) (P : Finset (Fin N)) (m : ℕ) : Request (types F G N) :=
  ⟨h, d.ready P, m, fun c => (d.token c).getD 0⟩
variable (h P m T d) in
/-- What holds of the desk on any replies. -/
structure Tidied : Prop where
  cover : ∀ c ∈ P, (d.token c).isSome ∨ (d.owes c).isSome ∨ c ∈ d.bad
  ready : ∀ c, (d.token c).isSome → c ∈ P ∧ d.owes c = none ∧ c ∉ d.bad
  owing : ∀ c x, d.owes c = some x → c ∈ P ∧ c ∉ d.bad ∧ ∀ r, x = some r → r ∈ d.attempts ∧ c ∈ r.signers
  bad : d.bad ⊆ P
  shape : ∀ r ∈ d.attempts, r.share = h ∧ r.msg = m ∧ r.signers ⊆ P ∧ T ≤ #r.signers
  pending : ∀ r ∈ d.attempts, ∀ c ∈ r.signers, d.share r c = none → d.token c = none ∧ (d.owes c = some (some r) ∨ d.owes c = none)
  single : ∀ r ∈ d.attempts, ∀ r' ∈ d.attempts, ∀ c ∈ r.signers, c ∈ r'.signers → d.share r c = none → d.share r' c = none → r = r'
  nodup : d.attempts.Nodup

theorem Tidied.first (k : Fin N → ℕ) : Tidied h P m T (Desk.send (F := F) (G := G) { count := k } P none) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all [Desk.send]
  rintro r rfl; simp at hx
omit [Field F] [AddCommGroup G] [Module F G] in
theorem send_empty : d.send ∅ none = d := by simp [Desk.send]
/-- Each attempt that lacks a share holds a party of its own that is not ready. -/
theorem Tidied.few (t : Tidied h P m T d) (open' : ∀ r ∈ d.attempts, ¬ d.Full r) : d.attempts.length + #(d.ready P) ≤ #P := by
  have pick : ∀ r ∈ d.attempts.toFinset, ∃ c, c ∈ r.signers ∧ d.share r c = none := fun r hr => by
    simpa [Desk.Full] using open' r (List.mem_toFinset.1 hr)
  choose f hf using pick
  have := Finset.card_le_card_of_injOn (s := d.attempts.toFinset.attach) (t := P \ d.ready P) (fun r => f r.1 r.2) (fun r _ => by
      have hr' := List.mem_toFinset.1 r.2
      have a := hf r.1 r.2
      simp [Desk.ready, (t.shape r hr').2.2.1 a.1, (t.pending r hr' _ a.1 a.2).1])
    fun r _ r' _ e => Subtype.ext (t.single r (List.mem_toFinset.1 r.2) r' (List.mem_toFinset.1 r'.2) _ (hf r r.2).1
      ((show f r.1 r.2 = f r'.1 r'.2 from e) ▸ (hf r' r'.2).1) (hf r r.2).2 ((show f r.1 r.2 = f r'.1 r'.2 from e) ▸ (hf r' r'.2).2))
  rw [card_attach, List.toFinset_card_of_nodup t.nodup, card_sdiff_of_subset (show d.ready P ⊆ P from filter_subset _ _)] at this
  have := card_le_card (filter_subset (fun c => (d.token c).isSome) P)
  unfold Desk.ready at *
  omega
theorem Tidied.send (t : Tidied h P m T d) (open' : ∀ r ∈ d.attempts, ¬ d.Full r) (enough : T ≤ #(d.ready P)) :
    Tidied h P m T (d.send (d.ready P) (some (d.request h P m))) := by
  have mem : ∀ c, c ∈ d.ready P ↔ (d.token c).isSome := fun c => by
    simp only [Desk.ready, mem_filter]; exact ⟨(·.2), fun x => ⟨(t.ready c x).1, x⟩⟩
  have old : ∀ r ∈ d.attempts, ∀ c ∈ r.signers, d.share r c = none → c ∉ d.ready P := fun r hr c hc hs => by
    simp [mem, (t.pending r hr c hc hs).1]
  have new : d.request h P m ∉ d.attempts := fun hr => by
    obtain ⟨c, a, b⟩ : ∃ c, c ∈ (d.request h P m).signers ∧ d.share (d.request h P m) c = none := by
      simpa [Desk.Full] using open' _ hr
    exact old _ hr c a b a
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c x hx => ?_, t.bad, fun r hr => ?_, fun r hr c hc hs => ?_,
    fun r hr r' hr' c hc hc' hs hs' => ?_, List.nodup_cons.2 ⟨new, t.nodup⟩⟩
  · by_cases e : c ∈ d.ready P
    · simp [Desk.send, e]
    · simpa [Desk.send, e] using t.cover c hc
  · by_cases e : c ∈ d.ready P
    · simp [Desk.send, e] at hc
    · simp only [Desk.send, if_neg e] at hc; exact absurd ((mem c).2 hc) e
  · by_cases e : c ∈ d.ready P
    · simp only [Desk.send, if_pos e, Option.some.injEq] at hx
      have := t.ready c ((mem c).1 e)
      refine ⟨this.1, this.2.2, fun r hr => ?_⟩
      rw [← hx] at hr; cases hr; exact ⟨List.mem_cons_self, e⟩
    · simp only [Desk.send, if_neg e] at hx
      have := t.owing c x hx
      exact ⟨this.1, this.2.1, fun r hr => ⟨List.mem_cons_of_mem _ (this.2.2 r hr).1, (this.2.2 r hr).2⟩⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨rfl, rfl, filter_subset _ _, enough⟩
    · exact t.shape r hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · have e : c ∈ d.ready P := hc
      simp [Desk.send, e]
    · simpa [Desk.send, old r hr c hc hs] using t.pending r hr c hc hs
  · rcases List.mem_cons.1 hr with rfl | hr <;> rcases List.mem_cons.1 hr' with rfl | hr'
    · rfl
    · exact absurd hc (old r' hr' c hc' hs')
    · exact absurd hc' (old r hr c hc hs)
    · exact t.single r hr r' hr' c hc hc' hs hs'
/-- A reply to a request to sign passes only if it holds a share. -/
def HasShare (d : Desk F G N) (o : Fin N → Option (Option F × (G × G))) (ok : Fin N → Prop) : Prop :=
  ∀ c r y, d.owes c = some (some r) → o c = some y → ok c → y.1.isSome
section
variable {o : Fin N → Option (Option F × (G × G))} {ok : Fin N → Prop} {c : Fin N}
theorem hear_quiet (q : d.owes c = none ∨ o c = none) : (d.hear o ok).token c = d.token c ∧ (d.hear o ok).owes c = d.owes c ∧
    (∀ r, (d.hear o ok).share r c = d.share r c) ∧ (c ∈ (d.hear o ok).bad ↔ c ∈ d.bad) := by
  rcases q with q | q <;> simp [Desk.hear, q]
theorem hear_good {x y} (a : d.owes c = some x) (b : o c = some y) (k : ok c) : (d.hear o ok).token c = some y.2 ∧
    (d.hear o ok).owes c = none ∧ (∀ r, (d.hear o ok).share r c = if x = some r then y.1 else d.share r c) ∧
    (c ∈ (d.hear o ok).bad ↔ c ∈ d.bad) := by
  simp [Desk.hear, a, b, k]
theorem hear_bad {x y} (a : d.owes c = some x) (b : o c = some y) (k : ¬ ok c) : (d.hear o ok).token c = d.token c ∧
    (d.hear o ok).owes c = none ∧ (∀ r, (d.hear o ok).share r c = d.share r c) ∧ c ∈ (d.hear o ok).bad := by
  simp [Desk.hear, a, b, k]
theorem hear_cases (d : Desk F G N) (o : Fin N → Option (Option F × (G × G))) (c : Fin N) :
    (d.owes c = none ∨ o c = none) ∨ ∃ x y, d.owes c = some x ∧ o c = some y := by
  cases d.owes c <;> cases o c <;> simp
theorem Tidied.hear (t : Tidied h P m T d) (H : HasShare d o ok) : Tidied h P m T (d.hear o ok) := by
  have less : ∀ r c, (d.hear o ok).share r c = none → d.share r c = none ∧ ¬ (d.owes c = some (some r) ∧ (o c).isSome ∧ ok c) := by
    intro r c e
    rcases hear_cases d o c with q | ⟨x, y, a, b⟩
    · exact ⟨(hear_quiet q).2.2.1 r ▸ e, by rcases q with q | q <;> simp [q]⟩
    · by_cases k : ok c
      · rw [(hear_good a b k).2.2.1] at e
        split_ifs at e with f
        · subst f; have := H c r y a b k; simp [e] at this
        · exact ⟨e, fun z => f (Option.some.inj (a.symm.trans z.1))⟩
      · exact ⟨(hear_bad a b k).2.2.1 r ▸ e, fun z => k z.2.2⟩
  have none_of_owes : ∀ c x, d.owes c = some x → d.token c = none := fun c x a => by
    by_contra n; have := (t.ready c (Option.isSome_iff_ne_none.2 n)).2.1; simp [a] at this
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c x hx => ?_, fun c hc => ?_, t.shape, fun r hr c hc hs => ?_,
    fun r hr r' hr' c hc hc' hs hs' => t.single r hr r' hr' c hc hc' (less _ _ hs).1 (less _ _ hs').1, t.nodup⟩
  all_goals rcases hear_cases d o c with q | ⟨x', y, a, b⟩
  · obtain ⟨e₁, e₂, -, e₄⟩ := hear_quiet (ok := ok) q; rw [e₁, e₂, e₄]; exact t.cover c hc
  · by_cases k : ok c
    · simp [(hear_good a b k).1]
    · simp [(hear_bad a b k).2.2.2]
  · obtain ⟨e₁, e₂, -, e₄⟩ := hear_quiet (ok := ok) q; rw [e₁] at hc; rw [e₂, e₄]; exact t.ready c hc
  · by_cases k : ok c
    · obtain ⟨-, e₂, -, e₄⟩ := hear_good a b k; rw [e₂, e₄]; exact ⟨(t.owing c x' a).1, rfl, (t.owing c x' a).2.1⟩
    · rw [(hear_bad a b k).1, none_of_owes c x' a] at hc; cases hc
  · obtain ⟨-, e₂, -, e₄⟩ := hear_quiet (ok := ok) q; rw [e₂] at hx; rw [e₄]; exact t.owing c x hx
  · by_cases k : ok c
    · rw [(hear_good a b k).2.1] at hx; cases hx
    · rw [(hear_bad a b k).2.1] at hx; cases hx
  · exact t.bad ((hear_quiet (ok := ok) q).2.2.2.1 hc)
  · exact (t.owing c x' a).1
  · obtain ⟨e₁, e₂, -, -⟩ := hear_quiet (ok := ok) q; rw [e₁, e₂]; exact t.pending r hr c hc (less _ _ hs).1
  · have p := (t.pending r hr c hc (less _ _ hs).1).2.resolve_right (by simp [a])
    have k : ¬ ok c := fun k => (less _ _ hs).2 ⟨p, by simp [b], k⟩
    exact ⟨(hear_bad a b k).1.trans (none_of_owes c x' a), .inr (hear_bad a b k).2.1⟩
theorem hear_attempts : (d.hear o ok).attempts = d.attempts := rfl
theorem hear_count : (d.hear o ok).count = d.count := rfl
/-- A reply that comes lowers the number of parties that owe one. -/
theorem owing_hear : (d.hear o ok).owing ⊆ d.owing ∧ ∀ c ∈ d.owing, (o c).isSome → #(d.hear o ok).owing < #d.owing := by
  have sub : (d.hear o ok).owing ⊆ d.owing := fun c hc => by
    simp only [Desk.owing, mem_filter, mem_univ, true_and, Desk.hear] at hc ⊢
    split_ifs at hc with e
    exacts [e.1, hc]
  refine ⟨sub, fun c hc ho => card_lt_card ⟨sub, fun z => ?_⟩⟩
  have := z hc
  simp only [Desk.owing, mem_filter, mem_univ, true_and] at hc
  simp [Desk.owing, Desk.hear, hc, ho] at this
end

/-! ## Counts -/
section
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}
theorem calls_bind_leaves {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a)
    (hf : Leaves (fun x => (f x).Calls o b) p) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact Prog.Calls.mono hf (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hf x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hf r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem leaves_via {Q' : Type} {R' : Q' → Type} {I : α → Prop} (v : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α)
    (h : Leaves I p) : Leaves I (p.via v) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r (h r))
theorem leaves_each' : ∀ {n : ℕ} (f : Fin n → Prog Q R α) (I : Fin n → α → Prop), (∀ i, Leaves (I i) (f i)) →
    Leaves (fun v => ∀ i, I i (v i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, f, I, hf => leaves_bind _ _ (leaves_mono _ (hf 0) fun _ ha => leaves_bind _ _
      (leaves_mono _ (leaves_each' (fun i => f i.succ) (fun i => I i.succ) fun i => hf i.succ) fun _ hv i =>
        Fin.cases ha (fun i => hv i) i))
end
variable {pub : G × (Fin N → G)} {s : ℕ}
theorem turn_eq (R x) : turn Φ pub s d R x = .ask (.round (asks Φ s d R x)) fun o =>
    hashing (each N (check Φ pub (d.send R x) o)) >>= fun ok => pure ((d.send R x).hear o ok) := rfl
theorem loop_full {n r} (e : (d.attempts.find? fun r => decide (d.Full r)) = some r) : loop Φ pub s h P m n d =
    (fun v => ({ sig := some (v.2.1, ∑ c ∈ r.signers, (d.share r c).getD 0), found := guilty d.bad }, d.count)) <$>
      hashing (challenge r) := by
  rw [loop.eq_def]; simp only [e]
theorem loop_zero (e : (d.attempts.find? fun r => decide (d.Full r)) = none) :
    loop Φ pub s h P m 0 d = pure ({ found := guilty d.bad }, d.count) := by
  rw [loop.eq_def]; simp only [e]
theorem loop_succ {n} (e : (d.attempts.find? fun r => decide (d.Full r)) = none) : loop Φ pub s h P m (n + 1) d =
    if #P < Φ.T + #d.bad then pure ({ found := guilty d.bad }, d.count)
    else if Φ.T ≤ #(d.ready P) then turn Φ pub s d (d.ready P) (some (d.request h P m)) >>= loop Φ pub s h P m n
    else turn Φ pub s d ∅ none >>= loop Φ pub s h P m n := by
  rw [loop.eq_def]; simp only [e]; rfl
theorem hashing_calls {α : Type} {o : Act (scheme Φ) → Bool} (ho : ∀ x, o (.oracle x) = false) (p : Code F G N α) :
    (hashing (Φ := Φ) (place := id) p).Calls o 0 := by
  exact Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (g := fun x => call (R := Act.Reply) (Act.oracle (S := scheme Φ) x))
    (fun x => Prog.Calls.call_zero (ho x) _) (Prog.Calls.none p 0)
theorem turn_calls {o : Act (scheme Φ) → Bool} (ho : ∀ x, o (.oracle x) = false) (R x) :
    (turn Φ pub s d R x).Calls o (o (.round (asks Φ s d R x))).toNat := by
  rw [turn_eq]
  exact ⟨le_rfl, fun v => Prog.Calls.bind_le (b := 0) (hashing_calls ho _) (fun _ => .pure _ _) (by simp)⟩
theorem turn_leaves (R x) : Leaves (fun d' => ∃ o ok, HasShare (d.send R x) o ok ∧ d' = (d.send R x).hear o ok)
    (turn Φ pub s d R x) := by
  rw [turn_eq]
  refine fun o => leaves_bind _ _ (leaves_mono _ (leaves_via _ _ (leaves_each' _
    (fun c (v : Prop) => ∀ r y, (d.send R x).owes c = some (some r) → o c = some y → v → y.1.isSome) fun c => ?_))
    fun ok hk => ⟨o, ok, hk, rfl⟩)
  unfold check; split
  · next r y a b =>
    refine leaves_map _ _ (leaves_all _ fun v r' y' _ b' ⟨z, hz, _⟩ => ?_)
    rw [b] at b'; cases b'; simp [Option.mem_def.1 hz]
  · next n => exact fun r y a b => (n r y a b).elim
theorem open_of_find (e : (d.attempts.find? fun r => decide (d.Full r)) = none) : ∀ r ∈ d.attempts, ¬ d.Full r := by
  simpa using e
theorem loop_rounds (n : ℕ) (d : Desk F G N) : (loop Φ pub s h P m n d).Calls Act.isRound n := by
  induction n generalizing d with
  | zero =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_zero e]; trivial
    · rw [loop_full e]; exact (hashing_calls (fun _ => rfl) _).map
  | succ n ih =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_succ e]
      refine .ite trivial (.ite ?_ ?_) <;> exact (turn_calls (fun _ => rfl) _ _).bind_le ih (by simp [Act.isRound, add_comm])
    · rw [loop_full e]; exact ((hashing_calls (fun _ => rfl) _).map).mono (Nat.zero_le _)
theorem no_attempt (R : Finset (Fin N)) : startsAttempt (.round (asks Φ s d R none)) = false := by
  simp only [startsAttempt, decide_eq_false_iff_not, asks]
  rintro ⟨c, run, r, e⟩
  split_ifs at e; simp at e
/-- A mark that spares oracle calls and rounds with no request counts the attempts at most. -/
theorem loop_attempts {o : Act (scheme Φ) → Bool} (ho : ∀ x, o (.oracle x) = false)
    (idle : ∀ d, o (.round (asks Φ s d ∅ none)) = false) (n : ℕ) (d : Desk F G N) (t : Tidied h P m Φ.T d) :
    (loop Φ pub s h P m n d).Calls o (#P - Φ.T + 1 - d.attempts.length) := by
  induction n generalizing d with
  | zero =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_zero e]; trivial
    · rw [loop_full e]; exact ((hashing_calls ho _).map).mono (Nat.zero_le _)
  | succ n ih =>
    cases e : d.attempts.find? fun r => decide (d.Full r)
    · rw [loop_succ e]
      split_ifs with a b
      · trivial
      · have few := t.few (open_of_find e)
        refine (calls_bind_leaves (b := #P - Φ.T + 1 - (d.attempts.length + 1)) ((turn_calls ho _ _).mono (Bool.toNat_le _))
          (leaves_mono _ (turn_leaves _ _) ?_)).mono (by omega)
        rintro _ ⟨o', ok, H, rfl⟩
        exact ih _ ((t.send (open_of_find e) b).hear H)
      · have := turn_calls (Φ := Φ) (pub := pub) (s := s) (d := d) ho ∅ none
        rw [idle] at this
        refine (calls_bind_leaves (b := #P - Φ.T + 1 - d.attempts.length) this (leaves_mono _ (turn_leaves _ _) ?_)).mono (by simp)
        rintro _ ⟨o', ok, H, rfl⟩
        rw [send_empty] at H ⊢
        exact ih _ (t.hear H)
    · rw [loop_full e]; exact ((hashing_calls ho _).map).mono (Nat.zero_le _)
theorem counts : Counts := by
  intro F G _ _ _ N Φ pub s h P m k
  dsimp only [coordinator]
  simp only [Bool.false_eq_true, if_false, Pg.pure_eq, Pg.ret_bind]
  split_ifs
  · have rest : ∀ {o : Act (scheme Φ) → Bool}, (∀ x, o (.oracle x) = false) → (∀ d, o (.round (asks Φ s d ∅ none)) = false) →
        Leaves (fun d => (loop Φ pub s h P m (fuel Φ.T P) d).Calls o (#P - Φ.T + 1)) (turn Φ pub s { count := k } P none) :=
      fun ho idle => leaves_mono _ (turn_leaves _ _) (by
        rintro _ ⟨o, ok, H, rfl⟩; exact loop_attempts ho idle _ _ ((Tidied.first k).hear H))
    refine ⟨?_, fun c => ?_, (turn_calls (fun _ => rfl) _ _).bind_le (loop_rounds _) (by simp [Act.isRound, fuel, add_comm])⟩
    · have := turn_calls (Φ := Φ) (pub := pub) (s := s) (d := { count := k }) (o := startsAttempt) (fun _ => rfl) P none
      rw [no_attempt] at this
      exact (calls_bind_leaves this (rest (fun _ => rfl) fun _ => no_attempt _)).mono (by simp)
    · exact (calls_bind_leaves ((turn_calls (fun _ => rfl) _ _).mono (Bool.toNat_le _))
        (rest (fun _ => rfl) fun _ => by simp [asksParty, asks])).mono (by omega)
  · exact ⟨trivial, fun _ => trivial, trivial⟩
end Common.Threshold.Rounds.Roast
