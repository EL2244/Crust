import Graupel.Adaptive.Quantum.Proof.CoinPlan
/-! # Simulations with lost states, and the coins that the code waiting keeps -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge Proof.Up
open scoped ENNReal
variable {Q Q' σ σ' α β π τ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

theorem steady_step (P : Setting E) (c : Code R E σ) (q : Extra R E σ) (x : Call E) (m : Memory E) (s) :
    Leaves (fun r => Step P m r.2.1) (serve P c q x (m, s)) := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact leaves_map _ fun _ => Step.same
  rw [serve_message _ _ _ hx]
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (serve_step P c x m _) fun _ h =>
    leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => h
theorem spent_support {w : Q → ℕ} {p : Prog Q R α} {A : α → ℕ → Prop} (H : (x : Q) → τ → PMF (R x × τ)) :
    ∀ {n} t, Spent w p n A → ∀ r ∈ (lawWith H p t).support, ∃ m, A r.1 m := by
  induction p with
  | ret a => intro n t h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨n, h⟩
  | draw d k ih => intro n t h r hr; obtain ⟨b, u, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b t (h b u) r hb
  | ask x k ih => intro n t h r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 _ (h.2 _) r hb
theorem sim_spent {τ' : Type} {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')} {u} {p : Prog Q R α}
    {p' : Prog Q' R' β} {post} {w n A} (h : (simJudge H H').J u p p' post) (l : Spent w p n A) :
    (simJudge H H').J u p p' fun a b w' => (∃ m, A a m) ∧ post a b w' := fun F F' le =>
  Sim.supp (p := lawWith H p u.1) (p' := lawWith H' p' u.2) (Rel := fun (a : α × τ) (b : β × τ') => post a.1 b.1 (a.2, b.2)) h F F'
    fun a b r => le a b ⟨spent_support H _ l a r.1, r.2⟩

section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ}
  {extra : Setting E → Extra (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {extra' : Setting E → Extra (Two R' V') E σ'} {s₀' : σ'} {ok' : σ' → Prop}
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
  (Rel : Dealt → Memory E → σ × Cache → σ' × Cache → M.σ × M'.σ → Prop) (gone : M.σ → Prop)
  (stays : ∀ x t, gone t → ∀ r ∈ (M.host x t).support, gone r.2) (lost : ∀ b t, gone t ∨ b = false → M.fin b t = 0)
  (ups : ∀ (T : M.σ × M'.σ → Prop) z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => T) 0 (up z) (up' z))
  (fin : ∀ κ m s s' t t' (b : Bool), Rel κ m s s' (t, t') → M.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok s.1)) t ≤
    M'.fin (b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ok' s'.1)) t')
  (step : ∀ κ x m s s' w, Rel κ m s s' w → ¬ m.bad → ¬ gone w.1 → (simJudge (beside g M.host) (beside g' M'.host)).J w
    (serve (setting F n N κ) (code (setting F n N κ) κ) (extra (setting F n N κ)) x (m, s))
    (serve (setting F n N κ) (code' (setting F n N κ) κ) (extra' (setting F n N κ)) x (m, s'))
    fun a b w' => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel κ a.2.1 a.2.2 b.2.2 w')
include stays lost ups fin step
/-- The simulation of vault_steps from related states, where a request need not keep the relation once the left game is lost. -/
theorem val_lost {κ m s s' t t'} (r : Rel κ m s s' (t, t')) (p) :
    val (M.under (vault F n N rel ν up code extra s₀ ok) g).host (M.under (vault F n N rel ν up code extra s₀ ok) g).fin p ((κ, m, s), t) ≤
      val (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').host (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').fin p
        ((κ, m, s'), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code extra s₀ ok; let L' := vault F n N rel ν' up' code' extra' s₀' ok'
  let Both (a : L.σ) (b : L'.σ) (w : M.σ × M'.σ) : Prop := ∃ κ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel κ m s s' w
  have keeps {γ : Type} (p : Prog (Q ⊕ Z) (Two R V) γ) {t} (d : gone t) : ∀ r ∈ (lawWith (beside g M.host) p t).support, gone r.2 :=
    lawWith_inv (Inv := gone) (fun y t d r u => by
      rcases y with x | z
      · exact stays x t d r u
      · cases (PMF.mem_support_pure_iff ..).1 u; exact d) p d
  have := worth_le (I := Unit) ⟨_, .pure ((), ((κ, m, s), t)), (M.under L g).host, (M.under L g).fin⟩
    ⟨_, .pure ((), ((κ, m, s'), t')), (M'.under L' g').host, (M'.under L' g').fin⟩ (fun a b => Both a.1 b.1 (a.2, b.2))
    (fun a => a.1.2.1.bad ∨ gone a.2) ?_ ?_ (.pure (.inr ⟨rfl, κ, m, s, s', rfl, rfl, r⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this; exact this
  · rintro x ⟨⟨κ, m, s⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have st := lawWith_leaves (leaves_bind (steady_step _ (code (setting F n N κ) κ) (extra (setting F n N κ)) x m s)
      (f := fun r => pure (r.1, κ, r.2)) (P' := fun r => Step _ m r.2.2.1) fun _ => id) t u h'
    exact d.imp st.flags.1 fun c => keeps _ c u h'
  · rintro o ⟨⟨κ, m, s⟩, t⟩ d
    refine le_antisymm ((avg_le_avg fun r u => (lost r.1 r.2 (d.symm.imp (fun c => keeps _ c r u) fun c => ?_)).le).trans
      (avg_const ..).le) zero_le
    exact lawWith_leaves (P := (· = false)) (leaves_map _ fun b => by simp [show m.bad = true from c]) t r u
  · rintro x ⟨_, t⟩ ⟨_, t'⟩ ⟨κ, m, s, s', rfl, rfl, r⟩ d
    have := j.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1, κ, r.2)) (post := fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w)
      (step κ x m s s' (t, t') r (fun c => d (.inl c)) fun c => d (.inr c))
      fun a b _ r => ⟨r.1, κ, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
    exact .map (Sim.mono (R₀ := fun a b => a.1.1 = b.1.1 ∧ Both a.1.2 b.1.2 (a.2, b.2)) this fun _ _ r => .inr r)
  · rintro o ⟨_, t⟩ ⟨_, t'⟩ ⟨κ, m, s, s', rfl, rfl, r⟩ -
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel κ m s s') (fun _ _ _ _ r => r) (ups _) κ.1.table o
      (if rel then m.freed else m.mus) 0 (t, t') r
    refine j.map (post := fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2) u ?_ (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    exact fin κ m s s' t t' b r
/-- The same from the start. -/
theorem vault_lost {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀'))
    (start : ∀ κ, Rel κ .start (s₀, 0) (s₀', 0) (t₀, t₀')) (B) :
    (M.under (vault F n N rel ν up code extra s₀ ok) g).worth B ≤ (M'.under (vault F n N rel ν' up' code' extra' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code extra s₀ ok; let L' := vault F n N rel ν' up' code' extra' s₀' ok'
  have s := Judge.Still.start (j := j) (T := fun _ w => w = (t₀, t₀')) (fun _ _ _ _ r => r) (ups _) 0 (t₀, t₀') rfl
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, κ, .start, s₀, 0) ∧ b.2 = (κ, .start, s₀', 0) ∧ w = (t₀, t₀') := by
    refine j.map (mid := fun a b w => ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ w = (t₀, t₀')) (j.bind s ?_) ?_
    · rintro κ _ w ⟨rfl, r⟩
      exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
    · rintro _ ⟨i, _⟩ _ ⟨κ, rfl, rfl, rfl⟩
      exact ⟨κ, rfl, rfl, rfl⟩
  refine (first_under M L g _).trans_le (le_of_le_of_eq ?_ (first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, ⟨⟩⟩
  exact val_lost F n N rel M M' g g' Rel gone stays lost ups fin step (start κ) _
end

/-! ## The routine on coins serves two kinds of requests -/
/-- The requests that open a piece of a coin. -/
def opening : Call E → Bool | .reveal .. | .bare .. => true | _ => false
variable (toss : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ))
/-- The routine with no draw, and with draws alone. -/
def asking : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ) | .draw, c => pure (0, c) | x, c => toss x c
def drawing : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ) | .ask .., c => pure (0, c) | x, c => toss x c
theorem tests_same {c c' : Code R E σ} (e : c.test = c'.test) (stem L o) : ∀ l s, c.tests stem L o l s = c'.tests stem L o l s
  | [], _ => rfl
  | k :: l, s => by simp only [Code.tests, e, tests_same e stem L o l]
variable (P : Setting E) (κ : Dealt) (pad : (x : Pad.Call (pads P)) → π → Prog (Q ⊕ Table') (Two R Table'.Ans) (x.Reply × π))
theorem serve_asking {x : Call E} (h : ¬ x.isOra) (h' : ¬ opening x) (s) :
    (waiting P κ pad toss).serve P x s = (waiting P κ pad (asking toss)).serve P x s := by
  have t := tests_same (c := waiting P κ pad toss) (c' := waiting P κ pad (asking toss)) rfl
  obtain ⟨m, s⟩ := s
  cases x <;> first | exact absurd rfl h | exact absurd rfl h' | (simp only [Code.serve, t]; try rfl)
theorem serve_drawing {x : Call E} (h : opening x) (s) :
    (waiting P κ pad toss).serve P x s = (waiting P κ pad (drawing toss)).serve P x s := by
  have t := tests_same (c := waiting P κ pad toss) (c' := waiting P κ pad (drawing toss)) rfl
  obtain ⟨m, s⟩ := s
  cases x <;> first | cases h; done | (simp only [Code.serve, t]; rfl)

/-! ## Kept coins stay, and each list is claimed once -/
/-- The lists with no coin. -/
def unkept (l : List (Task × ByParty Digest)) (K : Wide.Coins) : ℕ := #{y ∈ l.toFinset | K y = none}
/-- The coins of K₀ are kept, and n pays for k more and for a claim of each list with no coin. -/
def Owes (K₀ : Wide.Coins) (k : ℕ) (v : View) (s _ : Waiting π τ) (n : ℕ) : Prop :=
  unkept v.2 s.kept + k ≤ n ∧ ∀ y r, K₀ y = some r → s.kept y = some r
theorem unkept_keep {l K y r} (mem : y ∈ l) (e : K y = none) : unkept l (update K y (some r)) + 1 ≤ unkept l K := by
  refine card_lt_card ⟨fun x h => ?_, fun h => ?_⟩
  · simp only [mem_filter] at h ⊢
    by_cases c : x = y
    · exact ⟨h.1, c ▸ e⟩
    · exact ⟨h.1, (update_of_ne c ..).symm.trans h.2⟩
  · simpa using h (mem_filter.2 ⟨List.mem_toFinset.2 mem, e⟩)
theorem kept_keep {K₀ K : Wide.Coins} {y r} (e : K y = none) (h : ∀ y r, K₀ y = some r → K y = some r) (z v) (u : K₀ z = some v) :
    update K y (some r) z = some v := (update_of_ne (fun c => by rw [c] at u; cases e.symm.trans (h _ _ u)) ..).trans (h z v u)
variable {w : Q ⊕ Table' → ℕ} (cells : ∀ z, w (.inr z) = 0) (pads0 : ∀ x p, Whole.Costs w (pad x p) 0)
  (asks : ∀ x c, Whole.Costs w (toss x c) x.isAsk.toNat) (K₀ : Wide.Coins)
include cells in
theorem free_cell (z : Table') : (countJudge w).Still (· ≤ ·) 0 (table (R := R) z) (table z) :=
  fun k n r => ⟨(cells z).trans_le (Nat.zero_le _), fun a => ⟨a, rfl, by rw [cells]; exact r⟩⟩
omit P κ pad toss in
theorem owes_moves {v : View} {c : ℕ} {p : Waiting π τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (α × Waiting π τ)}
    (h : ∀ s, Whole.Costs w (p s) c) (l : ∀ s, Leaves (·.2.kept = s.kept) (p s)) : Moves (countJudge w) (Owes K₀) v c p p :=
  fun k s _ n r => spent_of (h s) (l s) (by have := r.1; omega) fun a m e u => ⟨a, rfl, by rw [e]; have := r.1; omega, e ▸ r.2⟩
omit P κ pad toss in
theorem owes_goes {v : View} {c : ℕ} {p : Waiting π τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Waiting π τ)}
    (h : ∀ s, Whole.Costs w (p s) c) (l : ∀ s, Leaves (·.kept = s.kept) (p s)) : Goes (countJudge w) (Owes K₀) v c p p :=
  fun k s _ n r => spent_of (h s) (l s) (by have := r.1; omega) fun a m e u => ⟨a, by rw [e]; have := r.1; omega, e ▸ r.2⟩
include cells in
theorem owes_value (v e) : Moves (countJudge w) (Owes K₀) v 0 ((waiting P κ pad toss).value e) ((waiting P κ pad toss).value e) :=
  owes_moves K₀ (fun s => Whole.costs_map (Spent.costs (Still.late (j := countJudge (R := Two R Table'.Ans) w) (T := (· ≤ ·))
    (fun _ _ _ => le_trans) (fun z => free_cell cells (.gate z)) (.edge e) s.gate 0 (0 : ℕ) le_rfl)))
    fun _ => leaves_map _ fun _ => rfl
include cells pads0 asks in
set_option maxRecDepth 4000 in
theorem owes_follows : Follows (countJudge w) (waiting P κ pad toss) (waiting P κ pad toss) (Owes K₀) ⟨0, 1, 1, 0, 0, 0, 1⟩ := by
  have f := waiting_follows κ (j := countJudge w) (Low := fun k _ _ n => k ≤ n) (o := 1) (fun _ _ _ _ _ => le_trans)
    (fun _ _ z _ => free_cell cells z) (pad := pad) (pad' := pad)
    (fun x k p _ _ _ n r => spent_of (pads0 x p) (leaves_true _) (Nat.zero_le _) fun a m _ u => ⟨a, rfl, by omega⟩)
    (toss := toss) (toss' := toss) fun x k _ c _ _ (n : ℕ) r =>
      have r : k + x.isAsk.toNat ≤ n := by cases e : x.isAsk <;> simpa [e] using r
      spent_of (asks x c) (leaves_true _) (by omega) fun a m _ u => ⟨a, rfl, by omega⟩
  have same (s : Waiting π τ) (c : ℕ) : s.Same s ∧ 0 + c ≤ c := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (Nat.zero_add c).le⟩
  have still {α : Type} {v : View} {s s' : Waiting π τ} {c} {p p' : Prog (Q ⊕ Table') (Two R Table'.Ans) α} (h : Whole.Costs w p c) :
      (countJudge w).Still (Owes K₀ · v s s') c p p' :=
    fun k n r => spent_of h (leaves_true _) (by have := r.1; omega) fun a m _ u => ⟨a, rfl, by have := r.1; omega, r.2⟩
  have any {α β : Type} {p : Prog (Q ⊕ Table') (Two R Table'.Ans) α} {g : α → Prog (Q ⊕ Table') (Two R Table'.Ans) β} {q : β → Prop}
      (h : ∀ a, Leaves q (g a)) : Leaves q (p >>= g) := leaves_bind (leaves_true _) fun a _ => h a
  refine {
    less := fun _ _ _ _ _ _ l r => ⟨by have := r.1; omega, r.2⟩, low := zero_le_one, low' := le_rfl
    up := fun v s _ z => still (f.up v s s z 0 _ (same s _)).costs
    commit := fun v s _ a b => still (f.commit v s s a b 0 _ (same s _)).costs
    gate := fun v s _ a b c d => still (f.gate v s s a b c d 0 _ (same s _)).costs
    other := fun v s _ a b c => still (f.other v s s a b c 0 _ (same s _)).costs
    look := fun v s _ z => still (f.look v s s z 0 _ (same s _)).costs
    edge := fun v a b c d => owes_moves K₀ (fun s => (f.edge v a b c d 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    value := fun v a => owes_moves K₀ (fun s => (f.value v a 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    lot := fun v a b c d => owes_moves K₀ (fun s => (f.lot v a b c d 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    fix := fun v a b => owes_moves K₀ (fun s => (f.fix v a b 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    bare := fun v a b c d => owes_moves K₀ (fun s => (f.bare v a b c d 0 s s _ (same s _)).costs)
      fun _ => any fun _ => any fun _ => leaves_map _ fun _ => rfl
    «unseal» := fun v a b => owes_moves K₀ (fun s => (f.unseal v a b 0 s s _ (same s _)).costs) fun _ => any fun _ => leaves_map _ fun _ => rfl
    test := fun v a b c => owes_moves K₀ (fun s => (f.test v a b c 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    settle := fun m a b => owes_goes K₀ (fun s => (f.settle m a b 0 s s _ (same s _)).costs) fun _ => any fun _ => any fun _ => rfl
    free := fun v a b c d => owes_goes K₀ (fun s => (f.free v a b c d 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    emit := fun v a b c => owes_moves K₀ (fun s => (f.emit v a b c 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    tell := fun m a => owes_moves K₀ (fun s => (f.tell m a 0 s s _ (same s _)).costs) fun _ => any fun _ => leaves_map _ fun _ => rfl
    close := fun m a b c => owes_moves K₀ (fun s => (f.close m a b c 0 s s _ (same s _)).costs)
      fun _ => any fun _ => any fun _ => any fun _ => any fun _ => rfl
    mark := fun v a => owes_moves K₀ (fun s => (f.mark v a 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    sync := fun m a b => owes_goes K₀ (fun s => (f.sync m a b 0 s s _ (same s _)).costs) fun _ => leaves_map _ fun _ => rfl
    finish := fun v i k s s' n r => still (v := v) (s := s) (s' := s') (f.finish v i 0 s s _ (same s _)).costs k n r
    grow := fun k v y s _ n r => ⟨?_, r.2⟩, frees := rfl
    coin := fun m tid L pieces k s _ n r => spent_of (f.coin m tid L pieces 0 s s _ (same s _)).costs
      (L := fun a => a.2.kept = s.kept ∨ ∃ y u, y ∈ m.listed ∧ s.kept y = none ∧ a.2.kept = update s.kept y (some u)) ?_
      (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) r.1)) fun a c e u => ⟨a, rfl, ?_⟩ }
  · refine leaves_bind (due_new P m _ _ _ tid L pieces) ?_
    rintro (_ | c | y) new
    exacts [leaves_map _ fun _ => .inl rfl, .inl rfl, leaves_map _ fun _ => .inr ⟨y, _, (new y rfl).1, (new y rfl).2, rfl⟩]
  · have := r.1
    rcases e with e | ⟨y, v, mem, no, e⟩ <;> rw [Owes, e]
    · exact ⟨by dsimp only at this u; omega, r.2⟩
    · have := unkept_keep (r := v) mem no
      exact ⟨by simp only [Memory.view] at *; omega, kept_keep no r.2⟩
  · have : unkept (y :: v.2) s.kept ≤ unkept v.2 s.kept + 1 := by
      unfold unkept; rw [List.toFinset_cons, filter_insert]; split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    have := r.1
    dsimp only at *; omega
end Graupel.Falls.Wide.Steady
