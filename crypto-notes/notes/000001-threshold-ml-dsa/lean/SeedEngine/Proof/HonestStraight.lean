import SeedEngine.Statement.Straight
import Common.Tools.Calls
/-! The calls of the simulator, the engine and the functionality. -/
noncomputable section
namespace SeedEngine.Proof
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen]

section Rules
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

theorem counted_mono {p : Prog Q R α} {P P' : α → ℕ → Prop} (h : Counted o p P) (i : ∀ a n, P a n → P' a n) :
    Counted o p P' := by
  induction p generalizing P P' with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b => ih b (h b) i
  | ask x k ih => exact fun r => ih r (h r) fun a n => i _ _

theorem counted_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → ℕ → Prop} {S : β → ℕ → Prop} (h : Counted o p P)
    (k : ∀ a n, P a n → Counted o (f a) fun b m => S b (m + n)) : Counted o (p >>= f) S := by
  induction p generalizing P S with
  | ret a => exact k a 0 h
  | draw l g ih => exact fun b => ih b (h b) k
  | ask x g ih =>
    exact fun r => ih r (h r) fun a n e => counted_mono (k a _ e) fun b m => by rw [add_assoc]; exact id

theorem counted_map {p : Prog Q R α} {f : α → β} {S : β → ℕ → Prop} (h : Counted o p fun a n => S (f a) n) :
    Counted o (f <$> p) S :=
  counted_bind (f := fun a => pure (f a)) h fun _ _ e => by simpa [Counted, pure] using e

theorem counted_zero {p : Prog Q R α} (h : p.Calls o 0) : Counted o p fun _ n => n = 0 := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have z : (o x).toNat = 0 := Nat.le_zero.1 h.1
    exact fun r => counted_mono (ih r (by simpa using h.2 r)) fun _ n e => by omega

/-- A step with no marked call. -/
theorem counted_free {p : Prog Q R α} {f : α → Prog Q R β} {S : β → ℕ → Prop} (h : p.Calls o 0) (k : ∀ a, Counted o (f a) S) :
    Counted o (p >>= f) S := counted_bind (counted_zero h) fun a _ e => by subst e; exact k a

theorem counted_call {x : Q} (h : o x = true) : Counted o (call x : Prog Q R (R x)) fun _ n => n = 1 := fun _ => by
  simp [Counted, h]

theorem counted_via {o' : Q' → Bool} (g : (x : Q) → Prog Q' R' (R x))
    (hg : ∀ x, Counted o' (g x) fun _ n => n = (o x).toNat) {p : Prog Q R α} {P : α → ℕ → Prop} (h : Counted o p P) :
    Counted o' (p.via g) P := by
  induction p generalizing P with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact counted_bind (hg x) fun r n e => by subst e; exact ih r (h r)

theorem ite_seq (c : Prop) [Decidable c] (p p' : Prog Q R α) (f : α → Prog Q R β) :
    (if c then p >>= f else p' >>= f) = (if c then p else p') >>= f := by split <;> rfl

variable {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)} (ha : ∀ z, Counted o (ask z) fun _ n => n = 1)
include ha

theorem counted_grow (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)}
    (hp : ∀ i z, (part i z).Calls o 0) : ∀ n, Counted o (grow ask g j part n) fun _ m => m = n
  | 0 => rfl
  | n + 1 => counted_bind (counted_grow g j hp n) fun y m e => counted_free (hp _ _) fun b =>
      counted_bind (ha _) fun a k e' => by subst e e'; show 0 + 1 + m = m + 1; omega

theorem counted_trees (P : G.Program) (g : G.Dg) (m : G.Msg) :
    ∀ l : List G.H, Counted o (trees ask P g m l) fun _ n => n = (l.map fun j => parts (P.layers j)).sum
  | [] => rfl
  | j :: l => counted_bind (counted_grow ha g j (fun _ _ => .pure _ _) _) fun y a e =>
      counted_bind (counted_trees P g m l) fun z b e' => by
        subst e e'; show 0 + _ + _ = _; simp [add_comm]

theorem counted_advance (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Counted o (advance ask X P j v sent e) fun r n => n = takes X P j v sent e ∧ ∀ v', r = some v' → v'.len = v.len + 1 := by
  unfold advance takes
  dsimp only
  cases X.read P (v.len + 1) e with
  | none => exact ⟨rfl, fun _ k => by cases k⟩
  | some m =>
    dsimp only
    by_cases own : ∃ x, P.when x = v.len + 1 ∧ P.owner x = some j ∧ P.keep (v.len + 1) m x ≠ sent x
    · rw [if_pos own, if_pos own]; exact ⟨rfl, fun _ k => by cases k⟩
    rw [if_neg own, if_neg own]
    refine counted_bind (ha _) fun a n₁ e₁ => ?_
    simp only [ite_seq]
    refine counted_bind (P := fun _ n => n = if P.Linked ∧ (v.len + 1 = P.tied + 1 ∨ v.len + 1 = P.tied + 3) then 1 else 0) ?_
      fun c n₂ e₂ => ?_
    · by_cases h1 : P.Linked ∧ v.len + 1 = P.tied + 1
      · rw [if_pos h1, if_pos ⟨h1.1, .inl h1.2⟩]; exact counted_map (ha _)
      rw [if_neg h1]
      by_cases h3 : P.Linked ∧ v.len + 1 = P.tied + 3
      · rw [if_pos h3, if_pos ⟨h3.1, .inr h3.2⟩]; exact counted_map (ha _)
      · rw [if_neg h3, if_neg fun k => k.2.elim (fun x => h1 ⟨k.1, x⟩) fun x => h3 ⟨k.1, x⟩]; rfl
    refine counted_bind (P := fun _ n => n = if v.len + 1 = P.tied + 4 then ∑ l ∈ P.dealers, parts (P.layers l) else 0) ?_
      fun z n₃ e₃ => ?_
    · split_ifs
      · exact counted_mono (counted_trees ha P _ _ _) fun _ _ k => k.trans (sum_map_toList ..)
      · rfl
    refine ⟨by rw [← e₂, ← e₃, e₁]; omega, fun v' k => ?_⟩
    split_ifs at k
    cases k
    simp [View.len]
end Rules

theorem oneSide : OneSide := fun G _ => by
  have side : ∀ {o : G.Both → Bool}, (∀ c, o (.inr c) = false) → ∀ {α : Type} (p : G.Acts α), (acts p).Calls o 0 :=
    fun ho _ p => Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (ho c) _) (.none p 0)
  refine ⟨fun α p => side (fun _ => rfl) p, fun X M c s => ?_⟩
  have key : ∀ {o : G.Both → Bool} {n : ℕ}, (∀ c, o (.inr c) = false) → (∀ u, c.user = some u → (o (.inl u)).toNat ≤ n) →
      (front X M c s).Calls o n := fun {o n} h1 h2 => by
    have one : ∀ u, c.user = some u → (call (Sum.inl u) : Prog G.Both (Both.Ans G) _).Calls o n :=
      fun u e => (Prog.Calls.call _).mono (h2 u e)
    cases c with
    | hash z => exact .map (.call_zero (h1 _) _)
    | fix k => exact (side h1 _).mono n.zero_le
    | store k l v y => exact .map (one _ rfl)
    | draw i => exact .map (one _ rfl)
    | start i x priv =>
      refine Prog.Calls.bind (b := 0) (one _ rfl) fun a => ?_
      rcases a with _ | ⟨rid, k⟩
      exacts [trivial, .map (side h1 _)]
    | join i k y entry => exact Prog.Calls.bind (b := 0) (one _ rfl) fun _ => side h1 _
    | reply i k e entry => exact Prog.Calls.bind (b := 0) (one _ rfl) fun _ => side h1 _
    | aside i k p y => exact (side h1 _).mono n.zero_le
    | verdict i k y => exact (side h1 _).mono n.zero_le
    | result i k => exact .map (one _ rfl)
    | peek i k late => exact .map (one _ rfl)
  exact ⟨key (fun _ => rfl) fun _ _ => le_rfl, key (fun _ => rfl) fun u e => by simp [e]⟩

theorem handsOn : HandsOn := fun G _ X M z s => by
  show PMF.map _ (PMF.bind (PMF.map _ (PMF.bind (G.oracle.answer z s.2.2) _)) _) = _
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, lawWith, Prog.bind, PMF.pure_bind]
  exact congrArg _ (funext fun a => PMF.pure_bind _ _)

theorem send_counted (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    Counted (fun _ => true) (L.send X t j y) fun r n => n = spends L.req.prog j L.view.len ∧ r.1 ≠ .stop := by
  unfold Live.send spends
  dsimp only
  by_cases lt : L.view.len < L.req.prog.last
  · rw [if_pos lt, ite_seq]
    refine counted_bind (P := fun _ n => n = if L.view.len < L.req.prog.last ∧ L.view.len + 1 = L.req.prog.tied + 4 ∧
      j ∈ L.req.prog.dealers then parts (L.req.prog.layers j) else 0) ?_ fun z n e => And.intro (by rw [← e]; omega) fun k => by cases k
    by_cases d : L.view.len + 1 = L.req.prog.tied + 4 ∧ j ∈ L.req.prog.dealers
    · rw [if_pos d, if_pos ⟨lt, d⟩]
      exact counted_map (counted_grow (fun _ => counted_call rfl) _ _ (fun _ _ => .pure _ _) _)
    · rw [if_neg d, if_neg fun k => d k.2]; rfl
  · rw [if_neg lt, if_neg fun k => lt k.1]
    exact ⟨rfl, fun k => by cases k⟩

theorem engineCalls : EngineCalls := fun G _ X c s => by
  cases c with
  | hash z => exact counted_map (counted_call rfl)
  | fix k => rfl
  | store k l v y => rfl
  | draw i =>
    simp only [engine]
    split_ifs
    exacts [fun _ => rfl, rfl]
  | start i x priv =>
    simp only [engine]
    split
    · rfl
    · split_ifs
      exacts [fun _ => rfl, rfl]
  | join i k y entry =>
    simp only [engine, cost]
    cases s.runs i k with
    | joining L =>
      simp only [Run.mirror]
      split_ifs
      · exact counted_bind (send_counted X L _ i _) fun a n e => by
          show 0 + n = if a.1 = .stop then 0 else _
          rw [if_neg e.2, e.1, zero_add]
      · exact (if_pos rfl).symm
    | _ => rfl
  | reply i k e entry =>
    simp only [engine, cost]
    cases s.runs i k with
    | live L =>
      simp only [Run.mirror]
      split_ifs
      · refine counted_bind (counted_advance (fun _ => counted_call rfl) X _ i _ _ e) fun a n h => ?_
        cases a with
        | none =>
          show 0 + n = _ + if Sent.stop = .stop then 0 else _
          rw [if_pos rfl, h.1]; omega
        | some v =>
          refine counted_bind (send_counted X { L with view := v } _ i entry) fun b m h' => ?_
          show 0 + m + n = _ + if b.1 = .stop then 0 else _
          rw [if_neg h'.2, h.1, h'.1, h.2 v rfl, zero_add, add_comm]
      · rfl
    | _ => rfl
  | aside i k p y => simp only [engine]; split <;> rfl
  | verdict i k y =>
    simp only [engine]
    split
    · split_ifs <;> rfl
    · rfl
  | result i k => rfl
  | peek i k late => rfl

/-- The mark of calls of the hash on the side of the adversary. -/
def hashes : G.Adv → Bool
  | .hash _ => true
  | _ => false

theorem hash_counted (z : G.Hash) : Counted hashes (call (Adv.hash z) : G.Acts _) fun _ n => n = 1 := counted_call rfl

theorem fails_calls (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls hashes 0 := .map (.call_zero rfl 0)

theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls hashes 0 := by
  unfold follows
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro le_rfl fun _ _ => And.intro le_rfl fun _ => trivial
    | exact And.intro le_rfl fun _ _ => trivial
    | exact And.intro le_rfl fun _ => trivial
    | trivial

theorem spoils_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils M P t rid T).Calls hashes 0 := by
  unfold spoils
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]

theorem sends_counted (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    Counted hashes (sends X M s j n L T) fun r m => m ≤ spends L.req.prog j L.view.len ∧ r.1 ≠ .stop := by
  unfold sends
  dsimp only
  split_ifs with lt
  · refine counted_bind (P := fun _ m => m = spends L.req.prog j L.view.len) ?_ fun _ m e =>
      And.intro (by omega) fun k => by cases k
    unfold sendsRound
    refine counted_free (.call_zero rfl 0) fun las => counted_free (.call_zero rfl 0) fun a =>
      counted_free (.sample _ _) fun u => counted_free (.sample _ _) fun u' => counted_free (.call_zero rfl 0) fun b => ?_
    refine counted_bind (counted_grow hash_counted _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun g m e => ?_
    show 0 + m = _
    simp only [e, spends, lt, true_and, zero_add]
  · exact And.intro (Nat.zero_le _) fun k => by cases k
  all_goals exact counted_free (.call_zero rfl 0) fun _ _ _ => And.intro (Nat.zero_le _) fun k => by cases k

theorem simulatorCalls : SimulatorCalls := fun G _ X M c s => by
  have side : ∀ {α : Type} {p : G.Acts α} {P : α → ℕ → Prop}, Counted hashes p P →
      Counted (fun | .inr (.hash _) => true | _ => false) (acts p) P :=
    fun h => counted_via _ (fun x r => by cases x <;> rfl) h
  have stop : ∀ {i k} {P : G.Sent × G.Sim → ℕ → Prop}, (∀ s', P (.stop, s') 0) →
      Counted hashes ((Sent.stop, ·) <$> fails s i k) P :=
    fun h => counted_map (counted_mono (counted_zero (fails_calls ..)) fun a _ e => e ▸ h a)
  cases c with
  | hash z => exact counted_map (counted_mono (counted_call rfl) fun _ _ e => ⟨e.le, fun _ _ _ k => by cases k⟩)
  | fix k => exact side fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | store k l v y => exact fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | draw i => exact fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | start i x priv =>
    refine counted_free (.call_zero rfl 0) fun a => ?_
    rcases a with _ | ⟨rid, k⟩
    · exact And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
    refine counted_map (side ?_)
    simp only [simulator]
    split
    exacts [And.intro (Nat.zero_le _) fun _ _ _ _ => rfl, fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl]
  | join i k y entry =>
    refine counted_free (.call_zero rfl 0) fun _ => side ?_
    simp only [simulator]
    split
    · next L e =>
      split
      · split_ifs
        · refine counted_free (.call_zero rfl 0) fun _ => counted_mono (sends_counted ..) fun r m h => ⟨?_, fun _ _ _ k => by cases k⟩
          simp only [cost, e, if_neg h.2, h.1]
        · exact stop fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
      · exact And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
    · exact And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | reply i k e entry =>
    refine counted_free (.call_zero rfl 0) fun _ => side ?_
    simp only [simulator]
    split
    · next L e' =>
      split
      · split_ifs with lt
        all_goals try exact stop fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
        all_goals
          refine counted_bind (counted_advance hash_counted X _ i _ _ e) fun a n h => ?_
          cases a with
          | none => exact stop fun _ => ⟨by simp only [cost, e', if_pos lt, h.1]; omega, fun _ _ _ k => by cases k⟩
          | some v =>
            refine counted_free ?_ fun T => counted_mono (sends_counted ..) fun r m h' => ⟨?_, fun _ _ _ k => by cases k⟩
            · first | exact Prog.Calls.bind (b := 0) (follows_calls ..) fun _ => spoils_calls .. | trivial
            · have := h'.1
              simp only [cost, e', if_pos lt, if_neg h'.2, h.1, h.2 v rfl] at this ⊢
              omega
      · exact And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
    · exact And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | aside i k p y =>
    refine side (counted_mono (counted_zero ?_) fun r _ e => ⟨e.le.trans (Nat.zero_le _), fun _ _ _ _ => e⟩)
    simp only [simulator]
    split
    exacts [.ite trivial (.map (fails_calls ..)), trivial]
  | verdict i k y =>
    refine side (counted_mono (counted_zero ?_) fun r _ e => ⟨e.le.trans (Nat.zero_le _), fun _ _ _ _ => e⟩)
    simp only [simulator]
    split
    · split
      exacts [.bind (b := 0) (.call_zero rfl 0) fun _ =>
        .ite (.bind (b := 0) (.call_zero rfl 0) fun _ => trivial) (.map (fails_calls ..)), trivial]
    · trivial
  | result i k => exact fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl
  | peek i k late => exact fun _ => And.intro (Nat.zero_le _) fun _ _ _ _ => rfl

theorem functionalityCalls : FunctionalityCalls := fun G _ X M s => by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · cases c with
    | draw i => exact .ite (.map (.sample _ _)) trivial
    | start i x priv =>
      simp only [user]
      split
      exacts [trivial, .ite (.bind (b := 0) (.call_one _) fun _ => trivial) trivial]
    | _ => trivial
  · cases c with
    | hash z => exact .map (.call_one _)
    | enter i n e offset =>
      simp only [adversary]
      repeat' split
      all_goals first | trivial | exact .map (.sample _ _)
    | _ => trivial

theorem parts_mono {a b : ℕ} (h : a ≤ b) : parts a ≤ parts b := Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem costFits : CostFits := fun G X runs c a h => by
  have sp : ∀ (P : G.Program) j n, (∀ j ∈ P.dealers, P.layers j ≤ G.deep) → spends P j n ≤ parts G.deep := fun P j n k => by
    unfold spends
    split_ifs with d
    exacts [parts_mono (k j d.2.2), Nat.zero_le _]
  have tk : ∀ (P : G.Program) j v m e, (∀ j ∈ P.dealers, P.layers j ≤ G.deep) →
      takes X P j v m e ≤ 2 + Fintype.card G.H * parts G.deep := fun P j v m e k => by
    have : ∑ l ∈ P.dealers, parts (P.layers l) ≤ Fintype.card G.H * parts G.deep :=
      (sum_le_card_nsmul _ _ _ fun l hl => parts_mono (k l hl)).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    unfold takes
    dsimp only
    split
    · omega
    · split_ifs <;> omega
  rw [add_mul, one_mul]
  cases c with
  | hash z => show 1 ≤ _; omega
  | start i x priv => simp only [cost]; split_ifs <;> omega
  | join i k y entry =>
    simp only [cost]
    split
    · next L e => have := sp _ i L.view.len (h i k L (.inl e)); split_ifs <;> omega
    · omega
  | reply i k e entry =>
    simp only [cost]
    split
    · next L e' =>
      have := sp _ i (L.view.len + 1) (h i k L (.inr e'))
      have := tk _ i L.view L.sent e (h i k L (.inr e'))
      split_ifs <;> omega
    · omega
  | _ => exact Nat.zero_le _

end SeedEngine.Proof
