import RimeCapped.Levers.Statement.Bound
import RimeCapped.Proof.End.HostsSolver
import RimeCapped.Proof.End.Swap
/-! # The simulator makes at most 2 G + 2^19 calls of H of its own for each attempt -/
noncomputable section
namespace RimeCapped.Levers.Count
open Classical Finset Function Common
open RimeCapped.Count (passOn beside_eq mem_map mem_pure spends_mono spends_bind spends_map spends_of_calls calls_map calls_after)
variable {ρ : Row} {α β σ Q : Type} {R : Q → Type}

variable {early : Bool} {S : Source ρ} {A : Mat}
/-- A draw that passes its tests counts one attempt. -/
theorem draw_att {ℓ arm} {b : Box.State S} (h : b.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1) {r}
    (hr : r ∈ (Box.answer early S A (.draw ℓ arm) b).support) : r.2.books.att = b.books.att + 1 := by
  rw [Box.answer, if_pos h] at hr
  obtain ⟨x, rfl⟩ := mem_map hr
  rfl
/-- The count of attempts does not fall. -/
theorem att_le (c : Box.Call ρ) (b : Box.State S) {r} (hr : r ∈ (Box.answer early S A c b).support) : b.books.att ≤ r.2.books.att := by
  cases c with
  | books => rw [mem_pure hr]
  | slot => rw [mem_pure hr]; dsimp only; split <;> exact le_rfl
  | close ℓ => rw [mem_pure hr]; dsimp only; split <;> exact le_rfl
  | draw ℓ arm =>
    by_cases h : b.books.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1
    · rw [draw_att h hr]; omega
    · rw [Box.answer, if_neg h] at hr; rw [mem_pure hr]
  | refine j I =>
    rw [Box.answer] at hr
    split at hr
    · obtain ⟨x, rfl⟩ := mem_map hr; exact le_rfl
    · rw [mem_pure hr]
  | release j =>
    rw [Box.answer] at hr
    split at hr
    · split at hr
      · obtain ⟨x, rfl⟩ := mem_map hr; exact le_rfl
      · rw [mem_pure hr]
    · rw [mem_pure hr]

/-- The attempts that may still be aimed. -/
def waiting (s : Sim.State ρ) : Finset ℕ :=
  {j ∈ range ρ.Qa | ∃ u, s.attempts j = some u ∧ (u.stage = .drawn ∨ ∃ o I r, u.stage = .kept o I r)}
/-- The calls that the simulator may still make. -/
def owed (s : Sim.State ρ) (b : Box.State S) : ℕ := (2 * ρ.G + 2 ^ 19) * (ρ.Qa - b.books.att) + 2 * ρ.G * #(waiting s)
/-- Each attempt has a number under the cap. -/
def Under (s : Sim.State ρ) : Prop := ∀ j u, s.attempts j = some u → j < ρ.Qa
variable (early S A) in
/-- With n calls left, the player ends with P. -/
def Pays (p : Box.Player ρ α) (b : Box.State S) (n : ℕ) (P : α × Box.State S → ℕ → Prop) : Prop :=
  Law.Spends (fun _ => true) (p.serve (passOn (Box.answer early S A)) b) n P
theorem pays_box {c : Box.Call ρ} {f : c.Reply → Box.Player ρ α} {b n P}
    (h : ∀ r ∈ (Box.answer early S A c b).support, Pays early S A (f r.1) r.2 n P) : Pays early S A (Sim.box c >>= f) b n P := h
/-- A part with k calls of H, whose results meet X, leaves all other calls and does not lower the count of attempts. -/
theorem pays_seq {p : Box.Player ρ α} {k : ℕ} (h : p.Calls Sum.isLeft k) {X : α → Prop} (hX : Leaves X p) {f : α → Box.Player ρ β} {n P}
    (b : Box.State S) (hf : ∀ x, X x → ∀ (b' : Box.State S) n', b.books.att ≤ b'.books.att → n ≤ n' → Pays early S A (f x) b' n' P) {N} (hN : k + n ≤ N) :
    Pays early S A (p >>= f) b N P := by
  induction p generalizing k b N with
  | ret a => exact hf a hX b N le_rfl (by omega)
  | draw q g ih => exact fun x _ => ih x (h x) (hX x) b hf hN
  | ask x g ih =>
    cases x with
    | inl y =>
      have h1 : 1 ≤ k := h.1
      exact ⟨by simp only [Bool.toNat_true]; omega, fun o => ih o (h.2 o) (hX o) b hf (by simp only [Sum.isLeft_inl, Bool.toNat_true]; omega)⟩
    | inr c => exact pays_box (c := c) fun r hr => ih r.1 (h.2 r.1) (hX r.1) r.2 (fun x hx b' n' l => hf x hx b' n' ((att_le c b hr).trans l)) hN
theorem read_calls (s : Sim.State ρ) (y : Bytes) : (Sim.read s y).Calls Sum.isLeft 1 := by
  unfold Sim.read
  cases s.written y
  exacts [.call_one _, .pure _ _]
theorem box_calls (c : Box.Call ρ) : (Sim.box c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem hash_calls (y : Bytes) : (Sim.hash (ρ := ρ) y).Calls Sum.isLeft 1 := .call_one _
theorem seek_calls (n : ℕ) : (firstSome (Sim.seek ρ) n).Calls Sum.isLeft (n * (1 + 0)) :=
  Prog.Calls.firstSome (.sample_bind fun _ => (hash_calls _).bind fun _ => .pure _ _) n
theorem seek_right (n : ℕ) : (firstSome (Sim.seek ρ) n).Calls Sum.isRight (n * (0 + 0)) :=
  Prog.Calls.firstSome (.sample_bind fun o => (Prog.Calls.call_zero (o := Sum.isRight) (x := Sum.inl (take 48 o)) rfl 0).bind fun _ => .pure _ _) n
theorem seek_leaves : ∀ n, Leaves (fun r => ∀ x ∈ r, ρ.Fits x.2) (firstSome (Sim.seek ρ) n)
  | 0 => nofun
  | n + 1 => by
    have pass (o : Out) (c : Challenge) : ∀ x ∈ (if ρ.Fits c then some (o, c) else none), ρ.Fits x.2 := fun x hx => by
      split_ifs at hx with e <;> cases hx
      exact e
    have : Leaves (fun r => ∀ x ∈ r, ρ.Fits x.2) (Sim.seek ρ) := fun o v => pass o _
    rw [firstSome]
    exact leaves_seq this fun r hr => by cases r; exacts [seek_leaves n, hr]
theorem challenges_calls (mu) (I : ρ.Places) (a) : (Row.challenges (Sim.hash (ρ := ρ)) mu I a).Calls Sum.isLeft (ρ.G * (2 * 1)) :=
  Prog.Calls.each fun _ => (Prog.Calls.challengeOf hash_calls _ _).map

/-- What an answer leaves. -/
def Left (m : ℕ) (r : (α × Sim.State ρ) × Box.State S) (left : ℕ) : Prop := Under r.1.2 ∧ owed r.1.2 r.2 + m ≤ left
theorem left_of {s s' : Sim.State ρ} {b b' : Box.State S} {m n k : ℕ} {v : α} (hs : Under s') (hw : #(waiting s') + k ≤ #(waiting s))
    (hb : b.books.att ≤ b'.books.att) (hn : owed s b + m ≤ n + 2 * ρ.G * k) : Left m ((v, s'), b') n := by
  refine ⟨hs, ?_⟩
  have := Nat.mul_le_mul_left (2 * ρ.G + 2 ^ 19) (Nat.sub_le_sub_left hb ρ.Qa)
  have := Nat.mul_le_mul_left (2 * ρ.G) hw
  unfold owed at *; dsimp only; rw [Nat.mul_add] at this; omega
variable {s s' : Sim.State ρ} {j : ℕ} {u : Sim.Attempt ρ} {g : Sim.Stage ρ}
theorem under_stage (hs : Under s) (hu : s.attempts j = some u) (e : s'.attempts = update s.attempts j (some { u with stage := g })) : Under s' :=
  fun i v hv => by
    by_cases h : i = j
    · exact h ▸ hs j u hu
    · rw [e, update_of_ne h] at hv; exact hs i v hv
theorem waiting_stage (e : s'.attempts = update s.attempts j (some u)) : waiting s' ⊆ insert j (waiting s) := fun i hi => by
  by_cases h : i = j
  · exact mem_insert.2 (.inl h)
  · simp only [waiting, e, mem_filter, update_of_ne h] at hi; exact mem_insert_of_mem (mem_filter.2 hi)
theorem waiting_done (e : s'.attempts = update s.attempts j (some { u with stage := g })) (h1 : g ≠ .drawn) (h2 : ∀ o I r, g ≠ .kept o I r) :
    waiting s' ⊆ (waiting s).erase j := fun i hi => by
  by_cases h : i = j
  · subst h; simp [waiting, e, h1, h2] at hi
  · simp only [waiting, e, mem_filter, update_of_ne h] at hi; exact mem_erase.2 ⟨h, mem_filter.2 hi⟩
theorem finished (g : Sim.Stage ρ) (hs : Under s) (hu : s.attempts j = some u) (e : s'.attempts = update s.attempts j (some { u with stage := g }))
    (h1 : g ≠ .drawn) (h2 : ∀ o I r, g ≠ .kept o I r) : Under s' ∧ #(waiting s') + 0 ≤ #(waiting s) :=
  ⟨under_stage hs hu e, (card_le_card (waiting_done e h1 h2)).trans card_erase_le⟩

variable (hp : ∀ c, ρ.Fits c → Peak ρ.P (c - ρ.fixed)) (img : Vec 6 Fq → Vec 6 Fq)
include hp
theorem pays_draw (ℓ base) (hs : Under s) (b : Box.State S) (m : ℕ) :
    Pays early S A (Sim.answer img (.draw ℓ base) s) b (owed s b + m) (Left m) := by
  rw [Sim.answer]
  cases s.key with
  | none => exact ⟨hs, le_rfl⟩
  | some key =>
    refine pays_box fun r hr => ?_
    rw [mem_pure hr]
    dsimp only
    split
    · exact ⟨hs, le_rfl⟩
    rename_i h
    have h := not_not.1 h
    have hb := h.1
    have e : (2 * ρ.G + 2 ^ 19) * (ρ.Qa - b.books.att) = (2 * ρ.G + 2 ^ 19) * (ρ.Qa - (b.books.att + 1)) + 2 * ρ.G + 2 ^ 19 := by
      rw [show ρ.Qa - b.books.att = ρ.Qa - (b.books.att + 1) + 1 by omega]; ring
    intro keys _ β _
    have last (arm : Option (Out × Challenge)) (ha : ∀ x ∈ arm, ρ.Fits x.2) (n : ℕ) (hn : owed s b + m ≤ n + 2 ^ 19) :
        Pays early S A (Sim.box (.draw ℓ (arm.map fun x => (x.2 - ρ.fixed, scale (x.2 - ρ.fixed) key.1))) >>= fun k =>
          pure (k.join.elim (some ((0 : ρ.Low), keys), { s with key := some key, lost := true }) fun k =>
            (some (Row.low k, keys), { s with key := some key, attempts := update s.attempts b.books.att (some ⟨base, keys, k, arm, .drawn⟩) }))) b n (Left m) := by
      refine pays_box fun r hr => ?_
      have := draw_att ⟨h, fun x hx => ?_⟩ hr
      · show Left m (Option.elim _ _ _, r.2) n
        cases r.1.join with
        | none => exact ⟨hs, by show _ * (ρ.Qa - r.2.books.att) + 2 * ρ.G * #(waiting s) + m ≤ n; unfold owed at hn; rw [this]; omega⟩
        | some k =>
          have w := Nat.mul_le_mul_left (2 * ρ.G) ((card_le_card (waiting_stage (s := s) (j := b.books.att) (u := ⟨base, keys, k, arm, .drawn⟩)
            (s' := { s with key := some key, attempts := update s.attempts b.books.att (some ⟨base, keys, k, arm, .drawn⟩) }) rfl)).trans (card_insert_le ..))
          refine ⟨fun i v hv => ?_, ?_⟩
          · by_cases c : i = b.books.att
            · exact c ▸ hb
            · exact hs i v ((update_of_ne c _ _).symm.trans hv)
          · unfold owed at hn ⊢; simp only [Option.elim_some]; rw [this]; rw [Nat.mul_add] at w; omega
      · obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 hx
        exact hp _ (ha y hy)
    show Pays early S A (ite _ _ _) b _ _
    split
    · have g : ∀ (N : ℕ) (p : Box.Player ρ (Option (Out × Challenge))) k, p.Calls Sum.isLeft k → p.Calls Sum.isRight 0 → Leaves (fun r => ∀ x ∈ r, ρ.Fits x.2) p →
        ∀ {γ : Type} {f : _ → Box.Player ρ γ} {P}, (∀ x, (∀ y ∈ x, ρ.Fits y.2) → ∀ n, N ≤ n → Pays early S A (f x) b n P) → ∀ n, k + N ≤ n →
          Pays early S A (p >>= f) b n P := by
        intro N p
        induction p with
        | ret a => exact fun k _ _ hX _ _ _ hf n l => hf a hX n (by omega)
        | draw q g ih => exact fun k h h' hX _ _ _ hf n l x _ => ih x k (h x) (h' x) (hX x) hf n l
        | ask x g ih =>
          intro k h h' hX _ _ _ hf n l
          cases x with
          | inl y =>
            have h1 : 1 ≤ k := h.1
            exact ⟨by simp only [Bool.toNat_true]; omega, fun o => ih o _ (h.2 o) (h'.2 o) (hX o) hf _ (by simp only [Sum.isLeft_inl, Bool.toNat_true]; omega)⟩
          | inr c => exact absurd h'.1 (by simp)
      have l : 2 ^ 19 ≤ owed s b := by unfold owed; omega
      refine g (owed s b + m - 2 ^ 19) _ _ (seek_calls _) (seek_right _) (seek_leaves _) (fun x hx n l => last x hx n (by omega)) _ ?_
      omega
    · exact last none nofun _ le_self_add
theorem pays_answer (c : Core.Call ρ) (hs : Under s) (b : Box.State S) (m : ℕ) :
    Pays early S A (Sim.answer img c s) b (c.isHash.toNat + (owed s b + m)) (Left m) := by
  have plain {γ : Type} {p : Box.Player ρ (γ × Sim.State ρ)} {k w : ℕ} (h : p.Calls Sum.isLeft k)
      (hX : Leaves (fun r => Under r.2 ∧ #(waiting r.2) + w ≤ #(waiting s)) p) {N} (hN : k + (owed s b + m) ≤ N + 2 * ρ.G * w) (hk : k ≤ N) :
      Pays early S A p b N (Left m) := by
    have := pays_seq (early := early) (A := A) h hX (f := pure) (n := N - k) (P := Left m) b
      (fun x hx b' n' l l' => left_of hx.1 hx.2 l (by omega)) (N := N) (by omega)
    rwa [bind_pure] at this
  have same : Under s ∧ #(waiting s) + 0 ≤ #(waiting s) := ⟨hs, le_rfl⟩
  cases c with
  | draw ℓ base => simpa [Core.Call.isHash] using pays_draw hp img ℓ base hs b m
  | hash y => exact plain (read_calls s y).map (leaves_map _ fun _ => same) le_self_add le_self_add
  | books | slot | close => exact plain (box_calls _).map (leaves_map _ fun _ => same) le_self_add le_self_add
  | deal rest =>
    refine plain (w := 0) (.pure _ 0) ?_ le_self_add (Nat.zero_le _)
    show Under (Prod.snd (ite ..)) ∧ #(waiting (Prod.snd (ite ..))) + 0 ≤ _
    split_ifs <;> exact same
  | flag j =>
    refine plain (w := 0) (.pure _ 0) ?_ le_self_add (Nat.zero_le _)
    show Under (Prod.snd _) ∧ _
    split
    · rename_i hu
      split_ifs
      exacts [finished .flagged hs hu rfl nofun nofun, finished .done hs hu rfl nofun nofun]
    · exact same
  | refine j e =>
    rw [Sim.answer]
    split
    · rename_i base keys k arm hu
      cases Row.offer _ _ _ e with
      | none => exact plain (w := 0) (.pure _ 0) (finished .dropped hs hu rfl nofun nofun) le_self_add (Nat.zero_le _)
      | some v =>
        refine plain (w := 0) (box_calls _).map (leaves_map _ fun r => ⟨under_stage hs hu rfl, card_le_card ((waiting_stage rfl).trans_eq ?_)⟩)
          le_self_add (Nat.zero_le _)
        exact insert_eq_of_mem (mem_filter.2 ⟨mem_range.2 (hs _ _ hu), _, hu, .inl rfl⟩)
    · exact plain (w := 0) (.pure _ 0) (by exact same) le_self_add (Nat.zero_le _)
  | release j =>
    rw [Sim.answer]
    split
    · rename_i hu
      refine plain (w := 0) (box_calls _).map (leaves_map _ fun r => ?_) le_self_add (Nat.zero_le _)
      dsimp only; split_ifs
      exacts [finished .done hs hu rfl nofun nofun, same]
    · exact plain (w := 0) (.pure _ 0) (by exact same) le_self_add (Nat.zero_le _)
  | reveal j aim =>
    rw [Sim.answer]
    split
    iterate 2
      rename_i hu
      exact plain (w := 0) (Prog.Calls.sample _ 0).map (leaves_map _ fun _ => finished .done hs hu rfl nofun nofun) le_self_add (Nat.zero_le _)
    · rename_i base keys k arm o I r hu
      have mem : j ∈ waiting s := mem_filter.2 ⟨mem_range.2 (hs _ _ hu), _, hu, .inr ⟨_, _, _, rfl⟩⟩
      have one := card_erase_add_one mem
      have done {s' : Sim.State ρ} {g} (e : s'.attempts = update s.attempts j (some ⟨base, keys, k, arm, g⟩)) (h1 : g ≠ .drawn) (h2 : ∀ o I r, g ≠ .kept o I r) :
          Under s' ∧ #(waiting s') + 1 ≤ #(waiting s) :=
        ⟨under_stage hs hu e, by have := card_le_card (waiting_done (u := ⟨base, keys, k, arm, .kept o I r⟩) e h1 h2); omega⟩
      have big := Nat.mul_le_mul_left (2 * ρ.G) (show 1 ≤ #(waiting s) by omega)
      refine plain (w := 1) (k := ρ.G * (2 * 1) + 0) (.sample_bind fun n => ?_) (leaves_any _ fun n => ?_) (by omega) (by unfold owed; omega) <;>
        rcases aim.filter _ with _ | aim <;> simp only [Option.elim_none, Option.elim_some]
      · trivial
      · split_ifs
        exacts [trivial, (challenges_calls ..).bind fun _ _ => trivial]
      · exact done rfl nofun nofun
      · split_ifs
        · exact done rfl nofun nofun
        · refine leaves_any _ fun cs i => done rfl ?_ fun _ _ _ => ?_ <;> cases Row.picked .. <;> nofun
    · exact plain (w := 0) (.pure _ 0) (by exact same) le_self_add (Nat.zero_le _)
theorem pays_serve {B : Prog (Core.Call ρ) Core.Call.Reply α} {n : ℕ} (h : Law.Calls Core.Call.isHash B n) (hs : Under s)
    (b : Box.State S) (m : ℕ) : Pays early S A (B.serve (Sim.answer img) s) b (n + (owed s b + m)) fun _ left => m ≤ left := by
  induction B generalizing n s b with
  | ret a => exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  | draw q f ih => exact fun x hx => ih x (h x hx) hs b
  | ask c f ih =>
    have h1 := h.1
    show Law.Spends _ ((Sim.answer img c s >>= _).serve _ b) _ _
    rw [serve_seq]
    refine spends_bind (spends_mono (pays_answer hp img c hs b (n - c.isHash.toNat + m)) (by omega) fun r _ _ l l' => ?_)
    exact spends_mono (ih r.1.1 (h.2 _) l'.1 r.2) (by have := l'.2; omega) fun _ _ _ l h => h.trans l
/-- A run of the caller beside the simulator, and then a part with at most m calls of H. -/
theorem run_calls {B : Core.Player ρ} {n m : ℕ} (h : Law.Calls Core.Call.isHash B n) {f : Forgery × Sim.State ρ → Box.Player ρ α}
    (hf : ∀ r, (f r).Calls Sum.isLeft m) :
    Law.Calls (fun _ => true) (Box.run early S A (Sim.serve img B >>= f)) (n + (2 * ρ.G + 2 ^ 19) * ρ.Qa + m) := by
  rw [Box.run, beside_eq, serve_seq]
  refine calls_map (calls_after (m := m) (spends_mono (pays_serve hp img h (fun _ _ e => by cases e) _ m) (by simp [owed, waiting, Books.empty, add_assoc])
    fun _ _ _ l l' => l'.trans l) fun r => ?_)
  have := Prog.Calls.serve (o := Sum.isLeft) (o' := fun _ => true) (k := 1) (h := passOn (Box.answer early S A))
    (fun x s => by cases x; exacts [(Prog.Calls.call_one _).map, .sample _ _]) (hf r.1) r.2
  rw [one_mul] at this
  exact this.law
end RimeCapped.Levers.Count
