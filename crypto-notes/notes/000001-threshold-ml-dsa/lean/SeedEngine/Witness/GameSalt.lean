import SeedEngine.Witness.GameSmall
/-! # Control in the game: the own salt

If a party takes a request whatever salt stands at its place, the coordinator replays a request. The name is the same, so the
mask of an input is the same, and two lists show the difference of two private values. The functionality lets a party join a
name once. -/
noncomputable section
namespace SeedEngine.Witness.Salt
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The program: holder 1 inputs its private value, and there is no output. -/
@[reducible] def P (_ : Name) : G.Program := prog {0, 1, 2} Role.input.get none fun _ => none

/-- The request with the salts of holders 1 and 2. -/
def request (a b : Option Dg) : Name := ⟨false, fun j => if j = 1 then a.getD default else b.getD default, default, default, false⟩

/-- Holders 1 and 2 form a name, and holder 1 sends its list for the private value `x`. It then gets the same request with the
private value `x'` and the same reply to Join. The event: it takes the request both times, and its two lists differ by
`x - x'`. -/
def attack (x x' : Z) : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let o : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 1 (request a b) x)
  let u : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 2 (request a b) 0)
  let y : G.Mac := (u.map fun r => r.2 1).getD 0
  let s : G.Sent ← call (Call.join (G := G) 1 1 y fun _ => ())
  let _ ← call (Call.draw (G := G) 1)
  let o' : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 1 (request a b) x')
  let s' : G.Sent ← call (Call.join (G := G) 1 2 y fun _ => ())
  pure (o.isSome ∧ o'.isSome ∧ ∃ m m' : G.Msg, s = .round m ∧ s' = .round m' ∧ m (.prog ()) - m' (.prog ()) = x - x')

/-! ## The variant -/

/-- The request that a name holds. -/
abbrev req (n : Name) : G.Request := ⟨P n, n.salt, fun _ _ => n.source⟩

theorem ends_start' {i : Fin 4} {n priv} {s : G.Real} {T Q} (h0 : i ≠ 0) (h3 : i ≠ 3)
    (h : ∀ rid T' salt (L : G.Live), T' (.name n) = some rid → Grows T T' → L.req = req n → L.priv = priv → L.view = ⟨rid, []⟩ →
      Q (some (rid, fun v => if v ∈ (P n).targets ∧ v ≠ i then (s.table (P n)).join rid i v else 0),
        { s with salt := salt, runs := put s.runs i (s.count i) (.joining L) }) T') :
    Ends (noSalt G (profile P) (.start i n priv) s) T Q := by
  have : i ∉ G.corrupt := by simpa using h0
  simp only [noSalt, if_neg this]
  refine ends_start (y := req n) rfl ?_ fun rid T' k g => h rid T' _ _ k g rfl rfl rfl
  simp only [update_self]
  exact fits (by fin_cases i <;> simp at h0 h3 ⊢) ..

theorem drawn {i} {s : G.Real} {T Q} (h : Ends (engine (profile P) (.draw i) s) T Q) : Ends (noSalt G (profile P) (.draw i) s) T Q := h

theorem joined {i n y e} {s : G.Real} {T Q} (h : Ends (engine (profile P) (.join i n y e) s) T Q) :
    Ends (noSalt G (profile P) (.join i n y e) s) T Q := h

theorem sending_input (L : G.Live) (n : Name) (rid : Dg) (hr : L.req = req n) (hv : L.view = ⟨rid, []⟩) (t : G.Table) :
    ∃ m : G.Msg, (sending (profile P) L t 1 ()).1 = .round m ∧
      m (.prog ()) = L.priv - ∑ U : G.Sets, if 1 ∈ U.1 then 0 else t.src rid U := by
  have lt : L.view.len < L.req.prog.last := by rw [hr, hv]; exact Nat.zero_lt_one.trans_eq (last_eq (ρ := .input)).symm
  refine ⟨L.message t 1 () 0, by rw [sending, if_pos lt], ?_⟩
  obtain ⟨y, priv, vals, car, las, view, sent, got⟩ := L
  cases hr
  cases hv
  simp [Live.message, Program.when, Program.owner, View.len, Program.listed, Program.masked, Program.own, Points.at, without,
    Live.world]
  exact sum_congr rfl fun _ _ => by congr

theorem sum_join (t : G.Table) (rid : Dg) (n : Name) :
    (if 1 ∈ (P n).targets ∧ (1 : G.H) ≠ 2 then (t.mix zero).join rid 2 1 else 0) =
      ∑ j ∈ (req n).prog.targets.erase 1, (t.mix zero).join rid j 1 := by
  rw [if_pos (by simp), show (req n).prog.targets.erase 1 = {0, 2} by ext j; fin_cases j <;> simp, sum_pair (by decide),
    join_mix t rid 0, if_neg (by decide), zero_add]

theorem real_side (x x' : Z) (t : G.Table) :
    Runs (noSalt G (profile P)) (attack x x') (begin t) (fun _ => none) fun a _ _ => a := by
  refine runs_call.2 (ends_fix (X := profile P) ?_)
  dsimp only [begin, Option.getD]
  refine runs_call.2 (drawn (ends_draw (by decide) rfl fun a => ?_))
  dsimp only
  refine runs_call.2 (drawn (ends_draw (by decide) rfl fun b => ?_))
  dsimp only
  refine runs_call.2 (ends_start' (by decide) (by decide) fun rid T₁ s₁ L k₁ _ r p v => ?_)
  dsimp only
  refine runs_call.2 (ends_start' (by decide) (by decide) fun rid' T₂ s₂ _ k₂ g₂ _ _ _ => ?_)
  dsimp only
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (joined (ends_join (L := L) (by simp [put]) (by rw [r]) ?_ ?_))
  · rw [r, v]; dsimp only [Option.map, Real.table, Option.getD]; convert sum_join t rid' _
  dsimp only
  refine runs_call.2 (drawn (ends_draw (by decide) rfl fun c => ?_))
  dsimp only
  refine runs_call.2 (ends_start' (by decide) (by decide) fun rid T₃ s₃ L' k₃ g₃ r' p' v' => ?_)
  dsimp only
  obtain rfl := g₃.eq k₂ k₃
  refine runs_call.2 (joined (ends_join (L := L') (by simp [put]) (by rw [r']) ?_ ?_))
  · rw [r', v']; dsimp only [Option.map, Real.table, Option.getD]; convert sum_join t rid _
  obtain ⟨m, e, w⟩ := sending_input L _ rid r v (t.mix zero)
  obtain ⟨m', e', w'⟩ := sending_input L' _ rid r' v' (t.mix zero)
  refine ⟨rfl, rfl, m, m', e, e', ?_⟩
  rw [w, w', p, p']
  exact sub_sub_sub_cancel_right ..

/-! ## The functionality -/
section Ideal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The party has joined the name. -/
def In (i : G.H) (rid : G.Dg) (s : G.Func) : Prop := ∃ B, s.records rid = some B ∧ (B.priv i).isSome

theorem In.note {i : G.H} {rid rid' : G.Dg} {s s' : G.Func} {B B' : G.Record} (h : In i rid s)
    (e : s'.records = update s.records rid' (some B')) (k : s.records rid' = some B ∨ s.records rid' = none)
    (p : (B.priv i).isSome → (B'.priv i).isSome) : In i rid s' := by
  obtain ⟨C, a, b⟩ := h
  by_cases n : rid = rid'
  · subst n
    rw [a] at k
    obtain rfl : C = B := by simpa using k
    exact ⟨B', by rw [e, update_self], p b⟩
  · exact ⟨C, by rw [e, update_of_ne n, a], b⟩

theorem In.move {i : G.H} {rid : G.Dg} {s s' : G.Func} {T c a} (h : In i rid s) (m : Move X M s T c a s') : In i rid s' := by
  cases m with
  | start j x priv y rid' B _ _ _ k _ _ =>
    refine h.note (B := B) rfl (k.imp id And.left) fun p => ?_
    by_cases e : i = j
    · subst e; simp
    · simpa [update_of_ne e] using p
  | name _ _ _ k => exact h.note rfl (.inl k) id
  | enter _ _ _ _ _ _ _ _ _ _ _ _ k => exact h.note rfl (.inl k) id
  | spoil _ _ k => exact h.note rfl (.inl k) id
  | pass _ _ _ _ _ _ _ _ _ _ _ k => exact h.note rfl (.inl k) id
  | _ => exact h

theorem In.moves {i : G.H} {rid : G.Dg} {s s'} (m : Moves X M s s') (h : In i rid s.1) : In i rid s'.1 :=
  m.inv (J := In i rid) (fun _ _ _ _ _ h m => h.move m) h

/-- The input has this name, and the party has joined it. -/
def Used (i : G.H) (x : G.Name) (s : G.Func × Tb G) : Prop := ∃ rid, s.2 (.name x) = some rid ∧ In i rid s.1

theorem Used.step {i x s s' c a} (h : Used i x s) (m : Step X M s s' c a) : Used i x s' := by
  obtain ⟨rid, e, h⟩ := h
  refine ⟨rid, ?_⟩
  cases c with
  | store | draw => exact ⟨m.2 _ _ e, h.move m.1⟩
  | start =>
    obtain ⟨b, u, m, g, k, -⟩ := m
    exact ⟨k.grows _ _ (g _ _ e), In.moves k (h.move m)⟩
  | result | peek => exact m.2 ▸ ⟨e, h⟩
  | _ => exact ⟨Moves.grows m _ _ e, In.moves m h⟩

/-- A start that is answered uses the name up. -/
theorem used_of_start {i x priv s s' a} (m : Step X M s s' (.start i x priv) a) (h : a.isSome) : Used i x s' := by
  obtain ⟨b, ⟨u, U⟩, m, -, k, e⟩ := m
  cases m with
  | start _ _ _ y rid B _ _ t => exact ⟨rid, k.grows _ _ t, In.moves k ⟨{ B with priv := update B.priv i (some priv) }, by simp, by simp⟩⟩
  | _ => cases a <;> simp at h e

/-- A party joins a name once. -/
theorem Used.refuses {i x priv s s' a} (h : Used i x s) (m : Step X M s s' (.start i x priv) a) : ¬ a.isSome := fun k => by
  obtain ⟨rid, e, B, r, p⟩ := h
  obtain ⟨b, ⟨u, U⟩, m, g, -, e'⟩ := m
  cases m with
  | start _ _ _ y rid' B' _ _ t k' _ n =>
    obtain rfl := g.eq e t
    rw [r] at k'
    obtain rfl : B = B' := by simpa using k'
    simp [n] at p
  | _ => cases a <;> simp at k e'
end Ideal

theorem ideal_side (x x' : Z) (s) : Always (profile P) matching (attack x x') s fun a _ => ¬ a :=
  fun _ _ _ _ _ _ _ _ _ _ _ m₁ _ _ m₂ _ _ m₃ _ _ m₄ _ _ m₅ _ _ _ k =>
    ((((used_of_start m₁ k.1).step m₂).step m₃).step m₄).refuses m₅ k.2.1

/-- **Without the test of the own salt,** a replayed request shows the difference of any two private values. -/
theorem control (x x' : Z) : Wins (profile P) matching (noSalt G (profile P)) (attack x x') :=
  wins (fun _ => good_input (Subset.refl _) P nofun) (fun _ => not_linked) (by simp [attack, Prog.Calls, call, bind, Prog.bind, pure])
    (real_side x x') fun _ => ideal_side x x' _

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noSalt := (control 0 1).not_realizes

end SeedEngine.Witness.Salt
