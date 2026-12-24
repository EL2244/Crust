import ExactSeeds.SlotBatch.Proof.Joined.MissDefs
/-! # Views as walks in the table of the oracle -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- The messages of a view. -/
def msgs (v : J.E.View) : List J.E.Msg := v.steps.map (·.1.e)
/-- The view with one more step. -/
def snoc (v : J.E.View) (x : J.E.Step × J.E.Dg) : J.E.View := ⟨v.rid, v.steps ++ [x]⟩
/-- Each step of the view stands in the table. -/
def Path (T : J.Table) (P : J.E.Program) (v : J.E.View) : Prop := ∀ r < v.len, ∃ e m y, J.X.read P (r + 1) e = some m ∧
  T (.chain (r + 1) (v.upto r).now e) = some y ∧ y.1 = (v.upto (r + 1)).now ∧ (msgs v)[r]? = some (P.keep (r + 1) m)
/-- Calls of the chain lead from one digest to another. -/
def Reaches (T : J.Table) : J.E.Dg → J.E.Dg → Prop := Relation.ReflTransGen fun a b => ∃ r e y, T (.chain r a e) = some y ∧ y.1 = b

theorem upto_len (v : J.E.View) (r : ℕ) : (v.upto r).len = min r v.len := List.length_take
theorem upto_upto (v : J.E.View) (r k : ℕ) : (v.upto r).upto k = v.upto (min k r) := by
  simp only [SeedEngine.Setting.View.upto, List.take_take]
theorem upto_all {v : J.E.View} {r : ℕ} (hr : v.len ≤ r) : v.upto r = v := by
  cases v; simp only [SeedEngine.Setting.View.upto]; rw [List.take_of_length_le hr]
theorem upto_zero_now (v : J.E.View) : (v.upto 0).now = v.rid := by
  simp [SeedEngine.Setting.View.upto, SeedEngine.Setting.View.now]
theorem snoc_len (v : J.E.View) (x) : (snoc v x).len = v.len + 1 := by simp [snoc, SeedEngine.Setting.View.len]
theorem snoc_now (v : J.E.View) (x) : (snoc v x).now = x.2 := by simp [snoc, SeedEngine.Setting.View.now]
theorem snoc_upto {v : J.E.View} (x) {r : ℕ} (hr : r ≤ v.len) : (snoc v x).upto r = v.upto r := by
  simp only [snoc, SeedEngine.Setting.View.upto]; rw [List.take_append_of_le_length hr]
theorem msgs_len (v : J.E.View) : (msgs v).length = v.len := List.length_map _
theorem msgs_upto (v : J.E.View) (r : ℕ) : msgs (v.upto r) = (msgs v).take r := by
  simp only [msgs, SeedEngine.Setting.View.upto, List.map_take]

variable {T T' : J.Table} {P : J.E.Program} {v : J.E.View}
theorem Path.nil (hv : v.steps = []) : Path T P v := fun r hr => by simp [SeedEngine.Setting.View.len, hv] at hr
theorem Path.mono (p : Path T P v) (hT : ∀ z a, T z = some a → T' z = some a) : Path T' P v := fun r hr =>
  let ⟨e, m, y, h1, h2, h3⟩ := p r hr; ⟨e, m, y, h1, hT _ _ h2, h3⟩
theorem Path.upto (p : Path T P v) (k : ℕ) : Path T P (v.upto k) := fun r hr => by
  rw [upto_len] at hr
  obtain ⟨e, m, y, h1, h2, h3, h4⟩ := p r (by omega)
  refine ⟨e, m, y, h1, ?_, ?_, ?_⟩
  · rwa [upto_upto, min_eq_left (by omega)]
  · rwa [upto_upto, min_eq_left (by omega)]
  · rwa [msgs_upto, List.getElem?_take_of_lt (by omega)]
theorem Path.snoc (p : Path T P v) {e m y x} (h1 : J.X.read P (v.len + 1) e = some m)
    (h2 : T (.chain (v.len + 1) v.now e) = some y) (h3 : x.2 = y.1) (h4 : x.1.e = P.keep (v.len + 1) m) :
    Path T P (snoc v x) := fun r hr => by
  rw [snoc_len] at hr
  have hm : msgs (Miss.snoc v x) = msgs v ++ [x.1.e] := by simp [msgs, Miss.snoc]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
  · obtain ⟨e, m, y, k1, k2, k3, k4⟩ := p r hr
    refine ⟨e, m, y, k1, by rwa [snoc_upto _ hr.le], by rwa [snoc_upto _ hr], ?_⟩
    rwa [hm, List.getElem?_append_left (by rwa [msgs_len])]
  · refine ⟨e, m, y, h1, by rwa [snoc_upto _ le_rfl, upto_all le_rfl], ?_, ?_⟩
    · rw [upto_all (snoc_len v x).le, snoc_now, h3]
    · rw [hm, ← msgs_len, List.getElem?_concat_length, h4, msgs_len]
theorem Path.leadsTo (p : Path T P v) : ∀ r ≤ v.len, J.Leads T P v.rid ((msgs v).take r) (v.upto r).now
  | 0, _ => by rw [upto_zero_now]; exact .name
  | r + 1, hr => by
    obtain ⟨e, m, y, h1, h2, h3, h4⟩ := p r hr
    have hl : ((msgs v).take r).length = r := by rw [List.length_take, msgs_len]; omega
    have := Leads.step (m := m) (e := e) (y := y) (p.leadsTo r (by omega)) (by rwa [hl]) (by rwa [hl])
    rw [List.take_add_one, h4]
    rwa [hl, h3] at this
theorem Path.leads (p : Path T P v) : J.Leads T P v.rid (msgs v) v.now := by
  have := p.leadsTo v.len le_rfl
  rwa [upto_all le_rfl, List.take_of_length_le (msgs_len v).le] at this
theorem Path.reaches (p : Path T P v) {r : ℕ} : ∀ k, r + k ≤ v.len → Reaches T (v.upto r).now (v.upto (r + k)).now
  | 0, _ => .refl
  | k + 1, hk => by
    obtain ⟨e, m, y, -, h2, h3, -⟩ := p (r + k) hk
    exact (p.reaches k (by omega)).tail ⟨_, e, y, h2, h3⟩

/-- A walk back from the end of an old walk stays in the old table. -/
theorem back {l l' : Low J h} (ok : LowOk l') (hT : ∀ z a, l.T z = some a → l'.T z = some a) {x rid ms g}
    (hx : l.T (.name x) = some rid) (w : J.Leads l.T P rid ms g) : ∀ a, Reaches l'.T a g →
      Reaches l.T a g ∧ ∀ r b e y, l'.T (.chain r b e) = some y → y.1 = a → l.T (.chain r b e) = some y := by
  induction w with
  | name =>
    have no : ∀ r b e y, l'.T (.chain r b e) = some y → y.1 ≠ rid := fun r b e y hy e' => by
      have := ok.inj _ _ _ _ rid hy (hT _ _ hx) (by simp [outOf, e']) rfl
      cases this
    intro a ha
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨b, -, r, e, y, hy, e'⟩
    exacts [⟨.refl, fun r b e y hy e' => (no r b e y hy e').elim⟩, (no _ _ _ _ hy e').elim]
  | @step ms g e m y _ _ hy ih =>
    have one : ∀ r b e' y', l'.T (.chain r b e') = some y' → y'.1 = y.1 → l.T (.chain r b e') = some y' ∧ b = g :=
      fun r b e' y' hy' e₁ => by
        have := ok.inj _ _ _ _ y.1 hy' (hT _ _ hy) (by simp [outOf, e₁]) rfl
        cases this
        rw [hT _ _ hy] at hy'
        exact ⟨hy' ▸ hy, rfl⟩
    intro a ha
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨b, hb, r, e', y', hy', e₁⟩
    · exact ⟨.refl, fun r b e' y' hy' e₁ => (one r b e' y' hy' e₁).1⟩
    · obtain ⟨k, rfl⟩ := one _ _ _ _ hy' e₁
      exact ⟨(ih a hb).1.tail ⟨_, _, _, k, e₁⟩, (ih a hb).2⟩

theorem reply_msgs (v : J.E.View) (x : J.E.Spot) :
    P.reply v.seen x = if P.when x = 0 then 0 else (((msgs v)[P.when x - 1]?).getD 0) x := by
  simp only [SeedEngine.Setting.Program.reply, SeedEngine.Setting.Seen.step, SeedEngine.Setting.View.seen, msgs,
    List.getElem?_map]
  split_ifs
  · rfl
  · cases v.steps[P.when x - 1]? <;> rfl
theorem replies_msgs (v : J.E.View) : P.replies v.seen = repliesOf P (msgs v) := by
  funext p
  simp only [repliesOf, SeedEngine.Setting.Program.replies, reply_msgs]
  simp only [SeedEngine.Setting.Program.reply, SeedEngine.Setting.Seen.step, List.getElem?_map]
  split_ifs
  · rfl
  · cases (msgs v)[P.when (.prog p) - 1]? <;> rfl
theorem reply_upto (v : J.E.View) {r : ℕ} {x : J.E.Spot} (hx : P.when x ≤ r) : P.reply (v.upto r).seen x = P.reply v.seen x := by
  rw [reply_msgs, reply_msgs, msgs_upto]
  split_ifs with h0
  · rfl
  · rw [List.getElem?_take_of_lt (by omega)]
end ExactSeeds.SlotBatch.Joined.Proof.Miss
