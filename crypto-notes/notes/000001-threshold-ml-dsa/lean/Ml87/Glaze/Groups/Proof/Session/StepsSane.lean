import Ml87.Glaze.Groups.Proof.Session.StepsLow
import Ml87.Glaze.Groups.Proof.Session.Walk
-- A copy of `Ml87.Glaze.Joined.Proof.Session.StepsSane` for keys on small groups.
/-! # Sessions: tools for the steps that keep the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {B : Order Γ} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}

/-! ## Numbers and places -/
theorem rows_T (h : Γ.OnLines) (t : ℕ) : Γ.ρ.T - 1 < (Γ.line t).T' := by
  have := lines_sizes _ (h.2 t); have : 0 < Γ.ρ.T ∧ Γ.ρ.T ≤ (Γ.line t).T' := ⟨this.1, this.2.1⟩; omega
/-- A set of the size of its row has a hidden member. -/
theorem exists_hidden (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {S : Finset (Party Γ.ρ)} (h : #S = B.line.T') : ∃ i ∈ S, i ∉ U.1 := by
  by_contra! c
  have := card_le_card (s := S) (t := U.1) c
  rw [h, U.2] at this; exact absurd (hT _) this.not_gt
variable {t : Top Γ} {s : Sim Γ} {c : Core U Z}
/-- The hidden members of a tossed pool have joined. -/
theorem PoolOk.joinedOf {id p} (H : PoolOk U Z j g k t s c id p) (h : p.tossed ≠ none) {i} (hi : i ∈ p.set) (hu : i ∉ U.1) : i ∈ p.joined :=
  (H.hidden i hu).1.2 (H.entries.2 h i hi)
/-- A tossed pool has a listed set of the size of its row, and it is counted. -/
theorem PoolOk.team {id p} (H : PoolOk U Z j g k t s c id p) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (h : p.tossed ≠ none) :
    #p.set = p.order.line.T' ∧ Γ.Δ.listed p.set p.order.row :=
  let ⟨i, hi, hu⟩ := exists_hidden (U := U) hT H.size.1; ⟨H.size.1, ((H.hidden i hu).2.2 (H.joinedOf h hi hu)).2⟩
theorem PoolOk.counted {id p} (H : PoolOk U Z j g k t s c id p) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (h : p.tossed ≠ none) : (id, p.order) ∈ joins t.1 :=
  let ⟨i, hi, hu⟩ := exists_hidden (U := U) hT H.size.1; ((H.hidden i hu).2.2 (H.joinedOf h hi hu)).1
theorem slotAt_number {id b n} (hn : n < B.K) : slotAt c id B (B.number b n) = (blockAt c id b).map (·.2 n) := by
  rw [slotAt, B.number_div hn, B.number_mod hn]

/-! ## Logs and ledgers -/
theorem Approved.add {w : Log (scheme Γ)} {m} (h : Approved k w m) (e) : Approved k (w.add e) m :=
  let ⟨i, run, r, ⟨o, n, h1⟩, h2⟩ := h; ⟨i, run, r, ⟨o, n, List.mem_cons_of_mem _ h1⟩, h2⟩
theorem answers_add (w : Log (scheme Γ)) (e) : answers w ⊆ answers (w.add e) := fun x hx => by
  simp only [answers, Log.add, List.mem_toFinset, List.mem_filterMap] at hx ⊢
  exact let ⟨y, hy, h⟩ := hx; ⟨y, List.mem_cons_of_mem _ hy, h⟩
/-- A new event that asks for no further pool. -/
theorem Sane.logged (H : Sane U Z j g N k t s c) (e) (hj : joins (t.1.add e) = joins t.1) : Sane U Z j g N k (t.1.add e, t.2) s c :=
  { H with
    pools := fun id p hp => { H.pools id p hp with
      hidden := by rw [hj]; exact (H.pools id p hp).hidden
      blocks := fun b ω h => let ⟨z, hz, o⟩ := (H.pools id p hp).blocks b ω h; ⟨z, hz, { o with }⟩ }
    approved := fun i run M h => (H.approved i run M h).add e
    cap := by rw [hj]; exact H.cap
    count := let ⟨F, h1, h2⟩ := H.count; ⟨F, h1.trans (answers_add _ e), h2⟩
    msgs := ⟨fun m hm => (H.msgs.1 m hm).add e, H.msgs.2⟩
    view := fun id b i v hv => ⟨(H.view id b i v hv).1.add e, (H.view id b i v hv).2⟩ }
/-- The ledgers after party `i` moved block `b` to a new stage. -/
abbrev restage (t : Top Γ) (i : Party Γ.ρ) (id : Sid) (h : Held Γ) (b : ℕ) (st : Stage Γ) : Top Γ :=
  (t.1, update t.2 i ((t.2 i).staged id h b st))
theorem restage_pools {i id h b st} (hh : (t.2 i).pools id = some h) {i' id' h'}
    (e : ((restage t i id h b st).2 i').pools id' = some h') : ∃ h₀ ∈ (t.2 i').pools id', h'.set = h₀.set ∧ h'.order = h₀.order ∧
      h'.tag = h₀.tag ∧ ∀ b', h'.stage b' = if (id', b', i') = (id, b, i) then st else h₀.stage b' := by
  by_cases c : i' = i
  · subst c
    simp only [update_self, Ledger.staged] at e
    by_cases c : id' = id
    · subst c
      rw [update_self] at e; cases e
      exact ⟨h, hh, rfl, rfl, rfl, fun b' => by simp [update_apply]⟩
    · rw [update_of_ne c] at e
      exact ⟨h', e, rfl, rfl, rfl, fun b' => by simp [c]⟩
  · simp only [update_of_ne c] at e
    exact ⟨h', e, rfl, rfl, rfl, fun b' => by simp [c]⟩
theorem restage_none {i id h b st} (hh : (t.2 i).pools id = some h) (i' id') :
    ((restage t i id h b st).2 i').pools id' ≠ none ↔ (t.2 i').pools id' ≠ none := by
  by_cases c : i' = i
  · subst c
    by_cases c : id' = id
    · subst c; simp [Ledger.staged, hh]
    · simp [Ledger.staged, update_of_ne c]
  · simp [update_of_ne c]
theorem restage_approved (i id h b st i') : ((restage t i id h b st).2 i').approved = (t.2 i').approved := by
  by_cases c : i' = i
  · subst c; simp [Ledger.staged]
  · simp [update_of_ne c]
theorem stageOf_restage {i id h b st} (hh : (t.2 i).pools id = some h) (id' b' i') :
    stageOf (restage t i id h b st) id' b' i' = if (id', b', i') = (id, b, i) then some st else stageOf t id' b' i' := by
  by_cases c : i' = i
  · subst c
    by_cases c : id' = id
    · subst c; simp [stageOf, Ledger.staged, hh, update_apply]; split_ifs <;> rfl
    · simp [stageOf, Ledger.staged, update_of_ne c, c]
  · simp [stageOf, update_of_ne c, c]
/-- A block that was used up stays so when another block moves. -/
theorem used_restage {i id h b st} (hh : (t.2 i).pools id = some h) (hu : h.stage b ≠ .used) {id' b' i'}
    (e : stageOf t id' b' i' = some .used) : stageOf (restage t i id h b st) id' b' i' = some .used := by
  rw [stageOf_restage hh, if_neg, e]
  rintro ⟨⟩
  exact hu (by simpa [stageOf, hh] using e)

/-! ## Hosts -/
variable (U Z j g N) (d : Deal Γ.ρ) (a : Rho × Mat) (K : Party Γ.ρ → Party Γ.ρ → B32)
abbrev LowSt := (Core U Z × Track Γ) × Stock Γ
/-- The simulator's state is sane, or a mark is set. -/
def Fine (t : Top Γ) (R : NowSt U Z) : Prop := R.1.2.Set ∨ Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1
variable {U Z j g N d a K}
/-- A step of a party is its control part under the host of operations. -/
theorem keepsSane_step {i run x} (h : ∀ t (R : NowSt U Z), Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1 → i ∉ U.1 →
    (model Γ N.a N.s).allows t.1 i run x →
    ∀ r ∈ (lawWith (fun y => nowHost U Z g N d a j K (.act i y)) (control (keyOf d a).pub i run x (t.2 i)) R).support,
      Fine U Z j g N d a (t.1.add (.step i run x r.1.1 []), update t.2 i r.1.2) r.2) : KeepsSane U Z j g N d a K (.step i run x) := by
  intro t R H r hr
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  simp only [ruling] at hy
  split_ifs at hy with e
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    simp only [lawWith_via, lawWith_call] at hw
    exact h t R H e.1 e.2.1 w hw
  · rw [mem_lawWith_pure.1 hy]; exact .inr H
theorem mem_nowHost {y R r} : r ∈ (nowHost U Z g N d a j K y R).support ↔
    ∃ w ∈ (lawWith (lowHost U Z g N d a) (midBare U Z j ((Γ.test U Z).seen d) K y R.1.1) R.2).support,
      (w.1.1, (w.1.2, R.1.2.note R.1.1 w.1.2 y w.1.1), w.2) = r := by
  refine mem_under.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, mem_lawWith_map.2 ⟨w, hw, rfl⟩, rfl⟩
theorem set_note (m : Marks) (s s' : Sim Γ) (y : Inner Γ) (v : y.Ans) (h : m.Set) : (m.note s s' y v).Set := by
  rcases y with _ | _ | ⟨_, x⟩ | ⟨i, x⟩
  · exact h
  · exact h.imp_left .inl
  all_goals cases x <;> first | exact h | exact h.imp_left Or.inl | exact h.imp_right (Or.imp_left Or.inl) | exact h.imp_right (Or.imp_right Or.inl)
/-- Marks stay set. -/
theorem marks_stay {y R} (h : R.1.2.Set) : ∀ r ∈ (nowHost U Z g N d a j K y R).support, r.2.1.2.Set := by
  intro r hr
  obtain ⟨w, -, rfl⟩ := mem_nowHost.1 hr
  exact set_note _ _ _ _ _ h
/-- A typed oracle reads its cell, or fills it. -/
theorem mem_ora {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {z : Ora Γ} {s u r}
    (hr : r ∈ (lawWith h (Sim.ora z s) u).support) : r.2 = u ∧ (s.table z = some r.1.1 ∧ r.1.2 = s ∨
      s.table z = none ∧ r.1.2 = { s with table := update s.table z (some r.1.1) }) := by
  unfold Sim.ora at hr
  cases e : s.table z <;> simp only [e, Option.elim] at hr
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
    exact ⟨(mem_lawWith_sample.1 hv).2, .inr ⟨rfl, rfl⟩⟩
  · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
/-- Work on cells leaves the core as it is. -/
theorem low_still {x : Low U Z} (hx : ∀ id n y, x ≠ .core id n y) {u} : ∀ r ∈ (lowHost U Z g N d a x u).support, r.2.1.1 = u.1.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  have all {β : Type} (p : OnCells Γ β) {P : β → Prop} (h : ∀ b, P b) : Runs (fun _ => True) P p :=
    (Runs.all p).mono (fun _ h => h) fun b _ => h b
  refine ((?_ : Runs (fun _ => True) (fun r => r.2.1 = u.1.1) (celled U Z g N d a x u.1)).law (J := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) trivial y hy).1
  cases x with
  | hash x => exact rfl
  | core id n x => exact absurd rfl (hx _ _ _)
  | list | grow | arm | seed => exact Runs.map (all _ fun _ => rfl)
  | deal id n J due B =>
    exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => (Runs.all _).bind fun _ _ => rfl) fun _ => Runs.map (all _ fun _ => rfl)
  | hide id n B i => exact Runs.ite (fun _ => (Runs.all _).bind fun _ _ => rfl) fun _ => Runs.map (all _ fun _ => rfl)
/-- A test of the results of a call of the core holds under the low layer. -/
theorem low_core {id n x} {u : LowSt U Z} {P : x.Reply × Core U Z → Prop}
    (h : ∀ nonce coin, Runs (R := fun _ : Take Γ => Cell Γ) (fun _ => True) P (coreBy U Z g N d a nonce coin x u.1.1)) :
    ∀ r ∈ (lowHost U Z g N d a (.core id n x) u).support, P (r.1, r.2.1.1) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  exact (((h _ _).serve (J := fun _ => True) (fun _ _ _ _ => Runs.all _) trivial).law (J := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) trivial w hw).1.1
/-- An allowed call `draw` opens a nonce. -/
theorem mem_low_draw {id n b m i w p z} {u : LowSt U Z} (hz : u.1.1.1.blocks b = some (p, z)) (hm : m < p.team.order.K) (ok : p.Allows m (z m).toShot (.draw i w)) :
    ∀ r ∈ (lowHost U Z g N d a (.core id n (.act b m (.draw i w))) u).support, ∃ y : Latent Γ × Pair, r.1 = some (image a.2 y.2) ∧
      r.2.1.1 = (acted u.1.1.1 b m p z (.draw i w) ((z m).opened a.2 i w y), u.1.1.2) := by
  intro r hr
  refine low_core (x := .act b m (.draw i w)) (P := fun r => ∃ y : Latent Γ × Pair, r.1 = some (image a.2 y.2) ∧
    r.2 = (acted u.1.1.1 b m p z (.draw i w) ((z m).opened a.2 i w y), u.1.1.2)) (fun nonce coin => ?_) r hr
  refine Runs.map ?_
  rw [route_some hz, if_pos ⟨hm, ok, nofun⟩]
  exact Runs.map ((Runs.all _).bind fun y _ => ⟨y, rfl, rfl⟩)
/-- The attempt after a call `last`. -/
abbrev steered (g : Bytes → Out) (d : Deal Γ.ρ) (a : Rho × Mat) (A : Team Γ) (z : (Γ.test U Z).Slot) (i : Party Γ.ρ) (w : Twist Γ.R) (msg : Bytes) (shift : Pad 11)
    (y : Latent Γ × Pair) : (Γ.test U Z).Slot := { z.opened a.2 i w y with
  closed := some ((pickAt g A.order.rules (keyOf d a).pub (muOf g (keyOf d a).pub.pk msg) (cells (image a.2 y.2) + shift)).map (ballOf g),
    (Γ.test U Z).Others A i (z.images · ≠ none)) }
/-- An allowed call `last` opens a nonce and steers, while there is room for its message. -/
theorem mem_low_last {id n b m i w msg shift p z} {u : LowSt U Z} (hz : u.1.1.1.blocks b = some (p, z)) (hm : m < p.team.order.K)
    (ok : p.Allows m (z m).toShot (.last i w msg shift)) (room : u.1.1.2.length < N.a) :
    ∀ r ∈ (lowHost U Z g N d a (.core id n (.act b m (.last i w msg shift))) u).support, ∃ y : Latent Γ × Pair, r.1 = some (image a.2 y.2) ∧
      r.2.1.1 = (acted u.1.1.1 b m p z (.last i w msg shift) (steered g d a p.team (z m) i w msg shift y), msg :: u.1.1.2) := by
  intro r hr
  refine low_core (x := .act b m (.last i w msg shift)) (P := fun r => ∃ y : Latent Γ × Pair, r.1 = some (image a.2 y.2) ∧
    r.2 = (acted u.1.1.1 b m p z (.last i w msg shift) (steered g d a p.team (z m) i w msg shift y), msg :: u.1.1.2)) (fun nonce coin => ?_) r hr
  refine Runs.map ?_
  rw [route_some hz, if_pos ⟨hm, ok, nofun⟩]
  refine Runs.map ?_
  simp only [actBy, if_pos room]
  exact (Runs.all _).bind fun y _ => ⟨y, rfl, rfl⟩
/-- A loop over a list with no repeats. The invariant reads the set of passes that are done. -/
theorem foldlM_inv {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f : α → β → Prog Q R α}
    {I : Set β → α → σ → Prop} (step : ∀ D b x u, b ∉ D → I D x u → ∀ r ∈ (lawWith h (f x b) u).support, I (insert b D) r.1 r.2)
    {l : List β} (hl : l.Nodup) {D x u} (hD : ∀ b ∈ l, b ∉ D) (hI : I D x u) :
    ∀ r ∈ (lawWith h (l.foldlM f x) u).support, I (D ∪ {b | b ∈ l}) r.1 r.2 := by
  induction l generalizing D x u with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; simpa using hI
  | cons b l ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have := ih hl.of_cons (D := insert b D) (fun b' hb' e => e.elim (fun e => (List.nodup_cons.1 hl).1 (e ▸ hb'))
      (hD b' (List.mem_cons_of_mem _ hb'))) (step D b x u (hD b List.mem_cons_self) hI y hy) r hr
    convert this using 1
    ext; simp [or_assoc, or_left_comm]

end Glaze.Game.Joined.Sess
