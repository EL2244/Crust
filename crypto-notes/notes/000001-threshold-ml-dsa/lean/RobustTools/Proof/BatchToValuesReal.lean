import RobustTools.Proof.BatchToTurnsInv
import RobustTools.Proof.BatchToEngineFront
/-! What a step of the wider engine leaves unchanged. -/
noncomputable section
namespace RobustTools.Proof.Batch.Values
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Engine
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {L L' : G.Live} {i : G.H} {n : ℕ}

/-- The request, the name and the points of a run stay. -/
structure Stays (L L' : G.Live) : Prop where
  (req : L'.req = L.req) (rid : L'.view.rid = L.view.rid) (vals : L'.vals = L.vals) (car : L'.car = L.car) (las : L'.las = L.las)
theorem Stays.refl (L : G.Live) : Stays L L := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Stays.world (h : Stays L L') (t : G.Table) : L'.world t = L.world t := by
  simp only [Live.world, h.rid, h.vals, h.car, h.las]

theorem advance_rid (P : G.Program) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Leaves (fun o => ∀ v', o = some v' → v'.rid = v.rid) (advance call X P i v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · refine leaves_ite nofun (leaves_seq _ fun a => ?_)
    have last (o z) (c : Prop) [Decidable c] (s) : Leaves (V := Setting.Hash.Ans G) (fun o => ∀ v', o = some v' → v'.rid = v.rid)
        (pure (if c then none else some (⟨v.rid, v.steps ++ [(⟨s, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ : G.View))) := fun v' h => by
      split_ifs at h
      cases h; rfl
    split_ifs <;> repeat first | exact last _ _ _ _ | refine leaves_seq _ fun _ => ?_

theorem send_stays (t : G.Table) (y : G.Entry) : Leaves (fun o => Stays L o.2 ∧ o.2.view = L.view) (L.send X t i y) := by
  unfold Live.send
  dsimp only
  refine leaves_ite ?_ ⟨.refl _, rfl⟩
  split_ifs <;> exact leaves_seq _ fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem speaks_stays (t : G.Table) : Leaves (fun o => Stays L o.2) (speaks (E := E) X L t i) :=
  leaves_ite (leaves_map (send_stays t _) fun _ h => h.1) (.refl _)

theorem hears_stays (t : G.Table) (e : G.Str) :
    Leaves (fun o => Stays L o.2 ∧ ∀ v q, o.1 = some (v, q) → v.rid = L.view.rid) (hears (E := E) X L t i e) := by
  refine leaves_bind (advance_rid _ _ _ _) ?_
  rintro (_ | v) h
  · exact ⟨.refl _, nofun⟩
  · refine leaves_map (speaks_stays (L := { L with view := v }) t) fun o k => ⟨⟨k.req, k.rid.trans (h v rfl), k.vals, k.car, k.las⟩, ?_⟩
    rintro _ _ ⟨⟩
    exact h v rfl

/-- The state after an act of the run `(i, n)`, which was `L`. -/
structure Edits (R R' : G.Real) (i : G.H) (n : ℕ) (L : G.Live) : Prop where
  (hid : R'.hid = R.hid) (known : R'.known = R.known) (store : R'.store = R.store)
  other : ∀ j k, ¬ (j = i ∧ k = n) → R'.runs j k = R.runs j k
  used : R'.runs i n ≠ .unused
  stays : ∀ L', living (R'.runs i n) = some L' → Stays L L'

variable {R : G.Real} {T : Tape G} {a : Aux G} {y : G.Entry}
theorem Edits.refl (e : living (R.runs i n) = some L) : Edits R R i n L :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun h => (by rw [h] at e; cases e), fun L' h => by rw [e] at h; cases h; exact .refl _⟩
theorem Edits.put (x : G.Run) (used : x ≠ .unused) (h : ∀ L', living x = some L' → Stays L L') (J mem) :
    Edits R { R with runs := put R.runs i n x, joined := J, memory := mem } i n L :=
  ⟨rfl, rfl, rfl, fun _ _ q => Plain.put_ne _ _ q, by simpa only [Plain.put_self], by simpa only [Plain.put_self]⟩

theorem leaves_real {c : G.Call} (h₁ : ∀ i, c ≠ .draw i) (h₂ : ∀ k, c ≠ .fix k) {P : Setting.Call.Ans G c × G.Real → Prop}
    (hp : Leaves P (engine X c R)) : ∀ r ∈ (realHost X c (R, T)).support, P (r.1, r.2.1) := fun r hr => by
  rw [real_eq h₁ h₂] at hr
  exact ToIdeal.leaves_via hp _ _ _ _ (Turns.mem_onTape hr)

theorem enter_edits {r} (e : R.runs i n = .joining L) (hr : r ∈ (plusReal y X M (.enter i n) ((R, T), a)).support) :
    Edits R r.2.1.1 i n L := by
  simp only [plusReal, e] at hr
  split_ifs at hr
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine leaves_real (P := fun r => Edits R r.2 i n L) (fun _ h => by cases h) (fun _ h => by cases h) ?_ w hw
    simp only [engine, e, if_true]
    exact leaves_bind (send_stays _ _) fun o h => Edits.put (.live o.2) (fun h => by cases h) (by rintro _ ⟨⟩; exact h.1) _ _
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact Edits.refl (congrArg living e)

theorem hear_edits {e r} (h : R.runs i n = .live L) (hr : r ∈ (plusReal y X M (.hear i n e) ((R, T), a)).support) :
    Edits R r.2.1.1 i n L ∧ ∀ v q, r.1 = some (v, q) → v.rid = L.view.rid := by
  simp only [plusReal, h] at hr
  by_cases sp : ¬ a.spoiled L.view.rid
  · rw [if_pos sp] at hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have k : Edits R w.2.1 i n L := by
      refine leaves_real (P := fun r => Edits R r.2 i n L) (fun _ h => by cases h) (fun _ h => by cases h) ?_ w hw
      simp only [engine, h]
      refine leaves_ite (leaves_bind (advance_rid _ _ _ _) ?_) (Edits.put .stopped (fun h => by cases h) (fun _ h => by cases h) _ _)
      rintro (_ | v) k
      · exact Edits.put .stopped (fun h => by cases h) (fun _ h => by cases h) _ _
      · exact leaves_bind (send_stays (L := { L with view := v }) _ _) fun o g => Edits.put (.live o.2) (fun h => by cases h)
          (by rintro _ ⟨⟩; exact ⟨g.1.req, g.1.rid.trans (k v rfl), g.1.vals, g.1.car, g.1.las⟩) _ _
    refine ⟨by dsimp only; split_ifs; exacts [Edits.refl (congrArg living h), k], fun v q e => ?_⟩
    have := k.stays
    revert e this
    rcases w.2.1.runs i n with _ | _ | L' | _ | _ <;> rcases w.1 with _ | _ | _ <;> simp only [spoken, mirror] <;> intro e this <;> cases e <;>
      exact (this L' rfl).rid
  · rw [if_neg sp] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨Edits.refl (congrArg living h), nofun⟩

theorem finish_edits {r} (h : R.runs i n = .live L) (hr : r ∈ (plusReal y X M (.finish i n) ((R, T), a)).support) :
    Edits R r.2.1.1 i n L := by
  simp only [plusReal, h] at hr
  split_ifs at hr
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine leaves_real (P := fun r => Edits R r.2 i n L) (fun _ h => by cases h) (fun _ h => by cases h) ?_ w hw
    simp only [engine, h]
    exact leaves_ite (Edits.put (.passed _ _) (fun h => by cases h) (fun _ h => by cases h) _ _) (Edits.put .stopped (fun h => by cases h) (fun _ h => by cases h) _ _)
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact Edits.refl (congrArg living h)

theorem draw_store {r} (hr : r ∈ (plusReal y X M (.draw i) ((R, T), a)).support) : r.2.1.1.store = R.store := by
  simp only [plusReal, realHost, under, engine₀, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hr
  split_ifs at hw
  · obtain ⟨x, -, rfl⟩ := mem_lawWith_map.1 hw
    rfl
  · obtain rfl := mem_lawWith_pure.1 hw
    rfl

/-! ## Acts of the layer -/

variable {b : RS G × Tb₁ E} {s : Hy E}
theorem law_up (c : Plus G) : lawWith (below X M) (up₁ c) b = (plusReal E.entry X M c b.1).map fun r => (r.1, r.2, b.2) := by
  rw [up₁, lawWith_call]; rfl
theorem law_peek : lawWith (below X M) peek₁ b = .pure (b.1.1.1, b) := by
  rw [peek₁, lawWith_call]; exact PMF.pure_map _ _
/-- The state after a look. -/
def looked (X : G.Profile) (M : G.Program → G.Matching) (s : Hy E) (h : E.Sim) (odd : Prop) (b : RS G) : Hy E :=
  ⟨{ h with base := { h.base with runs := mirrors b.1.1 } }, s.flag ∨ ¬ Sane X M b.1, s.odd ∨ odd⟩
theorem law_done {α : Type} (p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)) : lawWith (below X M) (doneH up₁ s p) b =
    (lawWith (below X M) p b).map fun r => ((r.1.1, looked X M s r.1.2.1 r.1.2.2 r.2.1), r.2) := by
  simp only [doneH, fresh, lawWith_seq, lawWith_pure, bind_assoc, pure_bind]
  refine congrArg _ (funext fun r => ?_)
  have e₁ : lawWith (below X M) (up₁ .look) r.2 = .pure (mirrors r.2.1.1.1, r.2) := (law_up _).trans (PMF.pure_map _ _)
  have e₂ : lawWith (below X M) (up₁ .clash) r.2 = .pure (¬ Sane X M r.2.1.1, r.2) := (law_up _).trans (PMF.pure_map _ _)
  exact (congrArg (PMF.bind · _) e₁).trans ((PMF.pure_bind _ _).trans ((congrArg (PMF.bind · _) e₂).trans (PMF.pure_bind _ _)))
theorem mem_keep {h : E.Sim} {o P r} (hr : r ∈ (lawWith (below X M) (keep up₁ i h o P) b).support) :
    r.2.1.1.1 = b.1.1.1 ∧ ∃ l, r.1 = { h with said := l } := by
  unfold keep at hr
  split at hr
  · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨?_, _, rfl⟩
    split_ifs at hx
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hx
      rw [grow_pure] at hw
      exact (Turns.mem_hashes _ hw).1
    · rw [mem_lawWith_pure.1 hx]
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨rfl, _, rfl⟩

theorem keeps_done {α : Type} (p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)) (h : s.bad) : Leaves (Hy.bad ·.2) (doneH up₁ s p) :=
  leaves_seq _ fun _ => leaves_bind (P := fun y => s.flag → y.2) (leaves_seq _ fun _ => leaves_seq _ fun _ => .inl)
    fun _ k => h.imp k .inl
theorem keeps_hyb (redraw) : Engine.Keeps Hy.bad ((hyb (E := E) X M (up₁ (E := E)) redraw).core X) where
  fix _ _ _ h := leaves_seq _ fun _ => leaves_map (keeps_done _ h) fun _ => id
  draw _ _ h := keeps_done _ h
  start _ _ _ _ h := keeps_done _ h
  go _ _ _ h := keeps_done _ h
  reply _ _ _ _ h := keeps_done _ h
  entry _ _ _ _ _ _ h := leaves_bind (keeps_done _ h) fun _ k => leaves_seq _ fun _ => k
  finish _ _ _ h := leaves_map (keeps_done _ h) fun _ => id
  shows _ _ _ _ _ h := keeps_done _ h

end RobustTools.Proof.Batch.Values
