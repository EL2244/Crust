import ExactSeeds.Robust.Proof.ReduceFree
/-! # The link at batches and at settling -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Reduce
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn Sim simValues)
open ExactSeeds.Proof.Reduce
variable {X : Ctx} {ad : Bytes → Prop} {C : Finset (Fin (prof X ad).N)} {cap : ℕ}

section Batches
variable {Γ : Profile} {τ τ' : Type} {st : State Γ τ} {st' : State Γ τ'} {b : ℕ} {B B' : Batch Γ.N}
theorem set_at (e : st'.batches = st.batches.set b B') (h : st.batches[b]? = some B) (b' : ℕ) :
    st'.batches[b']? = if b' = b then some B' else st.batches[b']? := by
  have l := (List.getElem?_eq_some_iff.1 h).1
  rw [e, List.getElem?_set]
  by_cases q : b' = b
  · subst q; simp [l]
  · simp [q, Ne.symm q]
/-- A flag that the new record of batch `b` keeps stays set. -/
theorem flag_set (e : st'.batches = st.batches.set b B') (h : st.batches[b]? = some B) (f : Batch Γ.N → Bool)
    (k : f B = true → f B' = true) {b' : ℕ} : (∃ x, st.batches[b']? = some x ∧ f x = true) →
    ∃ x, st'.batches[b']? = some x ∧ f x = true := by
  rintro ⟨x, hx, fx⟩
  rw [set_at e h]
  split_ifs with q
  · subst q; exact ⟨B', rfl, k (Option.some.inj (h.symm.trans hx) ▸ fx)⟩
  · exact ⟨x, hx, fx⟩
theorem req_set (e : st'.batches = st.batches.set b B') (h : st.batches[b]? = some B) (k : B'.req = B.req) (b' : ℕ) :
    reqOf st' b' = reqOf st b' := by
  rw [reqOf, reqOf, set_at e h]
  split_ifs with q
  · subst q; simp [h, k]
  · rfl
theorem going_set (e : st'.batches = st.batches.set b B') (h : st.batches[b]? = some B) (k : B'.going = B.going) (b' : ℕ) :
    Going st' b' ↔ Going st b' := by
  rw [Going, Going, set_at e h]
  split_ifs with q
  · subst q; simp [h, k]
  · rfl
theorem flag_append (e : st'.batches = st.batches ++ [B]) (f : Batch Γ.N → Bool) {b' : ℕ} :
    (∃ x, st.batches[b']? = some x ∧ f x = true) → ∃ x, st'.batches[b']? = some x ∧ f x = true := by
  rintro ⟨x, hx, fx⟩
  exact ⟨x, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx], fx⟩
theorem going_append (e : st'.batches = st.batches ++ [B]) (k : B.going = false) (b' : ℕ) (r : BatchReq Γ.N) :
    Going st' b' ∧ reqOf st' b' = some r ↔ Going st b' ∧ reqOf st b' = some r := by
  rw [Going, Going, reqOf, reqOf, e]
  rcases lt_trichotomy b' st.batches.length with l | l | l
  · rw [List.getElem?_append_left l]
  · subst l; simp [k]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none l.le]
end Batches

variable {st : State (prof X ad) (Ledger X)} (h : Link C st)
include h
theorem Link.name (r : BatchReq X.Γ.N) : Link C { st with batches := st.batches ++ [⟨r, false, false, false⟩] } :=
  h.frame (fun _ _ _ h => h) rfl (going_append rfl rfl) (fun _ => flag_append rfl (·.spoiled))
    (fun _ => flag_append rfl (·.passed)) rfl rfl rfl rfl rfl rfl
theorem Link.verdict {i b B p} {pass : Bool} (hB : st.batches[b]? = some B)
    (g : ∀ j r v, HasSent st j r v → HasSent (Proof.put st i p) j r v) :
    Link C { Proof.put st i p with batches := st.batches.set b { B with passed := B.passed || pass } } :=
  h.frame g rfl (fun b' r => by rw [going_set rfl hB (by rfl), req_set rfl hB (by rfl)])
    (fun _ => flag_set rfl hB (·.spoiled) (by exact id)) (fun _ => flag_set rfl hB (·.passed) (by intro e; simp [e]))
    rfl rfl rfl rfl rfl rfl
/-- A batch that has passed went on and was not spoiled. -/
theorem Link.live (hp : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b) {b : ℕ} (p : Passed st b) :
    st.values.spoils b = none := not_not.1 fun n => (hp b p).2 (h.spoils b n)
theorem Link.made (hp : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b) {k x} (p : Passed st x.1) (m : Makes st k x) :
    st.values.Made k x := m.imp fun r e => ⟨(h.batch _ r).2 ⟨(hp _ p).1, e.1⟩, e.2⟩
theorem Link.att (hp : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b) {a} (p : Passed st a.1) (m : IsAttempt st a) :
    st.values.Att a := m.imp fun r e => ⟨(h.batch _ r).2 ⟨(hp _ p).1, e.1⟩, e.2⟩

theorem Link.allowed_go (F : Facts C cap (hints X ad) topOf st) {b B z} {named : ℕ → Vec 6 ℤ} (hg : MayGo C cap st b B)
    (hn : ∀ g k, 0 ≤ named g k ∧ named g k ≤ X.Γ.f * 1023) : st.values.Allowed (.go b B.req z named) := by
  obtain ⟨f1, f2, f3, f4⟩ := F.go b B hg
  refine ⟨?_, hn, f1, fun k x hx => ?_, fun x hx a o => ?_, fun x hx a ⟨r, e, l⟩ q => ?_⟩
  · rcases e : st.values.batch b with _ | ⟨r, z, n⟩
    · rfl
    · obtain ⟨⟨B', e', g⟩, -⟩ := (h.batch b r).1 (Ledger.req_eq_some.2 ⟨z, n, e⟩)
      have := hg.2.1
      rw [Option.some.inj (hg.1.symm.trans e'), g] at this
      cases this
  · have := f2 k x hx
    split_ifs at this ⊢
    · exact this
    · exact ⟨h.made F.passed this.1 this.2, h.live F.passed this.1⟩
  · obtain ⟨c, p, e⟩ := f3 x hx a (h.owner ▸ o)
    exact ⟨c, h.live F.passed p, Option.map_eq_none_iff.1 ((h.errors a true).symm.trans e)⟩
  · obtain ⟨g, e'⟩ := (h.batch _ r).1 e
    exact f4 x hx a.1 g ⟨r, e', by rw [← q, Ledger.parts_eq e l]; exact fresh_mem l⟩
theorem Link.go (F : Facts C cap (hints X ad) topOf st) {b B z named n} (hg : MayGo C cap st b B) : Link C { st with
    batches := st.batches.set b { B with going := true }, count := n
    owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x
    values := st.values.record (.go b B.req z named) () } :=
  { h with
    batch := fun b' r => by
      rw [req_set rfl hg.1 (by rfl), Going, set_at rfl hg.1]
      by_cases q : b' = b
      · subst q; simp [Ledger.go_req_self, reqOf, hg.1]
      · rw [if_neg q]; exact (congrArg (· = some r) (Ledger.go_req_ne (y := ()) _ q)).to_iff.trans (h.batch b' r)
    spoils := fun b' e => flag_set rfl hg.1 (·.spoiled) (by exact id) (h.spoils b' e)
    used := fun b' e => flag_set rfl hg.1 (·.passed) (by exact id) <| by
      obtain ⟨-, f2, f3, -⟩ := F.go b B hg
      rcases e with e | ⟨k, x, hx, q, rfl⟩ | ⟨x, hx, a, o, rfl⟩
      · exact h.used b' e
      · have := f2 k x hx
        rw [if_neg q] at this
        exact this.1
      · exact (f3 x hx a (h.owner ▸ o)).2.1
    owner := funext fun x => by rw [Ledger.go_owner, h.owner] }

theorem Link.allowed_spoil {b r} (hb : st.batches[b]? = some ⟨r, true, false, false⟩) : st.values.Allowed (.spoil b r) := by
  refine ⟨(h.batch b r).2 ⟨⟨_, hb, rfl⟩, by simp [reqOf, hb]⟩, not_not.1 fun n => ?_, fun u => ?_⟩
  · obtain ⟨B, e, s⟩ := h.spoils b n
    rw [← Option.some.inj (hb.symm.trans e)] at s
    cases s
  · obtain ⟨B, e, s⟩ := h.used b u
    rw [← Option.some.inj (hb.symm.trans e)] at s
    cases s
theorem Link.spoil {b r y} (hb : st.batches[b]? = some ⟨r, true, false, false⟩) : Link C { st with
    batches := st.batches.set b ⟨r, true, true, false⟩, values := st.values.record (.spoil b r) y } :=
  { h with
    batch := fun b' r' => by rw [going_set rfl hb (by rfl), req_set rfl hb (by rfl)]; exact h.batch b' r'
    spoils := fun b' e => by
      by_cases q : b' = b
      · exact ⟨_, (set_at rfl hb b').trans (if_pos q), rfl⟩
      · exact flag_set rfl hb (·.spoiled) (by intro; rfl) (h.spoils b' fun n => e ((update_of_ne q ..).trans n))
    used := fun b' e => flag_set rfl hb (·.passed) (by exact id) (h.used b' e) }

theorem Link.allowed_settle (hp : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b) {a msg} (p : Passed st a.1)
    (m : IsAttempt st a) (o : ∃ y, st.owner y = some a) (n : st.settled a = none) : st.values.Allowed (.settle a msg) :=
  ⟨h.att hp p m, h.live hp p, by rwa [Ledger.Owns, h.owner], Option.map_eq_none_iff.1 ((h.settled a).trans n)⟩
theorem Link.settle {a msg w} (p : Passed st a.1) (n : st.settled a = none) : Link C { st with
    settled := update st.settled a (some msg), signed := msg :: st.signed, values := st.values.record (.settle a msg) w } :=
  have n' : st.values.settled a = none := Option.map_eq_none_iff.1 ((h.settled a).trans n)
  { h with
    used := fun b e => e.elim (h.used b) fun q => q ▸ p
    settled := fun a' => by
      by_cases q : a' = a
      · subst q; simp [Ledger.record]
      · simpa [Ledger.record, q] using h.settled a'
    signed := fun a' m w' e => by
      by_cases q : a' = a
      · subst q; simp only [Ledger.record, update_self, Option.some.injEq, Prod.mk.injEq] at e; simp [e.1]
      · exact List.mem_cons_of_mem _ (h.signed a' m w' ((update_of_ne q ..).symm.trans e))
    given := fun a' z e => (h.given a' z e).imp fun m => Exists.imp fun w' e => ⟨update_keeps n' e.1, e.2⟩ }

omit h in
/-- The attempts of a list settle in order. -/
theorem tracks_settle {Q τ κ : Type} {R : Q → Type} {val : Values Q R X.Γ.N X.ρ τ} {g : (y : Q) → κ → PMF (R y × κ)}
    (r : Request (prof X ad)) (h : Link C st) (t : τ × κ) (hp : ∀ b, Passed st b → Going st b ∧ ¬ Spoiled st b)
    (ha : ∀ a ∈ r.attempts, Passed st a.1 ∧ IsAttempt st a ∧ ∃ y, st.owner y = some a) :
    Tracks C val g ((Answer.done (ρ := X.ρ), ·) <$> settle (prof X ad) X.ρ (freeValues univ) r st)
      ((Answer.done, ·) <$> settle (prof X ad) X.ρ val r (withValues st t.1)) st.values t := by
  unfold settle
  generalize r.attempts = as at ha
  induction as generalizing st t with
  | nil => exact tracks_pure rfl h
  | cons a as ih =>
    obtain ⟨p, m, o⟩ := ha a List.mem_cons_self
    simp only [List.foldlM_cons]
    by_cases n : st.settled a = none
    · rw [if_pos n, if_pos (show (withValues st t.1).settled a = none from n)]
      simp only [bind_assoc, pure_bind, map_bind]
      exact tracks_call (.settle a r.msg) (h.allowed_settle hp p m o n) _ _ rfl fun u _ =>
        ih (h.settle p n) (u.1, u.2) hp fun a' e => ha a' (List.mem_cons_of_mem _ e)
    · rw [if_neg n, if_neg (show ¬ (withValues st t.1).settled a = none from n)]
      simp only [pure_bind]
      exact ih h t hp fun a' e => ha a' (List.mem_cons_of_mem _ e)
end ExactSeeds.Robust.Proof.Reduce
