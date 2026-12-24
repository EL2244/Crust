import NunatakCores.Wire.Proof.Pads
import NunatakCores.Wire.Proof.Algebra
/-! # What a call keeps of the book and of the secrets -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key}

def topOf : Call p Γ → Option Name | .act n (.top i ..) => some (n, i) | _ => none
/-- What the book keeps. -/
structure Grows (B B' : Book p Γ) : Prop where
  requests : ∀ n r, B.At n r → B'.At n r
  rounds : ∀ a, B.rounds a ≠ none → B'.rounds a = B.rounds a
  tops : ∀ a i m, B.tops a i = some m → B'.tops a i = some m
  opens : ∀ a s i v, B.opens a s i = some v → B'.opens a s i = some v
  sent : ∀ a, B.sent a ⊆ B'.sent a
structure Writes (a₀ : Option Name) (B B' : Book p Γ) : Prop where
  rounds : ∀ a, B.rounds a ≠ none → B'.rounds a = B.rounds a
  tops : ∀ a i m, B.tops a i = some m → B'.tops a i = some m
  opens : ∀ a s i v, B.opens a s i = some v → B'.opens a s i = some v
  sent : ∀ a, B.sent a ⊆ B'.sent a
  other : ∀ a, a₀ ≠ some a → B'.tops a = B.tops a ∧ (B'.truth a).1 = (B.truth a).1
  rounded : ∀ a i, B'.tops a i ≠ none → B.tops a i ≠ none ∨ B.rounds a ≠ none

set_option maxRecDepth 8000 in
theorem writes_step {B : Book p Γ} {pk} (h : B.Sound g pk) (x : Call p Γ) : Leaves (fun o => Writes (topOf x) B o.2) (Book.step Q x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Adversary p β} {P} (x : c → Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
    split; exacts [x ‹_›, y]
  have r {a₀} : Writes a₀ B B := ⟨fun _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id, fun _ => le_rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => .inl⟩
  have calls {a₀ j a s v y} (e : B.phase j a = some (.before s, v)) (T : Name → View) (hT : ∀ a, (T a).1 = (B.truth a).1) :
      Writes a₀ B { B.calls j a s v y with truth := T } := { r (a₀ := a₀) with
    opens := fun a' s' i w o => by
      obtain ⟨-, _, -, -, f⟩ := h.phase _ _ _ _ e
      show (B.calls j a s v y).opens a' s' i = _
      rw [Book.calls_opens, if_neg, o]
      rintro ⟨rfl, rfl, rfl⟩; simp [f.2 _ le_rfl] at o
    other := fun a _ => ⟨rfl, hT a⟩ }
  have first {a} (T : View) (e : T.1 = (B.truth a).1) (a') : (update B.truth a T a').1 = (B.truth a').1 := by
    by_cases z : a' = a
    · rw [z, update_self, e]
    · rw [update_of_ne z]
  have sent (a j a') : B.sent a' ⊆ update B.sent a (insert j (B.sent a)) a' := by
    by_cases z : a' = a
    · rw [z, update_self]; exact Set.subset_insert _ _
    · rw [update_of_ne z]
  cases x with
  | key => exact fun _ => { r (a₀ := none) with }
  | propose | restart => exact { r (a₀ := none) with }
  | drop => simp only [Book.step]; split <;> exact { r (a₀ := none) with }
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | close => exact { r (a₀ := none) with }
      | join | fail | pass | spoil => exact ite (fun _ => { r (a₀ := none) with }) r
      | round i ρ v => exact ite (fun c => { r (a₀ := none) with rounds := fun a e => update_of_ne (by rintro rfl; exact e c.1) .. }) r
      | nonce | block | enter | showNonce | showBlock | showAttempt =>
        exact ite (fun _ o => by cases o; exacts [r, { r (a₀ := none) with }]) r
      | hear => simp only [Book.act]; split; exacts [fun _ _ _ _ => { r (a₀ := none) with }, r]
      | tell =>
        simp only [Book.act]; split
        exacts [ite (fun _ => by show Writes _ _ _; split_ifs <;> exact { r (a₀ := none) with }) r, r]
      | top i j msg =>
        simp only [Book.act]; split
        next e₁ e₂ =>
          have one (T S) (hT : ∀ a, a ≠ (n, i) → T a = B.truth a) : Writes (some (n, i)) B { B.topped j (n, i) msg with truth := T, signed := S } :=
            { r (a₀ := none) with
              tops := fun a l m o => by
                obtain ⟨-, _, -, -, f⟩ := h.phase _ _ _ _ e₁
                show (B.topped j (n, i) msg).tops a l = _
                rw [Book.topped_tops, if_neg, o]
                rintro ⟨rfl, rfl⟩; simp [f.1] at o
              other := fun a e => have e : a ≠ (n, i) := fun z => e (congrArg _ z.symm); ⟨update_of_ne e .., congrArg _ (hT a e)⟩
              rounded := fun a l o => by
                by_cases z : a = (n, i)
                · exact .inr (by simp [z, e₂])
                · exact .inl (by rwa [show (B.topped j (n, i) msg).tops a = B.tops a from update_of_ne z ..] at o) }
          exact ite (fun _ o => by cases o; exacts [r, one _ _ fun _ e => update_of_ne e ..]) (one _ _ fun _ _ => rfl)
        next => exact r
      | openBlock | openNonce =>
        simp only [Book.act]; split
        next e => exact ite (fun _ => ite (fun _ o => by cases o; exacts [r, calls e _ (first _ rfl)]) (calls e _ fun _ => rfl)) r
        next => exact r
      | finish =>
        simp only [Book.act]; split
        · refine ite (fun _ => ite (fun _ => ite (fun _ o => ?_) ?_) { r (a₀ := none) with }) r
          · cases o; exacts [r, { r (a₀ := none) with sent := sent _ _ }]
          · exact { r (a₀ := none) with sent := sent _ _ }
        · exact r
    · exact r

/-- What the secrets keep. -/
def Stay (s : Seen p) (V : Vault p) (s' : Seen p) (V' : Vault p) : Prop := ∀ a, (s.tries a).number ≠ none →
  (s'.tries a).number ≠ none ∧ V'.draw s' a = V.draw s a ∧ (s'.tries a).setting = (s.tries a).setting ∧
    ((s.tries a).chal ≠ none → s'.tries a = s.tries a)
theorem runs_stay {α : Type} {Φ : α → Seen p → Vault p → Prop} {P : α → Prop} {c : Adversary p α} {s V} (w : s.Wf Q) (h : Runs Q g key Φ c s V)
    (l : Leaves P c) : Runs Q g key (fun a s' V' => Φ a s' V' ∧ P a ∧ Stay s V s' V') c s V := by
  induction c generalizing s V with
  | ret a => exact ⟨h, l, fun _ e => ⟨e, rfl, rfl, fun _ => rfl⟩⟩
  | draw q f ih => exact fun b => ih b w (h b) (l b)
  | ask x f ih => cases x with
    | inl x => exact ih _ w h (l _)
    | inr x =>
      refine ⟨h.1, fun r hr => (ih _ (w.note h.1.1 _) (h.2 r hr) (l _)).mono fun a s' V' e => ⟨e.1, e.2.1, fun b n => ?_⟩⟩
      have al := h.1.1
      have t : ((s.note x r.1).tries b).number ≠ none ∧ ((s.note x r.1).tries b).setting = (s.tries b).setting ∧
          ((s.tries b).chal ≠ none → (s.note x r.1).tries b = s.tries b) := by
        cases x with
        | enter a₀ =>
          have : (s.note (.enter a₀ _ _) r.1).tries b = s.tries b := update_of_ne (by rintro rfl; exact n al.1) ..
          rw [this]; exact ⟨n, rfl, fun _ => rfl⟩
        | settle a₀ =>
          by_cases z : b = a₀
          · subst z; exact ⟨by simpa [Seen.note] using n, by simp [Seen.note], fun c => absurd al.2.1 c⟩
          · have : (s.note (.settle a₀ _ _) r.1).tries b = s.tries b := update_of_ne z ..
            rw [this]; exact ⟨n, rfl, fun _ => rfl⟩
        | _ => exact ⟨n, rfl, fun _ => rfl⟩
      obtain ⟨e1, e2, e3, e4⟩ := e.2.2 b t.1
      exact ⟨e1, e2.trans ((draw_stays w al hr).2 b n), e3.trans t.2.1, fun c => (e4 (by rwa [t.2.2 c])).trans (t.2.2 c)⟩

variable (Q g key) in
/-- The invariant, with two more facts. -/
structure Fine (s : Base p Γ) : Prop where
  inv : Inv Q g key s.1 s.2.1 s.2.2
  rounded : ∀ a i, s.1.tops a i ≠ none → s.1.rounds a ≠ none
  settled : ∀ a, (s.2.1.tries a).chal ≠ none → (s.2.1.tries a).round = roundOf s.1 a ∧
    (s.1.truth a).1 = (s.2.2.draw s.2.1 a).top (s.2.1.tries a).setting (roundOf s.1 a)
/-- What a call keeps. -/
structure Keeps (s s' : Base p Γ) : Prop extends Grows s.1 s'.1 where
  draw : ∀ a, s.1.rounds a ≠ none → s'.2.2.draw s'.2.1 a = s.2.2.draw s.2.1 a ∧ (s'.2.1.tries a).setting = (s.2.1.tries a).setting
variable {s : Base p Γ}
theorem Fine.numbered (f : Fine Q g key s) {a} (h : s.1.rounds a ≠ none) : (s.2.1.tries a).number ≠ none := fun e => by
  obtain ⟨⟨ρ, v⟩, k⟩ := Option.ne_none_iff_exists'.1 h
  rcases (f.inv.sound.rounds a ρ v k).2 with k | k <;> simp [(f.inv.linked.number a).1 e] at k
theorem roundOf_congr {B B' : Book p Γ} {a} (h : B'.rounds a = B.rounds a) : roundOf B' a = roundOf B a := by rw [roundOf, h, roundOf]

/-- The attempt that a call of Top names. -/
theorem top_settles (f : Fine Q g key s) (n i j msg) : Runs Q g key (fun o s' V' => (s'.tries (n, i)).chal ≠ none →
    (s'.tries (n, i)).round = roundOf o.2 (n, i) ∧ (o.2.truth (n, i)).1 = (V'.draw s' (n, i)).top (s'.tries (n, i)).setting (roundOf o.2 (n, i)))
    (Book.step Q (.act n (.top i j msg)) s.1) s.2.1 s.2.2 := by
  have run := f.inv.step
  have old := f.settled (n, i)
  simp only [Book.step]
  split
  next k r hk hr =>
    simp only [Book.act]
    split
    next v ρ u e₁ e₂ =>
      simp only [Runs.ite_iff, Runs.map_iff, Runs.pure_iff]
      refine ⟨fun all => ⟨safe_of (f.inv.settle (a := (n, i)) hr e₁ e₂ all).1, fun o ho _ => ?_⟩, fun _ => old⟩
      rw [truly, direct_settle] at ho
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      have : roundOf s.1 (n, i) = ρ := by rw [roundOf, e₂]; rfl
      exact ⟨by simp only [Seen.note, update_self]; exact this.symm, by simp only [Option.elim, update_self, Seen.note, Vault.draw]; exact congrArg _ this.symm⟩
    next => exact old
  next => exact old

theorem Fine.step (ok : Γ.Ok) (f : Fine Q g key s) {x : Call p Γ} {o} (h : o ∈ (base Q g key x s).support) : Fine Q g key o.2 ∧ Keeps s o.2 := by
  obtain ⟨i, w, st⟩ := (runs_stay f.inv.wf (f.inv.step ok x) (writes_step f.inv.sound x)).same.2 _ (mem_base h)
  have req := base_requests h
  refine ⟨⟨i, fun a l e => ?_, fun a c => ?_⟩, ⟨req, w.rounds, w.tops, w.opens, w.sent⟩, fun a e => ⟨(st a (f.numbered e)).2.1, (st a (f.numbered e)).2.2.1⟩⟩
  · have : s.1.rounds a ≠ none := (w.rounded a l e).elim (f.rounded a l) id
    exact (w.rounds a this).trans_ne this
  by_cases z : topOf x = some a
  · match x, z with
    | .act n (.top i j msg), z => cases z; exact (top_settles f n i j msg).same.2 _ (mem_base h) c
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨r, m, hr, all, -⟩ := i.linked.settled a c' e
  rw [(w.other a z).1] at all
  have top : s.1.tops a (Γ.hidden r.crew) ≠ none := by rw [all _ (ok.hidden _)]; nofun
  obtain ⟨r', hr', -⟩ := f.inv.sound.joined _ a.1 (by rw [f.inv.sound.tops _ _ top]; nofun)
  cases hr.unique (req _ _ hr')
  have c₀ := f.inv.linked.settles a r m hr' all
  have ρ := f.rounded _ _ top
  obtain ⟨-, e2, -, e4⟩ := st a (f.numbered ρ)
  simp only [] at e2 e4
  rw [e2, e4 c₀, roundOf_congr (w.rounds a ρ), (w.other a z).2]
  exact f.settled a c₀
theorem Fine.close (f : Fine Q g key s) (j a) : Fine Q g key (s.1.close j a, s.2) := ⟨f.inv.close j a, f.rounded, f.settled⟩
theorem Fine.ended (f : Fine Q g key s) (j a) : Fine Q g key (ended s.1 a j, s.2) := ⟨(f.inv.close j a).sent _, f.rounded, f.settled⟩
theorem Fine.start : Fine Q g key (({}, {}, {}) : Base p Γ) := ⟨.start, fun _ _ h => absurd rfl h, fun _ h => absurd rfl h⟩

/-! ## The values in the book are true -/
/-- The bits of the top of an attempt. -/
def topBits (s : Base p Γ) (a : Name) : Bits :=
  bitsOf p (roundOf s.1 a).J ((s.2.2.draw s.2.1 a).top (s.2.1.tries a).setting (roundOf s.1 a))
section
variable (f : Fine Q g key s) {a : Name} {r : Request p Γ} (hr : s.1.At a.1 r)
include f hr
theorem Fine.top_true {m} (all : ∀ l ∈ Γ.honest r.crew, s.1.tops a l = some m) : bitsOf p (roundOf s.1 a).J (s.1.truth a).1 = topBits s a := by
  rw [(f.settled a (f.inv.linked.settles a r m hr all)).2, topBits]
theorem Fine.reads (ok : Γ.Ok) {st v} (all : ∀ l ∈ Γ.honest r.crew, s.1.opens a st l = some v) :
    s.2.1.hold ((s.2.1.tries a).plan.at st) = .read a v.chal := by
  obtain ⟨-, r', c, d, -⟩ := f.inv.sound.opens a _ _ v (all _ (ok.hidden _))
  cases hr.unique c
  rw [f.inv.plan hr (f.inv.sound.opens_passed (a := a) (by rw [all _ (ok.hidden _)]; nofun)) d]
  exact f.inv.linked.complete a r st v hr all
theorem Fine.low_true (ok : Γ.Ok) {b : p.Slot} {v} (all : ∀ l ∈ Γ.honest r.crew, s.1.opens a b l = some v) {i} (hi : p.slot i = b) (W) :
    ((s.1.truth a).2.1 - (16 : Fq) • p.moved (roundOf s.1 a).J) i = (trueValues key.2 W (s.2.2.draw s.2.1 a) v.chal).2.1 i := by
  have read := f.reads hr ok all
  rw [Plan.at_slot, ← hi] at read
  rw [Pi.sub_apply, f.inv.exact.low a i _ read, (f.settled a (f.inv.wf.read _ _ _ read).1).1]
  simp only [trueValues, Draw.low, Draw.point, Pi.sub_apply, Pi.add_apply]; ring
theorem Fine.all_true (ok : Γ.Ok) {v} (all : ∀ l ∈ Γ.honest r.crew, s.1.opens a p.slots l = some v) :
    told s.1 a (s.1.truth a).1 (s.1.truth a).2.1 (s.1.truth a).2.2 = trueValues key.2 (topBits s a) (s.2.2.draw s.2.1 a) v.chal := by
  have heard (l hl) := (f.inv.sound.opens a _ l v (all l hl)).1
  refine Prod.ext (f.top_true hr fun l hl => (heard l hl).1) (Prod.ext (funext fun i => ?_) ?_)
  · exact f.low_true hr ok (v := v.cut p (p.slot i)) (fun l hl => (heard l hl).2.2.1 _ (p.slot i).2) rfl _
  · have read := f.reads hr ok all
    rw [Plan.at_last] at read
    exact f.inv.exact.resp a _ read
end
end NunatakCores.Wire
