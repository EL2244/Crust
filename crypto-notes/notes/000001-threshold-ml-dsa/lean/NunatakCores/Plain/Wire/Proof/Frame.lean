import NunatakCores.Plain.Wire.Proof.Pads
/-! # What stays of an attempt once it is rounded, in the exact form -/
noncomputable section
namespace NunatakCores.Plain.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores.Wire (Rings Tag Bits Tagged Label Shared shared Links Message Notes Gaps Open Cells lift noted again Fresh Given trueValues total
  shown_lift lift_keep leaves_serve posterior)
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {wd : Widths} {down : Fq →+ ZMod R.modulus} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
variable {k : Γ.Party → R.Keys} {α : Type}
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
theorem writes_step {B : Book p Γ} {pk} (h : B.Sound g pk) (x : Call p Γ) : Leaves (fun o => Writes (topOf x) B o.2) (Book.step wd g Q key.pub x B) := by
  have ite {c : Prop} {_ : Decidable c} {β} {a b : Asker p β} {P} (x : c → Leaves P a) (y : Leaves P b) : Leaves P (if c then a else b) := by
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
  | propose | restart => exact { r (a₀ := none) with }
  | drop => simp only [Book.step]; split <;> exact { r (a₀ := none) with }
  | act n x =>
    simp only [Book.step]
    split
    · cases x with
      | close => exact { r (a₀ := none) with }
      | join | fail | pass | spoil => exact ite (fun _ => { r (a₀ := none) with }) r
      | round i ν =>
        simp only [Book.act]; split
        exacts [ite (fun c => { r (a₀ := none) with rounds := fun a e => update_of_ne (by rintro rfl; exact e c.1) .. }) r, r]
      | nonce | early | arc | block | enter | showNonce | showBlock | showAttempt =>
        exact ite (fun _ o => by cases o; exacts [r, { r (a₀ := none) with }]) r
      | hear => simp only [Book.act]; split; exacts [{ r (a₀ := none) with }, r]
      | tell =>
        simp only [Book.act]; split
        exacts [ite (fun _ => { r (a₀ := none) with }) r, r]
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

/-- The values of an attempt that was entered stay. -/
def Stay (s : Seen p) (V : Vault p) (s' : Seen p) (V' : Vault p) : Prop := ∀ a, (s.tries a).number ≠ none →
  s'.draw V' a = s.draw V a ∧ (s'.tries a).number ≠ none ∧ (s'.tries a).plan = (s.tries a).plan ∧
    ∀ b, s'.named ((s.tries a).plan.block b) = s.named ((s.tries a).plan.block b)
theorem runs_stay {Φ : α → Seen p → Vault p → Prop} {c : Asker p α} {s V} (h : Runs wd Q g key Φ c s V) (w : s.Wf wd Q)
    (cp : ∀ a, V.copies a = none) : Runs wd Q g key (fun _ s' V' => Stay s V s' V') c s V := by
  induction c generalizing s V with
  | ret a => exact fun _ e => ⟨rfl, e, rfl, fun _ => rfl⟩
  | draw q f ih => exact fun b => ih b (h b) w cp
  | ask x f ih =>
    refine ⟨h.1, fun r hr => ?_⟩
    have stays := draw_stays w cp h.1.1 hr
    have one (a) (e : (s.tries a).number ≠ none) : ((s.note x r.1).tries a).number ≠ none ∧ ((s.note x r.1).tries a).plan = (s.tries a).plan ∧
        ∀ b, (s.note x r.1).named ((s.tries a).plan.block b) = s.named ((s.tries a).plan.block b) := by
      cases x with
      | enter a₀ =>
        have : a ≠ a₀ := by rintro rfl; exact e h.1.1.1
        simp only [Seen.note, update_of_ne this]; exact ⟨e, trivial, fun _ => rfl⟩
      | settle a₀ =>
        by_cases z : a = a₀
        · subst z; simp only [Seen.note, update_self]; exact ⟨e, trivial, fun _ => trivial⟩
        · simp only [Seen.note, update_of_ne z]; exact ⟨e, trivial, fun _ => trivial⟩
      | block n => exact ⟨e, rfl, fun z => update_of_ne (fun e' : (s.tries a).plan.block z = n => (w.born a _ e (.inr ⟨z, rfl⟩)).1 (e' ▸ h.1.1)) ..⟩
      | _ => exact ⟨e, rfl, fun _ => rfl⟩
    exact (ih _ (h.2 r hr) (w.note h.1.1 _) (stays.1 ▸ cp)).mono fun _ s' V' t a e =>
      let ⟨t1, t2, t3, t4⟩ := t a (one a e).1
      ⟨t1.trans (stays.2 a e), t2, t3.trans (one a e).2.1, fun b => ((one a e).2.1 ▸ t4 b).trans ((one a e).2.2 b)⟩

variable (wd Q g key) in
structure Fine (s : Base p Γ) : Prop where
  inv : Inv wd Q g key s.1 s.2.1 s.2.2
  rounded : ∀ a j, s.1.tops a j ≠ none → s.1.rounds a ≠ none
variable (wd key) in
/-- What a move keeps. -/
structure Keeps (s s' : Base p Γ) : Prop extends Grows s.1 s'.1 where
  draw : ∀ a, s.1.rounds a ≠ none → s'.2.1.draw s'.2.2 a = s.2.1.draw s.2.2 a ∧ topBits wd key s' a = topBits wd key s a
theorem sceneOf_eq {B : Book p Γ} {a κ} (h : B.rounds a = some κ) : sceneOf B a = κ := by rw [sceneOf, h]; rfl
/-- The scene of the record is that of the book, up to what is named for the items. -/
theorem scene_D {B : Book p Γ} {s V} (i : Inv wd Q g key B s V) {a κ} (h : B.rounds a = some κ) : (s.scene wd key.1.2 a κ.known).D = κ.D := by
  obtain ⟨-, -, b, c, -⟩ := i.pub.rounds a κ h
  simp only [Seen.scene, b, c, Option.getD_some]

theorem Fine.step (ok : Γ.Ok) {s : Base p Γ} (f : Fine wd Q g key s) {x : Call p Γ} {o} (h : o ∈ (base wd Q g key x s).support) :
    Fine wd Q g key o.2 ∧ Keeps wd key s o.2 := by
  have run := f.inv.step ok x
  have w : Writes (topOf x) s.1 o.2.1 := leaves_law (writes_step f.inv.sound x) _ _ _ (mem_base h)
  have st : Stay s.2.1 s.2.2 o.2.2.1 o.2.2.2 := (runs_stay run f.inv.wf f.inv.exact.copies).same.2 _ (mem_base h)
  have i' : Inv wd Q g key o.2.1 o.2.2.1 o.2.2.2 := run.same.2 _ (mem_base h)
  refine ⟨⟨i', fun a j e => ?_⟩, ⟨base_requests h, w.rounds, w.tops, w.opens, w.sent⟩, fun a e => ?_⟩
  · have : s.1.rounds a ≠ none := (w.rounded a j e).elim (f.rounded a j) id
    rwa [w.rounds a this]
  · obtain ⟨κ, z⟩ := Option.ne_none_iff_exists'.1 e
    have z' := (w.rounds a e).trans z
    obtain ⟨t1, -, t3, t4⟩ := st a (f.inv.pub.rounds a κ z).2.1
    refine ⟨t1, ?_⟩
    rw [topBits, topBits, sceneOf_eq z, sceneOf_eq z', t1]
    congr 1; funext i
    simp only [Scene.top, scene_D f.inv z, scene_D i' z']
    simp only [Seen.scene, t3, t4]
theorem Fine.close {s : Base p Γ} (f : Fine wd Q g key s) (j a) : Fine wd Q g key (s.1.close j a, s.2) := ⟨f.inv.close j a, f.rounded⟩
theorem Fine.ended {s : Base p Γ} (f : Fine wd Q g key s) (j a) : Fine wd Q g key (ended s.1 a j, s.2) := ⟨(f.inv.close j a).sent _, f.rounded⟩
theorem Fine.start : Fine wd Q g key (({}, {}, {}) : Base p Γ) := ⟨.start, fun _ _ h => absurd rfl h⟩

/-! ## What shows once all honest signers have called -/
section
variable {s : Base p Γ} (f : Fine wd Q g key s) {a : Name} {r : Request p Γ} (hr : s.1.At a.1 r) (ok : Γ.Ok)
include f hr ok
theorem Fine.scene {m} (all : ∀ i ∈ Γ.honest r.crew, s.1.tops a i = some m) : ∃ κ, s.1.rounds a = some κ ∧ (s.2.1.tries a).known = κ.known ∧
    (s.1.truth a).1 = (s.2.1.scene wd key.1.2 a κ.known).top (s.2.1.draw s.2.2 a) := by
  have c := f.inv.linked.settles a r m hr all
  obtain ⟨κ, z⟩ := Option.ne_none_iff_exists'.1 (f.rounded a _ ((all _ (ok.hidden _)).trans_ne nofun))
  have e := (f.inv.pub.rounds a κ z).2.2.2.2 c
  exact ⟨κ, z, e, e ▸ f.inv.pub.top a c⟩
theorem Fine.top_true {m} (all : ∀ i ∈ Γ.honest r.crew, s.1.tops a i = some m) :
    bitsOf p (sceneOf s.1 a).D (s.1.truth a).1 = topBits wd key s a := by
  obtain ⟨κ, z, -, e⟩ := f.scene hr ok all
  rw [topBits, e, sceneOf_eq z]
theorem Fine.reads {st v} (all : ∀ i ∈ Γ.honest r.crew, s.1.opens a st i = some v) :
    s.2.1.hold ((s.2.1.tries a).plan.at st) = .read a v.chal ∧ ∀ i ∈ Γ.honest r.crew, s.1.tops a i = some v.msg := by
  obtain ⟨t, r', c, d, -⟩ := f.inv.sound.opens a st _ v (all _ (ok.hidden _))
  cases hr.unique c
  rw [f.inv.plan hr (f.inv.sound.tops _ _ (t.1.trans_ne nofun)) d]
  exact ⟨f.inv.linked.complete a r st v hr all, fun i hi => (f.inv.sound.opens a st i v (all i hi)).1.1⟩
theorem Fine.low_true {v i} {b : p.Slot} (all : ∀ i ∈ Γ.honest r.crew, s.1.opens a b i = some v) (hi : p.slot i = b) (W) :
    ((s.1.truth a).2.1 - (16 : Fq) • (sceneOf s.1 a).D) i = (trueValues key.2 W (s.2.1.draw s.2.2 a) v.chal).2.1 i := by
  obtain ⟨h1, h2⟩ := f.reads hr ok all
  obtain ⟨κ, z, e, -⟩ := f.scene hr ok h2
  rw [Plan.at_slot, ← hi] at h1
  simp only [Pi.sub_apply, f.inv.exact.low a i _ h1, e, sceneOf_eq z, trueValues, Scene.low, scene_D f.inv z, Pi.add_apply]
  ring
theorem Fine.all_true {v} (all : ∀ i ∈ Γ.honest r.crew, s.1.opens a p.slots i = some v) :
    told s.1 a (s.1.truth a).1 (s.1.truth a).2.1 (s.1.truth a).2.2 = trueValues key.2 (topBits wd key s a) (s.2.1.draw s.2.2 a) v.chal := by
  obtain ⟨h1, h2⟩ := f.reads hr ok all
  rw [Plan.at_last] at h1
  refine Prod.ext (f.top_true hr ok h2) (Prod.ext (funext fun i => ?_) (f.inv.exact.resp a _ h1))
  exact f.low_true hr ok (v := v.cut p (p.slot i)) (fun l hl => (f.inv.sound.opens a _ l v (all l hl)).1.2.2.1 _ (p.slot i).2) rfl _
end

/-! ## Terms -/
theorem term_split (C' : Finset Γ.Party) (c : Γ.Crew) (j : Γ.Party) (N : Named R) (s : Base p Γ) (a) (l : Label p) :
    term down C' c j N (values wd key k N.theta s a) l = term down C' c j {} (values wd key k 0 s a) l + term down C' c j N ({ zeta := -N.theta }, 0) l := by
  simp only [term, values]
  rw [NunatakCores.Wire.term_split c j N.toNamed, add_add_add_comm]
  congr 1
  cases l with
  | release =>
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [← map_add, ← mul_add, ← mul_add, NunatakCores.Wire.fill_zero, ← NunatakCores.Wire.fill_split, add_zero]
  | _ => exact (add_zero _).symm
theorem sum_terms (G : Given R C' ε) (hd : Down wd down) (c : Γ.Crew) (s : Base p Γ) (a) (l : Label p) :
    ∑ i ∈ Γ.honest c, term down C' c i {} (values wd key k 0 s a) l = total c key.2 k (topBits wd key s a) (s.2.1.draw s.2.2 a) l := by
  simp only [term, values, sum_add_distrib]
  rw [NunatakCores.Wire.sum_terms G.ok G.rings G.sub G.card]
  cases l with
  | release =>
    funext i
    have small : #C' < #(Γ.signers c) := by rw [G.card, G.ok.size.2]; exact G.ok.size.1
    simp only [Pi.add_apply, Finset.sum_apply, total, ← map_sum, ← mul_sum, Pi.zero_apply, NunatakCores.Wire.fill_zero,
      mul_left_comm _ (modq (joint wd (s.2.1.draw s.2.2 a)) i)]
    rw [show ∑ j ∈ Γ.honest c, R.res.weight R.atRes (Γ.signers c) j * R.res.phi R.atRes C' (R.res.x j) = 1 from
      NunatakCores.Wire.sum_factors G.rings.slots.2.1 G.sub small, mul_one]
    rcases hd with e | e
    · simp [apart, joint, e, modq, Draw.release]
    · rw [show modq (joint wd (s.2.1.draw s.2.2 a)) i * 8 = ((joint wd (s.2.1.draw s.2.2 a) i * 8 : ℤ) : Fq) by simp [modq], e]
      simp only [apart, Draw.release, Pi.sub_apply]; push_cast; ring
  | _ => exact add_eq_left.2 (sum_eq_zero fun _ _ => rfl)
theorem bitsOf_injective (D : Vec 6 Fq) : Injective (bitsOf p D) := fun w w' h => funext fun i =>
  sub_left_injective (b := (((2 ^ (p.r₂ + 5) * (D i).val + q) / (2 * q) / 2 ^ p.r₂ : ℕ) : ZMod 16))
    ((by decide : Injective fun (v : ZMod 16) (e : Fin 4) => ((v.val / 2 ^ e.val : ℕ) : ZMod 2)) (funext fun e => congrFun h (i, e)))
end NunatakCores.Plain.Wire
