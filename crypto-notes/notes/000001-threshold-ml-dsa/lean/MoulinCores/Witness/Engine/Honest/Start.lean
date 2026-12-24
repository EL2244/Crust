import MoulinCores.Witness.Engine.Honest.Near

/-! # The calls after the message, and a state of the game on messages for given values -/
noncomputable section
namespace MoulinCores.Run.Honest.Late
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Witness.Run Wire.Outer Wire.Relay SeedEngine
open MoulinCores.Honest (second first ask hon)

/-! ## Programs -/
section Programs
variable {p : Profile} {α β σ τ : Type} (c : p.Crew)
/-- A call of a signer on the attempt, or the call for its verdict. -/
def Known (x : MoulinCores.Call p) : Prop := (∃ j ∈ p.signers c, ∃ y : Five p, x = .act 2 (y.act j)) ∨ Asks x
/-- The program makes such calls alone. -/
def Only : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only (k b) | .ask (.inl _) k => ∀ r, Only (k r) | .ask (.inr x) k => Known c x ∧ ∀ r, Only (k r)
variable {c}
theorem Only.bind {m : Adversary p α} {f : α → Adversary p β} (h : Only c m) (h' : ∀ a, Only c (f a)) : Only c (m >>= f) := by
  induction m with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Only.forM {ι : Type} {f : ι → Adversary p Unit} (l : List ι) (h : ∀ j ∈ l, Only c (f j)) : Only c (l.forM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j (by simp)).bind fun _ => ih fun i hi => h i (by simp [hi])
theorem Only.mapM {ι : Type} {f : ι → Adversary p α} (l : List ι) (h : ∀ j ∈ l, Only c (f j)) : Only c (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j (by simp)).bind fun _ => (ih fun i hi => h i (by simp [hi])).bind fun _ => trivial
theorem only_second (k : Public) (msg : Bytes) : Only c (second (p.signers c) 2 k msg) := by
  have all (y : Five p) : Only c (MoulinCores.Honest.all (p.signers c) 2 y.act) :=
    .forM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, y, rfl⟩, fun _ => trivial⟩
  refine .bind (.mapM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, .top msg, rfl⟩, fun _ => trivial⟩) fun _ => .bind (all (.hear _)) fun _ =>
    .bind (.forM _ fun _ _ => .bind (.mapM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, .opens, rfl⟩, fun _ => trivial⟩) fun _ => all (.tell ..)) fun _ =>
    .bind (all .release) fun _ => ⟨.inr trivial, fun r => ?_⟩
  rcases r with _ | _ | z
  · trivial
  · trivial
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact fun _ _ _ _ _ _ _ _ => trivial
theorem calm_all (S : Finset p.Party) (n) (x : p.Party → Act p) (hx : ∀ j, Permits c (2, 0) (.act n (x j))) :
    Calm c (2, 0) (MoulinCores.Honest.all S n x) :=
  .forM (f := fun j => ask (.act n (x j)) >>= fun _ => pure ()) (fun j => ⟨hx j, fun _ => ⟨rfl, trivial⟩⟩) _
theorem calm_one {x : MoulinCores.Call p} (hx : Permits c (2, 0) x) {f : Adversary p α} (hf : Calm c (2, 0) f) : Calm c (2, 0) (ask x >>= fun _ => f) :=
  ⟨hx, fun _ => ⟨rfl, hf⟩⟩
theorem calm_first (v : Choices p) (S : Finset p.Party) : Calm v.crew (2, 0) (ask .key >>= fun _ => first v S) := by
  have batch (n g) : Calm v.crew (2, 0) (MoulinCores.Honest.batch v S n g) := calm_one (by exact rfl) (calm_all _ _ _ fun _ => by exact trivial)
  refine calm_one (by exact trivial) (.bind (.bind (batch ..) fun _ => calm_one (by exact trivial) (calm_all _ _ _ fun _ => by exact trivial)) fun _ =>
    .bind (.bind (batch ..) fun _ => calm_one (by exact trivial) (calm_all _ _ _ fun _ => by exact trivial)) fun _ => .bind (batch ..) fun _ =>
    .bind (.forM (fun _ => calm_one (by exact trivial) (by exact trivial)) _) fun _ => calm_one (by exact trivial) (.bind (.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _) fun _ =>
    calm_one (by exact trivial) (.bind (calm_all _ _ _ fun _ => by exact trivial) fun _ => by exact trivial)))
theorem fine_second (S : Finset p.Party) (k : Public) (msg : Bytes) : Fine c (2, 0) (· ≠ none) (second S 2 k msg) := by
  have stage : Calm c (2, 0) (MoulinCores.Honest.stage S 2) := by
    let π (r : Vec 6 Fq × Option (Fp × Prop × Option Dither)) : Vec 6 Fq × Fp := (r.1, r.2.elim 0 (·.1))
    have map (f : p.Party → Adversary p _) (l : List p.Party) : l.mapM (fun j => π <$> f j) = List.map π <$> l.mapM f := by
      induction l with
      | nil => simp; rfl
      | cons j l ih => simp only [List.mapM_cons, ih, _root_.map_bind, bind_map_left, map_pure, List.map_cons]
    have := (Calm.mapM (c := c) (a₀ := (2, 0)) (f := fun j => π <$> (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0))))
      (fun j => ⟨trivial, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) S.toList).bind fun r =>
        calm_all S 2 (.tell 0 · (r.map (·.1)).sum (r.getLastD (π (0, none))).2) fun _ => trivial
    have e (r : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) : (r.map π).map (·.1) = r.map (·.1) ∧
        (r.map π).getLastD (π (0, none)) = π (r.getLastD (0, none)) := ⟨List.map_map, List.getLastD_map⟩
    simp only [map, bind_map_left] at this
    unfold MoulinCores.Honest.stage
    refine cast (congrArg (Calm c (2, 0)) (congrArg _ (funext fun r => ?_))) this
    erw [(e r).1, (e r).2]
  refine (Calm.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _).fine fun w => (calm_all _ _ _ fun _ => by exact trivial).fine fun _ =>
    (Calm.forM (fun _ => stage) _).fine fun _ => (calm_all _ _ _ fun _ => by exact rfl).fine fun _ => .inr ⟨trivial, fun r => ?_, fun r hr => ?_⟩
  · rcases r with _ | _ | z
    · trivial
    · trivial
    · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
      exact fun _ _ _ _ _ _ _ _ => trivial
  · rcases r with _ | _ | z
    exacts [⟨none, rfl, not_not.2 rfl⟩, ⟨none, rfl, not_not.2 rfl⟩, (hr trivial).elim]

variable {I : (x : Bytes ⊕ MoulinCores.Call p) → σ → PMF (Two (fun _ => Out) MoulinCores.Call.Reply x × σ)}
  {K : (x : Bytes ⊕ MoulinCores.Call p) → τ → PMF (Two (fun _ => Out) MoulinCores.Call.Reply x × τ)} {H : Bytes → Out} {Rel : σ → τ → Prop}
  (hI : ∀ z s, I (.inl z) s = .pure (H z, s)) (hK : ∀ z t, K (.inl z) t = .pure (H z, t))
include hI hK
theorem mirror_calm (step : ∀ x s t, Permits c (2, 0) x → Rel s t → Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {A : Adversary p α} (h : Calm c (2, 0) A) {s t} (i : Rel s t) : Joint (fun r r' => Rel r.2 r'.2) (lawWith I A s) (lawWith K A t) := by
  induction A generalizing s t with
  | ret a => exact .pure i
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b) i
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _) i
    · refine (step x s t h.1 i).bind fun r r' ⟨e, i'⟩ => ?_
      have := ih r.1 (h.2 r.1).2 i'
      rw [e, ← (h.2 r.1).1]; exact this
theorem mirror_only (step : ∀ x s t, Known c x → Rel s t → Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {A : Adversary p α} (h : Only c A) {s t} (i : Rel s t) : Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith I A s) (lawWith K A t) := by
  induction A generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b) i
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _) i
    · exact (step x s t h.1 i).bind fun r r' ⟨e, i'⟩ => e ▸ ih r.1 (h.2 r.1) i'
end Programs

/-! ## A state of the game on messages for given values -/
section Start
variable {p : Profile} {R : Rings p} {C' : Finset p.Party} {N : Counts} {key : Key} {ε : ℝ}
/-- The desk at the message, with the slots and named points `h`. -/
def deskOf (h : R.Holds) (B : Book p) (lead : High) : Desk R := { book := B, named := fun _ => some fun _ => h, lead := update 0 (2, 0) lead }
theorem exists_start (h₀ : R.Holds) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f) (t : 1 ≤ N.tries) (t' : 1 ≤ N.tests)
    (hu : ∑ j ∈ hon v ∅, v.points.unit j = 1) (ht : KeyTest key.2.1) : ∃ B : Book p, MoulinCores.Honest.Prepared v key.pub ∅ B ∧ B.signed = [] ∧
      ∀ (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (lead : High), (V.tries (2, 0)).plan.honest = hon v ∅ → (V.tries (2, 0)).plan.nonce = (1, 0) →
        (V.tries (2, 0)).entered = hon v ∅ → modq (V.tries (2, 0)).noise.1 = ∑ j ∈ hon v ∅, y (2, 0) j →
        (∀ a j, ¬ (a = (2, 0) ∧ j ∈ hon v ∅) → y a j = 0) →
        Tied g C' N key v.crew (2, 0) B { lead := update 0 (2, 0) lead } (deskOf h₀ B lead) V y := by
  have ne := MoulinCores.Honest.hon_nonempty (v := v) (C := ∅) ok (Nat.zero_le _)
  obtain ⟨B₁, ⟨h₁, -⟩, s₁⟩ := MoulinCores.Honest.seg_first (H := H) (key := key) (k := key.pub) (N := N) hu ne t
  have same : onSteps H N key = MoulinCores.Honest.host (p := p) H key N ∅ := by
    unfold onSteps MoulinCores.Honest.host
    congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
  have j := mirror_calm (Rel := Rel g C' N key v.crew (2, 0)) (onSteps_hash H N key) (onClerk_hash H g C' N key v.crew (fun _ => default) fun _ _ => (0, default, 0))
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR hC t' hx) (calm_first v (hon v ∅)) (s := ({}, {})) (t := ({}, {}, {}, 0))
    ⟨rfl, rfl, Kept.first ok (Nat.zero_le _), by simp, rfl, ⟨fun l j => by cases l <;> simp [Sent], fun _ => rfl⟩,
      fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok _).ne_empty, nofun, empty_subset _⟩
  obtain ⟨r', hr'⟩ := PMF.support_nonempty (lawWith (onClerk H g C' N key v.crew (fun _ => default) fun _ _ => (0, default, 0))
    (ask .key >>= fun _ => first v (hon v ∅)) ({}, {}, {}, 0))
  obtain ⟨r, hr, -, tied⟩ := j.right hr'
  have eB : r.2.1 = B₁ := by
    rw [same, lawWith_seq, MoulinCores.Honest.det_key ht] at hr
    replace hr := PMF.pure_bind _ _ ▸ hr
    rw [s₁] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl
  have k := tied.kept
  have eW := tied.book
  rw [eB] at eW
  obtain ⟨⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩, rq, loc⟩ := h₁
  refine ⟨blank { B₁ with signed := [] }, ⟨⟨q₁, q₂, q₃, q₄, q₅, rfl, rfl⟩, rq, loc⟩, rfl, fun V y lead a₁ a₂ a₃ a₄ a₅ => ?_⟩
  obtain ⟨⟨s, snd, lnk, msk⟩, keyed, active, -, -, -, -, fresh, plans, -, full, -, -⟩ := k
  rw [eW] at snd lnk msk keyed active fresh plans full
  have at2 : (blank B₁).At 2 (MoulinCores.Honest.req v .attempts) := by rw [Book.At, rq]; rfl
  obtain ⟨j₀, hj₀⟩ := ne
  have ro : (2, 0) ∈ B₁.rounded := (snd.passed j₀ 2 (snd.phase j₀ _ _ _ (loc j₀ hj₀).2.2.2).1).2 0 _ ⟨at2, rfl, Nat.one_pos⟩
  have en : B₁.entered (2, 0) = hon v ∅ := full _ ro _ at2
  have only (a) (ha : a ∈ B₁.started) : a = (2, 0) := by
    obtain ⟨r, ⟨x, y, z⟩, -⟩ := plans a ha
    rw [Book.At, rq] at x
    obtain ⟨n, i⟩ := a
    rcases n with _ | _ | _ | n <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq, reduceCtorEq] at x
    · subst x; cases y
    · subst x; cases y
    · subst x; exact Prod.ext rfl (Nat.lt_one_iff.1 z)
  refine ⟨rfl, ⟨⟨s, { snd with signed := fun a r m x z => ?_ }, { lnk with }, { msk with }⟩, keyed, active, fun _ _ _ => ⟨nofun, nofun⟩,
      fun a j u e => by simp [deskOf, q₅] at e, fun a j u e => by simp [deskOf, q₄] at e, fun a j e => by simp [deskOf, q₃] at e, fresh,
      fun a ha => ?_, fun a j hj => a₅ a j ?_, full, ⟨fun a => by simp [deskOf, q₅], by simp [deskOf]⟩, fun _ => rfl, rfl, rfl⟩,
    fun r hr => ?_, rfl, ⟨fun l j => by cases l <;> simp [Sent, deskOf, q₃, q₄, q₅], fun _ => rfl⟩,
    fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok _).ne_empty, nofun, empty_subset _⟩
  · obtain ⟨l, hl⟩ := Reader.exists_honest ok (C := ∅) (Nat.zero_le _) r
    simpa [deskOf, q₃] using z l hl
  · obtain rfl := only a ha
    exact ⟨_, ⟨at2, rfl, Nat.one_pos⟩, a₁, a₂, a₃.trans en.symm, a₄.trans (by rw [← en]; rfl)⟩
  · rintro ⟨rfl, x⟩; exact hj (en ▸ x)
  · change r ∈ B₁.requests at hr
    rw [rq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
end Start

end MoulinCores.Run.Honest.Late
