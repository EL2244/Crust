import MoulinCores.Witness.Engine.Runs.Near
import MoulinCores.Witness.Engine.Honest.Start

/-! # A state of the game on messages for given values, at the attempt of batch 2 or 3 -/
noncomputable section
namespace MoulinCores.Run.Honest.At
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Witness.Run Wire.Outer Wire.Relay SeedEngine
open MoulinCores.Honest hiding Kept Ready
open Late (Five)

/-! ## Programs -/
section Programs
variable {p : Profile} {α β σ τ : Type} (c : p.Crew) (m : ℕ)
/-- A call of a signer on the attempt, or the call for its verdict. -/
def Known (x : MoulinCores.Call p) : Prop := (∃ j ∈ p.signers c, ∃ y : Five p, x = .act m (y.act j)) ∨ Asks x
/-- The program makes such calls alone. -/
def Only : Adversary p α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only (k b) | .ask (.inl _) k => ∀ r, Only (k r) | .ask (.inr x) k => Known c m x ∧ ∀ r, Only (k r)
variable {c m}
theorem Only.bind {u : Adversary p α} {f : α → Adversary p β} (h : Only c m u) (h' : ∀ a, Only c m (f a)) : Only c m (u >>= f) := by
  induction u with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem Only.forM {ι : Type} {f : ι → Adversary p Unit} (l : List ι) (h : ∀ j ∈ l, Only c m (f j)) : Only c m (l.forM f) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j (by simp)).bind fun _ => ih fun i hi => h i (by simp [hi])
theorem Only.mapM {ι : Type} {f : ι → Adversary p α} (l : List ι) (h : ∀ j ∈ l, Only c m (f j)) : Only c m (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; trivial
  | cons j l ih => rw [List.mapM_cons]; exact (h j (by simp)).bind fun _ => (ih fun i hi => h i (by simp [hi])).bind fun _ => trivial
theorem only_second (k : Public) (msg : Bytes) : Only c m (second (p.signers c) m k msg) := by
  have all (y : Five p) : Only c m (MoulinCores.Honest.all (p.signers c) m y.act) :=
    .forM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, y, rfl⟩, fun _ => trivial⟩
  refine .bind (.mapM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, .top msg, rfl⟩, fun _ => trivial⟩) fun _ => .bind (all (.hear _)) fun _ =>
    .bind (.forM _ fun _ _ => .bind (.mapM _ fun j hj => ⟨.inl ⟨j, mem_toList.1 hj, .opens, rfl⟩, fun _ => trivial⟩) fun _ => all (.tell ..)) fun _ =>
    .bind (all .release) fun _ => ⟨.inr trivial, fun r => ?_⟩
  rcases r with _ | _ | z
  · trivial
  · trivial
  · simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact fun _ _ _ _ _ _ _ _ => trivial
theorem calm_all (S : Finset p.Party) (n) (x : p.Party → Act p) (hx : ∀ j, Permits c (m, 0) (.act n (x j))) :
    Calm c (m, 0) (MoulinCores.Honest.all S n x) :=
  .forM (f := fun j => ask (.act n (x j)) >>= fun _ => pure ()) (fun j => ⟨hx j, fun _ => ⟨rfl, trivial⟩⟩) _
theorem calm_one {x : MoulinCores.Call p} (hx : Permits c (m, 0) x) {f : Adversary p α} (hf : Calm c (m, 0) f) : Calm c (m, 0) (ask x >>= fun _ => f) :=
  ⟨hx, fun _ => ⟨rfl, hf⟩⟩
theorem calm_round (v : Choices p) (S : Finset p.Party) (n) : Calm v.crew (m, 0) (roundOn v S n) :=
  calm_one (by exact trivial) (.bind (.mapM (fun _ => .call (by exact trivial) fun _ => by exact rfl) _) fun _ =>
    calm_one (by exact trivial) (.bind (calm_all _ _ _ fun _ => by exact trivial) fun _ => by exact trivial))
theorem calm_first (v : Choices p) (S : Finset p.Party) : Calm v.crew (m, 0) (first v S) := by
  have batch (n g) : Calm v.crew (m, 0) (MoulinCores.Honest.batch v S n g) := calm_one (by exact rfl) (calm_all _ _ _ fun _ => by exact trivial)
  exact .bind (.bind (batch ..) fun _ => calm_one (by exact trivial) (calm_all _ _ _ fun _ => by exact trivial)) fun _ =>
    .bind (.bind (batch ..) fun _ => calm_one (by exact trivial) (calm_all _ _ _ fun _ => by exact trivial)) fun _ => .bind (batch ..) fun _ =>
    .bind (.forM (fun _ => calm_one (by exact trivial) (by exact trivial)) _) fun _ => calm_round v S 2
theorem fine_second (S : Finset p.Party) (k : Public) (msg : Bytes) : Fine c (m, 0) (· ≠ none) (second S m k msg) := by
  have stage : Calm c (m, 0) (MoulinCores.Honest.stage S m) := by
    let π (r : Vec 6 Fq × Option (Fp × Prop × Option Dither)) : Vec 6 Fq × Fp := (r.1, r.2.elim 0 (·.1))
    have map (f : p.Party → Adversary p _) (l : List p.Party) : l.mapM (fun j => π <$> f j) = List.map π <$> l.mapM f := by
      induction l with
      | nil => simp; rfl
      | cons j l ih => simp only [List.mapM_cons, ih, _root_.map_bind, bind_map_left, map_pure, List.map_cons]
    have := (Calm.mapM (c := c) (a₀ := (m, 0)) (f := fun j => π <$> (·.getD (0, none)) <$> ask (.act m (.open 0 j (0, 0))))
      (fun j => ⟨trivial, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) S.toList).bind fun r =>
        calm_all S m (.tell 0 · (r.map (·.1)).sum (r.getLastD (π (0, none))).2) fun _ => trivial
    have e (r : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) : (r.map π).map (·.1) = r.map (·.1) ∧
        (r.map π).getLastD (π (0, none)) = π (r.getLastD (0, none)) := ⟨List.map_map, List.getLastD_map⟩
    simp only [map, bind_map_left] at this
    unfold MoulinCores.Honest.stage
    refine cast (congrArg (Calm c (m, 0)) (congrArg _ (funext fun r => ?_))) this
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
theorem mirror_calm {a₀} (step : ∀ x s t, Permits c a₀ x → Rel s t → Joint (fun r r' => r'.1 = blur x r.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {A : Adversary p α} (h : Calm c a₀ A) {s t} (i : Rel s t) : Joint (fun r r' => Rel r.2 r'.2) (lawWith I A s) (lawWith K A t) := by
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
theorem mirror_only (step : ∀ x s t, Known c m x → Rel s t → Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (I (.inr x) s) (K (.inr x) t))
    {A : Adversary p α} (h : Only c m A) {s t} (i : Rel s t) : Joint (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith I A s) (lawWith K A t) := by
  induction A generalizing s t with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l k ih => exact (Joint.same l).bind fun b _ e => e ▸ ih b (h b) i
  | ask x k ih =>
    rcases x with x | x
    · show Joint _ ((I (.inl x) s).bind _) ((K (.inl x) t).bind _)
      rw [hI, hK, PMF.pure_bind, PMF.pure_bind]; exact ih _ (h _) i
    · exact (step x s t h.1 i).bind fun r r' ⟨e, i'⟩ => e ▸ ih r.1 (h.2 r.1) i'
end Programs

/-! ## The books at the message -/
section Books
variable {p : Profile} {H : Bytes → Out} {N : Counts} {key : Key} {k : Public} (v : Choices p) (m : ℕ) (cd : Option Name)
variable (k) in
/-- The book is ready for the attempt, and no message was sent. -/
def Fresh (B : Book p) : Prop := MoulinCores.Honest.ReadyAt v m ∅ (fun _ => cd) k B ∧
  (B.tops = (fun _ _ => none) ∧ B.opens = (fun _ _ _ => none) ∧ B.releases = fun _ _ => none) ∧ ∀ r ∈ B.requests, r.crew = v.crew
/-- All signers close the first attempt, and batch 3 takes its nonce and blocks on. -/
def carry (S : Finset p.Party) : Adversary p (List (Vec 6 Fq)) := do
  all S 2 (.close 0); ask (.propose (reqAt v fun _ => some (2, 0))); all S 3 .join
  roundOn v S 3
variable {v m cd}
theorem fresh_two {B : Book p} (h : Prepared v k ∅ B) : Fresh k v 2 none B :=
  ⟨h.ready, ⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩, fun r hr => by
    rw [h.2.1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl⟩
theorem seg_carry {B₂ : Book p} (h : Prepared v k ∅ B₂) (r₂ : Room v ∅ B₂) (hN : 2 ≤ N.tries) (hu : ∑ j ∈ hon v ∅, v.points.unit j = 1) :
    ∃ B₃, Seg H key N ∅ (carry v (hon v ∅)) B₂ B₃ (rounds v 3 (hon v ∅) fun _ => (2, 0)) ∧ Fresh k v 3 (some (2, 0)) B₃ := by
  obtain ⟨⟨k₂, sp, tops, opens, rel, ak, ts⟩, q₂, mid⟩ := h
  obtain ⟨spl, made, st, ro, en, tr, idle⟩ := r₂
  let cs : p.Slot → Option Name := fun _ => some (2, 0)
  let G (l : List (Request p)) (B : Book p) : Prop := B = { B₂ with requests := l, status := B.status, held := B.held, phase := B.phase }
  have keep {l B} (g : G l B) (s h ph) : G l { B with status := s, held := h, phase := ph } := by simp only [G]; rw [g]
  let L (s : Status) (h : Hold) (x : Loc p) : Prop := x.status 3 = s ∧ x.held (.kit (0, 0)) = some .free ∧ x.held (.nonce (1, 0)) = some h ∧
    ∀ b, x.held (.block ((2, 0), b)) = some h
  obtain ⟨B₃, i₃, s₃⟩ := Seg.forM (H := H) (key := key) (N := N) (C := ∅)
    (Inv := Round (hon v ∅) (fun _ => G B₂.requests) (L .idle (.bound (2, 0))) (L .idle .free))
    (f := fun j => ask (.act 2 (.close 0 j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v ∅).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      obtain ⟨a₁, a₂, a₃, a₄⟩ := (i.2 j hj).2 hd
      simp only [loc] at a₂ a₃ a₄
      refine ⟨B.close j (2, 0), i.next (keep i.1 _ _ _) ⟨a₁, ?_, ?_, fun b => ?_⟩
        fun l hl => loc_close B hl _, Seg.skip (a := some ()) (.quiet ?_) (.pure _ _)⟩
      · simp [loc, Book.close, Book.mark, Book.setPhase, a₂]
      · simp [loc, Book.close, Book.mark, Book.setPhase, a₃]
      · simp [loc, Book.close, Book.mark, Book.setPhase, a₄]
      · rw [step_act (k := k) (r := req v .attempts) (by rw [i.1]; exact k₂) (by rw [i.1, q₂]; rfl), Book.act])
    (B := B₂) (.start rfl fun j hj => ⟨idle j hj, (mid j hj).1, (mid j hj).2.1, (mid j hj).2.2.1⟩)
  obtain ⟨g₃, l₃⟩ := i₃.done
  let reqs := [req v .kits, req v .nonces, req v .attempts, reqAt v cs]
  have at3 {B} (g : G reqs B) : B.key = some k ∧ B.requests[3]? = some (reqAt v cs) := by rw [g]; exact ⟨k₂, rfl⟩
  obtain ⟨B₄, i₄, s₄⟩ := Seg.forM (H := H) (key := key) (N := N) (C := ∅)
    (Inv := Round (hon v ∅) (fun _ => G reqs) (L .idle .free) (L .joined (.locked 3)))
    (f := fun j => ask (.act 3 (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v ∅).toList []
    (fun d j rest B e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      have := (i.2 j hj).2 hd
      have q : B.requests = reqs := by rw [i.1]
      refine ⟨_, ?_, seg_join' (k := k) (r := reqAt v cs) ⟨rfl, rfl⟩ (at3 i.1).1 (at3 i.1).2 hj this.1 fun y h => ?_⟩
      · refine i.next (keep i.1 _ _ _) ?_ fun l hl => by rw [loc_setStatus _ hl, loc_mark _ hl]
        refine ⟨by simp [loc, Book.setStatus], by simpa [loc, Book.setStatus, Book.mark, carries_at] using this.2.1,
          by simp [loc, Book.setStatus, Book.mark, carries_at], fun b => ?_⟩
        simp only [loc, Book.setStatus, Book.mark, update_self]
        exact if_pos ((carries_at _).2 (.inr ⟨b, _, rfl, rfl⟩))
      · rcases (carries_at y).1 h with rfl | ⟨b, a, c, rfl⟩
        · exact ⟨this.2.2.1, req v .nonces, by rw [q]; rfl, rfl, fun _ _ => rfl⟩
        · obtain rfl : (2, 0) = a := Option.some.inj c
          exact ⟨this.2.2.2 b, req v .attempts, by rw [q]; rfl, rfl, fun _ _ => rfl⟩)
    (B := { B₃ with requests := B₃.requests ++ [reqAt v cs] }) (.start (by simp only [G]; rw [g₃, q₂]; rfl) l₃)
  obtain ⟨g₄, l₄⟩ := i₄.done
  obtain ⟨B₆, s₆, g₆, l₆⟩ := seg_roundAt (H := H) (key := key) (N := N) (C := ∅) (k := k) (n := 3) (cs := cs) (B₀ := B₄) (by simp)
    (at3 g₄).1 (at3 g₄).2 (by rw [g₄]; exact sp) (by rw [g₄]; exact spl) (fun b => by rw [g₄]; exact made b)
    (by rw [g₄]; exact st) (by rw [g₄]; exact ro) (by rw [g₄]; exact en) (by rw [g₄]; show B₂.tries < _; omega) hu
    fun j hj => ⟨(l₄ j hj).1, (l₄ j hj).2.1, (l₄ j hj).2.2.1, fun b a e => by obtain rfl : (2, 0) = a := Option.some.inj e; exact (l₄ j hj).2.2.2 b⟩
  obtain ⟨⟨k1, -, k3, k4, k5, k6, k7⟩, k8, -⟩ := g₆
  rw [forM_pure] at s₃ s₄
  have t₆ : B₆.tops = fun _ _ => none := by rw [k3, g₄]; exact tops
  have o₆ : B₆.opens = fun _ _ _ => none := by rw [k4, g₄]; exact opens
  have r₆ : B₆.releases = fun _ _ => none := by rw [k5, g₄]; exact rel
  refine ⟨B₆, s₃.skip ((seg_propose _ _).skip (s₄.skip s₆)), ⟨⟨k1.trans (at3 g₄).1, by rw [k8, g₄]; exact ⟨rfl, rfl⟩,
    fun _ _ => by rw [o₆], by rw [r₆], by rw [k6, g₄]; simp [ak], by rw [k7, g₄]; exact ts⟩,
    by rw [t₆], fun j hj => ⟨⟨(l₆ j hj).2.1, fun b _ => (l₆ j hj).2.2.1 b, fun _ => (l₆ j hj).1⟩, (l₆ j hj).2.2.2⟩⟩, ⟨t₆, o₆, r₆⟩, fun r hr => ?_⟩
  rw [k8, g₄] at hr
  simp only [reqs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl
/-- A calm program leads to such a book. -/
theorem exists_fresh (ok : p.Ok) (hm : m = 2 ∧ cd = none ∧ 1 ≤ N.tries ∨ m = 3 ∧ cd = some (2, 0) ∧ 2 ≤ N.tries)
    (hu : ∑ j ∈ hon v ∅, v.points.unit j = 1) : ∃ (A : Adversary p (List (Vec 6 Fq))) (B : Book p) (g : OnVault p (List (Vec 6 Fq))),
      Calm v.crew (m, 0) A ∧ Seg H key N ∅ A { key := some k, keyed := True } B g ∧ Fresh k v m cd B := by
  obtain ⟨B₁, ⟨h₁, r₁⟩, s₁⟩ := seg_first (H := H) (key := key) (k := k) (N := N) hu (hon_nonempty (v := v) (C := ∅) ok (Nat.zero_le _))
    (by omega)
  rcases hm with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, t⟩
  · exact ⟨_, B₁, _, calm_first v _, s₁, fresh_two h₁⟩
  · obtain ⟨B₃, s₃, f₃⟩ := seg_carry (H := H) (key := key) h₁ r₁ t hu
    exact ⟨_, B₃, _, (calm_first v _).bind fun _ => (calm_all _ _ _ fun _ => by exact trivial).bind fun _ =>
      calm_one (by exact rfl) ((calm_all _ _ _ fun _ => by exact trivial).bind fun _ => calm_round v _ 3), s₁.bind fun _ => s₃, f₃⟩
end Books

/-! ## A state of the game on messages for given values -/
section Start
variable {p : Profile} {R : Rings p} {C' : Finset p.Party} {N : Counts} {key : Key} {ε : ℝ} {m : ℕ} {cd : Option Name}
/-- The desk at the message, with the points `h` named for all values. -/
def deskOf (m : ℕ) (h : R.Holds) (B : Book p) (lead : High) : Desk R :=
  { book := B, named := fun _ => some fun _ => h, lead := update 0 (m, 0) lead }
theorem exists_start (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (ok : p.Ok) (hR : R.Ok ε) (hC : #C' = p.f)
    (hm : m = 2 ∧ cd = none ∧ 1 ≤ N.tries ∨ m = 3 ∧ cd = some (2, 0) ∧ 2 ≤ N.tries) (t' : 1 ≤ N.tests)
    (hu : ∑ j ∈ hon v ∅, v.points.unit j = 1) (ht : KeyTest key.2.1) (h : R.Holds) :
    ∃ (B : Book p) (V₀ : Vault p) (y₀ : Name → p.Party → Vec 5 Fq), Fresh key.pub v m cd B ∧ B.signed = [] ∧
      ∀ (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (lead : High), (∀ a, a ≠ (m, 0) → V.tries a = V₀.tries a ∧ y a = y₀ a) →
        (V.tries (m, 0)).plan.honest = hon v ∅ → (V.tries (m, 0)).plan.nonce = (1, 0) →
        (V.tries (m, 0)).entered = hon v ∅ → modq (V.tries (m, 0)).noise.1 = ∑ j ∈ hon v ∅, y (m, 0) j →
        (∀ j ∉ hon v ∅, y (m, 0) j = 0) →
        Tied g C' N key v.crew (m, 0) B { lead := update 0 (m, 0) lead } (deskOf m h B lead) V y := by
  have ne := hon_nonempty (v := v) (C := ∅) ok (Nat.zero_le _)
  obtain ⟨A, B₁, gv, calm, s₁, h₁⟩ := exists_fresh (H := H) (key := key) (k := key.pub) (v := v) ok hm hu
  have same : onSteps H N key = MoulinCores.Honest.host (p := p) H key N ∅ := by
    unfold onSteps MoulinCores.Honest.host
    congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
  have j := mirror_calm (Rel := Rel g C' N key v.crew (m, 0)) (onSteps_hash H N key) (onClerk_hash H g C' N key v.crew (fun _ => default) fun _ _ => (0, default, 0))
    (fun _ ⟨_, _⟩ ⟨_, _, _, _⟩ hx ⟨e, h⟩ => by cases e; exact h.step ok hR hC t' hx) (calm_one (x := .key) (by exact trivial) calm)
    (s := ({}, {})) (t := ({}, {}, {}, 0))
    ⟨rfl, rfl, Kept.first ok (Nat.zero_le _), by simp, rfl, ⟨fun l j => by cases l <;> simp [Sent], fun _ => rfl⟩,
      fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok _).ne_empty, nofun, empty_subset _⟩
  obtain ⟨r', hr'⟩ := PMF.support_nonempty (lawWith (onClerk H g C' N key v.crew (fun _ => default) fun _ _ => (0, default, 0))
    (ask .key >>= fun _ => A) ({}, {}, {}, 0))
  obtain ⟨r, hr, -, tied⟩ := j.right hr'
  have eB : r.2.1 = B₁ := by
    rw [same, lawWith_seq, det_key ht] at hr
    replace hr := PMF.pure_bind _ _ ▸ hr
    rw [s₁] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl
  have k := tied.kept
  have eW := tied.book
  rw [eB] at eW
  obtain ⟨⟨⟨q₁, rq, q₂, q₆, -, -⟩, q₇, loc⟩, ⟨q₃, q₄, q₅⟩, crew⟩ := h₁
  refine ⟨blank { B₁ with signed := [] }, r'.2.2.2.1, r'.2.2.2.2, ⟨⟨⟨q₁, rq, q₂, q₆, Set.notMem_empty _, rfl⟩, q₇, loc⟩, ⟨q₃, q₄, q₅⟩, crew⟩, rfl,
    fun V y lead a₀ a₁ a₂ a₃ a₄ a₅ => ?_⟩
  obtain ⟨⟨s, snd, lnk, msk⟩, keyed, active, -, -, -, -, fresh, plans, unused, full, -, -⟩ := k
  rw [eW] at snd lnk msk keyed active fresh plans unused full
  have atm : (blank B₁).At m (reqAt v fun _ => cd) := rq.1
  obtain ⟨j₀, hj₀⟩ := ne
  have ro : (m, 0) ∈ B₁.rounded := (snd.passed j₀ m (snd.phase j₀ _ _ _ (loc j₀ hj₀).2).1).2 0 _ ⟨atm, rfl, Nat.one_pos⟩
  have en : B₁.entered (m, 0) = hon v ∅ := full _ ro _ atm
  refine ⟨rfl, ⟨⟨s, { snd with signed := fun a r m x z => ?_ }, { lnk with }, { msk with }⟩, keyed, active, fun _ _ _ => ⟨nofun, nofun⟩,
      fun a j u e => by simp [deskOf, q₅] at e, fun a j u e => by simp [deskOf, q₄] at e, fun a j e => by simp [deskOf, q₃] at e, fresh,
      fun a ha => ?_, fun a j hj => ?_, full, ⟨fun a => by simp [deskOf, q₅], by simp [deskOf]⟩, fun _ => rfl, rfl, rfl⟩,
    crew, rfl, ⟨fun l j => by cases l <;> simp [Sent, deskOf, q₃, q₄, q₅], fun _ => rfl⟩,
    fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok _).ne_empty, nofun, empty_subset _⟩
  · obtain ⟨l, hl⟩ := Reader.exists_honest ok (C := ∅) (Nat.zero_le _) r
    simpa [deskOf, q₃] using z l hl
  · by_cases e : a = (m, 0)
    · subst e
      exact ⟨_, ⟨atm, rfl, Nat.one_pos⟩, a₁, a₂, a₃.trans en.symm, a₄.trans (by rw [← en]; rfl)⟩
    · rw [(a₀ a e).1, (a₀ a e).2]; exact plans a ha
  · by_cases e : a = (m, 0)
    · subst e; exact a₅ j (en ▸ hj)
    · rw [(a₀ a e).2]; exact unused a j hj
end Start

end MoulinCores.Run.Honest.At
