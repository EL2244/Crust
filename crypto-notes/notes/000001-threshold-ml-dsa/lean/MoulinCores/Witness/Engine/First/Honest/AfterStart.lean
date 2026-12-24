import MoulinCores.Witness.Wire.FirstSigns
import MoulinCores.Witness.Engine.Honest.Start

/-! # The first kind: a state of the game on messages for given values, and the run from the message on -/
noncomputable section
namespace MoulinCores.Run.First.Honest.Late
open Common Common.KeyOnly Finset Function Classical Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends
open Wire (Rings)
open Wire.Relay (blank)
open Wire.Witness.Run (Joint onSteps onSteps_hash signers_nonempty Permits)
open MoulinCores.Honest (ask all makeKit makeNonce makeTry topAll stage output second first hon crew req Prepared)
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {g : (z : Table R) → z.Val} {C' : Finset p.Party} {N : Counts} {key : Key}
  {c : p.Crew} {H : Bytes → Out} {named : ℕ → Named R} {ε : ℝ}

theorem same_host : onSteps (p := p) H N key = MoulinCores.Honest.host H key N ∅ := by
  unfold onSteps MoulinCores.Honest.host; congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
theorem serves {n} {x : Act p} (h : Permits c (2, 0) (.act n x) := by exact trivial) : Serves c (1, 0) (2, 0) (.act n x) := ⟨h, nofun⟩

/-- From the message on, the clerk gives the output of the ideal steps. -/
theorem joint_second (F : Fits panel ∅ C' R ε) (hN : 1 ≤ N.tests) (k : Public) (msg : Bytes) {s t} (b : Before panel g C' N key c (1, 0) (2, 0) 0 s t) :
    Joint (fun r r' => (r.1 ≠ none → r'.1 = r.1) ∧ Last r.2 r'.2) (lawWith (onSteps H N key) (second (p.signers c) 2 k msg) s)
      (lawWith (onClerk panel H g C' N key c (1, 0) named) (second (p.signers c) 2 k msg) t) := by
  simp only [second, MoulinCores.Honest.rest, forM_succ, lawWith_seq, PMF.bind_bind]
  refine (joint_early F (m := topAll (p.signers c) 2 msg) (Part.mapM _ fun _ => .call ⟨serves, trivial⟩ fun _ => rfl) b).bind fun _ _ ⟨e, b⟩ => ?_
  rw [e]
  exact (joint_early F (part_all fun _ _ => ⟨serves, trivial⟩) b).bind fun _ _ ⟨_, b⟩ => (joint_stages F b _ le_rfl).bind fun _ _ b =>
    (joint_stage F le_rfl b).bind fun _ _ b => (joint_calls (Rel := fun s t => Wire.First.Witness.Run.Good panel g C' N key c (1, 0) (2, 0) s t ∨ Lost key c (2, 0) s t)
      (fun j => .act 2 (.release 0 j)) _ (fun j hj _ _ h => release_step F hN (mem_toList.1 hj) h) (.inl (b.2 rfl))).bind fun _ _ b =>
        joint_output F _ _ _ b

/-- The batches of an honest run on messages end in a state that is tied. -/
theorem joint_first (F : Fits panel ∅ C' R ε) (v : Choices p) (hu : ∑ j ∈ p.signers v.crew, v.points.unit j = 1) (ht : KeyTest key.2.1) :
    Joint (fun r r' => Before panel g C' N key v.crew (1, 0) (2, 0) 0 r.2 r'.2)
      (lawWith (onSteps H N key) (ask .key >>= fun _ => first v (crew v)) ({}, {}))
      (lawWith (onClerk panel H g C' N key v.crew (1, 0) named) (ask .key >>= fun _ => first v (crew v)) ({}, {})) := by
  have start : Rel panel g C' N key v.crew (1, 0) (2, 0) ({}, {}) ({}, {}) := ⟨rfl, rfl, Held.first F.profile (Nat.zero_le _), by simp, rfl, rfl,
    ⟨fun l j _ => by cases l <;> simp [Wire.Outer.Sent, Wire.First.Ends.down], fun _ _ => rfl⟩, nofun,
    fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty F.profile _).ne_empty, nofun, empty_subset _, rfl, rfl⟩
  have keyed : ∀ r ∈ (lawWith (onSteps H N key) (ask .key) (({} : Book p), ({} : Vault p))).support, r.2.1 = { key := some key.pub, keyed := True } := by
    intro r hr
    rw [same_host, MoulinCores.Honest.det_key ht] at hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
  rw [lawWith_seq, lawWith_seq]
  refine (and_left (joint_kits F (m := ask .key) ⟨⟨⟨⟨trivial, nofun⟩, trivial⟩, nofun⟩, fun _ => ⟨rfl, trivial⟩⟩ ⟨start, by simp, nofun⟩) keyed).bind
    fun ⟨k, B, V⟩ ⟨k', t⟩ ⟨⟨_, i⟩, eB⟩ => ?_
  obtain rfl : B = { key := some key.pub, keyed := True } := eB
  simp only [first, lawWith_seq]
  obtain ⟨B₁, s₁, -, -, r₁, -, -, l₁⟩ := MoulinCores.Honest.seg_makeKit (v := v) (H := H) (key := key) (N := N) (C := ∅) (k := key.pub)
    (B := { key := some key.pub, keyed := True }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (by rwa [hon, sdiff_empty])
  rw [hon, sdiff_empty] at s₁ l₁
  have pro (g : Program) : Early v.crew (1, 0) (2, 0) (.propose (req v g)) := ⟨⟨rfl, fun _ e => by cases e; rfl⟩, trivial⟩
  refine (and_left (joint_kits F (m := makeKit v (crew v)) ?_ i) (P := fun r => r.2.1 = B₁) fun r hr => ?_).bind fun r r' ⟨⟨_, i, _, u⟩, eB⟩ => ?_
  · exact (Part.drop ⟨pro _, fun _ e => by cases e; rfl⟩ (part_all fun _ hj => ⟨⟨serves, hj⟩, nofun⟩)).bind fun _ =>
      .drop ⟨⟨serves, trivial⟩, nofun⟩ (part_all fun _ _ => ⟨⟨serves, trivial⟩, nofun⟩)
  · rw [same_host, s₁ V] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  have b : Before panel g C' N key v.crew (1, 0) (2, 0) 0 r.2 r'.2 := ⟨i, ⟨⟨_, by rw [Book.At, eB, r₁]; rfl, rfl⟩, fun j hj =>
    (i.2.sound.held j (.kit (0, 0)) (by rw [show (blank r.2.1).held j _ = _ from eB ▸ (l₁ j hj).2.2]; simp)).1⟩, u⟩
  have batch (n g) : Part (Early v.crew (1, 0) (2, 0)) (MoulinCores.Honest.batch v (crew v) n g) := .drop (pro g) (part_all fun _ hj => ⟨serves, hj⟩)
  exact (joint_early F (m := makeNonce v (crew v)) ((batch _ _).bind fun _ => .drop ⟨serves, trivial⟩ (part_all fun _ _ => ⟨serves, trivial⟩)) b).bind
    fun _ _ ⟨_, b⟩ => (joint_early F (m := makeTry v (crew v)) ((batch _ _).bind fun _ => (Part.forM _ fun _ _ => .drop ⟨serves, trivial⟩ (by exact trivial)).bind
      fun _ => .drop ⟨serves, trivial⟩ ((Part.mapM _ fun _ => .call ⟨serves, trivial⟩ fun _ => rfl).bind fun _ => .drop ⟨serves, trivial⟩
        ((part_all fun _ _ => ⟨serves, trivial⟩).bind fun _ => by exact trivial))) b).mono fun _ _ h => h.2

/-- The desk at the message, with the named points `m`. -/
def deskOf (m : Named R) (B : Book p) (lead : High) : Desk R := { book := B, named := fun _ => some fun _ => m, lead := update 0 (2, 0) lead }
theorem exists_start (m : Named R) (H : Bytes → Out) (g : (z : Table R) → z.Val) (v : Choices p) (F : Fits panel ∅ C' R ε) (t : 1 ≤ N.tries)
    (hu : ∑ j ∈ hon v ∅, v.points.unit j = 1) (ht : KeyTest key.2.1) : ∃ B : Book p, Prepared v key.pub ∅ B ∧ B.signed = [] ∧
      (.kit (0, 0) ∈ B.made ∧ .nonce (1, 0) ∈ B.made) ∧
      ∀ (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (lead : High), (V.tries (2, 0)).plan.honest = hon v ∅ → (V.tries (2, 0)).plan.nonce = (1, 0) →
        (V.tries (2, 0)).entered = hon v ∅ → modq (V.tries (2, 0)).noise.1 = ∑ j ∈ hon v ∅, y (2, 0) j →
        (∀ a j, ¬ (a = (2, 0) ∧ j ∈ hon v ∅) → y a j = 0) →
        Before panel g C' N key v.crew (1, 0) (2, 0) 0 (B, V) ({ lead := update 0 (2, 0) lead }, ⟨deskOf m B lead, V, y, 0⟩) := by
  have ok := F.profile
  have S : hon v ∅ = crew v := sdiff_empty
  have ne := MoulinCores.Honest.hon_nonempty (v := v) (C := ∅) ok (Nat.zero_le _)
  obtain ⟨B₁, ⟨h₁, -⟩, s₁⟩ := MoulinCores.Honest.seg_first (H := H) (key := key) (k := key.pub) (N := N) hu ne t
  obtain ⟨r', hr'⟩ := PMF.support_nonempty (lawWith (onClerk panel H g C' N key v.crew (1, 0) fun _ => m) (ask .key >>= fun _ => first v (crew v)) ({}, {}))
  obtain ⟨r, hr, ⟨-, tied⟩, po, -⟩ := (joint_first (H := H) F v (by rwa [S] at hu) ht).right hr'
  have eB : r.2.1 = B₁ := by
    rw [same_host, lawWith_seq, MoulinCores.Honest.det_key ht] at hr
    replace hr := PMF.pure_bind _ _ ▸ hr
    rw [← S, s₁] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rfl
  have k := tied.held.kept
  have cr := tied.held.crews
  have eW := tied.book
  have pl := tied.pool
  rw [eB] at eW po
  obtain ⟨⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩, rq, loc⟩ := h₁
  obtain ⟨⟨s, snd, lnk, msk⟩, keyed, active, -, -, -, -, fresh, plans, -, full, -, -⟩ := k
  simp only [base] at snd lnk msk keyed active fresh plans full
  rw [eW] at snd lnk msk keyed active fresh plans full cr
  rw [pl] at cr
  obtain ⟨j₀, hj₀⟩ := ne
  refine ⟨blank { B₁ with signed := [] }, ⟨⟨q₁, q₂, q₃, q₄, q₅, rfl, rfl⟩, rq, loc⟩, rfl,
    ⟨(snd.held j₀ _ (by rw [show (blank B₁).held j₀ _ = _ from (loc j₀ hj₀).1]; simp)).2,
      (snd.held j₀ _ (by rw [show (blank B₁).held j₀ _ = _ from (loc j₀ hj₀).2.1]; simp)).2⟩, fun V y lead a₁ a₂ a₃ a₄ a₅ => ?_⟩
  have at2 : (blank B₁).At 2 (req v .attempts) := by rw [Book.At, rq]; rfl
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
  refine ⟨⟨rfl, rfl, ⟨⟨⟨s, { snd with signed := fun a r m x z => ?_ }, { lnk with }, { msk with }⟩, keyed, active, fun _ _ _ => ⟨nofun, nofun⟩,
      fun _ _ _ _ => nofun, fun a j u e => by simp [deskOf, base, q₄] at e, fun a j e => by simp [deskOf, base, q₃] at e, fresh,
      fun a ha => ?_, fun a j hj => a₅ a j ?_, full, ⟨fun a => by simp [deskOf, base, q₅], by simp [deskOf, base]⟩, fun _ => rfl, rfl, rfl⟩,
      fun a a' j w w' e => by simp [deskOf, q₄] at e, fun a j u r e => by simp [deskOf, q₄] at e, cr⟩,
    fun r hr => ?_, rfl, rfl, ⟨fun l j _ => by cases l <;> simp [Wire.Outer.Sent, Wire.First.Ends.down, deskOf, q₃, q₄, q₅], fun _ _ => rfl⟩,
    fun a j u e => by simp [q₄] at e, fun _ _ x => absurd (subset_empty.1 x) (signers_nonempty ok _).ne_empty, nofun, empty_subset _, rfl, rfl⟩,
    po, fun a s j e => by simp [q₄] at e⟩
  · obtain ⟨l, hl⟩ := Reader.exists_honest ok (C := ∅) (Nat.zero_le _) r
    simpa [deskOf, base, q₃] using z l hl
  · obtain rfl := only a ha
    exact ⟨_, ⟨at2, rfl, Nat.one_pos⟩, a₁, a₂, a₃.trans en.symm, a₄.trans (by rw [← en]; rfl)⟩
  · rintro ⟨rfl, x⟩; exact hj (en ▸ x)
  · change r ∈ B₁.requests at hr
    rw [rq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end MoulinCores.Run.First.Honest.Late
