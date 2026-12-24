import MoulinCores.Witness.Wire.FirstRun.Ending
import MoulinCores.Witness.Wire.Signs
import MoulinCores.Witness.Wire.Tags
import MoulinCores.Witness.Rate

/-! # Honest parties sign on the messages of the first kind -/
noncomputable section
namespace MoulinCores.Wire.First.Witness
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

namespace Run
open Wire.Witness.Run (Joint blur Passed Hashes onSteps onSteps_hash honestRun_eq map_mapM)
open Honest (ask all makeKit makeNonce makeTry topAll stage output)
variable {R : Rings p} {panel : p.Crew → Finset p.Party} {g : (z : Table R) → z.Val} {C' : Finset p.Party} {N : Counts} {key : Key} {c : p.Crew}
  {ν a₀ : Name} {H : Bytes → Out} {named : ℕ → Named R} {ε : ℝ}

/-- No stage from `k` on was opened. -/
def Upto (k : ℕ) (B : Book p) : Prop := ∀ a s j, B.opens a s j ≠ none → s < k
variable (c ν a₀) in
/-- Calls that neither open nor release. Only signers join. -/
def Early (x : Call p) : Prop := Serves c ν a₀ x ∧
  match x with | .act _ (.join j) => j ∈ p.signers c | .act _ (.open ..) | .act _ (.release ..) => False | _ => True
theorem Early.shut {x : Call p} (h : Early c ν a₀ x) (n i j κ) : x ≠ .act n (.open i j κ) := fun e => by subst e; exact h.2
theorem Tied.admits {B T W V y kp} (h : Tied panel g C' N key c ν a₀ B T W V y kp) {x : Call p} (hx : Early c ν a₀ x)
    (po : Pooled c B ∨ ∀ r ∈ B.requests, r.program = .kits) : W.Admits N x := by
  cases x with
  | act n x =>
    cases x with
    | join j =>
      intro c' e
      rw [Desk.program, h.book] at e
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rcases po with ⟨⟨q, hq, z⟩, po⟩ | po
      · rw [h.pool, Desk.program, h.book, ← e₂, crew_at h.crew (show B.At n r from hr)]
        exact ⟨by rw [show (Relay.blank B).requests[(0 : ℕ → ℕ) n]? = _ from hq, ← z, ← crew_at h.crew hq]; rfl, po j hx.2⟩
      · rw [po r (List.mem_of_getElem? hr)] at e₁; cases e₁
    | «open» | release => exact hx.2.elim
    | ask => exact hx.1.1
    | _ => trivial
  | _ => trivial
variable (panel g C' N key c ν a₀) in
def Before (k : ℕ) (s : Book p × Vault p) (t : Tally R × State R) : Prop := Rel panel g C' N key c ν a₀ s t ∧ Pooled c s.1 ∧ Upto k s.1

variable (F : Fits panel ∅ C' R ε)
include F
theorem joint_kits {α : Type} {m : Adversary p α} (hm : Part (fun x => Early c ν a₀ x ∧ ∀ r, x = .propose r → r.program = .kits) m) {s t}
    (i : Rel panel g C' N key c ν a₀ s t ∧ (∀ r ∈ s.1.requests, r.program = .kits) ∧ Upto 0 s.1) :
    Joint (fun r r' => r'.1 = r.1 ∧ Rel panel g C' N key c ν a₀ r.2 r'.2 ∧ (∀ q ∈ r.2.1.requests, q.program = .kits) ∧ Upto 0 r.2.1)
      (lawWith (onSteps H N key) m s) (lawWith (onClerk panel H g C' N key c ν named) m t) :=
  hm.joint (Rel := fun s t => Rel panel g C' N key c ν a₀ s t ∧ (∀ r ∈ s.1.requests, r.program = .kits) ∧ Upto 0 s.1) (onSteps_hash H N key)
    (onClerk_hash panel H g C' N key c ν named) (fun x ⟨_, _⟩ ⟨_, _, _, _, _⟩ hx ⟨⟨e, h⟩, k, u⟩ => by
      cases e
      refine (h.step F hx.1.1 (h.admits hx.1 (.inr k))).mono fun r r' ⟨a, b, n⟩ => ⟨a, b, ?_, by rw [Upto, n.opens hx.1.shut]; exact u⟩
      rcases n.requests with z | ⟨q, e, z⟩ <;> rw [z]
      exacts [k, List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 (hx.2 q e)⟩]) i
theorem joint_early {α : Type} {m : Adversary p α} (hm : Part (Early c ν a₀) m) {k s t} (i : Before panel g C' N key c ν a₀ k s t) :
    Joint (fun r r' => r'.1 = r.1 ∧ Before panel g C' N key c ν a₀ k r.2 r'.2)
      (lawWith (onSteps H N key) m s) (lawWith (onClerk panel H g C' N key c ν named) m t) :=
  hm.joint (onSteps_hash H N key) (onClerk_hash panel H g C' N key c ν named) (fun x ⟨_, _⟩ ⟨_, _, _, _, _⟩ hx ⟨⟨e, h⟩, po, u⟩ => by
    cases e
    exact (h.step F hx.1 (h.admits hx (.inl po))).mono fun r r' ⟨a, b, n⟩ => ⟨a, b, po.next n, by rw [Upto, n.opens hx.shut]; exact u⟩) i
/-- The openings of one round. No signer passes stage `k`, and none waits for Release. -/
theorem joint_opens {α : Type} {n i : ℕ} {m : Adversary p α} (hm : Part (fun x => ∃ j, x = .act n (.open i j (0, 0))) m) {k} (hk : k ≤ p.last) {s t}
    (h : Before panel g C' N key c ν a₀ k s t) : Joint (fun r r' => r'.1 = r.1 ∧ Before panel g C' N key c ν a₀ (k + 1) r.2 r'.2 ∧
      ∀ j a v, r.2.1.phase j a ≠ some (.releasing, v)) (lawWith (onSteps H N key) m s) (lawWith (onClerk panel H g C' N key c ν named) m t) := by
  have hs := h.1.2.sound
  refine (hm.joint (Rel := fun s t => Before panel g C' N key c ν a₀ (k + 1) s t ∧ (∀ j a v, s.1.phase j a ≠ some (.releasing, v)) ∧
      ∀ j a s' v, s.1.phase j a = some (.before s', v) → s' ≤ k) (onSteps_hash H N key) (onClerk_hash panel H g C' N key c ν named)
    (fun x ⟨B, _⟩ ⟨_, _, _, _, _⟩ ⟨j, hx⟩ ⟨⟨⟨e, h⟩, po, u⟩, nr, bf⟩ => ?one) ⟨⟨h.1, h.2.1, fun a s' j e => (h.2.2 a s' j e).trans (Nat.lt_succ_self _)⟩,
      fun j a v e => ?two, fun j a s' v e => ?three⟩).mono fun _ _ ⟨a, b, d, _⟩ => ⟨a, b, d⟩
  case one =>
    cases e; subst hx
    refine (and_left (h.step F (x := .act n (.open i j (0, 0))) ⟨trivial, nofun⟩ fun _ _ _ _ => by rw [h.pool]; rfl)
      (support_step (open_facts N B n i j (0, 0)))).mono fun r r' ⟨⟨a, b, nx⟩, f₁, f₂⟩ => ⟨a, ⟨b, po.next nx, fun a s' l e => ?_⟩,
        fun l a v e => ?_, fun l a s' v e => ?_⟩
    · exact (f₂ a s' l e).elim (u a s' l) fun ⟨v, e⟩ => Nat.lt_succ_of_le (bf l a s' v e)
    · exact (f₁ l a _ v e).elim nofun (nr l a v)
    · exact (f₁ l a _ v e).elim nofun (bf l a s' v)
  case two =>
    have := (hs.phase j a _ _ e).2.2.2.2.2.1 _ (Nat.lt_succ_self _)
    exact absurd (h.2.2 a _ j (by rw [show s.1.opens a p.last j = _ from this]; simp)) (not_lt.2 hk)
  case three =>
    rcases s' with _ | s'
    · exact Nat.zero_le _
    · have := (hs.phase j a _ _ e).2.2.2.2.1.2.2.1 _ (Nat.lt_succ_self _)
      exact h.2.2 a _ j (by rw [show s.1.opens a s' j = _ from this]; simp)
/-- The last replies, with Check. -/
theorem joint_tells {α : Type} {n i : ℕ} {m : Adversary p α} (hm : Part (fun x => ∃ j ψ D, x = .act n (.tell i j ψ D)) m) {s t}
    (h : Good panel g C' N key c ν a₀ s t) : Joint (fun r r' => r'.1 = r.1 ∧ Good panel g C' N key c ν a₀ r.2 r'.2)
      (lawWith (onSteps H N key) m s) (lawWith (onClerk panel H g C' N key c ν named) m t) :=
  hm.joint (onSteps_hash H N key) (onClerk_hash panel H g C' N key c ν named) (fun x ⟨B, V⟩ ⟨_, _, _, _, _⟩ ⟨j, ψ, D, hx⟩ ⟨⟨e, h⟩, po, su⟩ => by
    cases e; subst hx
    obtain ⟨r₀, B', e, f⟩ := tell_facts N B n i j (fun l a _ _ e => (h.sound.phase l a _ _ e).2.2.2.1) ψ D
    refine (and_left (h.step F (x := .act n (.tell i j ψ D)) ⟨trivial, nofun⟩ trivial) (P := fun r => r = (r₀, B', V)) fun r hr => by
      rw [Wire.Witness.Run.steps_eq, e, lawWith_pure, PMF.pure_map] at hr; exact (PMF.mem_support_pure_iff ..).1 hr).mono
        fun r r' ⟨⟨a, b, nx⟩, z⟩ => ⟨a, b, po.next nx, fun a' l v ph cl => ?_⟩
    subst z
    refine (f l a' v ph).elim (fun ph => nx.checked (su a' l v ph ?_)) fun t => nx.test a' l v t cl
    rw [Clean, show B'.opens = _ from nx.opens nofun] at cl; exact cl) h

omit F in
theorem stage_eq (S : Finset p.Party) (n : ℕ) : stage S n = (S.toList.mapM fun j => (fun r => (r.1, r.2.elim 0 (·.1))) <$> (·.getD (0, none)) <$>
      ask (.act n (.open 0 j (0, 0)))) >>= fun r : List (Vec 6 Fq × Fp) => all S n (.tell 0 · (r.map (·.1)).sum (r.getLastD (0, 0)).2) := by
  let π (r : Vec 6 Fq × Option (Fp × Prop × Option Dither)) : Vec 6 Fq × Fp := (r.1, r.2.elim 0 (·.1))
  have e (r : List (Vec 6 Fq × Option (Fp × Prop × Option Dither))) : (r.map π).map (·.1) = r.map (·.1) ∧
      (r.map π).getLastD (π (0, none)) = π (r.getLastD (0, none)) := ⟨List.map_map, List.getLastD_map⟩
  rw [stage]
  erw [map_mapM (fun j => (·.getD (0, none)) <$> ask (.act n (.open 0 j (0, 0)))) π, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  erw [(e r).1, (e r).2]
omit F in
theorem part_all {Q : Call p → Prop} {S : Finset p.Party} {n} {x : p.Party → Act p} (h : ∀ j ∈ S, Q (.act n (x j))) : Part Q (all S n x) :=
  .forM _ fun j hj => .drop (h j (mem_toList.1 hj)) trivial
theorem joint_stage {S : Finset p.Party} {n k : ℕ} (hk : k ≤ p.last) {s t} (h : Before panel g C' N key c ν a₀ k s t) :
    Joint (fun r r' => (k < p.last → Before panel g C' N key c ν a₀ (k + 1) r.2 r'.2) ∧ (k = p.last → Good panel g C' N key c ν a₀ r.2 r'.2))
      (lawWith (onSteps H N key) (stage S n) s) (lawWith (onClerk panel H g C' N key c ν named) (stage S n) t) := by
  rw [stage_eq, lawWith_seq, lawWith_seq]
  refine (joint_opens F (n := n) (i := 0) (Part.mapM _ fun j => by
    exact ⟨⟨j, rfl⟩, fun r => ⟨by rcases r with _ | ⟨ψ, _ | _⟩ <;> rfl, trivial⟩⟩) hk h).bind
    fun r r' ⟨e, b, nr⟩ => ?_
  rw [e]
  rcases hk.lt_or_eq with z | z
  · exact (joint_early F (part_all fun _ _ => by exact ⟨⟨trivial, nofun⟩, trivial⟩) b).mono fun _ _ x => ⟨fun _ => x.2, fun w => absurd w z.ne⟩
  · exact (joint_tells F (part_all fun j _ => ⟨j, _, _, rfl⟩) ⟨b.1, b.2.1, fun a j v e => (nr j a v e).elim⟩).mono
      fun _ _ x => ⟨fun w => absurd z w.ne, fun _ => x.2⟩
omit F in
theorem forM_succ (f : Adversary p Unit) (k : ℕ) : (List.range (k + 1)).forM (fun _ => f) = (List.range k).forM (fun _ => f) >>= fun _ => f := by
  rw [List.range_succ]
  induction List.range k with
  | nil => exact bind_pure_unit
  | cons a l ih => exact (congrArg (fun x => f >>= fun _ => x) ih).trans (LawfulMonad.bind_assoc ..).symm
theorem joint_stages {S : Finset p.Party} {n : ℕ} {s t} (h : Before panel g C' N key c ν a₀ 0 s t) (k : ℕ) (hk : k ≤ p.last) :
    let m : Adversary p Unit := (List.range k).forM fun _ => stage S n
    Joint (fun r r' => Before panel g C' N key c ν a₀ k r.2 r'.2) (lawWith (onSteps H N key) m s) (lawWith (onClerk panel H g C' N key c ν named) m t) := by
  induction k with
  | zero => exact .pure h
  | succ k ih =>
    simp only [forM_succ, lawWith_seq]
    exact (ih (by omega)).bind fun _ _ b => (joint_stage F (by omega) b).mono fun _ _ x => x.1 hk
theorem joint_output {n : ℕ} (k msg w) {s t} (h : Good panel g C' N key c ν (n, 0) s t ∨ Lost key c (n, 0) s t) :
    Joint (fun r r' => (r.1 ≠ none → r'.1 = r.1) ∧ Last r.2 r'.2) (lawWith (onSteps H N key) (output n k msg w) s)
      (lawWith (onClerk panel H g C' N key c ν named) (output n k msg w) t) := by
  rw [output, lawWith_seq, lawWith_seq, lawWith_call, lawWith_call]
  refine (ask_step F h).bind fun r r' ⟨e, i⟩ => ?_
  have hI := onSteps_hash (p := p) H N key
  have hK := onClerk_hash panel H g C' N key c ν named
  have hs (z : Vec 5 Fq) : Hashes (p := p) (do
      let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
      let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
      let σ := signature k ct c w z
      pure (if ← accepts hash 55 k.pk msg σ then some σ else none)) := by
    simp only [digest, challengeOf, accepts, verify, recompute, LawfulMonad.bind_assoc, pure_bind]
    exact fun _ _ _ _ _ _ _ _ => trivial
  obtain ⟨r, s⟩ := r; obtain ⟨r', t⟩ := r'
  rcases r with _ | _ | z
  pick_goal 3
  · obtain rfl : r' = _ := e trivial
    exact ((hs z).joint hI hK s t).mono fun _ _ ⟨e₁, e₂, e₃⟩ => ⟨fun _ => e₁.symm, e₂ ▸ e₃ ▸ i⟩
  all_goals
    refine .indep fun u hu u' hu' => ?_
    obtain rfl := mem_lawWith_pure.1 hu
    refine ⟨fun x => (x rfl).elim, ?_⟩
    rcases r' with _ | _ | z
    · rw [mem_lawWith_pure.1 hu']; exact i
    · rw [mem_lawWith_pure.1 hu']; exact i
    · obtain ⟨-, -, -, -, e₃⟩ := ((hs z).joint hI hK s t).right hu'
      exact e₃ ▸ i

theorem joint (v : Choices p) (msg : Bytes) (hN : 1 ≤ N.tests) (hu : ∑ j ∈ p.signers v.crew, v.points.unit j = 1) :
    Joint (fun r r' => (r.1.1 ≠ none → r'.1 = r.1.1) ∧ r'.2.vault = r.2 ∧ r'.2.desk.book.signed = r.1.2.signed) (honestRun H key N v msg)
      (fixed (oracles H g) (played panel C' N key (onMessages panel named v msg))) := by
  rw [honestRun_eq, onMessages, played_eq, Honest.coordinate_eq]
  refine .map _ _ ?_
  have sv {x : Call p} (h : Wire.Witness.Run.Permits v.crew (2, 0) x) (h' : ∀ r, x = .propose r → r.nonce = fun _ => (1, 0) := by exact nofun) :
    Serves v.crew (1, 0) (2, 0) x := ⟨h, h'⟩
  have start : Rel panel g C' N key v.crew (1, 0) (2, 0) ({}, {}) ({}, {}) := ⟨rfl, rfl, Ends.Held.first F.profile (Nat.zero_le _), by simp, rfl, rfl,
    ⟨fun l j _ => by cases l <;> simp [Outer.Sent, Ends.down], fun _ _ => rfl⟩, nofun,
    fun _ _ x => absurd (subset_empty.1 x) (Wire.Witness.Run.signers_nonempty F.profile _).ne_empty, nofun, empty_subset _, rfl, rfl⟩
  have host : onSteps (p := p) H N key = Honest.host H key N ∅ := by
    unfold onSteps Honest.host; congr 1 <;> funext x s <;> rcases x with x | x <;> rfl
  have keyed : ∀ r ∈ (lawWith (onSteps H N key) (ask .key) (({} : Book p), ({} : Vault p))).support, r.2.1 = { key := r.1, keyed := True } := by
    rw [lawWith_call]
    exact support_step (B := {}) (x := .key) (Φ := fun o => o.2 = { key := o.1, keyed := True }) (by
      rw [Book.step, if_neg not_false]; exact (Outer.Ends.map_iff _ _).2 fun _ => rfl)
  rw [lawWith_seq, lawWith_seq]
  refine (and_left (joint_kits F (m := ask .key) ⟨⟨⟨sv trivial, trivial⟩, nofun⟩, fun _ => ⟨rfl, trivial⟩⟩ ⟨start, by simp, nofun⟩) keyed).bind
    fun ⟨k, B, V⟩ ⟨k', t⟩ ⟨⟨e, i⟩, eB⟩ => ?_
  cases e
  obtain rfl : B = { key := k, keyed := True } := eB
  rcases k with _ | k
  · exact .pure ⟨fun _ => rfl, i.1.last⟩
  simp only [Honest.first, Honest.second, Honest.rest, forM_succ, lawWith_seq, PMF.bind_bind]
  obtain ⟨B₁, s₁, -, -, r₁, -, -, l₁⟩ := Honest.seg_makeKit (v := v) (H := H) (key := key) (N := N) (C := ∅) (k := k) (B := { key := some k, keyed := True })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (by rwa [Honest.hon, sdiff_empty])
  rw [Honest.hon, sdiff_empty] at s₁ l₁
  have pro (g : Program) : Early v.crew (1, 0) (2, 0) (.propose (Honest.req v g)) := ⟨sv rfl fun _ e => by cases e; rfl, trivial⟩
  have act {n} {x : Act p} (h : Wire.Witness.Run.Permits v.crew (2, 0) (.act n x) := by exact trivial) : Serves v.crew (1, 0) (2, 0) (.act n x) := sv h
  refine (and_left (joint_kits F (m := makeKit v (Honest.crew v)) ?_ i) (P := fun r => r.2.1 = B₁) fun r hr => ?_).bind fun r r' ⟨⟨_, i, _, u⟩, eB⟩ => ?_
  · exact (Part.drop ⟨pro _, fun _ e => by cases e; rfl⟩ (part_all fun _ hj => ⟨⟨act, hj⟩, nofun⟩)).bind fun _ =>
      .drop ⟨⟨act, trivial⟩, nofun⟩ (part_all fun _ _ => ⟨⟨act, trivial⟩, nofun⟩)
  · rw [host, s₁ V] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  have b : Before panel g C' N key v.crew (1, 0) (2, 0) 0 r.2 r'.2 := ⟨i, ⟨⟨_, by rw [Book.At, eB, r₁]; rfl, rfl⟩, fun j hj =>
    (i.2.sound.held j (.kit (0, 0)) (by rw [show (Relay.blank r.2.1).held j _ = _ from eB ▸ (l₁ j hj).2.2]; simp)).1⟩, u⟩
  have batch (n g) : Part (Early v.crew (1, 0) (2, 0)) (Honest.batch v (Honest.crew v) n g) := .drop (pro g) (part_all fun _ hj => ⟨act, hj⟩)
  refine (joint_early F (m := makeNonce v (Honest.crew v)) ((batch _ _).bind fun _ => .drop ⟨act, trivial⟩ (part_all fun _ _ => ⟨act, trivial⟩)) b).bind
    fun _ _ ⟨_, b⟩ => (joint_early F (m := makeTry v (Honest.crew v)) ((batch _ _).bind fun _ => (Part.forM _ fun _ _ => .drop ⟨act, trivial⟩ (by exact trivial)).bind
      fun _ => .drop ⟨act, trivial⟩ ((Part.mapM _ fun _ => .call ⟨act, trivial⟩ fun _ => rfl).bind fun _ => .drop ⟨act, trivial⟩
        ((part_all fun _ _ => ⟨act, trivial⟩).bind fun _ => by exact trivial))) b).bind fun _ _ ⟨_, b⟩ =>
    (joint_early F (m := topAll (Honest.crew v) 2 msg) (Part.mapM _ fun _ => .call ⟨act, trivial⟩ fun _ => rfl) b).bind fun _ _ ⟨e, b⟩ => ?_
  rw [e]
  exact (joint_early F (part_all fun _ _ => ⟨act, trivial⟩) b).bind fun _ _ ⟨_, b⟩ => (joint_stages F b _ le_rfl).bind fun _ _ b =>
    (joint_stage F le_rfl b).bind fun _ _ b => (joint_calls (Rel := fun s t => Good panel g C' N key v.crew (1, 0) (2, 0) s t ∨ Lost key v.crew (2, 0) s t)
      (fun j => .act 2 (.release 0 j)) _ (fun j hj _ _ h => release_step F hN (mem_toList.1 hj) h) (.inl (b.2 rfl))).bind fun _ _ b =>
        joint_output F _ _ _ b
end Run

theorem asOften : AsOften := fun _ _ _ _ _ _ _ _ _ v _ msg _ ok hR hC hN hu =>
  (Run.joint ⟨ok, hR, empty_subset _, hC⟩ v msg hN hu).event fun _ _ ⟨a, b, c⟩ ⟨σ, e, h⟩ => ⟨σ, (a (e ▸ nofun)).trans e, b ▸ c ▸ h⟩

theorem signsOnMessages : SignsOnMessages := fun p _ _ _ _ H _ key N v _ msg hv hR hC h5 h13 r hr => by
  obtain ⟨u, hu, a, b, c⟩ := (Run.joint ⟨hv.1, hR, empty_subset _, hC⟩ v msg hv.2.2.1 hv.2.2.2.1).right hr
  have := signsWhen p H key N v msg hv h5 h13 u hu
  simp only [b, c]
  exact ⟨this.1, fun t₁ t₂ t₃ t₄ t₅ t₆ => let ⟨e, va⟩ := this.2 t₁ t₂ t₃ t₄ t₅ t₆; ⟨(a (e ▸ nofun)).trans e, va⟩⟩

namespace Run
variable {R : Rings p} {α : Type}
/-- The code with the function `H` in place of the hash. -/
def onTables (H : Bytes → Out) (m : Code R α) : Prog (Table R) Table.Val α := m.via fun | .inl z => pure (H z) | .inr z => call z
theorem fixed_onTables (H : Bytes → Out) (g) (m : Code R α) : fixed g (onTables H m) = fixed (oracles H g) m := by
  induction m with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with x | x <;> exact ih _
theorem fixed_keeps (H : Bytes → Out) (m : Code R α) (T) :
    fixed (V := fun _ => Out) H (Prod.fst <$> m.serve (keeps Table.law) T) = lazy Table.law (onTables H m) T := by
  induction m generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ T
    · show fixed H (Prod.fst <$> (keeps Table.law (.inr x) T >>= fun r => (k r.1).serve (keeps Table.law) r.2)) = lazy _ (.ask x fun r => onTables H (k r)) T
      rw [lazy, keeps]
      cases T x with
      | none => exact congrArg (Table.law x).bind (funext fun v => ih v _)
      | some v => exact ih v T
instance (z : Table R) : Countable z.Val := match z with
  | .hash (.wrap ..) | .hash (.lock ..) | .pads (.top ..) | .pads (.stage ..) | .pads (.open ..) | .pads (.answer ..) | .hands (.pool _)
  | .hands (.kit _) | .hands (.nonce _) | .tagKeys | .blinds _ | .screens _ | .keys .. => inferInstance
end Run

theorem atRandom : AtRandom := fun p R panel ε C' N v named msg ok hR hC hN hu => by
  have no {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : lazy ν (pure False) (fun _ => none) True = 0 :=
    PMF.pure_apply_of_ne _ _ (by simp)
  have no' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : fixed g (pure False) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have h := Whole.lift (fun _ : Bytes => unif Out) (signs N v msg) (signsBy panel named C' N v msg) (pure False) (pure False) 1 0 fun H => by
    simp only [no', add_zero, one_mul, signs, signsBy, Threshold.Witness.fixed_bind, ← mean_ind_true, mean_bind]
    refine mean_mono _ fun key _ => ?_
    let c := played panel C' N key (onMessages panel named v (msg key.pub))
    have := Whole.lift Table.law (sample ((honestRun H key N v (msg key.pub)).map (·.1.1 ≠ none))) ((·.1 ≠ none) <$> Run.onTables H c)
      (pure False) (pure False) 1 0 fun g => by
      simp only [no', add_zero, one_mul, Threshold.Witness.fixed_map, Run.fixed_onTables]
      rw [show fixed g (sample _) = _ from PMF.bind_pure _, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map, mean_ind, mean_ind]
      exact (Run.joint ⟨ok, hR, empty_subset _, hC⟩ v _ hN hu).event fun _ _ ⟨a, _⟩ e => (a e).symm ▸ e
    simp only [no, add_zero, one_mul] at this
    rw [show lazy Table.law (sample _) _ = _ from PMF.bind_pure _, show (·.1 ≠ none) <$> Run.onTables H c = Run.onTables H ((·.1 ≠ none) <$> c) from
      (via_map ..).symm, ← Run.fixed_keeps, serve_map, Functor.map_map, Threshold.Witness.fixed_map, ← mean_ind_true, ← mean_ind_true, mean_map,
      mean_map] at this
    simp only [aside, Threshold.Witness.fixed_map, mean_map]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_pure ..)) (this.trans (le_of_eq (mean_congr _ fun _ _ => (mean_pure ..).symm)))
  simp only [no, add_zero, one_mul] at h
  simp only [← Common.law_eq_lazy] at h
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h

open MoulinCores.Witness (alone) in
/-- **The rate on the row 13 of 25 beside 12,** with the rings of proofs/serac.md and proofs/cores.md and all 25 holders as the panel. -/
theorem alone_rate : ∃ R : Rings alone, Ok R (fun _ => univ) (bits 252) ∧ ∃ (C' : Finset (Fin 25)) (v : Choices alone),
    #C' = 12 ∧ ∀ (named : ℕ → Named R) msg, 0.052 ≤ Pr (signsBy (fun _ => univ) named C' ⟨1, 1⟩ v msg) := by
  obtain ⟨ok, ⟨R, hR, -⟩, -⟩ := Wire.Witness.alone_rings
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 13) (by simp)
  obtain ⟨C', -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 12) (by simp)
  obtain ⟨pts, rate⟩ := MoulinCores.Witness.rateAtRows (alone, 0.052) (by simp)
  obtain ⟨s, u, b⟩ := pts ⟨S, hS⟩
  exact ⟨R, hR, C', ⟨⟨S, hS⟩, 0, 0, s, ()⟩, hC, fun named msg => (rate ⟨1, 1⟩ _ msg le_rfl le_rfl u b).trans
    (atRandom _ R _ _ C' _ _ named msg ok hR hC le_rfl u)⟩

end MoulinCores.Wire.First.Witness
