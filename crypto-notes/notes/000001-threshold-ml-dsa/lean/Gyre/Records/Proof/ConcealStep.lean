import Gyre.Records.Proof.ConcealWalk
import Gyre.Records.Proof.InvHost
/-! # Shifting hidden keys: the moves -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key}
  {m m' : Mem p π} {P : Pocket p π → Prop} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def Shift.proc (δ : Shift p π) (x : Proc p π) : Proc p π := x.members.elim x fun M => δ.at (x.job, M.1) x
/-- An encapsulation of a dealer in the shifted run. One to a spare key stays. -/
def Shift.wire (δ : Shift p π) (z : Seeds p.N π) (ek : π.kem.EK) (w : Bool × π.kem.CT × Key) : Bool × π.kem.CT × Key :=
  (w.1, if w.1 then w.2 else δ.lift z ek w.2)
def Shift.state (δ : Shift p π) (s : State p π) : State p π := { s with procs := s.procs.map δ.proc }
theorem Shift.set {s : State p π} {n : ℕ} {y : Proc p π} {M job} (h : y.members = some M) (j : y.job = job) :
    (δ.state s).procs.set n (δ.at (job, M.1) y) = (s.procs.set n y).map δ.proc := by
  simp only [Shift.state, List.map_set, Shift.proc, h, j, Option.elim]
/-- Equal replies, or a disclosure of a shifted key, and shifted states. -/
def Shift.After (δ : Shift p π) (tells : Prop) (r r' : Sent p π × State p π) : Prop :=
  (r'.1 = r.1 ∨ (tells ∧ r.1.keys ≠ [] ∧ r'.1.keys ≠ [])) ∧ r'.2 = δ.state r.2
theorem ite_state {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : State p π} (e : c' ↔ c) (h : c → a' = δ.state a) (h' : b' = δ.state b) :
    (if c' then a' else b') = δ.state (if c then a else b) := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.2 k), h k]
  · rw [if_neg k, if_neg (mt e.1 k), h']
namespace Sim₂
local notation "S" => Sim₂ δ z keys m m'
theorem step {s : State p π} {n x M} (hM : x.members = some M) (f : Fit δ z keys (x.job, M.1) x)
    (out : ∀ i ∉ p.C, ∀ y ∈ s.dealer (x.job, M.1) i, ∀ l, drawn keys (x.job, M.1) i l = some (y.2.out l))
    (hC : ∀ l ∈ p.C, (x.own.bind (·.wires l)).isSome → δ.D (x.job, M.1) x.party l = 0) (sl : Slots z s.seeds) (mv) :
    S (Good (readerAt z keys 1 m) enc s) (step enc Γ H E n x (x.job, M.1) M.2 mv s)
      (step enc Γ H E n (δ.at (x.job, M.1) x) (x.job, M.1) M.2 mv (δ.state s))
      (δ.After (mv.tells ∧ ∃ l, δ.D (x.job, M.1) x.party l ≠ 0)) := by
  have same {o t P} : S P (Pure.pure (o, s)) (Pure.pure (o, δ.state s)) (δ.After t) := pure ⟨.inl rfl, rfl⟩
  have put {y : Proc p π} (h : y.members = some M) (j : y.job = x.job) (d f k) :
      (⟨(δ.state s).procs.set n (δ.at (x.job, M.1) y), d, f, k⟩ : State p π) = δ.state ⟨s.procs.set n y, d, f, k⟩ := by
    rw [Shift.set h j]; rfl
  have put₁ {b c d e g h k} : δ.state ⟨s.procs.set n ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins, x.own, x.mine, x.objected,
      x.keys, b, c, d, e⟩, g, h, k⟩ = ⟨(δ.state s).procs.set n (δ.at (x.job, M.1) ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins,
      x.own, x.mine, x.objected, x.keys, b, c, d, e⟩), g, h, k⟩ := (put (by exact hM) (by rfl) _ _ _).symm
  unfold Records.step
  rw [show place Γ H E (δ.state s) (δ.at (x.job, M.1) x) = place Γ H E s x from rfl]
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · next l t =>
    rw [show (δ.at (x.job, M.1) x).own = x.own from rfl]
    cases hw : x.own.bind _ with
    | none => exact same
    | some w =>
      refine signedBy.bind (P' := fun a _ => (a → l ∈ p.C) ∧ True) (fun t a u g r => ⟨fun h => by_contra fun hl =>
        f.honest (g.signed l (.objection _ x.party) (r.signedBy h hl)), trivial⟩) fun a _ e => know fun hl => ?_
      subst e
      refine ite (fun _ => same) fun ha => ?_
      have : (δ.at (x.job, M.1) x).out l = x.out l := by simp [Shift.at, hC l (hl (not_not.1 ha)) (by rw [hw]; rfl)]
      rw [this]
      exact (mask_spare.map (Q' := Eq) fun _ _ e => by rw [e]).any fun _ _ e => pure ⟨.inl (by subst e; rfl), rfl⟩
  · exact ite (fun _ => sign.map fun _ _ e => ⟨.inl (by rw [e]), rfl⟩) fun _ => same
  · exact ite (fun _ => same) fun _ => (tagsOn f _).map fun _ _ e => ⟨.inl (by rw [e]), by dsimp only; exact (Eq.trans (by rfl) put₁.symm)⟩
  · refine (valid f _ _).map fun A _ e => ?_
    subst e
    by_cases h : Claim.vote ∈ x.said ∧ x.job.com.T ≤ (insert x.party A).card
    · rw [if_pos h, if_pos (by exact h)]
      refine ⟨?_, rfl⟩
      by_cases h0 : ∃ l, δ.D (x.job, M.1) x.party l ≠ 0
      · have := x.party.pos
        exact .inr ⟨⟨rfl, h0⟩, by simp; omega, by simp; omega⟩
      · push Not at h0
        exact .inl (by simp [Shift.at, h0])
    · rw [if_neg h, if_neg (by exact h)]; exact ⟨.inl rfl, rfl⟩
  · refine ite (fun _ => same) fun _ => ?_
    refine bind (P' := fun y _ => x.Keeps y.2 ∧ True) (test f out _ _ _ _) (fun _ _ _ _ r => ⟨r.leaves (test_keeps enc x ..), trivial⟩)
      fun y y' e => know fun k => pure ⟨.inl e.1, ?_⟩
    dsimp only; rw [e.2]; exact put (k.members.trans hM) k.job _ _ _
  · rw [show (δ.at (x.job, M.1) x).halted = x.halted from rfl, show (δ.at (x.job, M.1) x).script = x.script from rfl,
      show (δ.at (x.job, M.1) x).job = x.job from rfl]
    split
    · next V _ hV =>
      split
      · refine ite (fun hg => (mapM _ fun i hi => ?_).map fun _ _ e => ⟨.inl (by rw [e]), rfl⟩) fun _ => same
        split
        · next G hG => exact ite (fun _ => part f fun j hj => f.script V hV j ((hg.2 i (List.mem_range.1 hi) G hG).1 hj)) fun _ => pure rfl
        · exact pure rfl
      · refine pure ⟨.inl rfl, ?_⟩; dsimp only; split; exacts [(Eq.trans (by rfl) put₁.symm), rfl]
      · exact coin.map fun _ _ e => ⟨.inl rfl, by subst e; exact (Eq.trans (by rfl) put₁.symm)⟩
      · exact (tagsOn f _).map fun _ _ e => ⟨.inl (by rw [e]), by dsimp only; exact (Eq.trans (by rfl) put₁.symm)⟩
      · refine (valid f _ _).map fun A _ e => ⟨.inl rfl, ?_⟩
        subst e; exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) rfl
      · exact pure ⟨.inl rfl, (Eq.trans (by rfl) put₁.symm)⟩
      · refine (tagsOn f _).any fun _ _ e => pure ⟨.inl (by rw [e]), ?_⟩
        exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) (Eq.trans (by rfl) put₁.symm)
      · split
        · next old R r hj =>
          have tk (j) : R.keys j = (x.job, M.1).1.taker j := by rw [hj]; rfl
          refine (reach (x := x) sl).any ?_
          rintro (_ | links) _ ⟨rfl, e⟩
          · exact same
          · simp only [tk] at e ⊢
            exact (hand (x := x) (e links rfl)).any fun _ _ e => pure ⟨.inl e.symm, Eq.trans (by rfl) put₁.symm⟩
        · refine (pure (Q := Eq) rfl).any fun _ _ e => pure ⟨.inl (by rw [e]), ?_⟩
          exact ite_state Iff.rfl (fun _ => (Eq.trans (by rfl) put₁.symm)) (Eq.trans (by rfl) put₁.symm)
      · refine (valid f _ _).any fun A _ e => pure ⟨.inl rfl, ?_⟩
        subst e
        refine ite_state Iff.rfl (fun _ => ?_) rfl
        split <;> exact (Eq.trans (by rfl) put₁.symm)
      · exact same
    · exact same
theorem checkList {σ n x M e a b c} (sl : Slots z σ) : S P (checkList enc σ n x M e a b c) (checkList enc σ n x M e a b c) fun r r' =>
    r' = r.map (fun links l => (links l).map (δ.wire z (x.job.record.keys l))) ∧
      ∀ links ∈ r, ∀ l, ∀ w ∈ links l, w.1 = false → δ.Plain z (x.job.record.keys l) w.2 := by
  refine (eachAny fun i => by cases M i; exacts [pure rfl, signedBy]).any fun ok _ h => (eachAny fun _ => signedBy).any fun ob _ h' => ?_
  subst h h'
  refine any (each (Q := fun l (a b : Option (π.kem.CT × Key)) => b = a.map (fun c => (δ.wire z (x.job.record.keys l) (decide (ob l), c)).2) ∧
    ∀ c ∈ a, ¬ ob l → δ.Plain z (x.job.record.keys l) c) (fun _ _ _ _ _ _ => trivial) fun l => ite (fun h => pure (by simp [Shift.wire, h]))
      fun h => ite (fun _ => (linkTo sl).mono (fun _ => id) fun _ _ e => ⟨by simpa [Shift.wire, h] using e.1, fun c hc _ => e.2 c hc⟩)
        fun _ => pure ⟨rfl, nofun⟩) fun lk lk' h => pure ?_
  obtain rfl : lk' = _ := funext fun l => (h l).1
  simp only [Option.isSome_map]
  split
  · refine ⟨congrArg some (funext fun l => ?_), fun _ k l w hw h0 => ?_⟩
    · dsimp only
      cases (M l).filter _ <;> cases lk l <;> rfl
    · cases k
      obtain ⟨_, -, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact (h l).2 c hc (by simpa using h0)
  · exact ⟨rfl, nofun⟩
theorem rest {x : Proc p π} {M e links co k} (own : ∀ l, drawn keys (x.job, M) x.party l = some (k l)) (idle : ∀ i, x.keys i = none)
    (hC : ∀ l ∈ p.C ∩ x.job.com.members, δ.D (x.job, M) x.party l = 0) (h : Linked z x M links)
    (pl : ∀ l, ∀ w ∈ links l, w.1 = false → δ.Plain z (x.job.record.keys l) w.2) :
    S P (dealRest enc x M e links co k) (dealRest enc x M e (fun l => (links l).map (δ.wire z (x.job.record.keys l))) co
      fun l => k l + δ.D (x.job, M) x.party l) fun r r' => r'.1 = r.1 ∧ r'.2 = δ.at (x.job, M) r.2 := by
  unfold dealRest
  dsimp only
  refine any (eachAny fun l => kappa (k := k l) (l := l) (.inr (own l))) fun κ _ h1 => ?_
  refine any (eachAny fun l => (stream (k := k l) (l := l) (.inr (own l))).map fun _ _ e => by rw [e]) fun v _ h2 => ?_
  subst h1 h2
  unfold publish masked
  dsimp only
  refine any (eachAny fun l => ?_) fun w _ h3 => ?_
  · cases hl : links l with
    | none => exact pure rfl
    | some c =>
      obtain ⟨c1, c2, c3⟩ := c
      by_cases hc : l ∈ p.C
      · have h0 := hC l (Finset.mem_inter.2 ⟨hc, h.listed.1 l ((h.each l).1.2 (by rw [hl]; rfl)).1⟩)
        simp only [Option.map_some, Option.elim, h0, add_zero]
        cases c1
        · exact ((mask_any (y := (c2, c3)) (pl l _ hl rfl) h0).map (Q' := Eq) fun _ _ e => by rw [e]).map fun _ _ e => by rw [e]; rfl
        · exact (mask_spare.map (Q' := Eq) fun _ _ e => by rw [e]).map fun _ _ e => by rw [e]; rfl
      · obtain ⟨rfl, a⟩ := (h.each l).2 _ hl hc
        simp only [Option.map_some, Option.elim, Shift.wire, Bool.false_eq_true, if_false, lift_link a]
        exact ((mask_link (sid := (x.job, M)) a).map (Q' := Eq) fun _ _ e => by rw [e]; abel).map fun _ _ e => by rw [e]
  · subst h3
    refine any deal fun γ _ h4 => ?_
    subst h4
    refine sign.any fun σ _ h5 => pure ⟨by rw [h5], ?_⟩
    simp only [Shift.at, idle, Option.map_none]
    congr 1
    exact funext idle
theorem drive {s : State p π} {mv : Move p π} (hk : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none)
    (f : ∀ x ∈ s.procs[mv.proc]?, ∀ M ∈ x.members, Fit δ z keys (x.job, M.1) x ∧
      ∀ l ∈ p.C, (x.own.bind (·.wires l)).isSome → δ.D (x.job, M.1) x.party l = 0) (sl : Slots z s.seeds)
    (out : ∀ sid, ∀ i ∉ p.C, ∀ y ∈ s.dealer sid i, ∀ l, drawn keys sid i l = some (y.2.out l)) :
    S (Good (readerAt z keys 1 m) enc s) (drive enc Γ H E mv s) (drive enc Γ H E mv (δ.state s))
      (δ.After (mv.tells ∧ ∃ x ∈ s.procs[mv.proc]?, ∃ M ∈ x.members, ∃ l, δ.D (x.job, M.1) x.party l ≠ 0)) := by
  have g : (δ.state s).procs[mv.proc]? = (s.procs[mv.proc]?).map δ.proc := List.getElem?_map
  by_cases st : mv.Steps
  · rw [drive_steps enc Γ H E st, drive_steps enc Γ H E st, g]
    cases hx : s.procs[mv.proc]? with
    | none => exact pure ⟨.inl rfl, rfl⟩
    | some x =>
      cases hM : x.members with
      | none => simp only [Option.map_some, Shift.proc, hM, Option.elim]; exact pure ⟨.inl rfl, rfl⟩
      | some M =>
        simp only [Option.map_some, Shift.proc, hM, Option.elim, show (δ.at (x.job, M.1) x).members = some M from hM]
        exact (step hM (f x hx M hM).1 (out _) (f x hx M hM).2 sl mv).mono (fun _ => id) fun _ _ h =>
          ⟨h.1.imp_right fun h => ⟨⟨h.1.1, x, rfl, M, hM, h.1.2⟩, h.2⟩, h.2⟩
  cases mv with
  | enrol => exact enrol.map fun _ _ _ => ⟨.inl rfl, rfl⟩
  | draw i u =>
    rw [drive_draw, drive_draw, show (δ.state s).seeds = s.seeds from rfl]
    split
    · exact key.any fun _ _ e => by subst e; exact sign.any fun _ _ e => pure ⟨.inl (by rw [e]), rfl⟩
    · exact pure ⟨.inl rfl, rfl⟩
  | start i job links =>
    rw [drive_start, drive_start, show (δ.state s).seeds = s.seeds from rfl, show (δ.state s).procs.length = s.procs.length from List.length_map _]
    cases s.seeds.slot _ with
    | none => exact pure ⟨.inl rfl, rfl⟩
    | some b =>
      refine any (Q := Eq) (by cases job.fresh; exacts [pure rfl, checkRecord]) fun _ _ e => ?_
      subst e
      refine ite' Iff.rfl (fun _ => (closed _).any fun _ _ e => ?_) fun _ => pure ⟨.inl rfl, rfl⟩
      subst e
      exact sign.any fun _ _ e => pure ⟨.inl (by rw [e]), by simp [Shift.state, Shift.proc]⟩
  | receive j sid V links gifts =>
    rw [drive_receive, drive_receive]
    refine (arrive sl).map fun o _ e => ?_
    subst e
    obtain ⟨job, M⟩ := sid
    rcases o with _ | got
    · exact ⟨.inl rfl, rfl⟩
    cases job <;> simp only [settle]
    · exact ⟨.inl rfl, rfl⟩
    · exact ⟨.inl rfl, rfl⟩
    · cases Reshare.pick _ _ _ <;> exact ⟨.inl rfl, rfl⟩
  | deal n M e a b =>
    have : s.procs[n]? = none := hk.resolve_left fun h => h rfl
    simp only [Move.proc] at g
    simp only [drive_deal, g, this, Option.map_none]
    exact pure ⟨.inl rfl, rfl⟩
  | status n =>
    simp only [Records.drive, Move.proc] at g ⊢
    simp only [g]
    cases s.procs[n]? with
    | none => exact pure ⟨.inl rfl, rfl⟩
    | some x => exact pure ⟨.inl (by cases h : x.members <;> simp [Shift.proc, h, Shift.at, Shift.state]), rfl⟩
  | _ => exact (st trivial).elim
end Sim₂
end Gyre.Records
