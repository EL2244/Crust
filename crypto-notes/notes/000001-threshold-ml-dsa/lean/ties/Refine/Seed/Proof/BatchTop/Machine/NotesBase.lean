import Refine.Seed.Proof.BatchTop.Machine.Reading

/-! # Posts and contexts of one round, on each side -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

open _root_.Refine.Seed.Batch.Proof (Unjoined joinsAfter second runAfter fourth)

variable {st : setup.Setup} {G : Given st}

section Bodies
variable {T : Posts} {Nm : Names st} {y : Y G} {known : List (Part F (τ G))} {m n : Member F (τ G)} {j : F}
theorem joined_valid {H H' : Calls} (e : H'.S.kemValid = H.S.kemValid) {A J} (h : Joined H A J) : Joined H' A J :=
  ⟨h.1, fun l k hk => e ▸ h.2 l k hk⟩
theorem bodyA_strip (Nm : Names st) (ho : n.out = m.out) {s : Step} (hs : s.noted ∨ n.squares = m.squares) (l : F)
    {x x' : Log.Message} (hx : strip x = strip x') : bodyA T y n j s l x = bodyA T y m j s l x' :=
  (body_is (Nm := Nm) (K := []) (μ := n) (J := fun _ => none) (ρ := 0) (jk := fun _ => none) (sk := 0) (m := n)
    (u := bare n) rfl rfl (.inr rfl) l rfl).symm.trans (body_is (u := bare n) rfl ho hs l hx)
theorem read_body (Nm : Names st) (s l x) :
    (bodyOf (reading y.2.2.1 T known m) st (proc G j) (bare m) s l x).1 = bodyA T y m j s l x :=
  body_is (Nm := Nm) (K := known) (μ := m) (J := fun _ => none) (ρ := 0) (jk := fun _ => none) (sk := 0) (m := m)
    (u := bare m) rfl rfl (.inr rfl) l rfl
theorem got_body (Nm : Names st) (s l x) :
    (gotUp y.2.2.1 T known m j s l x).1 = bodyUp y.2.2.1 x.id l (bodyA T y m j s l x) := by
  rw [← read_body (known := known) Nm]
  unfold gotUp
  dsimp only
  split
  · rfl
  · split <;> rename_i e <;> first | exact e.symm | rfl
theorem ctxDown_congr (ho : n.out = m.out) : ctxDown Nm n = ctxDown Nm m := funext fun k => by
  cases k <;> simp only [ctxDown, ho]
theorem bodyA_join (x : Log.Message) (l : F) :
    (x.body.length = 1568 ∧ bodyA T y m j .join l x = .join x.body) ∨ bodyA T y m j .join l x = .malformed .join x.id := by
  simp only [bodyA, bodyOf]
  split
  · exact .inl ⟨‹_ ∧ _›.1, rfl⟩
  · exact .inr rfl
theorem bodyA_reveal (x : Log.Message) (l : F) :
    (∃ u, bodyA T y m j .reveal l x = .reveal u) ∨ bodyA T y m j .reveal l x = .malformed .reveal x.id := by
  simp only [bodyA, bodyOf]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl
theorem bodyA_deal (x : Log.Message) (l : F) :
    (∃ d, bodyA T y m j .deal l x = .deal d ∧ Canon y.2.2.1 (committee st \ m.out) l d) ∨
      bodyA T y m j .deal l x = .malformed .deal x.id := by
  simp only [bodyA, bodyOf]
  split
  · refine .inl ⟨_, rfl, fun i hi => ?_, fun κ u hu => funext fun _ => if_neg hu⟩
    simp only [Batch.digestsOf, Session.digestsOf, if_neg hi, reading, partIn, partUp, true_or, if_true]
  · exact .inr rfl
end Bodies

namespace Setting
variable {S : Setting G}

theorem dn_seen {n : Member F (τ G)} (h2 : n.out = S.m.out) {s : Step} (hs : s.noted ∨ n.squares = S.m.squares) (l : F) :
    (S.dn n).seen s l = (n.seen s l).bind fun u => (S.t.first s l <|> S.P s l).map fun x =>
      (ctxDown S.Nm S.m u.1, bodyA S.T S.y S.m S.j s l x) := by
  simp only [dn, down, read_body S.Nm, ctxDown_congr h2, fun x => bodyA_strip (T := S.T) (y := S.y) (j := S.j) S.Nm h2 hs l
    (x := x) rfl]
theorem d_seen (s l) : S.d.seen s l = (S.m.seen s l).bind fun u => (S.t.first s l).map fun x =>
    (ctxDown S.Nm S.m u.1, bodyA S.T S.y S.m S.j s l x) := by
  simp only [d, down, read_body S.Nm]
theorem activeA {a : Member F (types st)} (h : a.out = S.m.out) : active S.qA a = S.A :=
  (Batch.Proof.active_planOf ..).trans (by rw [activeOf, h])
theorem activeB {n : Member F (τ G)} (h : n.out = S.m.out) : active S.q n = S.A := (q_active n).trans (by rw [h])
theorem mem_parties {l : F} (h : l ∈ S.A) : l ∈ parties st := List.mem_toFinset.1 (mem_sdiff.1 h).1

/-- The posts under the round's contexts. -/
theorem under_one (s l) : (under S.i (S.K s)).1 s l = (S.P s l).map (gotUp S.h S.T S.g.known S.m S.j s l) := by
  simp only [under, i, inboxOf, inbox, inboxAt, P, K]
  cases postAt _ _ _ _ _ _ _ _ _ s l <;> simp
theorem underA_one (s l) : (under S.iA (S.KA s)).1 s l = (S.PA s l).map (bodyOf S.H st S.π S.d s l) := by
  simp only [under, iA, Batch.inboxOf, Batch.inboxAt, PA, KA]
  cases postOf _ _ _ _ _ _ _ s l <;> simp
theorem under_two {s l x} (h : S.P s l = some x) :
    (∃ b ∈ (under S.i (S.K s)).2 s l, (gotUp S.h S.T S.g.known S.m S.j s l x).1 ≠ b) ↔
      x.twice ∨ ∃ u ∈ S.t.first s l, u.id ≠ x.id := by
  have ne : (0 : Key) ≠ 1 := fun e => by cases congrFun e 0
  simp only [under, i, inboxOf, inbox, inboxAt]
  rw [show postAt _ _ _ _ _ _ _ _ _ s l = some x from h]
  by_cases c : x.twice ∨ ∃ u ∈ S.t.first s l, u.id ≠ x.id
  · simp only [Option.filter_some, c, decide_true, if_true, Option.map_some, iff_true]
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i e; rw [e]; exact fun k => ne (Body.malformed.inj k).2
    · assumption
  · simp only [Option.filter_some, c, decide_false, iff_false]
    simp
theorem underA_two {s l x} (h : S.PA s l = some x) :
    (∃ b ∈ (under S.iA (S.KA s)).2 s l, (bodyOf S.H st S.π S.d s l x).1 ≠ b) ↔
      x.twice ∨ ∃ u ∈ S.t.first s l, u.id ≠ x.id := by
  have ne : (0 : Dig) ≠ 1 := fun e => by cases congrFun e 0
  simp only [under, iA, Batch.inboxOf, Batch.inboxAt]
  rw [show postOf _ _ _ _ _ _ _ s l = some x from h]
  by_cases c : x.twice ∨ ∃ u ∈ S.t.first s l, u.id ≠ x.id
  · simp only [Option.filter_some, c, decide_true, if_true, Option.map_some, iff_true]
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i e; rw [e]; exact fun k => ne (Body.malformed.inj k).2
    · assumption
  · simp only [Option.filter_some, c, decide_false, iff_false]
    simp
theorem bodyA_of {s l} {x x' : Log.Message} (hx : strip x = strip x') :
    (bodyOf S.H st S.π S.d s l x).1 = bodyA S.T S.y S.m S.j s l x' :=
  let ⟨_, e⟩ := S.H_eq; body_is (u := S.d) e rfl (.inr rfl) l hx
theorem K_early (h : S.m.last ≠ some .reveal) (s) : S.K s = context S.q S.m s := if_pos h
theorem KA_early (h : S.m.last ≠ some .reveal) (s) : S.KA s = context S.qA S.d s := if_pos h
/-- The contexts under which the game's member reads beside the seeds. -/
theorem K_reveal (hl : S.m.last = some .reveal) :
    S.K .join = .name (nameOf S.q S.m) ∧ S.K .decide = .name (nameOf S.q S.m) ∧ S.K .reveal = .name (nameOf S.q S.m) ∧
    S.K .deal = runAfter S.q S.m S.i ∧ S.K .state = runAfter S.q S.m S.i ∧
    S.K .spread = .counted (recorded S.q (catchUp S.q S.m S.i)) ∧
    S.K .gather = .counted (recorded S.q (catchUp S.q S.m S.i)) := by
  let I := inboxAt S.h S.T S.Nm S.vk S.g.known S.m S.t S.j S.b
  have ic : ∀ {K K' : Step → Ctx (τ G)} {s}, K s = K' s → (I K).1 s = (I K').1 s := fun h => by simp only [I, inboxAt, h]
  have ei : S.i = I S.K := rfl
  obtain ⟨a, d, e, -⟩ := Batch.Proof.catchUp_shape S.q S.m (I (context S.q S.m))
  have eK : ∀ s, S.K s = if s = .spread ∨ s = .gather then .counted (recorded S.q (catchUp S.q S.m (I
      (context S.q (catchUp S.q S.m (I (context S.q S.m))))))) else
      context S.q (catchUp S.q S.m (I (context S.q S.m))) s := fun s => if_neg (not_not.2 hl)
  rw [e] at eK
  rw [ei]
  have k1 : S.K .join = .name (nameOf S.q S.m) := (eK _).trans (if_neg (by simp))
  have j1 : ∀ K' : Step → Ctx (τ G), K' .join = .name (nameOf S.q S.m) → (I S.K).1 .join = (I K').1 .join :=
    fun K' h => ic (k1.trans h.symm)
  have j2 := (Batch.Proof.joins_congr S.q S.m (j1 (context S.q S.m) rfl)).2
  have k2 : S.K .deal = context S.q { S.m with joins := joinsAfter S.q S.m (I (context S.q S.m)), seen := a, twice := d }
    .deal := (eK _).trans (if_neg (by simp))
  have r1 := Batch.Proof.recorded_catchUp S.q S.m (j1 (context S.q
    { S.m with joins := joinsAfter S.q S.m (I (context S.q S.m)), seen := a, twice := d }) rfl) (ic k2)
  refine ⟨k1, (eK _).trans (if_neg (by simp)), (eK _).trans (if_neg (by simp)), ?_, (eK _).trans ((if_neg (by simp)).trans ?_),
    (eK _).trans ((if_pos (.inl rfl)).trans (by rw [r1])), (eK _).trans ((if_pos (.inr rfl)).trans (by rw [r1]))⟩
  · rw [k2, runAfter, j2]; rfl
  · rw [runAfter, j2]; rfl
theorem KA_reveal (hl : S.m.last = some .reveal) :
    S.KA .join = .name (nameOf S.qA S.d) ∧ S.KA .decide = .name (nameOf S.qA S.d) ∧ S.KA .reveal = .name (nameOf S.qA S.d) ∧
    S.KA .deal = runAfter S.qA S.d S.iA ∧ S.KA .state = runAfter S.qA S.d S.iA ∧
    S.KA .spread = .counted (recorded S.qA (catchUp S.qA S.d S.iA)) ∧
    S.KA .gather = .counted (recorded S.qA (catchUp S.qA S.d S.iA)) := Batch.Proof.contexts_reveal (m := S.d) hl S.b
end Setting

end Refine.Seed.BatchTop.Proof.Machine
