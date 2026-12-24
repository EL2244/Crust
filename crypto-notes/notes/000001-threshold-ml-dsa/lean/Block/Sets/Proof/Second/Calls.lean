import Block.Proof.Second.Calls
import Block.Sets.Statement
import Block.Sets.Proof.Second.Draw
/-! # Each call of a resource has one answer in the middle game and on the core -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J : Joint} {s : Said} {α : Type}

def Joint.mid (J : Joint) : (Prep × Secrets) × Board rounds := ((J.b, J.u), J.B)
def Joint.sh (J : Joint) : (Prep × Memo) × Board rounds := ((J.b, J.n), J.B)
def Joint.of (x : (Prep × Memo) × Board rounds) (σ : Public × Secrets) : Joint := ⟨x.1.1, x.1.2, x.2, σ.1, σ.2⟩
/-- A program of the reduction's resources, run on the core. -/
def onCore (g : Table) (Q : Caps) (J : Joint) (q : Cored (α × (Prep × Memo) × Board rounds)) : PMF (α × Joint) :=
  (srv g Q q (J.p, J.u)).map fun r => (r.1.1, .of r.1.2 r.2)
/-- The two runs agree, and each outcome meets `P`. -/
def Agree (p : PMF (α × Joint)) (p' : PMF (α × (Prep × Secrets) × Board rounds)) (P : α → Joint → Prop) : Prop :=
  p.map (fun r => (r.1, r.2.mid)) = p' ∧ ∀ r ∈ p.support, P r.1 r.2
theorem Agree.pure {a : α} {J' : Joint} {P : α → Joint → Prop} {p p'} (e : p = .pure (a, J')) (e' : p' = .pure (a, J'.mid)) (h : P a J') :
    Agree p p' P := by
  subst e e'; exact ⟨PMF.pure_map .., fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h⟩
theorem Agree.mono {p p'} {P P' : α → Joint → Prop} (a : Agree p p' P) (h : ∀ x J', P x J' → P' x J') : Agree p p' P' :=
  ⟨a.1, fun r hr => h _ _ (a.2 r hr)⟩
theorem After.grows {J' : Joint} (a : After g bad Q s J J') (i) : J.Grows g bad i J' :=
  ⟨fun _ _ h => a.same.b ▸ h, fun _ _ h => a.same.b ▸ h, fun _ => a.same.passed, a.kept, a.key, fun _ _ _ => by rw [a.same.B]⟩
theorem Joint.Grows.refl (i) : J.Grows g bad i J := ⟨fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ _ => rfl⟩
theorem Joint.Grows.trans {i} {J' J'' : Joint} (a : J.Grows g bad i J') (b : J'.Grows g bad i J'') : J.Grows g bad i J'' :=
  ⟨fun x y h => b.named x y (a.named x y h), fun x y h => b.drawn x y (a.drawn x y h), fun x h => b.passed x (a.passed x h),
    fun x h => b.kept x (a.kept x h), fun x h => b.key x (a.key x h), fun x j n => (b.sent x j n).trans (a.sent x j n)⟩

/-- When a call may be made. -/
def Legal (g : Table) (bad : ℕ → Prop) (s : Said) (J : Joint) (c : Option ℕ) : (scheme Q).Ask → Prop
  | .inl (.fetch sid t _) => (∀ i ∈ c, bad i) ∨ (J.Named sid t → J.b.drawn sid = none → J.Reads s t)
  | .inl (.join _) => (∀ i ∈ c, bad i) ∨ J.p.key.isSome
  | .inr (.inl y) => ∀ i ∈ c, bad i ∨ J.May g bad s i y
  | _ => True
/-- What a call tells its caller. -/
def Post (g : Table) (bad : ℕ → Prop) (J : Joint) (c : Option ℕ) : (y : (scheme Q).Ask) → (scheme Q).Ans y → Joint → Prop
  | .inl (.fetch sid t new), r, J' => J'.B.sent = J.B.sent ∧ ∀ f ∈ (r : Option Fetched), (J.Named sid t ∧ J'.Drawn sid t) ∧
      f.pub = (lead bad J'.b ⟨sid, t, none, []⟩).pub ∧ ∀ i ∈ c, if new then ∃ c ∈ t.receivers, i ∈ c.parties else i ∈ t.S
  | .inr (.inl (.send a _)), _, J' => ∀ a' j, (J'.B.sent a' j).isSome → a' = a ∨ (J.B.sent a' j).isSome
  | .inr (.inl (.passes a)), r, J' => J'.B.sent = J.B.sent ∧ (id (α := Prop) r → a = a.1.at → J'.Named a.1.sid a.1.task → J'.Passed g bad a.1)
  | _, _, J' => J'.B.sent = J.B.sent
def Good (g : Table) (bad : ℕ → Prop) (Q : Caps) (s : Said) (J : Joint) (c : Option ℕ) (y : (scheme Q).Ask) (r : (scheme Q).Ans y)
    (J' : Joint) : Prop := J'.Inv g bad Q s ∧ J.Grows g bad c J' ∧ Post g bad J c y r J'

theorem agree_fetch (F : J.Inv g bad Q s) (c sid t new) (legal : Legal (Q := Q) g bad s J c (.inl (.fetch sid t new))) :
    Agree (onCore g Q J ((shadow Q).ideal bad c (.inl (.inl (.fetch sid t new))) J.sh))
      (fixed g ((middle g Q).ideal bad c (.inl (.inl (.fetch sid t new))) J.mid)) (Good g bad Q s J c (.inl (.fetch sid t new))) := by
  have no : Good g bad Q s J c (.inl (.fetch sid t new)) none J := ⟨F, .refl c, rfl, nofun⟩
  cases c with
  | none => exact .pure (PMF.pure_map ..) rfl no
  | some i =>
    cases may : J.b.may bad i sid t new with
    | none =>
      refine .pure ?_ ?_ no
      · simp only [onCore, Joint.sh, prepare, may, Option.elim]; exact PMF.pure_map ..
      · simp only [Joint.mid, prepare, may, Option.elim]; rfl
    | some N =>
      obtain ⟨⟨t', N'⟩, nm, c⟩ := Option.bind_eq_some_iff.1 may
      obtain ⟨ok, c'⟩ := Option.ite_none_right_eq_some.1 c
      obtain ⟨(rfl : t' = t), hon, -, mem⟩ := ok
      all_goals
        obtain rfl : N' = N := Option.some.inj c'
        cases dr : J.b.drawn sid with
        | some f =>
          have e : J.b.give i sid new f = { J.b with fetched := insert (i, sid, new) J.b.fetched } := by
            rw [Prep.give, ← dr, update_eq_self]
          refine .pure (a := some (f i)) (J' := { J with b := J.b.give i sid new f }) ?_ ?_ ?_
          · simp only [onCore, Joint.sh, prepare, may, dr, Option.elim]; exact PMF.pure_map ..
          · simp only [Joint.mid, prepare, may, dr, Option.elim]; rfl
          · rw [e]
            refine ⟨⟨{ F.board with }, { F.started with }, fun a t d r => ⟨(F.keyed a t d r).1, (F.keyed a t d r).2⟩,
              fun a o h S z d => ⟨(F.batched a o h S z d).1, (F.batched a o h S z d).2⟩, F.tried, F.unset⟩,
              ⟨fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ _ _ => rfl⟩, rfl, fun _ hf => ?_⟩
            cases hf
            refine ⟨⟨⟨N', nm⟩, ⟨N', nm⟩, by rw [show _ = _ from dr]; rfl⟩, ?_, fun _ hi => by cases hi; exact mem⟩
            simp only [lead, dr, Option.elim]; exact F.started.pub sid f dr ..
        | none =>
          obtain ⟨μ, a, b, d⟩ := F.draw nm dr ((legal.resolve_left fun q => hon (q i rfl)) ⟨N', nm⟩ dr)
          have run : onCore g Q J ((shadow Q).ideal bad (some i) (.inl (.inl (.fetch sid t' new))) J.sh) =
              μ.map fun x => (some (x.1 i), ⟨J.b.give i sid new x.1, x.2.1, J.B, x.2.2.1, x.2.2.2⟩) := by
            simp only [onCore, Joint.sh, prepare, may, dr, Option.elim, srv_map, srv_bind, a, srv_pure, PMF.bind_map, PMF.map_bind,
              PMF.pure_map, Function.comp_def]; rfl
          rw [run]
          refine ⟨?_, fun r hr => ?_⟩
          · simp only [Joint.mid, prepare, may, dr, Option.elim, fix_map, fix_bind, b, fix_pure, PMF.bind_map, PMF.map_bind,
              PMF.map_comp, PMF.pure_map, Function.comp_def]; rfl
          · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
            obtain ⟨i1, i2⟩ := d x hx i new
            have now : (J.b.give i sid new x.1).drawn sid = some x.1 := update_self ..
            refine ⟨i1, i2.grows F _, rfl, fun _ hf => ?_⟩
            cases hf
            refine ⟨⟨⟨N', nm⟩, ⟨N', nm⟩, by rw [show _ = _ from now]; rfl⟩, ?_, fun _ hi => by cases hi; exact mem⟩
            simp only [lead, now, Option.elim]; exact i1.started.pub sid _ now ..
theorem answer_coin {O σ : Type} {R : O → Type} (draw : ℕ → Task → Named → σ → Prog O R ((ℕ → Fetched) × σ))
    (toss : ℕ → Prog O R lines18.Pub) (c sid) (b : Prep) (z : σ) : prepare Q bad draw toss c (.coin sid) (b, z) =
    if Sets.Tosses b sid then (fun k => (some k, b.toss sid k, z)) <$> toss sid
    else pure (b.coins.lookup sid, b, z) := by cases c <;> rfl
theorem answer_join {O σ : Type} {R : O → Type} (draw : ℕ → Task → Named → σ → Prog O R ((ℕ → Fetched) × σ))
    (toss : ℕ → Prog O R lines18.Pub) (c sid) (b : Prep) (z : σ) : prepare Q bad draw toss c (.join sid) (b, z) =
    pure ((), if ∃ i ∈ c, ¬ bad i then b.join sid else b, z) := by cases c <;> rfl
theorem agree_join (F : J.Inv g bad Q s) (c sid) (legal : Legal (Q := Q) g bad s J c (.inl (.join sid))) :
    Agree (onCore g Q J ((shadow Q).ideal bad c (.inl (.inl (.join sid))) J.sh))
      (fixed g ((middle g Q).ideal bad c (.inl (.inl (.join sid))) J.mid)) (Good g bad Q s J c (.inl (.join sid))) := by
  by_cases h : ∃ i ∈ c, ¬ bad i
  · have key : J.p.key.isSome := legal.resolve_left fun q => let ⟨i, hi, n⟩ := h; n (q i hi)
    refine .pure (a := ()) (J' := { J with b := J.b.join sid }) ?_ ?_ ⟨(F.join key sid c).1, (F.join key sid c).2, rfl⟩
    · simp only [onCore, Joint.sh, answer_join, if_pos h]; exact PMF.pure_map ..
    · simp only [Joint.mid, answer_join, if_pos h]; rfl
  · refine .pure (a := ()) (J' := J) ?_ ?_ ⟨F, .refl c, rfl⟩
    · simp only [onCore, Joint.sh, answer_join, if_neg h]; exact PMF.pure_map ..
    · simp only [Joint.mid, answer_join, if_neg h]; rfl
theorem agree_coin (F : J.Inv g bad Q s) (c sid) :
    Agree (onCore g Q J ((shadow Q).ideal bad c (.inl (.inl (.coin sid))) J.sh))
      (fixed g ((middle g Q).ideal bad c (.inl (.inl (.coin sid))) J.mid)) (Good g bad Q s J c (.inl (.coin sid))) := by
  by_cases h : Sets.Tosses J.b sid
  · have key : J.p.key.isSome := F.started.joined sid h.1
    have st : Sets.Core.Tosses J.p sid := ⟨key, by rw [F.started.coins]; exact h.2.1, by rw [F.started.coins]; exact h.2.2⟩
    have ask : srv g Q (call (Core.Call.coin sid)) (J.p, J.u) = (unif lines18.Pub).map fun k => (some k, J.p.toss sid k, J.u) := by
      erw [srv_call]
      simp only [Core.answer, if_pos st, fix_map, fix_sample]
    have run : onCore g Q J ((shadow Q).ideal bad c (.inl (.inl (.coin sid))) J.sh) =
        (unif lines18.Pub).map fun k => (some k, ⟨J.b.toss sid k, J.n, J.B, J.p.toss sid k, J.u⟩) := by
      simp only [onCore, Joint.sh, answer_coin, if_pos h, Memo.toss, srv_map]
      erw [ask]
      simp only [PMF.map_comp]; rfl
    rw [run]
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [Joint.mid, answer_coin, if_pos h, fix_map, toss, fix_sample, PMF.map_comp]; rfl
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨(F.toss sid k c).1, (F.toss sid k c).2, rfl⟩
  · refine .pure (a := J.b.coins.lookup sid) (J' := J) ?_ ?_ ⟨F, .refl c, rfl⟩
    · simp only [onCore, Joint.sh, answer_coin, if_neg h]; exact PMF.pure_map ..
    · simp only [Joint.mid, answer_coin, if_neg h]; rfl
end Block.Sets.Middle.OnCore
