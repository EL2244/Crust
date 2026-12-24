import Sylvanite.Spec.Passwords.YardSealedOffline
import Sylvanite.Proof.Math.Passwords.Sealed.Lin
import Sylvanite.Proof.Math.Passwords.Sealed.Echo
import Sylvanite.Proof.Math.Passwords.YardOff.Ticks
import Sylvanite.Proof.Math.Passwords.YardOff.Fair
import Sylvanite.Proof.Math.Passwords.YardOff.SealedCalm
/-! The game with stand-ins and counts is linear and covered; the layers with the veil are fair and keep to a budget. -/
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  (tested : Bytes → Bool)

omit [Raid.Channel] in
theorem keyed_map {K' St' SK'} (F : Maps K St SK K' St' SK') (s : State K St SK) : (s.by F).keyed = s.keyed := by
  refine Prod.ext ?_ rfl
  simp only [State.keyed, State.map, List.map_map]
  refine List.map_congr_left ?_
  rintro (_ | ⟨_ | _, _⟩) - <;> rfl

theorem keptOff_linear (real) (win : ∀ {K St SK}, α → State K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (keptOff shape rates tenant tested real win).Linear := fun K St SK => by
  let R := (yardShaped shape rates tenant @win).Rel (K := K) (S := St) (SK := SK)
  have st := yard_step (K := K) (S := St) (SK := SK) shape rates tenant @win
  have ky {s s' T} (h : R s s' T) : State.keyed s = State.keyed s' := by
    obtain ⟨_, rfl, rfl, -⟩ := h; exact (keyed_map ..).trans (keyed_map ..).symm
  have tk n {s s' T} (h : R s s' T) : R (State.ticked n s) (State.ticked n s') T :=
    let ⟨s₀, a, b, o⟩ := h; ⟨State.ticked n s₀, a ▸ rfl, b ▸ rfl, o⟩
  have i := yard_init (K := K) (S := St) (SK := SK) shape rates tenant @win
  refine ⟨fun s s' T => R s.1 s'.1 T ∧ s.2 = s'.2, by cases i; exact .pure ⟨‹_›, rfl⟩, ?_,
    fun n _ _ _ h => ⟨tk n h.1, h.2⟩, ?_⟩
  · rintro q ⟨s, v⟩ ⟨s', _⟩ T ⟨h, rfl⟩
    replace h := tk q.toll h
    change Lin _ T (veiled shape rates tenant tested real q (s.ticked q.toll, v)) (veiled shape rates tenant tested real q (s'.ticked q.toll, v))
    generalize s.ticked q.toll = s, s'.ticked q.toll = s' at h
    have x := st q s s' T h
    have k : s.keyed = s'.keyed := ky h
    cases q
    case enrol =>
      refine .rand 32 fun r => x.bind ?_
      rintro ⟨o, t⟩ ⟨_, t'⟩ _ ⟨rfl, y⟩
      have e : s.drawn t = s'.drawn t' :=
        (drawn_keyed s t).trans ((congrArg₂ (fun a b : _ × _ => (b.1.drop a.1.length).filterMap (·.bind Prod.fst)) k (ky y)).trans
          (drawn_keyed s' t').symm)
      exact .pure ⟨rfl, y, by erw [e]⟩
    case renew => exact x.bind fun _ _ _ y => .pure ⟨y.1, y.2, by rw [show s.renewals = s'.renewals from congrArg Prod.snd k]⟩
    case answer =>
      refine x.bind ?_
      rintro ⟨o, t⟩ ⟨_, t'⟩ _ ⟨rfl, y⟩
      exact .pure ⟨rfl, y, by rw [other_keyed s, other_keyed s', k]⟩
    all_goals exact x.bind fun _ _ _ y => .pure ⟨y.1, y.2, rfl⟩
  · rintro a ⟨_, v⟩ ⟨_, _⟩ T ⟨⟨s, rfl, rfl, -⟩, rfl⟩
    classical exact decide_eq_decide.2 (and_congr_left' ((hw ..).trans (hw ..).symm))

theorem sealedOff_linear (off g p real) : (sealedOff shape rates tenant tested off g p real).Linear :=
  keptOff_linear shape rates tenant tested real _ fun _ _ _ _ _ =>
    and_congr .rfl (and_congr (Raid.Site.fair_map ..) Option.map_eq_none_iff)

noncomputable def keptOff_covered (real) (win : ∀ {K St SK}, α → State K St SK → Prop) (U) :
    Covered (keptOff shape rates tenant tested real win) Op.weights U where
  v a q := a.rand + q.outlay a
  u _ := 0
  costed a :=
    { I := fun _ s => s.1.Small
      init := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
      step := by
        rintro q _ ⟨s, v⟩ h
        have x := State.step_cost (a := a) shape rates tenant (s := s.ticked q.toll) h q
        cases q
        case enrol => exact SP.bind (m := a.rand) (SP.ask _) (fun _ _ => x.bind (fun _ e => SP.pure' e) (by omega)) (by omega)
        all_goals exact x.map fun _ e => e
      tick := fun _ _ _ h => h }
  u_le _ := Nat.zero_le _
  none q := (zero_add _).trans ((yardOff_covered shape rates tenant win U).none q)
  gen q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).gen q)
  eval q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).eval q)
  load q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).load q)
  start q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).start q)
  fin q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).fin q)
  corrupt q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).corrupt q)
  block q := (zero_add _).trans_le ((yardOff_covered shape rates tenant win U).block q)

omit [Raid.Channel] in
theorem steer_sp {β} {v : Pw.Act Loud ℕ Tagged ℕ → ℕ} {P : β → Prop} {p n} (twin f)
    (e : ∀ c a x y z, v (.game (.call (.enrol c a x y))) = v (.game (.call (.enrol c a z y)))) (h : SP v Pw.Act.tagged P p n) :
    SP v Pw.Act.tagged P (steer twin f p) n := by
  unfold steer; split
  · refine SP.subst (fun b => ?_) h
    unfold aim; split
    · exact ⟨(e ..).le, fun _ _ => trivial⟩
    · exact SP.ask _
  · exact h

noncomputable def veilFair (real twin) : (veiling shape tenant tested real twin).Fair Op.soft Op.toll Loud.mild where
  I s := (castFair shape tenant).I s.1
  init := (castFair shape tenant).init
  owns := by
    rintro q ⟨w, v⟩ h
    have x := (castFair shape tenant).owns q w h
    cases q
    case enrol => exact ⟨le_rfl, fun _ _ => (steer_sp _ _ (fun _ _ _ _ _ => by simp [Pw.Act.alien, Loud.mild]) x).bind
      (fun _ y => SP.pure' y) le_rfl⟩
    case renew => exact (steer_sp _ _ (fun _ _ _ _ _ => by simp [Pw.Act.alien, Loud.mild]) x).map (fun _ y => y) le_rfl
    all_goals exact x.map (fun _ y => y) le_rfl
  fins := by
    rintro q ⟨w, v⟩ h
    have x := (castFair shape tenant).fins q w h
    cases q
    case enrol => exact ⟨le_rfl, fun _ _ => (steer_sp _ _ (fun _ _ _ _ _ => rfl) x).bind (fun _ _ => SP.pure' trivial) le_rfl⟩
    case renew => exact (steer_sp _ _ (fun _ _ _ _ _ => rfl) x).map (fun _ _ => trivial) le_rfl
    all_goals exact x.map (fun _ _ => trivial) le_rfl

open Classical in
/-- The layer with the veil, which at the end tells whether the veil is whole. -/
noncomputable def teller (real twin) := (veiling shape tenant tested real twin).telling fun w => decide w.2.Whole

noncomputable def helper {Leak} {M : Model Bytes H} (hard) (real twin) (A : Adv M Leak Op Op.Ans α) :=
  (teller shape tenant tested real twin).helped hard (Sum.elim Op.soft fun _ => false) (Sum.elim Op.toll fun _ => 0) junkLoud (andTell A)

theorem helper_bounds {Leak} {M : Model Bytes H} (hard) (real twin) {A : Adv M Leak Op Op.Ans α} {b} (h : Op.weights.Bounds A b) :
    Loud.weights.Bounds (helper shape tenant tested hard real twin A) (b.aided 2 8) := by
  have calls {a x y n} (c : (cast shape tenant).Costs a x y ℕ Tagged ℕ) (z : a.rand = 0)
      (e : ∀ c n k k' j j', x (.call (.enrol c n k k')) = x (.call (.enrol c n j j')))
      (j : x junkLoud ≤ a.block ∧ x junkLoud ≤ a.load ∧ x junkLoud ≤ a.start) (h : Calls A (Sum.elim y fun _ => 0) n) :
      Calls (helper shape tenant tested hard real twin A) (Sum.elim x fun _ => 0) n :=
    ((veiling_costs z e c real twin).telling _).helped j (andTell_cost (v := fun _ => 0) h)
  refine ⟨((veilFair shape tenant tested real twin).telling _).helped
      ((andTell_cost (v := Sum.elim M.cost fun _ => 1) (y := fun _ => 0) (h.hash.mono_weight ?_)).mono_weight ?_)
      (andTell_cost (v := fun _ => 0) ((Cost.smul 2 h.own).mono_weight ?_)),
    calls (costs shape tenant {} (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) rfl (fun _ _ _ _ _ _ => rfl) ?_ h.keys,
    calls (costs shape tenant {} (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) rfl (fun _ _ _ _ _ _ => rfl) ?_ h.thefts,
    calls (costs shape tenant {} (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) rfl (fun _ _ _ _ _ _ => rfl) ?_ h.own,
    calls (costs shape tenant { block := 1, load := 1, start := 1 } (u := 1) ?_ (fun _ => 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..) rfl
      (fun _ _ _ _ _ _ => rfl) ?_ ((Cost.smul 8 h.calls).mono_weight ?_), h.pos⟩
  · rintro (_ | _ | _) <;> exact le_rfl
  · rintro (_ | (_ | _) | _) <;> exact le_rfl
  · rintro (_ | q | _) <;> first | exact Nat.zero_le _ | (cases q <;> simp [Op.toll, Op.weights, Op.runs])
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights, junkLoud, Raid.junkOp]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) |
        (simp [Op.runs, Op.weights, Op.price, starts]; done) |
        (simp only [Op.price, starts]; rename_i pw; cases pw <;> simp [Op.runs, Op.weights]; done) |
        (simp only [Op.price, starts]; rename_i pw _; cases pw <;> simp [Op.runs, Op.weights]))
    | (rintro (_ | _ | _) <;> simp [Op.weights]; done)
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.runs]

end Sylvanite.Pw.Yard
