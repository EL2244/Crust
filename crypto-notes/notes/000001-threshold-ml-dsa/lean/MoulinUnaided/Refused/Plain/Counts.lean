import MoulinUnaided.Refused.Plain.Statement
import MoulinUnaided.Proof.Active.Played
/-! # The calls of the forger that asks one signer -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open MoulinUnaided.Plain (halfway)
variable {T : Tools G₃} {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k s h a b : ℕ}
theorem calls_halfway (hk : ∀ z, (c (.oracle z)).toNat ≤ k) (hs : ∀ i n x, (c (.step i n x)).toNat ≤ s) (hh : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h)
    (hc : c (.ideal none (.inl .crs)) = false) (ha : ∀ x, (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if EngineWire.Played.isG x then b else a)
    (num msg) : (halfway T num msg).Calls c (6 * k + 25 * s + 3 * h + 122 * a + 456 * b) := by
  have o (z) : (oracle (T := T) z).Calls c k := ⟨hk z, fun _ => trivial⟩
  have o' (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (o z).bind (b := 0) fun _ => trivial
  have g (i n x e) : Few c (go (T := T) i n x e) s := Prog.Calls.map ⟨hs .., fun _ => trivial⟩
  have r (n x e w) : Few c (round (T := T) n x e w) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => .need fun _ => .need fun _ => trivial
  have e (n x e) : Few c (both (T := T) n x e) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => trivial
  have v (n x p w) : Few c (vow (T := T) n x p w) (s + (s + (h + (s + s)))) := (g ..).bind fun _ => (g ..).bind fun _ => .need fun _ => .need fun _ =>
    Few.bind (p := .mk (resource _)) ⟨hh _, fun _ => trivial⟩ fun _ => (g ..).bind fun _ => (g ..).bind (b := 0) fun _ =>
      .need fun _ => .need fun _ => trivial
  have kg (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * s + 2 * h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (r ..).bind fun _ =>
    (v ..).bind fun _ => (o' _).bind fun _ => (o' _).bind fun _ => (r ..).bind fun _ => (v ..).bind fun _ => .need fun _ => .need fun _ =>
      (e ..).bind (b := 0) fun _ => trivial) (by omega)
  have en (t o u n w) : ((EngineWire.Played.session T.wider t o u (rules 4) n w).via inEngine).Calls c (1 * (7 * a + 12 * b + n * (3 * a + 12 * b))) :=
    Prog.Calls.via (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
      ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (EngineWire.Played.calls_session le_rfl ha ..)
  have op : Few c (opening T num) _ := Few.bind (p := .mk (resource _)) (a := 0) ⟨by rw [hc]; exact le_rfl, fun _ => trivial⟩ fun _ =>
    Few.bind (p := .lift _) ((en ..).bind (b := 0) fun _ => trivial) fun _ => .need fun _ => (kg ..).bind (b := 0) fun _ => trivial
  refine Prog.Calls.bind_le (op.bind fun x => Few.bind (p := .lift _) ((en _ _ _ 15 _).bind (b := 0) fun _ => trivial) fun _ => .need fun _ => (r ..).bind fun _ =>
    (v ..).bind fun _ => (e ..).bind fun _ => (g ..).bind (b := 0) fun _ => .need fun _ => trivial)
    (fun _ => (o _).bind fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (o z).mono (by simp))
      (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (o _).bind (b := 0) fun _ => trivial) (by omega)
theorem bounded_halfway (num msg) : Bounded (fun _ => halfway T num msg) 8 32 256 512 512 := by
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  refine ⟨fun _ => (calls_halfway (k := 1) (s := 0) (h := 0) (a := 0) (b := 0) (fun _ => one _) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide),
    fun _ => (calls_halfway (k := 0) (s := 1) (h := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => one _) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide),
    fun _ => (calls_halfway (k := 0) (s := 0) (h := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => one _) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by norm_num),
    fun _ => (calls_halfway (k := 0) (s := 0) (h := 0) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide),
    fun _ => (calls_halfway (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide),
    fun _ => (calls_halfway (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide), by norm_num, le_rfl⟩
end MoulinUnaided.OneKey.Played

namespace MoulinUnaided.Plain
open Common Common.Threshold Common.Channels Moulin OneKey.Played
theorem within : Within := fun T num msg K₀ X κ σ a b => by
  have lift {o : Move (Real (OneKey.closed caps T limits 4) T.suite) → Bool} {m} (h : (halfway T num msg).Calls o m) (x) :
      (Active.Played.handing (κ := κ) (X := X) a b (halfway T num msg) x).Calls (Sum.elim o fun _ => false) m :=
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
      (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le⟩⟩⟩⟩
  have opens (j) (p : Moves T (Forgery τ)) (x) :
      (Active.Played.handing (κ := κ) (X := X) a b p x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) 2 :=
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
      ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => Prog.Calls.mono (a := 0)
        (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)) (Nat.zero_le _)⟩⟩⟩⟩
  have B := bounded_halfway (T := T) num msg
  have w : τ.Pub × (τ.Id → Option (Real (OneKey.closed caps T limits 4) T.suite).State) := ((), fun _ => none)
  exact ⟨lift (B.oracles w), fun x => (lift (B.steps w) x).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id,
    fun x => (lift (B.hashes w) x).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
    lift (B.messages w), lift (B.whole w), lift (B.parts w), fun j x => opens j _ x, B.caps⟩
end MoulinUnaided.Plain
