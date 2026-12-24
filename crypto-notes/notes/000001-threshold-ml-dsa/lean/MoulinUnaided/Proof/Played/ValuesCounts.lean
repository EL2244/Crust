import MoulinUnaided.Proof.Played.Values
import MoulinUnaided.Proof.Played.EngineRound
import MoulinUnaided.Proof.WireKeys.Streams
import MoulinUnaided.Witness.EngineWireRun
/-! # Numbers that code a session, and the calls of the forger -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset
variable {G : Setup} {F : Face G} {Γ : Suite G} {β : Type} {c : Move F Γ ⊕ Small Γ → Bool} {a b : ℕ}
theorem calls_turn {l d} {f : ℕ → Party G → Player F Γ β} {k n} (h : ∀ x y, (f x y).Calls c k) (hl : List.length l ≤ n) :
    (turn l d f).Calls c (n * k) :=
  ((WireKeys.calls_mapM (fun x => h _ _) _).mono (Nat.mul_le_mul_right _ (by rwa [List.length_zipIdx]))).map
def isG : Move F Γ → Bool | .G _ => true | _ => false
/-- A session in a setup of three parties, if a call of `G` counts `b` and any other move `a` at most. -/
theorem calls_session (hn : G.n ≤ 3) (ha : ∀ x, (c (.inl x)).toNat ≤ if isG x then b else a) (Φ : Wider Γ) (t o s ρ n v) :
    (session Φ t o s ρ n v).Calls c (7 * a + 12 * b + n * (3 * a + 12 * b)) := by
  have len (S : Finset (Party G)) : (S.sort (· ≤ ·)).length ≤ 3 := by
    rw [length_sort]; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le hn)
  have len' : (crowd t).length ≤ 3 := (crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)).trans hn
  have one (x : Move F Γ) : (move x).Calls c (if isG x then b else a) := ⟨ha x, fun _ => trivial⟩
  have toss (e d r) : (tossed (F := F) (Γ := Γ) e d r).Calls c (3 * b + b) :=
    ((WireKeys.calls_mapM (k := b) (fun _ => (one _).map) _).mono (Nat.mul_le_mul_right _ (len _))).bind fun _ => one _
  have step (z i) : (round Φ t o F (ρ.lay t) z i).Calls c (3 * a + 12 * b) := by
    refine (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ => (calls_turn (k := 3 * b + b) (fun _ j => ?_) (len _)).bind_le
      (fun _ => .pure _ 0) (by omega)
    split
    · refine Prog.Calls.bind (b := 0) ?_ fun _ => .sample _ _
      rename_i m _ _
      cases m.echo; exacts [trivial, toss ..]
    · trivial
  have loop (l : List ℕ) (z) : (l.foldlM (round Φ t o F (ρ.lay t)) z).Calls c (l.length * (3 * a + 12 * b)) := by
    induction l generalizing z with
    | nil => trivial
    | cons x l ih => rw [List.foldlM_cons]; exact ((step z x).bind ih).mono (by simp [add_mul, add_comm])
  refine (calls_turn (k := a) (fun _ _ => one _) len').bind_le (fun _ => (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ =>
    (calls_turn (k := 4 * b) (fun _ j => .sample_bind fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.map (WireKeys.calls_mapM (k := b) (fun e => ?_) _))
      fun _ => .pure _ 0) (len _)).bind fun _ => (loop _ _).bind (b := a) fun z => Prog.Calls.bind (b := 0) ?_ fun _ => .pure _ 0)
    (by rw [List.length_range]; omega)
  · split_ifs; exacts [(one _).map, trivial]
  · cases (honest t.old).head?; exacts [trivial, one _]
end MoulinUnaided.EngineWire.Played

namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined
open Moulin.Engine (Piece)
open IdealSigner (Oracle)

theorem numbers : Numbers := fun G k => by
  haveI : Nonempty (EngineWire.Name G × Piece) := ⟨(⟨.make 0⟩, fun _ => .inr 0), 0⟩
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat (EngineWire.Name G × Piece)
  have q (x a) : ((k + 1) * c x + a % (k + 1)) / (k + 1) = c x := by
    rw [Nat.mul_add_div k.succ_pos, Nat.div_eq_of_lt (Nat.mod_lt _ k.succ_pos), add_zero]
  refine ⟨fun n => (invFun c (n / (k + 1))).1, fun s a d => (k + 1) * c (s, d) + a % (k + 1), fun s a d => ⟨?_, ?_⟩, fun s a d s' a' d' e => ?_⟩
  · simp only [q, leftInverse_invFun hc (s, d)]
  · rw [Nat.mul_add_mod, Nat.mod_mod]
  · exact congrArg Prod.snd (hc ((q _ a).symm.trans ((congrArg (· / (k + 1)) e).trans (q _ a'))))
variable {T : Tools G₃} {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k s h a b : ℕ}
/-- A relay that may stop makes at most `n` marked moves. -/
def Few {α : Type} (c : Move (Real (closed caps T limits 4) T.suite) → Bool) (p : Net T α) (n : ℕ) : Prop := Prog.Calls c p.run n
theorem Few.bind {α β : Type} {p : Net T α} {f : α → Net T β} (hp : Few c p a) (hf : ∀ x, Few c (f x) b) : Few c (p >>= f) (a + b) :=
  Prog.Calls.bind hp fun | some x => hf x | none => trivial
theorem Few.need {α β : Type} {x : Option α} {f : α → Net T β} (hf : ∀ x, Few c (f x) b) : Few c (need x >>= f) b := by
  cases x; exacts [trivial, hf _]
/-- The calls of the forger, by the weight of an oracle call, a step, a call of the hash of commitments, a call of the engine's `G` and
another move in the engine. -/
theorem calls_forger (hk : ∀ z, (c (.oracle z)).toNat ≤ k) (hs : ∀ i n x, (c (.step i n x)).toNat ≤ s) (hh : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h)
    (hc : c (.ideal none (.inl .crs)) = false) (ha : ∀ x, (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if EngineWire.Played.isG x then b else a)
    (num msg) : (forger T num msg).Calls c (6 * k + 16 * s + 2 * h + 70 * a + 264 * b) := by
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
  have en (u w) : ((EngineWire.Played.session T.wider made 0 u (rules 4) 21 w).via inEngine).Calls c (1 * (7 * a + 12 * b + 21 * (3 * a + 12 * b))) :=
    Prog.Calls.via (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
      ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (EngineWire.Played.calls_session le_rfl ha ..)
  refine Prog.Calls.bind_le (Few.bind (p := .mk (resource _)) (a := 0) ⟨by rw [hc]; exact le_rfl, fun _ => trivial⟩ fun _ =>
    Few.bind (p := .lift _) ((en ..).bind (b := 0) fun _ => trivial) fun _ => .need fun _ => (kg ..).bind (b := 0) fun _ => trivial) (fun _ => (o _).bind fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (o z).mono (by simp))
      (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (o _).bind (b := 0) fun _ => trivial) (by omega)
theorem meets : Meets := by
  obtain ⟨name, num, hn, -⟩ := numbers G₃ 1
  have e : Nonempty (Piece ≃ Octets 64) := ⟨Fintype.equivOfCardEq (by
    rw [EngineWire.card_piece, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 64 = (2 ^ 8) ^ 64 from rfl, ← pow_mul])⟩
  refine ⟨trio_ok, ⟨2, by decide⟩, ⟨by decide, by decide, by norm_num, by norm_num⟩, by simp [AtCaps, caps, limits],
    ⟨⟨Piece, .refl _, e.some, 0, fun _ _ => default, name⟩, num, hn, ⟨⟨fun k _ => (default, k), fun _ _ => rfl⟩⟩⟩, fun T num msg => ?_⟩
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  refine ⟨fun _ => (calls_forger (k := 1) (s := 0) (h := 0) (a := 0) (b := 0) (fun _ => one _) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide),
    fun _ => (calls_forger (k := 0) (s := 1) (h := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => one _) (fun _ => le_rfl) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by decide),
    fun _ => (calls_forger (k := 0) (s := 0) (h := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => one _) rfl
      (fun _ => Nat.zero_le _) num msg).mono (by norm_num),
    fun _ => (calls_forger (k := 0) (s := 0) (h := 0) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide),
    fun _ => (calls_forger (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide),
    fun _ => (calls_forger (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
      (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg).mono (by decide), by norm_num, le_rfl⟩
end MoulinUnaided.OneKey.Played
