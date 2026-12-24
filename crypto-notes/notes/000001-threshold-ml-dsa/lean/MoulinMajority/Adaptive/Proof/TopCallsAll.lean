import MoulinMajority.Adaptive.Proof.TopCallsMove
import MoulinMajority.Adaptive.Proof.TopPlan
import MoulinMajority.Adaptive.Static.Proof.TopCallsProfiles
/-! # The calls of the simulator for falls -/
open MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_le calls_sample calls_call calls_each calls_pure weigh_below)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {α : Type} {e : Call → Bool} {A B : ℕ}

section
variable [Bad] (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb in
theorem calls_opening (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (ω : Coins G) (ok : a.transcript.task.Ok) :
    Law.Calls e (Sim.opening w a κ k ω) (8 * B) := by
  obtain ⟨-, -, -, hk⟩ := ok
  unfold Sim.opening
  dsimp only
  split
  · split
    · refine Law.calls_mono (n := B + (B + (B + (B + (B + 0))))) ?_ (by omega)
      refine calls_add (calls_call _ (hb _ rfl)) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      refine calls_add (calls_under hb _ _) fun _ => ?_
      trivial
    · next S key K heq =>
      rw [heq] at hk
      obtain ⟨K, k, w'⟩ := K
      obtain ⟨-, hK, -⟩ := hk
      refine calls_le (m := 0) (calls_each fun b => Law.calls_map.2 (calls_under hb _ _)) (fun _ => trivial) ?_
      have : K / 4 ≤ 8 := by omega
      have := Nat.mul_le_mul_right B this
      dsimp only
      omega
    · trivial
  · exact calls_pure _
include hb in
theorem calls_step (key : KeyInfo) (a : OnlineRun G) (secret : OutputShares) (x : Step) (M : Mat) :
    Law.Calls e (Sim.step key a secret x M) (if x.costly then 32 * B else 0) := by
  unfold Sim.step
  dsimp only
  refine calls_le (m := 0) (calls_each (n := if x.costly then B else 0) fun τ => ?_) (fun _ => trivial) (by split <;> simp)
  cases x with
  | w A img =>
    show Law.Calls e _ B
    dsimp only; split; exacts [Law.calls_map.2 (calls_under hb _ _), trivial]
  | testValue c =>
    show Law.Calls e _ B
    dsimp only; cases c τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
  | accept g =>
    show Law.Calls e _ B
    dsimp only; cases g τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
  | other => exact True.intro
  | commit => exact True.intro
include ha hb in
theorem pays_ahead (a : OnlineRun G) (x : Step) (s : State G) (hs : Calm s) :
    Pays e (Sim.ahead a x s) (A * extra x + if x.costly then 32 * B else 0) Calm := by
  intro n
  show Law.Spends e (Sim.ahead a x s n) _ _
  unfold Sim.ahead
  split
  · split
    · next key _ _ _ y _ =>
      have rest (M : Mat) (k : ℕ) (hk : (if x.costly then 32 * B else 0) ≤ k) : Law.Spends e (Sim.step key a y.secret x M >>= fun v =>
          pure (({ s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then
              { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b } : State G),
            ({ n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } } : Notes G))) k fun y _ => Calm y.1 :=
        Law.spends_bind.2 (Law.spends_of_calls (calls_step hb ..) hk fun v _ _ => calm_runs hs _ rfl fun b => .inl (by split <;> rfl))
      have one := calls_boxed ha (calls_one (c := fun _ => true) (Ora.a key.rho))
      have fork {p q : OverIdeal (State G × Notes G)} {k : ℕ} {P} (b : Bool) (h : b = true → Law.Spends e p k P)
          (h' : ¬ b = true → Law.Spends e q k P) : Law.Spends e (if b = true then p else q) k P := by
        split; exacts [h ‹_›, h' ‹_›]
      refine fork _ (fun h => ?_) fun _ => ?_
      · have u : extra x = 1 := by cases x <;> first | rfl | cases h
        rw [u]
        exact Law.spends_bind.2 (Law.spends_of_calls one (Nat.le_add_right _ _) fun M k hk => rest M k (by omega))
      · rw [pure_bind]
        exact rest _ _ (Nat.le_add_left _ _)
    · exact hs
  · exact hs
end

section
variable (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha hb
theorem counts_hooks (D : Finset (Party G)) : Counts (Sim.hooksAt D) e A (32 * B) :=
  let _ := Bad.of D
  { lift := fun _ _ _ h l _ => Law.spends_map.2 (spends_of_both (calls_boxed ha h) (leaves_via l) le_rfl fun _ _ h _ => h)
    wide := fun _ => pays_pure trivial
    before := fun r x s hs => pays_ahead ha hb r x s hs }
theorem counts_mode (F D : Finset (Party G)) : ModeCounts (Sim.modeAt F D) e (8 * B) (A * 1024 + 32 * B) where
  table w s hs n := Law.spends_map.2 (Law.spends_of_calls (calls_sample (n := 0) _) le_rfl fun _ _ _ => hs)
  dith w a s hs n := hs
  takes t j s hs := pays_pure hs
  first w a κ s ok hs n := by
    show Law.Spends e (Option.elim _ _ _) _ _
    cases (w.index a.transcript).bind fun k => n.coins[k]?.map (k, ·) with
    | none => exact hs
    | some y => exact Law.spends_map.2 (Law.spends_of_calls (@calls_opening G e B (Bad.of D) hb _ a κ y.1 y.2 ok) le_rfl fun _ _ _ => hs)
  enter x s hs n := @pays_enter G _ _ _ e (Bad.of F) _ _ _ (counts_hooks ha hb D) _ s hs n
  after x s hs := @pays_answer G _ _ _ e (Bad.of F) _ _ _ (counts_hooks ha hb D) x s hs
end

theorem oks_put {w : World G} (h : w.Oks) (k : ℕ) (ω : Draw G) : (w.put k ω).Oks := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  split <;> exact h b hb
theorem quiet_patch (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) (no : ℕ) (hz : Quiet z.1) :
    Quiet (Stand.patchAt D j z no).1 := by
  have all (o : Option (Stand G × Notes G)) (h : ∀ u, o = some u → Quiet u.1) : Quiet (o.getD z).1 := by
    cases o; exacts [hz, h _ rfl]
  refine all _ fun u hu => ?_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hu
  obtain ⟨I, -, y, -, ω, -, a, -, κ, -, _, -, rfl⟩ := hu
  simp only [World.rewrite_eq]
  exact ⟨oks_put hz.1 _ _, calm_runs hz.2 _ rfl fun b => .inl (by split <;> rfl)⟩
theorem quiet_patches (D : Finset (Party G)) (j : Party G) (l : List ℕ) (z : Stand G × Notes G) (hz : Quiet z.1) :
    Quiet (l.foldl (Stand.patchAt D j) z).1 := by
  induction l generalizing z with
  | nil => exact hz
  | cons no l ih => exact ih _ (quiet_patch D j z no hz)

theorem spends_answer (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B) (P : Finset (Party G))
    (x : Act G) (z : Stand G × Notes G) (hz : Quiet z.1) : Law.Spends e (Sim.answer P x z) (A * 1024 + 32 * B) fun y _ => Quiet y.2.1 := by
  cases x with
  | move x => exact Law.spends_map.2 (pays_move (counts_hooks ha hb _) (counts_mode ha hb _ _) (by omega) x z.1 hz z.2)
  | fall j =>
    show Quiet (Prod.snd (ite _ _ _) : Stand G × Notes G).1
    split
    · refine quiet_without ?_ j
      split
      exacts [hz, quiet_patches _ _ _ _ hz]
    · exact hz
theorem steps_falls (P : Finset (Party G)) {c : Call ⊕ Empty → Bool} {w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (simulatorAt G P).Steps Act.isOra c (fun z => Quiet z.1) w :=
  let _ : Bad := ⟨fun _ => False⟩
  { first := fun _ => quiet_init
    host := fun x z _ hz => spends_lowered (spends_up (spends_answer (e := fun y => c (.inl y)) ha hb P x z hz) hw fun _ _ _ h _ => h)
    last := fun o z _ => Law.calls_iff.2 (spends_lowered (Law.calls_iff.1 (by
      split
      · exact Law.calls_mono (@calls_last (Bad.of z.1.fallen) G (fun y => c (.inl y)) A ha o z.1.s) (by omega)
      · trivial))) }
def ansFalls (_ : Unit) : (x : Act G) → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) x.Reply
  | .move x => ansSim () x
  | .fall _ => pure none
theorem reads_falls (P : Finset (Party G)) : (simulatorAt G P).Reads Act.isOra Call.isOra (fun _ => ()) ansFalls id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | rfl | cases h
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact weigh_below rfl le_rfl | cases h
end Calls
open Calls in
theorem profilesFalls : ProfilesFalls := fun _ => ⟨⟨ansFalls, reads_falls ∅⟩, _,
  steps_falls ∅ (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
  steps_falls ∅ (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num)⟩
end MoulinMajority.Adaptive
