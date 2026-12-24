import Refine.MoulinMajority.Attempts.Counted.Laws
import Refine.MoulinMajority.Attempts.Counted.Statement
import Refine.MoulinMajority.Join.FedCost
import Refine.MoulinMajority.Witness.Wide
open Refine.Moulin MoulinMajority MoulinMajority.Clean MoulinMajority.CleanOnBytes Common.Hop Refine.Relays
/-! # The attacker behind the relay is an adversary of the counted claims -/
noncomputable section
set_option exponentiation.threshold 600
namespace Refine.MoulinMajority.Attempts.Counted
open _root_.MoulinMajority Refine.Moulin Classical Finset Shared.Games Moulin.Proof Common Cost
open Common (Sends Gains Layer Nothing onBelow)
open Cost.Data (code)
open _root_.MoulinMajority.Counted (Caps Prices Given Family)
open _root_.MoulinMajority.Counted.Forgery (toll win digits plain)
variable {G : Setup} {α : Type}

/-! ## There and back -/
theorem relay_run (k : Kit G) (A : Moulin.Adversary G α) (i) : (Moulin.relay k α).run A i = Prod.fst <$> (A i).serve (Moulin.relayed k) ({}, []) :=
  run_below _ (Moulin.relayed k) (A i) _
theorem leaves_behind {P : α → Prop} (k : Kit G) {A : Moulin.Adversary G α} {i} (h : Leaves P (A i)) : Leaves P (behind k A i) := by
  rw [behind, relay_run]
  exact leaves_through _ (leaves_bind (leaves_under _ h _) fun _ e => e)
theorem stream_digits (s : MoulinMajority.Stream) : stream (digits s) = s := by
  funext i
  have e : digits s = (finFunctionFinEquiv s).val := (finFunctionFinEquiv_apply s).symm
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv s) i
  rw [Equiv.symm_apply_apply] at this
  exact Fin.ext (by rw [this, ← e]; rfl)
/-- The direct call for the weights of the tie, on bytes. -/
def tieMove : ByteMove G → Bool | .ora (.tie ..) => true | _ => false
theorem back_read (z : ByteMove G) (h : tieMove z = false) : (back z).via Counted.Forgery.Call.read = call z := by
  rcases z with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _
  case ora.tie => cases h
  case fn.g w y => exact congrArg (Prog.ask (ByteMove.fn (G := G) (.g w y))) (funext fun s => congrArg Prog.ret (stream_digits s))
  case fn.prf key w y => exact congrArg (Prog.ask (ByteMove.fn (G := G) (.prf key w y))) (funext fun s => congrArg Prog.ret (stream_digits s))
  all_goals rfl
theorem relayed_tie (k : Kit G) (x : Call G) (s) (h : isTie x = false) : (Moulin.relayed k x s).Calls tieMove 0 := by
  obtain ⟨n, l⟩ := s
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _
  case ora.tie => cases h
  all_goals
    simp only [Moulin.relayed, Law.map_eq, bind, pure, call, Prog.bind, Option.elim]
    repeat' first
      | exact trivial | (refine ⟨le_rfl, fun _ => ?_⟩) | split | simp only [Prog.bind]
theorem plain_behind (k : Kit G) {A : Moulin.Adversary G α} (h : ∀ i, (A i).Calls isTie 0) : (plain α).run (behind k A) = (Moulin.relay k α).run A := by
  refine (through_run Counted.Forgery.Call.read (behind k A)).trans (funext fun i => ?_)
  rw [behind, via_twice]
  refine via_same back_read ?_
  rw [relay_run]
  exact never_bind (never_serve (relayed_tie k) (h i) _) fun _ => trivial

/-! ## Counts -/
theorem back_ora (z : ByteMove G) : Law.Calls Counted.Forgery.Call.isOra (back z) (1 * z.isOra.toNat) := by
  rcases z with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem back_msg (z : ByteMove G) : Law.Calls (!Counted.Forgery.Call.isOra ·) (back z) (1 * (!z.isOra).toNat) := by
  rcases z with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem back_profile : (through (Party G → Bytes) α (back (G := G))).Profile ByteMove.isOra Counted.Forgery.Call.isOra id := by
  intro z s h
  refine ⟨(back z).via fun y => call (Sum.inl y), rfl, fun n => ?_⟩
  rcases z with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases h
theorem back_gains {B : ByteAdversary G α} {v : Gains} {M : ℕ} (s : Sends ByteMove.isOra B M) (h : v.Bounds ByteMove.isOra B) :
    v.Bounds Counted.Forgery.Call.isOra fun i => (B i).via back := by
  have o := (tools.owns _ _ _ _ _ _ _ _ (through _ α (back (G := G))) ByteMove.isOra (onBelow Counted.Forgery.Call.isOra) B M s).1 (fun _ => True) 0
    ⟨fun _ => trivial, fun z _ h _ => by
      rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact absurd rfl h, fun _ _ _ => trivial⟩
  have e : v.under id 0 = v := by cases v; simp [Gains.under]
  have := (tools.passes _ _ _ _ _ _ _ _ (through _ α (back (G := G))) _ _ _ back_profile).1 ⟨()⟩ B v 0 (by simpa using o) h
  rwa [e, through_run] at this

/-! ## Sizes -/
/-- A message over the cap. -/
abbrev past (B : ℕ) (z : Counted.Forgery.Call G) : Bool := !z.isOra ∧ B < (code z).size
/-- A move on bytes whose call is over the cap. -/
def overMove (B : ℕ) (z : ByteMove G) : Bool := ¬ Law.Calls (past B) (back z) 0
theorem fits_of {B : ℕ} {z : Counted.Forgery.Call G} (h : (code z).size ≤ B) : Law.Calls (past B) (call z : Prog _ Counted.Forgery.Call.Reply _) 0 :=
  ⟨by simp [past, h], fun _ => trivial⟩
theorem free {B : ℕ} {z : ByteMove G} (h : Law.Calls (past B) (back z) 0) : (overMove B z).toNat ≤ 0 := by simp [overMove, h]
theorem free_fn {B : ℕ} (f : Fun) : (overMove B (ByteMove.fn (G := G) f)).toNat ≤ 0 :=
  free (by cases f <;> exact ⟨le_rfl, fun _ => trivial⟩)
theorem free_ora {B : ℕ} (z) : (overMove B (ByteMove.ora (G := G) z)).toNat ≤ 0 :=
  free (by cases z <;> first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩)
theorem free_hedge {B L n : ℕ} (b : 8 * L + 256 ≤ B) (hn : n < 2 ^ 4) : (overMove B (ByteMove.hedge (G := G) [] n)).toNat ≤ 0 := free (fits_of (by
  have := size_nat (show 8 < 2 ^ 4 by decide); have := size_nat hn; have := size_bytes []
  show (code (8 : ℕ)).size + ((code ([] : Bytes)).size + (code n).size + 1) + 1 ≤ B
  simp only [List.length_nil] at this; omega))
/-- The move that the relay passes on. -/
def sent : Call G → ByteMove G
  | .ora z => .ora z | .fn f => .fn f | .committee ρ y => .committee ρ y | .start j y => .start j y
  | .reply c y => .reply c (unframe y).1 (unframe y).2 | .stop c => .abort c | .sign c y => .sign c y
theorem relayed_free (k : Kit G) {c : ByteMove G → Bool} (x : Call G) (s) (fn : ∀ f, (c (.fn f)).toNat ≤ 0) (h0 : (c (.hedge [] 0)).toNat ≤ 0)
    (h2 : (c (.hedge [] 2)).toNat ≤ 0) (h3 : (c (.hedge [] 3)).toNat ≤ 0) (own : (c (sent x)).toNat ≤ 0) : Law.Calls c (Moulin.relayed k x s) 0 := by
  obtain ⟨n, l⟩ := s
  have either (t : Bytes) : (c (.hedge [] (if Keying t then 0 else 2))).toNat ≤ 0 := by split <;> assumption
  cases x <;> simp only [Moulin.relayed, Law.map_eq, bind, pure, call, Prog.bind, Option.elim] <;> simp only [sent] at own <;>
    repeat' first
      | exact trivial | (refine ask_free own fun _ => ?_) | (refine ask_free h3 fun _ => ?_) | (refine ask_free (fn _) fun _ => ?_)
      | (refine ask_free (either _) fun _ => ?_) | split | simp only [Prog.bind]
theorem relayed_short (k : Kit G) {B L : ℕ} (b : 8 * L + 256 ≤ B) (x : Call G) (s) (h : long L x = false) :
    Law.Calls (overMove B) (Moulin.relayed k x s) 0 := by
  refine relayed_free k x s free_fn (free_hedge b (by decide)) (free_hedge b (by decide)) (free_hedge b (by decide)) ?_
  cases x <;> simp only [long, decide_eq_false_iff_not, not_or, not_le, not_lt] at h
  case ora z => exact free_ora z
  case fn f => exact free_fn f
  case committee ρ y => exact free (fits_of (fits_two (t := 2) b (by decide) h.1 h.2))
  case start j y => exact free (fits_of (fits_two (t := 4) b (by decide) h.1 h.2))
  case sign c y => exact free (fits_of (fits_two (t := 7) b (by decide) h.1 h.2))
  case stop c =>
    refine free (fits_of ?_)
    have := size_nat (show 6 < 2 ^ 4 by decide); have := size_nat h
    show (code (6 : ℕ)).size + (code c).size + 1 ≤ B
    omega
  case reply c y =>
    refine free (fits_of ?_)
    have := size_nat (show 5 < 2 ^ 4 by decide); have := size_nat h.1; have := size_bytes (unframe y).1; have := size_bytes (unframe y).2
    have : (unframe y).1.length + (unframe y).2.length ≤ y.length := by simp only [unframe, List.length_take, List.length_drop]; omega
    show (code (5 : ℕ)).size + ((code c).size + ((code (unframe y).1).size + (code (unframe y).2).size + 1) + 1) + 1 ≤ B
    omega
theorem brief (k : Kit G) {x : Caps} {M L : ℕ} {A : Moulin.Adversary G Win} (h : Brief x M L A) : Counted.Forgery.Brief x (behind k A) := by
  refine ⟨fun i => Law.calls_mono (calls_via (Fed.relay_sends k h.moves i) back_msg) (by have := h.room.1; omega), fun i => ⟨?_, ?_⟩⟩
  · have : Law.Calls (overMove x.B) ((Moulin.relay k Win).run A i) 0 := by
      rw [relay_run]
      exact calls_add (n := 0) (m := 0) (none_serve (relayed_short k h.room.2) (h.short i).1 _) fun _ => trivial
    exact calls_via (k := 1) this fun z => by
      by_cases e : Law.Calls (past x.B) (back z) 0
      · exact Law.calls_mono e (Nat.zero_le _)
      · have : overMove x.B z = true := by simp [overMove, e]
        rw [this]
        rcases z with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact trivial | exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact spends_leaves (leaves_behind k (h.short i).2)

/-! ## Quantum attackers -/
theorem passes_on (k : Kit G) (x : Call G) (s) (h : x.isOra) :
    ∃ p, (Moulin.relayed k x s).via back = (·, s) <$> p ∧ Law.Plain Counted.Forgery.Call.isOra p 1 := by
  rcases x with z | f | _ | _ | _ | _ | _
  · exact ⟨back (.ora z), by cases z <;> rfl, by cases z <;> first | exact trivial | exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩
  · exact ⟨back (.fn f), by cases f <;> rfl, by cases f <;> exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩
  all_goals cases h
theorem shadow_serve (k : Kit G) {S} {t : Quantum.Tree S (Call G) Call.Reply α} (h : Single t) (ψ s) :
    (t.serve (fun x s => (Moulin.relayed k x s).via back) (fun a _ => .ret a) s).shadow ψ =
      Prod.fst <$> (t.shadow ψ).serve (fun x s => (Moulin.relayed k x s).via back) s := by
  induction t generalizing ψ s with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext fun b => ih b (h b) ψ s)
  | ask x f ih =>
    refine (shadow_after ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 (h r.1) ψ r.2)
  | act m op f ih => exact congrArg (Prog.draw _) (funext fun o => ih o (h o) _ s)
  | layer l f t ih =>
    show Prog.bind _ _ = Prog.bind (Prog.serve _ (Prog.bind _ _) s) _
    rw [Law.serve_bind, layer_kept fun x => (plain_kept (passes_on k) (h.1 x) s).1, Law.map_bind, Law.bind_assoc]
    exact congrArg _ (funext fun v => ih h.2 _ s)
theorem lifts (k : Kit G) {Q : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α} {n d h M : ℕ} (q : Keeps Q n d h M) :
    behind k Q.shadow = (lifted k Q).shadow ∧ (lifted k Q).Caps Counted.Forgery.Call.isOra 1 n d (h + 2 * M) := by
  refine ⟨funext fun i => ?_, q.1.1, fun i => caps_serve (passes_on k) (fun x s => ?_) (q.1.2 i) (q.2 i).2 _⟩
  · rw [behind, relay_run, Hop.via_map, Hop.via_serve]
    exact (shadow_serve k (q.2 i).1 _ _).symm
  · split
    · rename_i e
      rcases x with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ <;> first | exact trivial | exact ⟨le_rfl, fun _ => trivial⟩ | cases e
    · exact calls_via (k := 1) (Fed.relayed_ora k x s) back_ora

/-! ## The claims -/
theorem bounds_of (t : Transfer) (f : Counted.Forgery.Numbers.Claims) (f' : Counted.KeyOnly.Claims) : Bounds := by
  intro bits G k D x ok e s cap home thr len laid sized
  obtain ⟨F, hF⟩ := f.1 G k D x ok e s cap home thr len
  obtain ⟨F', hF'⟩ := f' G k D x ok e s cap home thr len
  refine ⟨F, F', fun y => ?_⟩
  intro E r A M L S a hA room hS B wins
  have w (onMu : Bool) : wins onMu ≤ win k (adversaryWins onMu) B := by
    rw [win, plain_behind k hA.noTie]; exact (t bits G k ok laid sized).1 onMu r A S a room hS
  have calls (n) (hn : ∀ i, Law.Calls Call.isOra (A i) n) (i) : Law.Calls Counted.Forgery.Call.isOra (B i) (n + 2 * M) :=
    Law.calls_mono (calls_via (Fed.relay_calls k hn hA.moves i) back_ora) (by omega)
  have lift (Q n d h) (e : A = Q.shadow) (q : Keeps Q n d h M) :
      B = (lifted k Q).shadow ∧ (lifted k Q).Caps Counted.Forgery.Call.isOra 1 n d (h + 2 * M) :=
    ⟨(congrArg (behind k) e).trans (lifts k q).1, (lifts k q).2⟩
  refine ⟨w, fun v hv => back_gains (Fed.relay_sends k hA.moves) (Fed.relay_gains k hv hA.moves), calls, lift, (hF y).1 B (brief k hA), fun hD => ?_⟩
  have K := hF' y B (brief k hA) fun i => leaves_behind k (hD i)
  exact ⟨K, fun hs b => ⟨fun n hn hc => (w b).trans ((K.2.2 hs b).1 _ hc (calls n hn)),
    fun Q n d h e q hc => (w b).trans ((K.2.2 hs b).2 _ n d _ hc (lift Q n d h e q).2 (lift Q n d h e q).1)⟩⟩
abbrev far : Setup := { Moulin.wide with maxReshares := 2 ^ 64, maxAttempts := 2 ^ 64 }
theorem met_of (f : Counted.Forgery.Numbers.Claims) (m : Counted.KeyOnly.Met) : Met := by
  have z : far.members 0 = ({0, 1, 2, 3, 4} : Finset (Fin 8)) := Witness.on_zero
  have o : far.members 1 = ({5, 6, 7} : Finset (Fin 8)) := Witness.on_one
  have l : Laid far := ⟨⟨Witness.laid.ok.1, fun ρ => ⟨(Witness.laid.ok.2 ρ).1, by
    match ρ with
    | 0 => rw [z]; decide
    | 1 => rw [o]; decide
    | ρ + 2 => rw [show far.members (ρ + 2) = ∅ from Witness.on_more ρ]; simp, (Witness.laid.ok.2 ρ).2.2⟩⟩, Witness.laid.dense⟩
  have made (y m) : (ByteMove.Wit.plainKem.enc y m).1.length = 1568 := by
    show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  have key (d) : (ByteMove.Wit.plainKem.gen d).1.length = 1568 :=
    show (List.ofFn d ++ List.replicate 1504 0).length = 1568 by rw [List.length_append, List.length_ofFn, List.length_replicate]
  obtain ⟨A, hA, hD⟩ := m far ⟨0, 2 ^ 30, 0⟩ (by norm_num)
  obtain ⟨a, size, hints⟩ := some_leaf (hA.2 fun _ => []).2 (hD fun _ => [])
  refine ⟨far, ⟨ByteMove.Wit.plainKem, id, 2 ^ 39⟩, fun _ => .ask (.start (1 : Fin 8) []) fun _ => .ret a,
    ⟨l.ok, fun j => (l.point_le (mem_filter.2 ⟨mem_univ j, rfl⟩)).2, fun _ => rfl, made⟩, l, ⟨key, fun a b _ => made a b, fun _ => Iff.rfl⟩,
    by simp [Room], rfl, rfl, by rw [z]; decide, ?_, ?_, fun d => ⟨(key d).trans_le (by norm_num), (List.length_ofFn.le).trans (by norm_num)⟩,
    fun _ => ⟨by norm_num [isStart], fun _ => trivial⟩, fun h => absurd (h fun _ => []).1 (by decide), fun _ _ => hints,
    ⟨⟨⟨Unit, Unit, Unit, 0⟩, fun _ => 1, fun _ => .ask (.start (1 : Fin 8) []) fun _ => .ret a⟩, rfl,
      ⟨by simp [Quantum.mass], fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, fun _ => ⟨fun _ => trivial, by norm_num [Call.isOra], fun _ => trivial⟩⟩, fun ε => ?_⟩
  · decide +kernel
  · exact fun _ => show 3 < 2 ^ 256 by norm_num
  refine ⟨⟨fun _ => ⟨by norm_num [Call.isOra], fun _ => trivial⟩, by norm_num, fun _ => ⟨⟨by decide +kernel, fun _ => trivial⟩, fun _ => size⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, by simp [Sizes],
    show 8 + 2 ^ 64 + 2 ^ 23 + 2 ^ 64 + 2 ^ 64 + 2 ^ 64 + 2 ^ 39 + 2 ^ 72 + 2 ^ 30 < 2 ^ 256 by norm_num, fun y hy => ?_⟩
  exact fun i hi => ((f.2.2.1 far ⟨2 ^ 72, 2 ^ 30, ε⟩ y 72 (by simp) ⟨by decide +kernel, le_rfl, le_rfl⟩ (18, 9, 5) (by simp) hy).2 i hi).trans (by norm_num)
theorem voids_holds : Voids := by
  refine ⟨fun n M => ?_, fun n d rest h0 h => ?_⟩
  · intro c e
    have c0 : 0 ≤ c := by positivity
    refine ⟨fun hn hM => ?_, fun hn => ?_⟩
    · have : c ≤ 2.5 * 2 ^ 128 := by
        have a : ((n + 2 * M : ℕ) : ℝ) ≤ (2 ^ 128 + 2 * 2 ^ 71 : ℕ) := Nat.cast_le.2 (by omega)
        have b : (own (2 * M) : ℝ) ≤ (2 ^ 43 * (2 * 2 ^ 71 + 2) : ℕ) := Nat.cast_le.2 (Nat.mul_le_mul_left _ (by omega))
        refine (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num)) b).trans ?_
        norm_num
      calc e ≤ 5 * (2.5 * 2 ^ 128) / 2 ^ 256 + 7 * (2.5 * 2 ^ 128) ^ 2 / 2 ^ 512 := by unfold e; gcongr
        _ ≤ _ := by norm_num
    · have : (2 : ℝ) ^ 254 ≤ c := by
        have a : ((2 ^ 253 : ℕ) : ℝ) ≤ (n + 2 * M : ℕ) := Nat.cast_le.2 (by omega)
        refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a zero_le_two) (Nat.cast_nonneg (own (2 * M))))
        norm_num
      calc (1 : ℝ) ≤ 5 * 2 ^ 254 / 2 ^ 256 + 0 := by norm_num
        _ ≤ e := by unfold e; gcongr; positivity
  · have a : ((2 ^ 252 : ℕ) : ℝ) ≤ d * n := by exact_mod_cast h
    have b : (1 / 4 : ℝ) ≤ √(d * n / 2 ^ 256) := Real.le_sqrt_of_sq_le (by
      rw [le_div_iff₀ (by positivity)]; refine le_trans ?_ a; norm_num)
    exact one_le_pow₀ (by linarith)
end Refine.MoulinMajority.Attempts.Counted
