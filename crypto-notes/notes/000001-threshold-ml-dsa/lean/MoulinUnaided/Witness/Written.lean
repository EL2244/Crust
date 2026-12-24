import MoulinUnaided.Witness.CrossedKeys
import MoulinUnaided.Proof.Active.Written
/-! # Contexts in the shape of the specification: an echo passes, and the premises are needed

The parties 0 and 1 have one host each, and the four slots are those of `Witness.Crossed`. Party 2 has no host. The session runs on the task
`false`, where each party has its own number. In the task `true` the parties 0 and 2 have changed their numbers. The controls hold for any KEM and PRF
and do not bound the other terms, so they speak against a claim only for a KEM and a PRF that are good. -/
noncomputable section
namespace MoulinUnaided.Written.Witness
open Classical Common Common.Channels Function Suite
open KeyChain (Context)
open Crossed (Reader stream faults gate gated held Held Holds Free held_get le_sure network_eq net)
open Crossed.Witness (fourSlots pr_sure pr_two fails_own put put_apply)
open scoped ENNReal

@[reducible] def trio : KeyChain.Plan := ⟨Bool × Bool, Unit, Unit, Fin 3, Unit, fun x => some ((), x.1), id, fun _ => (0, 1), id⟩
def hosts : Fin fourSlots.U → trio.Id := Fin.castSucc
@[reducible] def form {Dg : Type} (hash : Bool → Dg) (corrupt : Fin 3 → Prop) : Format trio :=
  ⟨Bool, Dg, hash, fun _ => false, fun t i => if t then 2 - i else i, corrupt, false⟩
variable {K₀ K X Y Dg : Type} {κ : Capsule K₀} {hash : Bool → Dg} {corrupt : Fin 3 → Prop}
abbrev Game (φ : Format trio) (κ : Capsule K₀) (K Y : Type) := Reader trio κ fourSlots Empty (fun _ => Unit) (Sender φ κ) K Y
/-- Each party gets the ciphertext of the other, and both read the stream of `x`. -/
def echo (φ : Format trio) (x : Bool × Bool) : Game φ κ K Y :=
  .ask (.inl (.inr (.inl (.send (0 : Fin 4))))) fun c₀ => .ask (.inl (.inr (.inl (.send (1 : Fin 4))))) fun c₁ =>
  .ask (.inl (.inr (.inr (((), false), (1 : Fin 4), (0 : Fin 2), c₀)))) fun _ => .ask (.inl (.inr (.inr (((), true), (0 : Fin 4), (1 : Fin 2), c₁)))) fun _ =>
  .ask (.inr (false, x)) fun r => .ask (.inr (true, x)) fun r' => .ret (r = r')
/-- The network encapsulates to party 0 itself. It hands the ciphertext of party 0 to party 1 in the name of the sender `i` on the task `t`,
learns that half, and foretells a stream of party 0. -/
def spoof [AddCommGroup K] (G : K₀ → Input (form hash corrupt) κ → K) (F : K → X ⊕ Unit → Y × K) (hashed : Bool × Bool → X) (t : Bool)
    (i : {i // corrupt i}) (x : Bool × Bool) : Game (form hash corrupt) κ K Y :=
  .ask (.inl (.inr (.inl .keys))) fun ek => .draw (κ.encaps (ek (0 : Fin 2))) fun c => .ask (.inl (.inr (.inl (.send (1 : Fin 4))))) fun c₁ =>
  .ask (.inl (.inr (.inl (.half (1 : Fin 2) c₁ (t, i, c.1))))) fun k => .ask (.inl (.inr (.inr (((), false), (1 : Fin 4), (0 : Fin 2), c.1)))) fun _ =>
  .ask (.inr (false, x)) fun r => .ret (r = stream (π := trio) F hashed (k + G c.2 (input (form hash corrupt) false 1 0 c.1 c₁)) () x.1 x)
abbrev Always (corrupt : Fin 3 → Prop) (p : ∀ (K₀ K X Y Dg : Type) (κ : Capsule K₀) (hash : Bool → Dg) [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y]
    [Fintype K₀] [Inhabited K₀] (_ : K₀ → Input (form hash corrupt) κ → K) (_ : K → X ⊕ Unit → Y × K), (Bool × Bool → X) → Bool × Bool → Prop) : Prop :=
  ∀ K₀ K X Y Dg κ hash [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] G F hashed x, p K₀ K X Y Dg κ hash G F hashed x
/-- **The premises can be met, and the echo passes** unless a decapsulation fails. It does so on any format, such as one whose numbers fall while
the parties rise, so it tests neither numbers nor order. -/
def Passes : Prop := Always (· = 2) fun _ K _ Y _ κ hash _ _ _ _ _ _ G F hashed x => let φ := form hash (· = 2)
  φ.Fits hosts ∧ Rising (echo φ x : Game φ κ K Y) ∧ InUse.Uses (echo φ x : Game φ κ K Y) 2 ∧
  Rising (spoof G F hashed true ⟨2, rfl⟩ x) ∧ InUse.Uses (spoof G F hashed true ⟨2, rfl⟩ x) 2 ∧
  (∀ (ψ : Format trio) (G' : _ → Input ψ κ → K), 1 - 2 * κ.failure ≤ Crossed.chance hosts (onInput ψ hosts G') F hashed (echo ψ x) .closed) ∧
  let ψ := { φ with task := fun _ => true }; ψ.Fits hosts ∧ ψ.number (ψ.task ()) 1 < ψ.number (ψ.task ()) 0
/-- **The term for the hash of tasks is needed.** If both tasks have one hash, the corrupt party 2 foretells a stream of the honest pair, and the
solver finds the collision. If the hashes differ, it does so only by a guess and the terms of the keys. -/
def Collides : Prop := Always (· = 2) fun _ _ _ Y _ κ hash _ _ _ _ _ _ G F hashed x => ∀ x₀,
  let φ := form hash (· = 2); let D := spoof G F hashed true ⟨2, rfl⟩ x; let F₀ := onInput φ hosts G
  (hash true = hash false → 1 - 2 * κ.failure ≤ Crossed.chance hosts F₀ F hashed D .closed ∧ clash φ hosts G F hashed D .closed x₀ = 1) ∧
  (Injective hash → Injective hashed → ∀ ε ε', Random φ hosts G F hashed D .closed ε' →
    (∀ a, κ.kem.cca .closed (toCca F₀ (Crossed.network hosts F hashed D) a) ≤ ε) →
    Crossed.chance hosts F₀ F hashed D .closed ≤ 1 / Fintype.card Y + faults κ fourSlots + 4 * (ε + 3 * ε'))
/-- **The premise on senders is needed.** If a host gives its half in the name of an honest peer, the network foretells the stream with no
collision of the hash. Two contexts then have one input surely, so `ToHash` fails without this premise. -/
def Named : Prop := Always (fun _ => True) fun _ _ _ _ _ κ hash _ _ _ _ _ _ G F hashed x => ∀ x₀,
  let φ := form hash fun _ => True; let D := spoof G F hashed false ⟨0, trivial⟩ x
  1 - 2 * κ.failure ≤ Crossed.chance hosts (onInput φ hosts G) F hashed D .closed ∧ (Injective hash → clash φ hosts G F hashed D .closed x₀ = 0) ∧
  collision .closed (fun y => pure (write φ hosts y))
    (Crossed.toTwins (write φ hosts) (toPrfOfSlots (onInput φ hosts G) (Crossed.network hosts F hashed D)) x₀) = 1
/-- Two origins on one task, the pair of 0 and 1 in both orders, and a program that reads under both. -/
@[reducible] def both : KeyChain.Plan := ⟨Bool, Bool, Bool, Fin 3, Unit, fun x => some (x, false), id, fun b => if b then (1, 0) else (0, 1), fun _ => ()⟩
@[reducible] def one : Format both := ⟨Unit, Unit, id, fun _ => (), fun _ i => i, (· = 2), ()⟩
def cross : Reader both κ fourSlots Empty (fun _ => Unit) (Sender one κ) K Y :=
  .ask (.inl (.inr (.inl (.send (0 : Fin 4))))) fun c₀ => .ask (.inl (.inr (.inl (.send (1 : Fin 4))))) fun c₁ =>
  .ask (.inl (.inr (.inr ((false, false), (1 : Fin 4), (0 : Fin 2), c₀)))) fun _ => .ask (.inl (.inr (.inr ((true, false), (0 : Fin 4), (1 : Fin 2), c₁)))) fun _ =>
  .ask (.inr (false, false)) fun r => .ask (.inr (false, true)) fun r' => .ret (r = r')
/-- **Rising pairs are needed.** A pair and the same pair in falling order have one input on one task, and `ToHash` fails for a program that reads
under both. No control shows that distinct numbers are needed. -/
def Falling : Prop := (∀ (K₀ : Type) (π : KeyChain.Plan) (φ : Format π) (κ : Capsule K₀) (σ : Slots) (party : Fin σ.U → π.Id) o o' (c c' : κ.CT),
  φ.task o = φ.task o' → π.ends o' = (π.ends o).swap →
  write φ party (.inr (.inr (o, false, c, c'))) = write φ party (.inr (.inr (o', true, c', c)))) ∧ one.Fits hosts ∧
  ∀ (K₀ K X Y : Type) (κ : Capsule K₀) [Inhabited Y] [AddCommGroup K] [Fintype K] (G : K₀ → Input one κ → K) (F : K → X ⊕ Unit → Y × K) hashed x₀,
    clash one hosts G F hashed cross .closed x₀ = 0 ∧ collision .closed (fun y => pure (write one hosts y))
      (Crossed.toTwins (write one hosts) (toPrfOfSlots (onInput one hosts G) (Crossed.network (π := both) hosts F hashed cross)) x₀) = 1

/-! ## Proofs -/
theorem free₀ : Free (π := trio) (κ := κ) (σ := fourSlots) hosts (fun _ => none) ((), false) (1 : Fin 4) (0 : Fin 2) :=
  ⟨rfl, rfl, rfl, by decide, fun _ _ e => nomatch e⟩
theorem free₁ (c c' : κ.CT) : Free (π := trio) hosts (put (fun _ => none) ((), false) (held (π := trio) ((), false) (1 : Fin 4) (0 : Fin 2) c c'))
    ((), true) (0 : Fin 4) (1 : Fin 2) :=
  ⟨by simp [put_apply], rfl, rfl, by decide, fun t p e => by
    rcases held_get (π := trio) (T := fun _ => none) (s := ((), false)) e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(by decide : (1 : Fin 4) ≠ 0), nomatch e]⟩
theorem fits (hash : Bool → Dg) : (form hash (· = 2)).Fits hosts := ⟨(by decide : ∀ t : Bool, Injective fun i : Fin 3 => if t then 2 - (i : ℕ) else i), fun _ _ _ _ => rfl, by decide, (by decide : ∀ u, ¬ hosts u = 2)⟩
theorem law_then {α : Type} {p : Prog Empty (fun _ => Unit) α} {f : α → Prog Empty (fun _ => Unit) Prop} {c} (h : ∀ a, Env.closed.law (f a) True ≤ c) :
    Env.closed.law (p.bind f) True ≤ c := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact (law_sample (E := Env.closed) d _).trans_le (mean_le _ fun b _ => ih b)
  | ask x => exact x.elim
section
variable {O H α : Type} {RO : O → Type} [Fintype K] [Nonempty K] {T : H → Option K}
theorem kept (y : O ⊕ H) : Leaves (fun r => (∀ z, y = .inr z → r.2 z ≠ none) ∧ ∀ z, T z ≠ none → r.2 z ≠ none) (keeps (V := RO) (fun _ => unif K) y T) := by
  rcases y with y | y
  · exact fun _ => ⟨nofun, fun _ => id⟩
  rcases e : T y with _ | v <;> simp only [keeps, e]
  · refine fun v => ⟨fun z q => by cases q; simp, fun z q => ?_⟩
    by_cases w : z = y
    · subst w; simp
    · simpa only [Function.update, dif_neg w] using q
  · exact ⟨fun z q => by cases q; simp [e], fun _ => id⟩
theorem stays {y y'} (h : T y ≠ none) (h' : T y' ≠ none) (p : Prog (O ⊕ H) (Two RO fun _ => K) α) :
    Leaves (fun r => r.2 y ≠ none ∧ r.2 y' ≠ none) (p.serve (keeps fun _ => unif K) T) :=
  Leaves.serve (B := fun T : H → Option K => T y ≠ none ∧ T y' ≠ none) _ (fun x _ q => (kept x).mono fun _ r => ⟨r.2 _ q.1, r.2 _ q.2⟩) p T ⟨h, h'⟩
end
variable [Inhabited Y] [AddCommGroup K]
theorem foretold (G : K₀ → Input (form hash corrupt) κ → K) (F : K → X ⊕ Unit → Y × K) (hashed : Bool × Bool → X) {t i} (x)
    (e : ∀ c c' : κ.CT, input (form hash corrupt) t i.1 1 c c' = input (form hash corrupt) false 0 1 c c') :
    1 - 2 * κ.failure ≤ Crossed.chance hosts (onInput (form hash corrupt) hosts G) F hashed (spoof G F hashed t i x) .closed := by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  rw [Crossed.chance, Crossed.real_eq]
  refine (pr_two (drawAll (κ := κ) (σ := fourSlots)) (fun w => κ.encaps (w.1 (0 : Fin 2)).1) (fun w c =>
    κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1 ≠ (w.2 1).2 ∨ κ.decaps (w.1 (0 : Fin 2)).2 c.1 ≠ c.2) (by positivity) (fun w c ok => ?_) ?_).trans_eq rfl
  · push Not at ok
    simp only [Prog.serve, gate, if_pos free₀, Prog.bind, Prog.via, Crossed.keyed, Prog.pure_eq, Option.bind_some,
      update_self, Option.map_some, held, Held.from, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    refine ⟨?_, id⟩
    rw [← ok.1, ← ok.2]
    exact congrArg (fun z => stream (π := trio) F hashed (G _ z + _) () x.1 x) (e ..).symm
  · refine (mean_mono _ fun w _ => mean_ind_or_le ..).trans ?_
    simp only [mean_const, mean_add]
    rw [Channels.fails, fails_own, two_mul, ENNReal.ofReal_add f0 f0]
theorem twinned [Fintype K] (G : K₀ → Input (form hash corrupt) κ → K) (F : K → X ⊕ Unit → Y × K) (hashed : Bool × Bool → X) {t i} (x x₀)
    (e : ∀ c c' : κ.CT, input (form hash corrupt) t i.1 1 c c' = input (form hash corrupt) false 0 1 c c') : let φ := form hash corrupt
    collision .closed (fun y => pure (write φ hosts y))
      (Crossed.toTwins (write φ hosts) (toPrfOfSlots (onInput φ hosts G) (Crossed.network hosts F hashed (spoof G F hashed t i x))) x₀) = 1 := by
  intro φ
  refine (pr_sure True ?_).trans (if_pos trivial)
  refine Leaves.bind (P := fun y => y.1 ≠ y.2 ∧ write φ hosts y.1 = write φ hosts y.2) (Leaves.bind (P := fun r => ∃ y : _ × _,
    (∃ a, r.2 (a, y.1) ≠ none ∧ r.2 (a, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ write φ hosts y.1 = write φ hosts y.2) (fun w => ?_) fun r h => ?_) fun _ h => eq_true h
  swap
  · show _ ∧ _
    rw [dif_pos h]; exact h.choose_spec.2
  obtain ⟨s, hs⟩ : ∃ s, Channels.slotOf (σ := fourSlots) (fun s => (w.2 s).1) (1 : Fin 2) (w.2 (1 : Fin 4)).1 none = some s := by
    unfold Channels.slotOf; rw [if_neg (by simp), dif_pos ⟨(1 : Fin 4), rfl, rfl⟩]; exact ⟨_, rfl⟩
  show Leaves _ (Prog.serve _ (Prog.via _ _) _)
  rw [network_eq, via_via]
  intro c
  simp only [Prog.serve, gate, if_pos free₀, Prog.bind, Prog.via, net, exchange, spared, hs, Prog.pure_eq, Option.bind_some, Option.elim,
    update_self, Option.map_some, held, Held.from, Bool.false_eq_true, if_false, Bool.not_false, if_true]
  refine (kept _).bind fun r q => ?_
  erw [hs]
  refine Leaves.bind (kept (.inr (s, _))) fun r' q' => (stays (q'.2 _ (q.1 _ rfl)) (q'.1 _ rfl) _).mono fun r q => ⟨(_, _), ⟨s, q⟩, nofun, ?_⟩
  exact e ..
omit [Inhabited Y] in
theorem spoof_rises (G : K₀ → Input (form hash corrupt) κ → K) (F : K → X ⊕ Unit → Y × K) (hashed : Bool × Bool → X) (t i x) :
    Rising (spoof G F hashed t i x) :=
  ⟨le_rfl, fun _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩
omit [Inhabited Y] [AddCommGroup K]
theorem no_clash (inj : Injective hash) (B : Prog Empty (fun _ => Unit) (Bool × Bool)) : collision .closed (fun t => pure (hash t)) B = 0 :=
  (pr_sure False ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => by
    exact eq_false fun q : y.1 ≠ y.2 ∧ hash y.1 = hash y.2 => q.1 (inj q.2))).trans (if_neg id)
theorem passes : Passes := fun K₀ K X Y Dg κ hash _ _ _ _ _ _ G F hashed x => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  refine ⟨fits hash, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    by simp [InUse.Uses, echo, Prog.Calls, InUse.shows, InUse.opens], spoof_rises .., by simp [InUse.Uses, spoof, Prog.Calls, InUse.shows, InUse.opens],
    fun ψ G => ?_, ⟨(fits hash).1, fun _ _ _ _ => rfl, (fits hash).2.2⟩, (by decide : 1 < 2)⟩
  have a := KeyChain.pr_unless Env.closed (drawAll (κ := κ) (σ := fourSlots)) (p := fun _ => .ret True)
    (q := fun w => (gated hosts (echo ψ x : Game _ κ K Y)).via (Crossed.keyed F hashed (onInput _ hosts G) w fun _ p => (w.2 p.slot).2))
    (fun w => κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1 ≠ (w.2 1).2 ∨ κ.decaps (w.1 (fourSlots.host 0)).2 (w.2 0).1 ≠ (w.2 0).2) fun w ok => by
      push Not at ok
      refine le_sure ?_ _
      simp only [gated, echo, Prog.serve, gate, if_pos free₀, Prog.bind, Prog.map_eq, Prog.via, Crossed.keyed, Prog.pure_eq]
      erw [if_pos (free₁ ..)]
      simp only [Prog.bind, Prog.via, Crossed.keyed, Prog.pure_eq, Option.bind_some, update_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
        and_false, if_true, if_false, Option.map_some, held, Held.from, Bool.not_false, Bool.not_true]
      refine ⟨?_, id⟩
      show stream (π := trio) F hashed (_ + onInput _ hosts G (κ.decaps (w.1 (fourSlots.host 0)).2 (w.2 0).1) _) _ _ _ =
        stream (π := trio) F hashed (_ + onInput _ hosts G (κ.decaps (w.1 (fourSlots.host 1)).2 (w.2 1).1) _) _ _ _
      rw [ok.1, ok.2, add_comm]
  rw [pr_sure True (by exact fun _ => rfl), if_pos trivial, ← Crossed.real_eq, ← mean_ind_true, mean_map] at a
  have b := ENNReal.toReal_le_of_le_ofReal (by positivity) (Crossed.fails_two (κ := κ) (σ := fourSlots) 1 0)
  unfold Crossed.chance; linarith
theorem named : Named := fun _ _ _ _ _ _ _ _ _ _ _ _ _ G F hashed x _ => 
  ⟨foretold G F hashed x fun _ _ => rfl, fun inj => no_clash inj _, twinned G F hashed x _ fun _ _ => rfl⟩
theorem falling : Falling := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ t e => by simp [write, e, t], ⟨fun _ => Fin.val_injective, by decide, by decide, (by decide : ∀ u, ¬ hosts u = 2)⟩,
    fun K₀ K X Y κ _ _ _ G F hashed x₀ => ⟨(pr_sure False ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => by
      exact eq_false fun q : y.1 ≠ y.2 ∧ _ => q.1 rfl)).trans (if_neg id), (pr_sure True ?_).trans (if_pos trivial)⟩⟩
  have f₀ : Free (π := both) (κ := κ) (σ := fourSlots) hosts (fun _ => none) (false, false) (1 : Fin 4) (0 : Fin 2) :=
    ⟨rfl, rfl, rfl, by decide, fun _ _ e => nomatch e⟩
  have f₁ (c c' : κ.CT) : Free (π := both) hosts (put (fun _ => none) (false, false) (held (π := both) (false, false) (1 : Fin 4) (0 : Fin 2) c c'))
      (true, false) (0 : Fin 4) (1 : Fin 2) := ⟨by simp [put_apply], rfl, rfl, by decide, fun t p e => by
    rcases held_get (π := both) (T := fun _ => none) (s := (false, false)) e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [(by decide : (1 : Fin 4) ≠ 0), nomatch e]⟩
  refine Leaves.bind (P := fun y => y.1 ≠ y.2 ∧ write one hosts y.1 = write one hosts y.2) (Leaves.bind (P := fun r => ∃ y : _ × _,
    (∃ a, r.2 (a, y.1) ≠ none ∧ r.2 (a, y.2) ≠ none) ∧ y.1 ≠ y.2 ∧ write one hosts y.1 = write one hosts y.2) (fun w => ?_) fun r h => ?_) fun _ h => eq_true h
  swap
  · show _ ∧ _
    rw [dif_pos h]; exact h.choose_spec.2
  obtain ⟨s, h1⟩ : ∃ s, Channels.slotOf (σ := fourSlots) (fun s => (w.2 s).1) (1 : Fin 2) (w.2 (1 : Fin 4)).1 none = some s := by
    unfold Channels.slotOf; rw [if_neg (by simp), dif_pos ⟨(1 : Fin 4), rfl, rfl⟩]; exact ⟨_, rfl⟩
  obtain ⟨s', h0⟩ : ∃ s, Channels.slotOf (σ := fourSlots) (fun s => (w.2 s).1) (0 : Fin 2) (w.2 (0 : Fin 4)).1 none = some s := by
    unfold Channels.slotOf; rw [if_neg (by simp), dif_pos ⟨(0 : Fin 4), rfl, rfl⟩]; exact ⟨_, rfl⟩
  show Leaves _ (Prog.serve _ (Prog.via _ _) _)
  rw [network_eq, via_via]
  simp only [gated, cross, Prog.serve, gate, if_pos f₀, Prog.bind, Prog.map_eq, Prog.via, net, exchange, Prog.pure_eq]
  erw [if_pos (f₁ ..)]
  simp only [Prog.bind, Prog.via, exchange, spared, Prog.pure_eq, Option.bind_some, update_apply, Prod.mk.injEq, Bool.false_eq_true,
    Bool.true_eq_false, and_true, if_true, if_false, Option.map_some, held, Held.from, Bool.not_false]
  repeat erw [h1]
  repeat erw [h0]
  simp only [Option.elim, Prog.bind, Prog.serve]
  refine (kept _).bind fun r₁ q₁ => (kept _).bind fun r₂ q₂ => (kept _).bind fun r₃ q₃ => (kept _).bind fun r₄ q₄ => ?_
  exact ⟨(_, _), ⟨s, q₄.2 _ (q₃.2 _ (q₂.2 _ (q₁.1 _ rfl))), q₄.1 _ rfl⟩, nofun, rfl⟩
theorem collides : Collides := fun K₀ K X Y Dg κ hash _ _ _ _ _ _ G F hashed x x₀ => by
  intro φ D F₀
  refine ⟨fun e => ⟨foretold G F hashed x fun _ _ => by simp [input, e], le_antisymm (Env.pr_le_one ..) ?_⟩, fun inj inj' ε ε' rnd cca => ?_⟩
  · exact (twinned G F hashed x x₀ fun _ _ => Prod.ext e rfl).ge.trans
      (toHash _ _ _ _ _ _ trio φ κ fourSlots hosts G F hashed D .closed x₀ (fits hash) (spoof_rises ..))
  · have p := (priced many_keys toHash InUse.oneTerm _ _ _ _ _ _ trio φ κ fourSlots hosts G F hashed D .closed x₀ (fits hash) (spoof_rises ..) ε ε' rnd).1 cca
    rw [show clash φ hosts G F hashed D .closed x₀ = 0 from no_clash inj _] at p
    have a := Crossed.claim_of pair_keys _ _ _ _ _ _ _ trio κ fourSlots hosts F₀ F hashed D .closed (fits hash).2.2.1 x
    have b : collision Env.closed (fun x => pure (hashed x)) (Crossed.toClash (Y := Y) hashed (Crossed.apart (Crossed.judged hosts F₀ D)) x) = 0 :=
      (pr_sure False ((Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun y _ => by
        exact eq_false fun q : y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 => q.1 (inj' q.2))).trans (if_neg id)
    have c : Env.closed.law (aside (fun _ => unif Y) (Crossed.apart (Crossed.judged hosts F₀ D))) True ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      rw [aside, Crossed.apart_serve, _root_.map_bind, law_sample]
      refine mean_le _ fun w _ => (law_sample (E := Env.closed) (κ.encaps (w.1 (0 : Fin 2)).1) _).trans_le (mean_le _ fun c _ => ?_)
      simp only [Prog.serve, Crossed.judging, Crossed.judge, if_pos free₀, Prog.bind, Prog.map_eq, Crossed.beneath, KeyChain.publicSide, Prog.pure_eq,
        Option.not_mem_none, false_and, exists_false, if_false, Crossed.Under.init, Prog.bind_assoc]
      refine law_then fun k => ?_
      rw [Exchanges.lookup_none rfl]
      generalize stream (π := trio) F hashed _ () x.1 x = v
      refine (law_sample (E := Env.closed) (unif Y) _).trans_le ((mean_mono _ fun y _ => ?_).trans_eq ((mean_ind_eq _ (b := v)).trans (unif_apply ..)))
      rw [← Env.ofReal_pr, pr_sure (y = v) (by exact propext ⟨And.left, (⟨·, id⟩)⟩)]
      by_cases e : y = v <;> simp [e, ind]
    have d := ENNReal.toReal_mono (by simp) c
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at d
    dsimp only at a
    unfold Env.Pr at a
    push_cast at p
    linarith
end MoulinUnaided.Written.Witness
