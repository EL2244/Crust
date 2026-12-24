import Block.Witness.Main
import Block.Proof.Quantum.Top
/-! # The premises on quantum adversaries can be met, and the counts can fail -/
noncomputable section
namespace Block.Quantum.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Block.Witness _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (law_mono)
open MoulinTracked.Signer (Kit lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit]

abbrev oneSlot : Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- Both inputs with equal weight, and an empty answer register. -/
def both : oneSlot.Basis → ℂ := fun z => if z.2.1 = 0 then (√2 : ℝ)⁻¹ else 0
/-- One call of `H` in superposition over two points, and then the forger of `Witness.Main`. -/
def probing (msg : Bytes) : Forger caps := ⟨oneSlot, both, fun i =>
  .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (after (forger msg i) .ret)⟩
/-- **A quantum adversary meets all premises and reaches the goal with a positive chance**, at any kit, and the caps lie in the range of
both kits on lines. It has one quantum call, four classical calls and 14 other moves. -/
def Probes : Prop := (∀ [Kit] msg, Inside caps (probing msg) 2 1 1 4 14 ∧ Sized caps 1 1 4 14 ∧ 0 < forgery caps {1} (probing msg).shadow) ∧
  @Range lines18 caps (2 ^ 60) ∧ @Range wide18 caps (2 ^ 60)
/-- Control: the circuit keeps the quantum call, so it does not meet the count 0. -/
def KeepsCall : Prop := ∀ [Kit] msg n, ¬ (circuit caps {1} (probing msg) 4 14).Caps MoulinTracked.Signer.Call.isOracle 1 0 1 n
/-- A request that names no attempt. -/
def idle : Request τ := ⟨hold0, {0, 1}, [], .keygen 0⟩
/-- An adversary with no call of an oracle. It has party 0 coordinate a request and run its last step. -/
def asking : Forger caps := ⟨oneSlot, both, fun _ => .ask (.step 0 0 (.inl (.coordinate idle))) fun _ =>
  .ask (.step 0 0 (.inr (.last 0 0 0))) fun _ => .ret ⟨hold0, [], sig0 0⟩⟩
/-- Control: the reduction makes calls of its own. With no room for them, the circuit does not have its distribution. -/
def NeedsRoom : Prop := ∀ [Kit], Counts caps asking 0 0 0 2 ∧ ¬ Same (reduction caps ∅ asking.shadow ()) ((circuit caps ∅ asking 0 0).shadow ())

theorem mass_both : mass both = 1 := by
  have : ‖((√2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by simp [Real.sq_sqrt]
  simp only [mass, both, Fintype.sum_prod_type, apply_ite (‖·‖ ^ 2 : ℂ → ℝ), this]
  simp
section
variable {c : Move (scheme caps) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
open Prog.Calls
include hb in
theorem calls_keygen : keygen.Calls c (14 * b) := by
  have m (y : Move (scheme caps)) (h : y.isOracle = false) : (Common.call y : Relay _).Calls c b := (Prog.Calls.call _).mono (hb y h)
  have g (n x) : (go n x).Calls c b := (m _ rfl).map
  have l (y) : (look y).Calls c b := m _ rfl
  have r (n x p) : (round n x p).Calls c (2 * b) := bind_le (g n x) (fun _ => bind_le (l _) (fun _ => pure _ 0) le_rfl) (by omega)
  have v (n x p) : (vow n x p).Calls c (3 * b) :=
    bind_le (g n _) (fun _ => bind_le (l _) (fun _ => bind_le (g n _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  exact bind_le (m _ rfl).map (fun _ => bind_le (r ..) (fun _ => bind_le (r ..) (fun _ => bind_le (v ..) (fun _ => bind_le (r ..)
    (fun _ => bind_le (v ..) (fun _ => bind_le (g ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
include ha hb in
theorem calls_forger (msg i) : (forger msg i).Calls c (4 * a + 14 * b) := by
  have o (z) : (oracle z).Calls c a := (Prog.Calls.call _).mono (ha z)
  refine bind_le (calls_keygen hb) (fun _ => bind_le (o _) (fun _ => bind_le (a := a + a) ?_
    (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) (by omega)
  exact bind_le (o _) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) (by omega)
end
theorem can_marked {α : Type} {p : Relay α} (n : Live.Marked Move.isOracle p) (c : Config (scheme caps)) :
    Can table p c fun _ c' => c' = c := by
  induction p with
  | ret => exact .pure rfl
  | draw => exact n.elim
  | ask x k ih =>
    obtain ⟨h, n⟩ := n
    cases x <;> cases h
    exact .bind ((can_oracle _).mono fun _ _ ⟨_, e⟩ => by subst e; exact ih _ (n _))
theorem shadow_probing (msg i) : ∃ p : Relay (Bool → ZMod 2), Live.Marked Move.isOracle p ∧
    (probing msg).shadow i = p >>= fun _ => forger msg i :=
  ⟨every (S := oneSlot) fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2),
    Live.marked_every fun _ => ⟨rfl, fun _ => trivial⟩,
    congrArg (Prog.bind _) (funext fun _ => (shadow_after ..).trans (bind_ret _))⟩
theorem counts_probing (msg) : Counts caps (probing msg) 1 1 4 14 := by
  refine ⟨⟨mass_both, fun i => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, caps_after.2 (Law.spends_of_calls
    (calls_forger (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) msg i).law le_rfl fun _ _ _ => trivial)⟩⟩, fun i => ?_⟩
  obtain ⟨p, m, e⟩ := shadow_probing msg i
  rw [e]; clear e
  induction p with
  | ret => exact (calls_forger (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) msg i).law
  | draw => exact m.elim
  | ask x k ih => exact ⟨by simp [m.1], fun r => law_mono (ih r (m.2 r)) (by simp [m.1])⟩
omit kit in
theorem probes : Probes := by
  refine ⟨fun msg => ?_, ⟨by decide, by decide⟩, by decide, by decide⟩
  have C : Still fun _ => .keygen com (.keygen 0) := ⟨rfl, nofun⟩
  refine ⟨⟨rfl, by norm_num, by norm_num, counts_probing msg, by norm_num⟩,
    ⟨rfl, by decide, by decide, by decide, .inl ⟨le_rfl, by norm_num, by norm_num⟩⟩, adv_pos (cmd := fun _ => .keygen com (.keygen 0)) fun i c A => ?_⟩
  obtain ⟨p, m, e⟩ := shadow_probing msg i
  rw [e]
  refine .bind ((can_marked m c).mono ?_); rintro - _ rfl
  refine .bind ((can_keygen (fun _ ⟨_, _, _, _, e⟩ => nomatch e) rfl A).mono ?_)
  rintro _ c ⟨rfl, B, -, A⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  refine .pure ?_
  have new : (model caps).New c.log c.log.Answered true 4 ⟨hold0, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line C A.told l
    refine absurd e (not_le.2 (bears fun x p => p.elim (fun ⟨y, p⟩ => ?_) fun p => ?_).1)
    · obtain ⟨n, -, p⟩ := party.1 p; simpa using ((A.told.noted ..).1 p).2
    · exact by_contra fun b => p ⟨party.2 trivial, fun q => b (A.told.corrupt ▸ (party.1 q).1)⟩
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, protects C A.told one_pos (List.mem_singleton_self _) _⟩))
    (mem_true ⟨trivial, new⟩)
omit kit in
theorem keepsCall : KeepsCall := fun _ _ u => absurd (u.2 ()).2.1 (not_le.2 (card_pos.2 (singleton_nonempty _)))

/-- A host that notes whether an oracle was called. -/
def noting : (x : MoulinTracked.Signer.Call) → Bool → PMF (x.Reply × Bool)
  | .oracle z, _ => .pure (table z, true)
  | .mask .., s | .seed _, s | .sums _, s | .publish, s | .draw _, s | .block .., s | .commit .., s | .test .., s | .release .., s => .pure (none, s)
def Ends {α : Type} (p : Core.Boxed α) (s t : Bool) : Prop := ∀ r ∈ (lawWith noting p s).support, r.2 = t
theorem Ends.draw {α β : Type} {q : PMF β} {k : β → Core.Boxed α} {s t} (h : ∀ b ∈ q.support, Ends (k b) s t) : Ends (.draw q k) s t :=
  fun r m => let ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; h b hb r m
theorem Ends.ask {α : Type} {x} {k : MoulinTracked.Signer.Call.Reply x → Core.Boxed α} {s t} (h : ∀ v, Ends (k v) (s || x.isOracle) t) :
    Ends (.ask x k) s t := fun r m => by
  obtain ⟨b, hb, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
  refine h b.1 r ?_
  cases x <;> obtain rfl := (PMF.mem_support_pure_iff ..).1 hb <;> cases s <;> exact m'
theorem ends_true {α : Type} (p : Core.Boxed α) : Ends p true true := by
  induction p with
  | ret => exact fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw q k ih => exact .draw fun b _ => ih b
  | ask x k ih => exact .ask ih
theorem ends_cut {α : Type} {S : Regs} {t : Tree S MoulinTracked.Signer.Call MoulinTracked.Signer.Call.Reply α} {ok q} (a ψ)
    (u : t.Caps (fun _ => false) ok q 0 0) : Ends ((t.cut MoulinTracked.Signer.Call.isOracle a 0).shadow ψ) false false := by
  induction t generalizing ψ with
  | ret => exact fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw p k ih => exact .draw fun b hb => ih b ψ (u b hb)
  | ask x k ih =>
    unfold Tree.cut
    split_ifs with h
    · exact fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]
    · contradiction
    · exact .ask fun v => by simpa [h] using ih v ψ (u.2 v)
  | act m op k ih => exact .draw fun b _ => ih b _ (u.2 b)
  | layer => exact absurd u.2.2.1 (by decide)
theorem unsigned {P : Command τ → Prop} {n} (h : ∀ r, ¬ P (.sign r)) : (attempts P).encard ≤ n := by
  rw [show attempts P = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, p⟩ => h _ p, Set.encard_empty]; exact zero_le
theorem gathers {α : Type} (g : Config (shadow caps)) (n) (k : _ → Core.Boxed α) {key msg} (hc : ¬ g.log.Corrupt 0)
    (hs : ∀ r, ¬ ∃ i n, g.log.Started i n (.sign r)) (hr : (g.state 0).runs 0 = some (.gathering key msg)) :
    Ends ((((code caps ∅).host (.step 0 0 (.inr (.last 0 0 0))) (g, n)).bind fun r =>
      .ret ((⟨hold0, [], sig0 0⟩ : Forgery τ), r.2)).bind k) false true := by
  simp only [code, coreHost, toShadow, serve_call]
  rw [Model.answer, if_pos ⟨hc, unsigned fun r => by simpa using hs r, nofun⟩]
  refine .draw fun _ _ => ?_
  simp only [Machine.step, hr]
  exact .ask fun _ => ends_true _
theorem starts (g : Config (shadow caps)) (n) {r} (hc : ¬ g.log.Corrupt 0) (hs : ∀ i n t, ¬ g.log.Started i n t) :
    ∃ s : ℕ → Machine, ((code caps ∅).host (.step 0 0 (.inl (.coordinate r))) (g, n) = .draw (PMF.pure ()) fun _ => .ret (some (none, []),
      ⟨g.log.add (.step 0 0 (.inl (.coordinate r)) none []), s, g.shared⟩, n)) ∧ (s 0).runs 0 = some (.gathering r.share.key r.msg) := by
  simp only [code, coreHost, toShadow, serve_call]
  rw [Model.answer, if_pos ⟨hc, unsigned fun r => by simp [hs], fun _ => hs _ _⟩]
  exact ⟨_, rfl, by rw [@update_self _ _ (_)]; simp only [Machine.set, update_self]⟩
omit kit in
theorem needsRoom : NeedsRoom := by
  intro _
  have u : Counts caps asking 0 0 0 2 := ⟨⟨mass_both, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  refine ⟨u, fun same => ?_⟩
  have a : Ends ((circuit caps ∅ asking 0 0).shadow ()) false false := ends_cut _ _ ((within_plain ∅ u).1.2 ())
  have b : Ends (reduction caps ∅ asking.shadow ()) false true := by
    rw [code_run]
    show Ends (Prog.bind (Prog.bind ((code caps ∅).host (.step 0 0 (.inl (.coordinate idle))) (_, _)) _) _) _ _
    obtain ⟨s, e, hs⟩ := starts ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => .init,
      (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩
      (.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩) (r := idle)
      (by simp [Log.Corrupt]) fun _ _ _ => by simp [Log.Started]
    rw [e]
    exact .draw fun _ _ => gathers _ _ _ (by simp [Log.Corrupt, Log.add]) (fun r => by simp [Log.Started, Log.add]) hs
  obtain ⟨r, m⟩ := (lawWith noting (reduction caps ∅ asking.shadow ()) false).support_nonempty
  exact absurd ((b r m).symm.trans (a r (same _ _ _ ▸ m))) (by decide)
end Block.Quantum.Witness
