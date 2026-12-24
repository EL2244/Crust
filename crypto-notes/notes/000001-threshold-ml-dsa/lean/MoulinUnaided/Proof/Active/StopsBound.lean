import MoulinUnaided.Witness.ActiveStops
import MoulinUnaided.Proof.Active.StopsChain
import MoulinUnaided.Proof.Active.CutGuard
import MoulinUnaided.Proof.Active.ChainGate
/-! # After a changed ciphertext, the adversary with no cuts never goes on -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs)
open OneKey (Tools closed)
open EngineWire (Limits)
open EngineWire.Apart (Guard)
open EngineWire.Apart.Witness (Noted Kept Follows loud kept_move kept_quiet game_zero compiled_leaves)
open JoinedWhole (Want)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β γ K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {s : EngineWire.Name (Z.setup C R)} {i j : Fin Z.n}

omit [AddCommGroup (Octets 32)] in
theorem read_map {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
    (M : Model P.onBoard) (C) (win : LogGoal P β) (f : α → β) (A : Beside P Γ RX α) :
    readGame M C win (fun w => f <$> A w) = readGame M C (fun a => win (f a)) A := by
  simp only [readGame, serve_map, bind_map_left]
def isEngine : Want Q T.engine → Bool | .engine _ => true | _ => false
omit [AddCommGroup (Octets 32)] in
theorem lowering_loud (S : Crs (Z.setup C R)) (x : Move (heard Q T L n).onBoard) (w) :
    (lowering S x w).Calls loud (1 * (marks (τ := τ) (fun _ => false) false isEngine x).toNat) := by
  rcases x with (z | (p | z) | z) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
    · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
omit [AddCommGroup (Octets 32)] in
theorem answer_loud (bad) (x : Move (Real (heard Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite) (S) :
    (Apart.answer (τ := τ) bad 2 x S).Calls (marks (τ := τ) (fun _ => false) false isEngine)
      (1 * (Sum.elim (realMoves (τ := τ) (fun _ => false) false isEngine) (fun _ => false) x).toNat) := by
  have look {β : Type} (p : Looks (τ := τ) rounds β) : (looking (τ := τ) (P := heard Q T L n) p).Calls (marks (τ := τ) (fun _ => false) false isEngine) 0 := by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask x k ih => exact ⟨le_rfl, fun _ => ih _⟩
  rw [one_mul]
  rcases x with (x | ⟨i, n, x⟩ | i | ⟨c, y | y⟩) | p
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine (look _).bind_le (fun r => ⟨le_rfl, fun o => ?_⟩) (zero_add _).le
    cases o with
    | none => trivial
    | some o => exact (look _).bind_le (fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Prog.Calls.map ?_
    show Prog.Calls _ (ite _ _ _) _
    split_ifs
    exacts [(look _).map, trivial]
  · trivial
abbrev Asker (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Prog (Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)))
variable (party F₀) in
/-- `Kept`, for a program above the exchange, the simulator of the later rounds and the step to the engine's network. -/
def Low (g : Guard (Z.setup C R)) (P : β → Guard (Z.setup C R) → Prop) (q : Asker Q T L n κ σ X β) : Prop := ∀ v U bad S str B,
  Kept T.wider g (fun r => P r.1.1.1) (((q.serve (passing party F₀ v) U).serve (Apart.answer (τ := τ) bad 2) S).serve (lowering str) B)
theorem Low.bind {g} {P : β → Guard (Z.setup C R) → Prop} {P' : γ → Guard (Z.setup C R) → Prop} {p : Asker Q T L n κ σ X β} {f}
    (h : Low party F₀ g P p) (h' : ∀ a g', P a g' → Low party F₀ g' P' (f a)) : Low party F₀ g P' (p >>= f) := fun v U bad S str B => by
  rw [serve_seq, serve_seq, serve_seq]
  exact (h v U bad S str B).bind fun r _ m => h' _ _ m _ _ _ _ _ _
variable (hj : j ∈ (s.1.old ∪ s.1.new).erase i \ (Z.setup C R).C)
include hj
theorem low_call {w g} (f : Follows i j s w g) (y) :
    Low party F₀ g (fun r => Follows i j s (noted s i y r w)) (.ask y .ret : Asker Q T L n κ σ X _) := fun v U bad S str B => by
  have quiet (c : (passing party F₀ v y U).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isEngine) fun _ => false) 0) :
      Kept T.wider g (fun _ => Follows i j s w) ((((.ask y .ret : Asker Q T L n κ σ X _).serve (passing party F₀ v) U).serve
        (Apart.answer (τ := τ) bad 2) S).serve (lowering str) B) :=
    kept_quiet hj (Prog.Calls.serve (m := 0) (lowering_loud str) (Prog.Calls.serve (m := 0) (answer_loud bad) 
      (Prog.Calls.bind (p := passing party F₀ v y U) (a := 0) (b := 0) c fun _ => by trivial) _) _) f
  rcases y with (z | _ | _ | ⟨c, (_ | _ | _ | y) | y⟩) | y | ⟨e, a, u, c⟩
  iterate 6 first | exact quiet ⟨le_rfl, fun _ => trivial⟩ | exact quiet trivial
  · refine Kept.bind (p := lowering str (.ideal c (.inl (.engine y))) B) (P := fun r => Follows i j s (r.1.join.elim w (w.note i s y))) ?_
      fun _ _ m _ _ => by exact m
    simp only [lowering]
    split_ifs
    exacts [fun _ _ => f, (kept_move hj f y).bind fun _ _ m _ _ => by exact m, fun _ _ => f]
  · exact quiet ⟨le_rfl, fun _ => trivial⟩
  · exact quiet (public_calls ..).map
  · exact quiet (.ite (Prog.Calls.map (.ite ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ trivial)) trivial)
theorem low_watch (p : Asker Q T L n κ σ X α) {w g} (f : Follows i j s w g) : Low party F₀ g (fun r => Follows i j s r.2)
    (p.serve (fun y w => (.ask y fun r => .ret (r, noted s i y r w) : Asker Q T L n κ σ X _)) w) := by
  induction p generalizing w g with
  | ret => exact fun _ _ _ _ _ _ _ _ => f
  | draw d k ih => exact fun v U bad S str B => Kept.draw fun c => ih c f v U bad S str B
  | ask y k ih => exact (low_call hj f y).bind fun r _ m => ih r m
omit hj
/-- The word as a value of the type of forgeries. -/
def coded (P : Prop) : Forgery τ := ⟨⟨keyOf 0 0, 0, ∅, 0⟩, if P then [] else [default], [], 0, fun _ => false⟩
def spoken (a : Forgery τ) : Prop := a.msg = []
omit [AddCommGroup (Octets 32)] in
theorem coded_iff (P : Prop) : spoken (coded P) = P := by by_cases h : P <;> simp [spoken, coded, h]
omit [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] in
theorem game_coded (A : Player Q T L n κ σ X Prop) : game said A = game (told spoken) fun x => coded <$> A x := by
  rw [game, game, named, named, show upward (fun x => coded <$> A x) = fun w => coded <$> upward A w from funext fun _ => via_map .., read_map (τ := τ),
    show logged said = fun a w => logged (told spoken) (coded a) w from funext₂ fun a _ => congrArg pure (coded_iff a).symm]
omit [Fintype K₀] [Inhabited K₀] in
theorem hands {e : (plan T).S} {d : Bool} {f : κ.CT → κ.CT} {a b : Fin σ.n} (ha : party (σ.host a) = Crossed.Side.owner (π := plan T) (e, d))
    (hb : party (σ.host b) = Crossed.Side.owner (π := plan T) (e, !d)) (hosts : σ.host a ≠ σ.host b) (hf : ∀ c, f c ≠ c) (v) : ∃ U,
    ∀ p : Asker Q T L n κ σ X β, (.ask (.inr (.inr ((e, d), b, σ.host a, (v.2 a).1))) fun _ => .ask (.inr (.inr ((e, !d), a, σ.host b, f (v.2 b).1))) fun _ => p :
      Asker Q T L n κ σ X β).serve (passing party F₀ v) (fun _ => none, fun _ => none) =
    .ask (.inl (.oracle (.inr (.inl (.inl (early (e, !d))))))) fun _ => .ask (.inr (later (e, !d))) fun _ => p.serve (passing party F₀ v) U := by
  let p₁ := Crossed.held (π := plan T) (e, d) b (σ.host a) (v.2 b).1 (v.2 a).1
  let T₁ : Crossed.Holds (plan T) κ σ := update (fun _ => none) (e, d) (some p₁)
  have h₁ (O) : passing (Q := Q) (L := L) (n := n) party F₀ v (.inr (.inr ((e, d), b, σ.host a, (v.2 a).1))) (O, fun _ => none) = pure ((), O, T₁) := by
    simp only [passing]
    rw [if_pos ⟨rfl, ha, hb, hosts.symm, nofun⟩, if_neg nofun]; rfl
  have h₂ (O) : ∃ U, passing (Q := Q) (L := L) (n := n) party F₀ v (.inr (.inr ((e, !d), a, σ.host b, f (v.2 b).1))) (O, T₁) =
      .ask (.inl (.oracle (.inr (.inl (.inl (early (e, !d))))))) fun _ => .ask (.inr (later (e, !d))) fun _ => .ret ((), U) := by
    simp only [passing]
    rw [if_pos ⟨update_of_ne (by simp) .., hb, ha.trans (by rw [Crossed.Side.peer, Bool.not_not]), hosts, fun t p q => by
        by_cases c : t = (e, d)
        · subst c; cases (update_self ..).symm.trans q; exact fun c => hosts (congrArg σ.host c).symm
        · cases (update_of_ne c ..).symm.trans q⟩,
      if_pos ⟨p₁, by rw [Crossed.Side.peer, Bool.not_not]; exact update_self .., by
        cases d; exacts [fun q => hf _ (congrArg Prod.fst q).symm, fun q => hf _ (congrArg Prod.snd q).symm]⟩]
    exact ⟨_, rfl⟩
  obtain ⟨U, h₂⟩ := h₂ fun _ => none
  refine ⟨U, fun p => ?_⟩
  rw [Prog.serve, h₁]
  show Prog.bind (passing party F₀ v _ (_, T₁)) _ = _
  rw [h₂]
  rfl
theorem kept_alone {A : Player Q T L n κ σ X (Forgery τ)} {P : Forgery τ → Prop} {g}
    (h : ∀ x v bad S str B, Kept T.wider g (fun r _ => P r.1.1.1) ((((A x).serve (passing party F₀ v) (fun _ => none, fun _ => none)).serve
      (Apart.answer (τ := τ) bad 2) S).serve (lowering str) B)) (x) : Kept T.wider g (fun a _ => P a) (lower party F₀ A x) := by
  unfold lower Apart.simulator alone
  simp only [serve_map, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  exact Kept.draw fun v => Kept.map (Kept.map (Kept.map (h _ v _ _ _ _)))
include hj in
theorem never {f a b} (A : Player Q T L n κ σ X α) (key : EngineWire.keyOf s i j = .inr s) (ha : party (σ.host a) = j) (hb : party (σ.host b) = i)
    (hf : ∀ c, f c ≠ c) (y v bad S str B) : Kept T.wider ⟨⊥, [], fun _ => none, fun _ => False⟩ (fun r _ => ¬ spoken r.1.1.1)
      ((((coded <$> altering s i j f a b A y).serve (passing party F₀ v) (fun _ => none, fun _ => none)).serve
        (Apart.answer (τ := τ) bad 2) S).serve (lowering str) B) := by
  have ne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_sdiff.1 hj).1
  let e : (plan T).S := (s, min i j, max i j)
  obtain ⟨d, e₁, e₂, e₃, o₁, o₂⟩ : ∃ d, decide (i < j) = d ∧ decide (j < i) = !d ∧ decide (i = max i j) = !d ∧
      Crossed.Side.owner (π := plan T) (e, d) = j ∧ Crossed.Side.owner (π := plan T) (e, !d) = i := by
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨false, by simp [l.le], by simp [l], by simp [l.le], min_eq_right l.le, max_eq_left l.le⟩
    · exact ⟨true, by simp [l], by simp [l.le], by simp [l], max_eq_right l.le, min_eq_left l.le⟩
  obtain ⟨U, h⟩ := hands (Q := Q) (L := L) (n := n) (F₀ := F₀) (β := Forgery τ) (ha.trans o₁.symm) (hb.trans o₂.symm)
    (fun q => ne (ha.symm.trans (q ▸ hb))) hf v
  let p : Asker Q T L n κ σ X (Forgery τ) := (A y).serve (fun y w => .ask y fun r => .ret (r, noted s i y r w)) .init >>= fun r => pure (coded r.2.went)
  have h₃ : (coded <$> altering s i j f a b A y).serve (passing party F₀ v) (fun _ => none, fun _ => none) = _ := Eq.trans (by
    unfold altering
    simp only [p, bind_pure_comp]
    rw [e₁, e₂, ← Functor.map_map (fun r : α × Noted _ => r.2.went) coded]
    rfl) (h p)
  have low (g) (m : Follows i j s .init g) : Low party F₀ g (fun a _ => ¬ spoken a) p :=
    (low_watch hj (A y) m).bind fun r _ m _ _ _ _ _ _ _ _ => fun q => m.still (cast (coded_iff _) q)
  rw [h₃]
  generalize p = p at low
  exact Kept.bind (p := .ask (.inr (early (e, !d))) .ret) (P := fun _ => Follows i j s .init)
    (fun _ _ => ⟨rfl, rfl, fun _ => id, id, .inr (key ▸ ⟨(e, false), rfl, Prod.ext rfl e₃⟩)⟩) fun _ g m => low g m v U bad _ str B
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] game Crossed.terms Crossed.faults EngineWire.compileParts Crossed.judged Crossed.chance plainly Env.Pr collision
  EngineWire.guesses in
theorem stops (hK : Crossed.Claim) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hN : NoName) (hS : Apart.SameCalls)
    (hE : EngineWire.Apart.Compiles) : Stops := by
  intro Q Z C R T L n α K₀ X κ σ _ _ _ party F₀ Ψ A k t m w p d s i j a b x₀ A' B ok inj hj key ha hb hA
  have gen {o} {m} (e : ℕ) (ho : ∀ y, (o (.inr y)).toNat ≤ e) (h : ∀ x, (A x).Calls o m) (x) : (coded <$> A' x).Calls o (m + 6 * e) := by
    have one {β : Type} (y) {k : _ → Asker Q T L n κ σ X β} {u} (hk : ∀ r, (k r).Calls o u) : (Prog.ask (.inr y) k).Calls o (u + e) :=
      ⟨(ho y).trans (Nat.le_add_left ..), fun r => (hk r).mono (by have := ho y; omega)⟩
    have alt (f) : (altering s i j f a b A x).Calls o (m + e + e + e + e) := one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => Prog.Calls.map
      ((Prog.Calls.serve (k := 1) (fun _ _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h x) _).mono (one_mul _).le)
    obtain ⟨f, -, rfl⟩ | ⟨z, rfl⟩ := hA
    exacts [(alt f).map.mono (by omega), (one _ fun _ => one _ fun _ => .ite (.pure _ _) (alt _)).map.mono (by omega)]
  have left {o} {m} (ho : ∀ y, o (.inr y) = false) (h : ∀ x, (A x).Calls o m) (x) : (coded <$> A' x).Calls o m :=
    gen 0 (fun y => (congrArg Bool.toNat (ho y)).le) h x
  have no (x) : Leaves (¬ spoken ·) (plainly party F₀ (fun x => coded <$> A' x) x) := by
    unfold plainly
    refine Kept.guarded (kept_alone (fun y v bad S str B => ?_) x)
    obtain ⟨f, hf, rfl⟩ | ⟨z, rfl⟩ := hA
    · exact never hj A key ha hb hf y v bad S str B
    show Kept _ _ _ (Prog.serve _ (Prog.serve _ (Prog.serve _ (coded <$> if (v.2 z).1 = (v.2 b).1 then _ else _) _) _) _)
    split_ifs with c
    · exact fun _ _ q => cast (coded_iff False) q
    · exact never hj A key ha hb (f := fun u => if u = (v.2 z).1 then (v.2 b).1 else (v.2 z).1)
        (fun u => by split_ifs with q; exacts [q ▸ Ne.symm c, Ne.symm q]) y v bad S str B
  have := told_le spoken party Ψ _ F₀ hK hR hF hW hN hS hE ⟨left (fun _ => rfl) B.oracles, left (fun _ => rfl) B.steps,
    left (fun _ => rfl) B.hashes, left (fun _ => rfl) B.messages, left (fun _ => rfl) B.whole, left (fun _ => rfl) B.parts,
    fun u => gen 1 (fun _ => Bool.toNat_le _) (B.opens u), B.caps⟩ ok inj x₀
  dsimp only at this
  rw [game_zero (P := (¬ spoken ·)) _ (compiled_leaves L no) (fun a t e => by
    exact congrArg (· && _) (decide_eq_false e)), zero_add, chance, ← game_coded] at this
  exact this
end MoulinUnaided.Active.Played
