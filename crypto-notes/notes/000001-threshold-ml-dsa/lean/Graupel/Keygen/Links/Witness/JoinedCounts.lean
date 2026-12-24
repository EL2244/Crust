import Graupel.Keygen.Links.Witness.JoinedPlan
import Graupel.Keygen.Links.Proof.Tapes
import MoulinUnaided.Proof.Active.Played
/-! # The calls of the relay through all rounds, coins with no masks, and premises that can be met -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.WireKeys (calls_mapM)

section
variable {Q α β : Type} {R : Q → Type} {c : Q → Bool}
theorem calls_fold {f : β → α → Prog Q R β} {k : ℕ} : ∀ (l : List α) (w : α → ℕ), (∀ z, ∀ x ∈ l, (f z x).Calls c (w x)) → (l.map w).sum ≤ k →
    ∀ z, (l.foldlM f z).Calls c k
  | [], _, _, _, _ => trivial
  | x :: l, w, h, le, z => by
    rw [List.foldlM_cons]
    exact (h z x (.head _)).bind_le (fun z => calls_fold l w (fun z y m => h z y (.tail _ m)) le_rfl z) le
end
section
open MoulinUnaided.EngineWire.Played
variable {G : Setup} {F : Face G} {Γ : Suite G} {c : MoulinUnaided.EngineWire.Move F Γ ⊕ Small Γ → Bool} {a b e : ℕ}
/-- The weights a of lists and replies, b of calls of G and e of the pass. -/
def weight (a b e : ℕ) : MoulinUnaided.EngineWire.Move F Γ → ℕ | .start .. => 0 | .G _ => b | .pass .. => e | .begin .. | .reply .. => a | _ => 1
theorem calls_session (ha : ∀ x, (c (.inl x)).toNat ≤ weight a b e x) (Φ : Wider Γ) (t o s ρ n v) :
    (session Φ t o s ρ n v).Calls c ((n + 1) * G.n * a + e + G.n * (n * (G.n + 1) + 4) * b) := by
  have len (S : Finset (Moulin.Engine.Party G)) : (S.sort (· ≤ ·)).length ≤ G.n := by
    rw [length_sort]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have len' : (crowd t).length ≤ G.n := crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls c _ := ⟨ha x, fun _ => trivial⟩
  have step (z i) : (round Φ t o F (ρ.lay t) z i).Calls c (G.n * a + G.n * (G.n * b + b)) := by
    refine (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ => (calls_turn (fun _ j => ?_) (len _)).bind (b := 0) fun _ => trivial
    split
    · refine Prog.Calls.bind (b := 0) ?_ fun _ => .sample _ _
      rename_i m _ _
      cases m.echo
      exacts [trivial, ((calls_mapM (k := b) (fun _ => (one _).map) _).mono (Nat.mul_le_mul_right _ (len _))).bind fun _ => one _]
    · trivial
  refine (calls_turn (k := 0) (fun _ _ => one _) len').bind_le (fun _ => (calls_turn (k := a) (fun _ _ => one _) len').bind fun _ =>
    (calls_turn (k := 4 * b) (fun _ j => .sample_bind fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.map (calls_mapM (k := b) (fun e => ?_) _))
      fun _ => .pure _ 0) (len _)).bind fun _ => (calls_fold _ _ (fun z i _ => step z i) le_rfl _).bind (b := e) fun z =>
        Prog.Calls.bind (b := 0) ?_ fun _ => trivial) (le_of_eq (by rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; ring))
  · split_ifs; exacts [(one _).map, trivial]
  · cases (Moulin.Engine.honest t.old).head?; exacts [trivial, one _]
end
section
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {o : Call Λ T N F ⊕ Names → Bool} {a b : ℕ}
/-- The relay of the last rounds gives 1,280 orders, and it calls the oracles ten times with the forgery. -/
theorem calls_forging (name : ∀ σ, o (.inr σ) = false) (step : ∀ x, (o (.inl (.inr (.inr (.inr x))))).toNat ≤ a)
    (ask : ∀ z, (o (.inl (.inl (.oracle z)))).toNat ≤ b) (stream : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b) (msg) :
    (forging Λ T N F msg ()).Calls o (1280 * a + 10 * b) := by
  have all {f : Party → Order Λ} : (each 128 fun i => order Λ T N F i (f i)).Calls o (128 * a) :=
    .each fun i => Prog.Calls.map ⟨step (i, f i), fun _ => trivial⟩
  have view (l : List Part) (h : l.length = 9) : (viewOf Λ T N F l).Calls o (6 * b) := by
    refine calls_fold _ (fun y : Part × ℕ => b * Relay.Rates.cost (23 + y.2)) (fun v y _ => Prog.Calls.via ?_ (Relay.Rates.take_calls ..)) ?_ _
    · rintro (z | z)
      exacts [⟨(ask z).trans (mul_one b).ge, fun _ => trivial⟩, ⟨(stream z).trans (mul_one b).ge, fun _ => trivial⟩]
    · rw [show (fun y : Part × ℕ => b * Relay.Rates.cost (23 + y.2)) = (fun k => b * Relay.Rates.cost (23 + k)) ∘ Prod.snd from rfl,
        ← List.map_map, List.zipIdx_map_snd, h]
      simp [List.range', Relay.Rates.cost]; omega
  have rest (y : List Part × (Party → Message)) (h : y.1.length = 9) : (viewOf Λ T N F y.1 >>= fun v =>
      (Graupel.Control.breaker F T N v.table.pk msg).via fun x => .ask (.inl (.inl x)) .ret).Calls o (10 * b) :=
    (view _ h).bind_le (b := 4 * b) (fun v => Prog.Calls.mono (a := b + (b + (b + (b + 0))))
      ((Prog.Calls.call _).mono (ask _) |>.bind fun _ => (Prog.Calls.call _).mono (ask _) |>.bind fun _ =>
        (Prog.Calls.call _).mono (ask _) |>.bind fun _ => (Prog.Calls.call _).mono (ask _) |>.bind fun _ => .pure _ 0) (by omega)) (by omega)
  have loop : ∀ (l : List ℕ) (y : List Part × (Party → Message)), y.1.length + l.length = 9 →
      (l.foldlM (fun y ι => common Λ T N F (sums ι) y) y >>= fun y => viewOf Λ T N F y.1 >>= fun v =>
        (Graupel.Control.breaker F T N v.table.pk msg).via fun x => .ask (.inl (.inl x)) .ret).Calls o (l.length * (128 * a) + 10 * b) := by
    intro l
    induction l with
    | nil => exact fun y h => (rest y h).mono (by simp)
    | cons ι l ih =>
      intro y h
      rw [List.foldlM_cons, LawfulMonad.bind_assoc, common, bind_map_left]
      exact Prog.Calls.bind_le all (fun m => ih _ (by simp at h ⊢; omega)) (by simp [add_mul]; omega)
  rw [forging, relay, upTo, LawfulMonad.bind_assoc]
  refine ⟨by rw [name]; exact Nat.zero_le _, fun _ => ?_⟩
  rw [name]
  exact Eq.mpr (congrArg (Prog.Calls o · _) (LawfulMonad.bind_assoc ..)) (all.bind_le (fun m => loop _ ([], m) rfl) (by simp; omega))
end
theorem capped : Capped := fun T N R J E F Q n msg hR X β RX p hp => by
  have all (c : (MoulinUnaided.EngineWire.Move (J.face (fun _ => True) F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool) (a b e a' b' m : ℕ)
      (right : ∀ z, c (.inr z) = false) (ha : ∀ x, (c (.inl (.inl x))).toNat ≤ weight a b e x)
      (step : ∀ x, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inr (.inr x))))))))).toNat ≤ a')
      (ask : ∀ z, (c (.inl (.inl (.base (.inl (.within (named J) (.inl (.oracle z)))))))).toNat ≤ b')
      (stream : ∀ z, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inl z)))))))).toNat ≤ b')
      (le : 22 * N * a + e + N * (21 * (N + 1) + 4) * b + (1280 * a' + 10 * b') ≤ m) (y) :
      (p >>= fun _ => (allRounds J F Q n msg y).via fun x => .ask (.inl x) .ret).Calls c m := by
    refine (hp.of_le fun x => by cases x; exacts [fun _ => rfl, fun h => by rw [right] at h; cases h]).bind_le (fun _ =>
      Prog.Calls.via (o := fun x => c (.inl x)) (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        ((calls_session ha ..).bind fun _ => Prog.Calls.via (k := 1) (o := Sum.elim (fun x => c (.inl (.inl (.base (.inl (.within (named J) x))))))
          fun _ => false) ?_ (calls_forging (fun _ => rfl) step ask stream msg))) (by simpa using le)
    rintro (x | _)
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
  have mark {b : Bool} : b.toNat ≤ 1 := Bool.toNat_le b
  exact ⟨fun y => (all _ 0 0 0 0 1 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => mark)
      (fun _ => mark) (by omega) y).law,
    fun y => (all _ 0 0 0 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega) y).law,
    fun y => (all _ 0 0 1 1 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => mark) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega) y).law,
    all _ 1 0 1 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega),
    all _ 0 1 0 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (le_of_eq (by ring)), hR⟩

theorem quiet : ∃ c, Quiet c := by
  have zero (s K) : ∃ v, scan s K v = 0 := by
    obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 (Tapes.table_eq s K ▸ Relay.Rates.zero_table s K 16)
    exact ⟨v, e⟩
  obtain ⟨v, hv⟩ := zero 13.2 155
  obtain ⟨w, hw⟩ := zero (√25.92) 60
  have chain (i l) : chained i l (fun _ => v) = 0 := sum_eq_zero fun _ _ => by rw [hv, mul_zero]
  refine ⟨(fun _ _ => v, fun g _ => if g.1.Seed then v else w, 0, 0), ?_, funext fun g => funext₂ fun a k => ?_⟩
  · simp only [masks, chain, ite_self]; rfl
  · simp only [errors]
    split_ifs
    exacts [chain .., hw]

set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  have card : Nat.card Moulin.Engine.Piece = Nat.card Digest := by
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    unfold Moulin.Engine.pieces; rfl
  obtain ⟨-, -, -, -, -, ⟨κ, -, -, -, -, -, -, -, -, fails, spread⟩, -⟩ := Active.Played.meets
  refine ⟨⟨Moulin.Engine.Piece, .refl _, (Finite.card_eq.1 card).some, 0, fun _ _ => (default, 0), 0, 0, 0⟩, κ,
    ⟨2, 2, id, Fin.rev, Fin.rev_rev, by decide⟩, id, fun _ j => j, by unfold Laid; decide, injective_id, ?_, spread⟩
  refine (mul_le_mul_of_nonneg_left fails (Nat.cast_nonneg _)).trans_lt ?_
  norm_num
end Graupel.Keygen.Links.Control
