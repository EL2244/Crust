import Graupel.Keygen.Joins.Witness.OwnPath
/-! # From the path to a positive chance, and the calls of the relay -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open Keygen.Joins.Control (Closer Few)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.Played
open Crossed (held)
open Links.Control (task named bought_nil weight calls_fold sums quiet right_all exchanged answers owners gateOn derived_pos real_walk pairKey
  reads_pair exchange sideOf holding)

section
variable {Λ : Tools} {α : Type} {F : After Λ.Hist α} {o : Call Λ F ⊕ Names → Bool} {a b : ℕ}
/-- The relay gives 1,280 orders and calls the oracles six times. -/
theorem calls_relay (name : ∀ σ, o (.inr σ) = false) (step : ∀ x, (o (.inl (.inr (.inr (.inr x))))).toNat ≤ a)
    (ask : ∀ z, (o (.inl (.inr (.inl z)))).toNat ≤ b) : (upTo F 9 >>= fun y => viewOf F y.1).Calls o (1280 * a + 6 * b) := by
  have all {f : Party → Order Λ} : (each 128 fun i => order F i (f i)).Calls o (128 * a) :=
    .each fun i => Prog.Calls.map ⟨step (i, f i), fun _ => trivial⟩
  have view (l : List Part) (h : l.length = 9) : (viewOf F l).Calls o (6 * b) := by
    refine calls_fold _ (fun y : Part × ℕ => b * Whole.Relay.Rates.cost (23 + y.2)) (fun v y _ => Prog.Calls.via ?_ (Whole.Relay.Rates.take_calls ..)) ?_ _
    · exact fun z => ⟨(ask z).trans (mul_one b).ge, fun _ => trivial⟩
    · rw [show (fun y : Part × ℕ => b * Whole.Relay.Rates.cost (23 + y.2)) = (fun k => b * Whole.Relay.Rates.cost (23 + k)) ∘ Prod.snd from rfl,
        ← List.map_map, List.zipIdx_map_snd, h]
      simp [List.range', Whole.Relay.Rates.cost]; omega
  have loop : ∀ (l : List ℕ) (y : List Part × (Party → Message)), y.1.length + l.length = 9 →
      (l.foldlM (fun y ι => common F (sums ι) y) y >>= fun y => viewOf F y.1).Calls o (l.length * (128 * a) + 6 * b) := by
    intro l
    induction l with
    | nil => exact fun y h => (view y.1 h).mono (by simp)
    | cons ι l ih =>
      intro y h
      rw [List.foldlM_cons, LawfulMonad.bind_assoc, common, bind_map_left]
      exact Prog.Calls.bind_le all (fun m => ih _ (by simp at h ⊢; omega)) (by simp [add_mul]; omega)
  rw [upTo, LawfulMonad.bind_assoc]
  refine ⟨by rw [name]; exact Nat.zero_le _, fun _ => ?_⟩
  rw [name]
  exact Eq.mpr (congrArg (Prog.Calls o · _) (LawfulMonad.bind_assoc ..)) (all.bind_le (fun m => loop _ ([], m) rfl) (by simp; omega))
theorem calls_none {Q β : Type} {R : Q → Type} (p : Prog Q R β) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
end

variable {T N R : ℕ} {J : Joint (Program.setup T N ∅ R)} {α : Type} {F : After J.late.Hist α} {Q : ℕ}
/-- Rounds 0 to 32 up to the last view. -/
def opening (y : (face J (fun _ => True) F Q).I × Moulin.Engine.Crs (Program.setup T N ∅ R)) : Played.Player (face J (fun _ => True) F Q) J.engine View :=
  (fun _ => do
    let _ ← Played.turn (Played.crowd task) false fun _ j => Played.move (.start j task)
    let m ← Played.turn (Played.crowd task) none fun c _ => Played.move (.begin c (named J).2)
    let z ← (List.range 21).foldlM (Played.round J.wider task 0 _ (Program.layout task)) ⟨[], m, fun _ => .inl none⟩
    let _ ← Played.turn (Played.crowd task) none fun c i => Played.move (.pass c () (Witness.tagsFor task z.y i))
    (upTo F 9 >>= fun y => viewOf F y.1).via (inward J F Q)) y
theorem passes_split (p y) : eachPasses J F Q p y = opening y >>= fun v => ((p v.table).via (asMoves F)).via (inward J F Q) := by
  have e : lastRounds J F Q p = (winning F p ()).via (inward J F Q) :=
    congrArg (Prog.via · _) (funext fun z => by rcases z with (_ | _) | _ <;> rfl)
  simp only [eachPasses, opening, e, winning, via_bind, LawfulMonad.bind_assoc]
theorem calls_opening {o : MoulinUnaided.EngineWire.Move (face J (fun _ => True) F Q) J.engine ⊕ Small J.engine → Bool} {a e a' b' : ℕ}
    (ha : ∀ x, (o (.inl x)).toNat ≤ weight a 1 e x)
    (step : ∀ x, (o (.inl (.base (.inl (.within (named J) (.inr (.inr (.inr x)))))))).toNat ≤ a')
    (ask : ∀ z, (o (.inl (.base (.inl (.within (named J) (.inr (.inl z))))))).toNat ≤ b') (y) :
    (opening y).Calls o (22 * N * a + N * e + (1280 * a' + 6 * b')) := by
  have len : (Played.crowd (task (T := T) (N := N) (R := R))).length ≤ N := Played.crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls o _ := ⟨ha x, fun _ => trivial⟩
  have next (z i) : (Played.round J.wider task 0 (face J (fun _ => True) F Q) (Program.layout task) z i).Calls o (N * a) := by
    rw [Played.round, bought_nil]
    exact (Played.calls_turn (k := a) (fun _ _ => one _) len).bind (b := 0) fun _ => trivial
  refine (Played.calls_turn (k := 0) (fun _ _ => one _) len).bind_le (fun _ => (Played.calls_turn (k := a) (fun _ _ => one _) len).bind fun _ =>
    (calls_fold _ _ (fun z i _ => next z i) le_rfl _).bind fun _ => (Played.calls_turn (k := e) (fun _ _ => one _) len).bind fun _ =>
      Prog.Calls.via (k := 1) (o := fun | .inl (.inl x) => o (.inl (.base (.inl (.later x)))) | .inl x => o (.inl (.base (.inl (.within (named J) x)))) | .inr _ => false) ?_
        (calls_relay (fun _ => rfl) step ask))
    (le_of_eq (by rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; ring))
  rintro ((x | x) | _)
  exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
theorem capped (hR : 23 * N ≤ R) {w k m} (few : Few w k m) {X β : Type} {RX : X → Type}
    {p : Prog _ (Two (Asking (face J (fun _ => True) F Q) J.engine) RX) β} (hp : p.Calls Sum.isLeft 0) :
    Bounded (fun y => p >>= fun _ => (eachPasses J F Q w y).via fun x => .ask (.inl x) .ret) (6 + k) 0 (1281 + N + m) (23 * N) 0 := by
  let up (x) : Prog _ (Two (Asking (face J (fun _ => True) F Q) J.engine) RX) _ := .ask (.inl x) .ret
  let tail (x : F.Q ⊕ Oracle) := ((asMoves F x).via (inward J F Q)).via up
  have split (y) : (p >>= fun _ => (eachPasses J F Q w y).via up) = (p >>= fun _ => (opening y).via up) >>= fun v => (w v.table).via tail := by
    simp only [passes_split, via_bind, via_via, LawfulMonad.bind_assoc, tail]
  have head (c : (MoulinUnaided.EngineWire.Move (face J (fun _ => True) F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool) (a e a' b' : ℕ)
      (right : ∀ z, c (.inr z) = false) (ha : ∀ x, (c (.inl (.inl x))).toNat ≤ weight a 1 e x)
      (step : ∀ x, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inr (.inr x))))))))).toNat ≤ a')
      (ask : ∀ z, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inl z)))))))).toNat ≤ b') (y) :
      (p >>= fun _ => (opening y).via up).Calls c (22 * N * a + N * e + (1280 * a' + 6 * b')) :=
    (hp.of_le fun x => by cases x; exacts [fun _ => rfl, fun h => by rw [right] at h; cases h]).bind_le (fun _ =>
      Prog.Calls.via (o := fun x => c (.inl x)) (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_opening ha step ask y)) (by simp)
  have mark {b : Bool} : b.toNat ≤ 1 := Bool.toNat_le b
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, hR⟩ <;> refine (split y).symm ▸ ?_
  · exact Hop.calls_le (head _ 0 0 0 1 (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => mark) y).law
      (fun v => Hop.calls_via (k := 1) (few v.table).1 fun x => by cases x <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) (by omega)
  · exact Hop.calls_le (head _ 0 0 0 0 (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl) y).law
      (fun v => Hop.calls_via (k := 0) (few v.table).1 fun x => by cases x <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩) (by omega)
  · refine Hop.calls_le (head _ 0 1 1 0 (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => mark) (fun _ => le_rfl) y).law
      (fun v => Hop.calls_via (k := 1) (few v.table).2 fun x => ?_) (by omega)
    rcases x with x | z
    exacts [⟨by cases e : F.isOracle x <;> simp [Program.wireMark, among', isMessage, isOracle, isHash, e], fun _ => trivial⟩,
      ⟨le_rfl, fun _ => trivial⟩]
  · exact (head _ 1 1 0 0 (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl) y).bind_le
      (fun v => Prog.Calls.via (k := 0) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _)) (by omega)
  · exact (head _ 0 0 0 0 (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl) y).bind_le
      (fun v => Prog.Calls.via (k := 0) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _)) (by omega)

theorem reaching : Reaching fun N _ _ F p => Keygen.Joins.Control.SureAll F N p := fun T N R J Q n h hQ hn hR => by
  obtain ⟨c, q⟩ := quiet
  refine ⟨fun _ _ => c, ?_⟩
  intro J
  have e (k x) : J.own k x = c := rfl
  clear_value J
  refine ⟨⟨fun _ _ => c, fun k x => (e k x).symm⟩, fun α F p k m sure few K₀ κ σ _ _ _ party G a ha _ hf => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, right⟩ := right_all hf
    obtain ⟨v, U, m, all⟩ := exchanged (o := answers J c) (F₀ := OnKem.half party G) (F := J.prf) (hashed := J.flat) (w := w)
      (RM := Asking (face J (fun _ => True) F Q) J.engine) injective_id owners ha
      (H := fun | .inl _ => fun _ _ _ => False | .inr z => gateOn (answers J c) (OnKem.half party G) J.prf J.flat w party (.inl (.inr z)))
      fun _ _ _ _ => id
    refine derived_pos e (real_walk hw (core h hQ hn sure (u := ((U, False), ()))
      (k := fun p => pairKey (OnKem.half party G) w (named J, p) (a p.1 p.2) (a p.2 p.1)) q
      ⟨fun z => .ask _ () (.call rfl) (.ret _ _), fun b x i j l root => reads_pair right b ?_ ?_ root⟩ (exchange (sideOf J) a) v
      (m.mono fun z _ _ _ => by cases z <;> exact id)))
    · simpa [sideOf, holding, held, l.le, l.not_gt] using all i j l.ne
    · simpa [sideOf, holding, held, l.le, l] using all j i l.ne'
  · exact capped hR few (p := exchange (sideOf J) a) ((Prog.Calls.each fun i => Prog.Calls.each (a := 0) fun j => by
      exact .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).mono (by simp))
theorem reached : Reached := fun T N R J Q n h hQ hn hR => (reaching T N R J Q n h hQ hn hR).imp fun _ u => u.imp fun _ v α F p k m sure =>
  v α F p k m (sure.all _)
theorem reachedAll : ReachedAll := ⟨reaching, fun _ _ _ _ l _ all _ _ b m => by
  have e : l.foldr List.cons [] = l := List.foldr_cons_nil
  cases (PMF.mem_support_pure_iff ..).1 m
  exact e.symm ▸ all⟩
end Graupel.Keygen.Links.Joins.Control
