import Graupel.Keygen.Links.Witness.JoinedKeys
import Graupel.Keygen.Links.Witness.JoinedCounts
/-! # From the path with no hand-over to a positive chance, and the calls of its relay -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.Played
open Crossed (held)

/-- Private oracles can take any values of their supports. -/
theorem walk_aside {O Z α : Type} {RO : O → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {g : (x : O ⊕ Z) → Two RO V x}
    (hg : ∀ z, g (.inr z) ∈ (ν z).support) {p : Prog (O ⊕ Z) (Two RO V) α} {a} (m : Walk (still g) p () a ()) :
    Walk (still fun z => g (.inl z)) (aside ν p) () a () := by
  obtain ⟨u, m, -⟩ := m.sim (h' := MoulinUnaided.Played.atop (still fun z => g (.inl z)) (keeps ν)) (I := fun _ u => ∀ z v, u.1 z = some v → v = g (.inr z))
    (fun x _ r _ u i e => by
      cases e
      rcases x with z | z
      · exact ⟨u, .ask _ () rfl (.ret _ _), i⟩
      rcases e : u.1 z with _ | v
      · refine ⟨(update u.1 z (some (g (.inr z))), ()), ?_, fun y v e' => ?_⟩
        · simp only [MoulinUnaided.Played.atop, keeps, e]
          exact .draw _ (hg z) (.ret _ _)
        · by_cases c : y = z
          · subst c; exact (Option.some.inj ((update_self (β := fun z => Option (V z)) y _ u.1).symm.trans e')).symm
          · exact i y v ((update_of_ne c ..).symm.trans e')
      · refine ⟨u, ?_, i⟩
        simp only [MoulinUnaided.Played.atop, keeps, e, i _ _ e]
        exact .ret _ _) (fun _ => none, ()) nofun
  exact m.serve.map Prod.fst
variable {T N R : ℕ} {J : Joint (Program.setup T N ∅ R)} {c : Coins}
/-- The public oracles, the streams under hk and the fresh strings on the path. -/
def strings (J : Joint (Program.setup T N ∅ R)) (c : Coins) : (x : (Public ⊕ Party × (Digest × Digest × Fin 3 ⊕ CoinInput)) ⊕ J.late.Name × Party) →
    Two (Two Public.Ans fun _ => Coins) (fun _ => Digest) x
  | .inl (.inl z) => shown z | .inl (.inr _) => c | .inr _ => 0
theorem derived_pos (e : ∀ k x, J.own k x = c) {Y : Prog (Outer J) Outer.Ans Prop} (m : Walk (still (answers J c)) Y () True ()) :
    0 < (Env.random Public.dist).Pr (derived (Λ := J.late) ⟨fun _ _ => c, fun k x => (e k x).symm⟩ Y) := by
  refine Walk.pos (g := shown) (fun z => ?_) (Played.keyed (Walk.mono ?_ (walk_aside (g := strings J c)
    (fun _ => PMF.mem_support_uniformOfFintype _) (Walk.via (m.mono fun z _ r _ q => ?_)))))
  · rcases z with (z | _ | _ | _) | z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
  · rintro (z | z) _ _ _ q <;> exact q
  · cases q
    rcases z with z | y
    · exact .ask _ () rfl (.ret _ _)
    · cases y
      iterate 3 exact .ask _ () rfl (.ask c () rfl ((congrArg (Walk _ _ () · ()) (e _ _)).mp (.ret _ _)))
      exact .ask c () rfl (.ret _ _)

/-! ## Counts -/
theorem bought_nil : Played.bought (task (T := T) (N := N) (R := R)) = [] := by simp [Played.bought]
variable {E : Evaluator} {F : Primitives E} {Q : ℕ}
theorem calls_each {o : MoulinUnaided.EngineWire.Move (J.face (fun _ => True) F Q) J.engine ⊕ Small J.engine → Bool} {a e a' b' : ℕ}
    (ha : ∀ x, (o (.inl x)).toNat ≤ weight a 1 e x)
    (step : ∀ x, (o (.inl (.base (.inl (.within (named J) (.inr (.inr (.inr x)))))))).toNat ≤ a')
    (ask : ∀ z, (o (.inl (.base (.inl (.within (named J) (.inl (.oracle z))))))).toNat ≤ b')
    (stream : ∀ z, (o (.inl (.base (.inl (.within (named J) (.inr (.inl z))))))).toNat ≤ b') (msg y) :
    (eachPasses J F Q msg y).Calls o (22 * N * a + N * e + (1280 * a' + 10 * b')) := by
  have len : (Played.crowd (task (T := T) (N := N) (R := R))).length ≤ N := Played.crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls o _ := ⟨ha x, fun _ => trivial⟩
  have next (z i) : (Played.round J.wider task 0 (J.face (fun _ => True) F Q) (Program.layout task) z i).Calls o (N * a) := by
    rw [Played.round, bought_nil]
    exact (Played.calls_turn (k := a) (fun _ _ => one _) len).bind (b := 0) fun _ => trivial
  refine (Played.calls_turn (k := 0) (fun _ _ => one _) len).bind_le (fun _ => (Played.calls_turn (k := a) (fun _ _ => one _) len).bind fun _ =>
    (calls_fold _ _ (fun z i _ => next z i) le_rfl _).bind fun _ => (Played.calls_turn (k := e) (fun _ _ => one _) len).bind fun _ =>
      Prog.Calls.via (k := 1) (o := Sum.elim (fun x => o (.inl (.base (.inl (.within (named J) x))))) fun _ => false) ?_
        (calls_forging (fun _ => rfl) step ask stream msg))
    (le_of_eq (by rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; ring))
  rintro (x | _)
  exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
theorem cappedOwn (hR : 23 * N ≤ R) (msg) {X β : Type} {RX : X → Type} {p : Prog _ (Two (Asking (J.face (fun _ => True) F Q) J.engine) RX) β}
    (hp : p.Calls Sum.isLeft 0) :
    Bounded (fun y => p >>= fun _ => (eachPasses J F Q msg y).via fun x => .ask (.inl x) .ret) 10 0 (1280 + N) (23 * N) 0 := by
  have all (c : (MoulinUnaided.EngineWire.Move (J.face (fun _ => True) F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool) (a e a' b' m : ℕ)
      (right : ∀ z, c (.inr z) = false) (ha : ∀ x, (c (.inl (.inl x))).toNat ≤ weight a 1 e x)
      (step : ∀ x, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inr (.inr x))))))))).toNat ≤ a')
      (ask : ∀ z, (c (.inl (.inl (.base (.inl (.within (named J) (.inl (.oracle z)))))))).toNat ≤ b')
      (stream : ∀ z, (c (.inl (.inl (.base (.inl (.within (named J) (.inr (.inl z)))))))).toNat ≤ b')
      (le : 22 * N * a + N * e + (1280 * a' + 10 * b') ≤ m) (y) :
      (p >>= fun _ => (eachPasses J F Q msg y).via fun x => .ask (.inl x) .ret).Calls c m :=
    (hp.of_le fun x => by cases x; exacts [fun _ => rfl, fun h => by rw [right] at h; cases h]).bind_le (fun _ =>
      Prog.Calls.via (o := fun x => c (.inl x)) (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_each ha step ask stream msg y)) (by simpa using le)
  have mark {b : Bool} : b.toNat ≤ 1 := Bool.toNat_le b
  exact ⟨fun y => (all _ 0 0 0 1 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => mark)
      (fun _ => mark) (by omega) y).law,
    fun y => (all _ 0 0 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega) y).law,
    fun y => (all _ 0 1 1 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => mark) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega) y).law,
    all _ 1 1 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega),
    all _ 0 0 0 0 _ (fun _ => rfl) (fun x => by cases x <;> first | exact le_rfl | exact mark) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by omega), hR⟩

theorem reachedOwn_of (core : CoreOwn) : ReachedOwn := fun T N R J E F Q n msg h hQ hn hR => by
  obtain ⟨c, q⟩ := quiet
  refine ⟨fun _ _ => c, ?_⟩
  intro J
  have e (k x) : J.own k x = c := rfl
  clear_value J
  refine ⟨⟨fun _ _ => c, fun k x => (e k x).symm⟩, fun K₀ κ σ _ _ _ party G a ha _ hf => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, right⟩ := right_all hf
    obtain ⟨v, U, m, all⟩ := exchanged (o := answers J c) (F₀ := OnKem.half party G) (F := J.prf) (hashed := J.flat) (w := w)
      (RM := Asking (J.face (fun _ => True) F Q) J.engine) injective_id owners ha
      (H := fun | .inl _ => fun _ _ _ => False | .inr z => gateOn (answers J c) (OnKem.half party G) J.prf J.flat w party (.inl (.inr z)))
      fun _ _ _ _ => id
    refine derived_pos e (real_walk hw (core T N R J E F Q n msg h hQ hn _ _ _ _ _ _ ((U, False), ()) c
      (fun p => pairKey (OnKem.half party G) w (named J, p) (a p.1 p.2) (a p.2 p.1)) q
      ⟨fun z => .ask _ () (.call rfl) (.ret _ _), fun b x i j l root => reads_pair right b ?_ ?_ root⟩ (exchange (sideOf J) a) v
      (m.mono fun z _ _ _ => by cases z <;> exact id)))
    · simpa [sideOf, holding, held, l.le, l.not_gt] using all i j l.ne
    · simpa [sideOf, holding, held, l.le, l] using all j i l.ne'
  · exact cappedOwn hR msg (p := exchange (sideOf J) a) ((Prog.Calls.each fun i => Prog.Calls.each (a := 0) fun j => by
      exact .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).mono (by simp))
end Graupel.Keygen.Links.Control
