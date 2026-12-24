import Block.Signer.Proof.Chain.Spec
import Moulin.Proof.Lines.Chain.SetAll
/-! # Fresh values at the points of each opening that is not refused -/
open Common Common.Hop Shared.Gauss.Core.Anew Moulin.Proof.Chain.SetAt Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box
open Moulin (Fp)
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain
open Classical Function Shared.Games
variable [Kit] [Steer]
theorem via_steer {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (f A mu wt) :
    (steer f call A mu wt : Common.P _).via H = steer f H A mu wt := by
  unfold steer
  split_ifs
  · rfl
  · simp only [Hop.via_bind, Hop.via_map, Hop.via_pure, via_each, via_call]
theorem calls_steer {Q : Type} {R : Q → Type} {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1) (f A mu wt) :
    Law.Calls c (steer f H A mu wt) 32 := by
  unfold steer
  split_ifs
  · trivial
  · exact calls_add (n := 16 * 1) (m := 16 * 1) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (h _)) fun _ =>
      calls_add (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (h _)) fun _ => trivial
namespace Fresh
open Shared.Gauss.Core.Anew (Low askLow down look fixed_peek fixed_sample down_askLow asks)
open Moulin.Proof.Lines.Chain.SetAt (W blank mode begin proj via_ending fixed_read fixed_digest carry left asks_one)
variable {α : Type} (C : Caps)
def spots (f : ℕ) (A : Mat) (mu : Bytes) (wt : Digits) : List Bytes :=
  if Steer.Refuses f A wt then [] else (List.finRange 16).map (points f A mu wt)
def listed (f : ℕ) (A : Mat) (mu : Bytes) (aw : Fin 768 → Fp) (sh : Digits) : PMF (List Bytes × W) :=
  (unif W).map fun w => (spots f A mu (digits w aw sh), w)
def opening (f : ℕ) (pk : PK) (msg : Bytes) (aw : Fin 768 → Fp) (sh : Digits) : Low W (Bytes × W × Option Pick) :=
  digest askLow pk msg >>= fun mu => .ask (.inl (.set (listed f pk.A mu aw sh))) fun z =>
    (fun p => (mu, z.elim 0 Prod.snd, p)) <$> steer f askLow pk.A mu (digits (z.elim 0 Prod.snd) aw sh)
def quiet (s : Pair) (r : Row) (pk : PK) (T : W) (u : Use) (t : Attempts) :
    PMF (Option (u.Value × List (ℕ × (Slot → Attempt)) × List (ℕ × Kit.Pub))) :=
  (fixed (fun _ => 0) (late C .sim s r pk T u (t, blank))).map (Option.map fun y => (y.1, y.2.1.blocks, y.2.1.drawn))
def tries (s : Pair) (r : Row) (pk : PK) (T : W) : (u : Use) → Attempts → Low W (Option (u.Value × Attempts))
  | .commit no i msg aw sh, t => match t.get no.unpair.1 i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then (fun x => some (x.2.1,
        { t.put no.unpair.1 i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) <$> opening no.unpair.2 pk msg aw sh
      else pure none
    | _ => pure none
  | u, t => Option.map (fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩)) <$> sample (quiet C s r pk T u t)
def host : (x : Ask) → Pair × State → Low W (x.Reply × Pair × State)
  | .f y, σ => (·, σ) <$> askLow y
  | .opens cls rho, σ =>
    pure (if σ.2.named = none then (some σ.2.T, σ.1, { σ.2 with named := some (cls, rho) }) else (none, σ))
  | .use u, σ => match σ.2.named with
    | some (_, rho) => (fun | some x => (some x.1, σ.1, { σ.2 with tries := x.2 }) | none => (none, σ)) <$>
        tries C σ.1 (rowOf (number u)) (σ.2.pk rho) σ.2.T u σ.2.tries
    | none => pure (none, σ)
def kept (σ : Pair × State) : Bool := decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → Good σ.2.A))
def close (o : Claim) (σ : Pair × State) : Low W Bool := (· && kept σ) <$> (ending o σ.2).via askLow
variable {G : Bytes → Out}
theorem fixed_steer (X : Cover) (f A mu wt) : fixed G (steer f (read X) A mu wt) = fixed (look G X) (steer f call A mu wt) := by
  rw [← via_steer, fixed_read]
attribute [local irreducible] steer digest
theorem room (hC : Cells) (f A mu aw sh) (x : Bytes) : ((listed f A mu aw sh).map fun z => x ∈ z.1) True ≤ .ofReal ePoint := by
  refine le_trans ?_ (hC f A mu aw sh x)
  rw [listed, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, Shared.Gauss.Numbers.chance]
  refine MeasureTheory.measure_mono (μ := (unif W).toOuterMeasure) fun w hw => ?_
  simp only [Set.mem_preimage, comp, Set.mem_singleton_iff, eq_iff_iff, iff_true, spots] at hw
  split_ifs at hw
  · cases hw
  · obtain ⟨j, -, e⟩ := List.mem_map.1 hw; exact ⟨j, e⟩

variable (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem put_spots (X : Cover) (f A mu wt) {β : Type} (F : Cover → PMF β) :
    ((unif (Fin (spots f A mu wt).length → Out)).bind fun v => F (if new then Redraw.write X (spots f A mu wt) v else X)) =
    (unif (Fin 16 → Out)).bind fun o => F (if mode new = .set then written X f A mu wt o else X) := by
  unfold written
  by_cases h : Steer.Refuses f A wt
  · have e : spots f A mu wt = [] := if_pos h
    generalize spots f A mu wt = l at e ⊢
    subst e
    simp only [if_pos h, Redraw.write, ite_self, PMF.bind_const]
  · have e : spots f A mu wt = (List.finRange 16).map (points f A mu wt) := if_neg h
    generalize spots f A mu wt = l at e ⊢
    subst e
    simp only [if_neg h]
    exact SetAt.written new X _ F
variable (hC : Cells)
include hC in
theorem down_opening (f pk msg aw sh) {c : ℕ} (hc : c < C.opens) (X : Cover) :
    down C.opens ePoint new g (opening f pk msg aw sh) (c, X) =
      (fixed (look (fun y => g (.inr y)) X) (digest call pk msg)).bind fun mu => (unif W).bind fun w =>
        (unif (Fin 16 → Out)).bind fun o => let X' := if mode new = .set then written X f pk.A mu (digits w aw sh) o else X
          (fixed (look (fun y => g (.inr y)) X') (steer f call pk.A mu (digits w aw sh))).map fun p => ((mu, w, p), c + 1, X') := by
  rw [opening, Shared.Gauss.Core.Anew.down_bind, ← Listed.via_digest, down_via, PMF.bind_map]
  refine congrArg _ (funext fun mu => ?_)
  refine (down_set _ _ _ _ ⟨hc, room hC f pk.A mu aw sh⟩ _).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_)))
  dsimp only [comp, Option.elim]
  simp only [down_map, ← via_steer askLow, down_via, PMF.map_comp]
  exact put_spots new X f pk.A mu (digits w aw sh) fun X' => (fixed (look (fun y => g (.inr y)) X') (steer f call pk.A mu (digits w aw sh))).map
    fun p => ((mu, w, p), c + 1, X')
theorem quiet_eq (s r pk T) (u : Use) (hu : ∀ no i m aw sh, u ≠ .commit no i m aw sh) (t : Attempts) (X : Cover) :
    fixed G (late C (mode new) s r pk T u (t, X)) =
      (quiet C s r pk T u t).map (Option.map fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩, X)) := by
  cases u with
  | commit no i m aw sh => exact (hu _ _ _ _ _ rfl).elim
  | draw no =>
    show fixed G (simulate C r pk T (.draw no) (t, X)) =
      PMF.map _ (PMF.map _ (fixed _ (simulate C r pk T (.draw no) (t, blank))))
    simp only [simulate]; split_ifs
    · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_pure, PMF.pure_map]; rfl
  | block no a => exact SetAt.quiet_eq C new s r pk T (.block no a) nofun t X
  | test no i c => exact SetAt.quiet_eq C new s r pk T (.test no i c) nofun t X
  | release no i => exact SetAt.quiet_eq C new s r pk T (.release no i) nofun t X
include hC in
theorem tries_eq (s r pk T) (u : Use) (t : Attempts) (X : Cover) :
    down C.opens ePoint new g (tries C s r pk T u t) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
  have calm (u : Use) (hu : ∀ no i m aw sh, u ≠ .commit no i m aw sh) : down C.opens ePoint new g
      (Option.map (fun y => (y.1, ⟨y.2.1, t.mus, y.2.2⟩)) <$> (sample (quiet C s r pk T u t) : Low W _)) (t.mus.length, X) =
      (fixed (fun y => g (.inr y)) (late C (mode new) s r pk T u (t, X))).map (carry t X) := by
    rw [down_map, down_sample, quiet_eq C new s r pk T u hu, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
  cases u with
  | draw no => exact calm _ nofun
  | block no a => exact calm _ nofun
  | test no i c => exact calm _ nofun
  | release no i => exact calm _ nofun
  | commit no i msg aw sh =>
    simp only [tries, late]
    rcases t.get no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> dsimp only <;>
      try exact (PMF.pure_map (carry t X) none).symm
    by_cases h : t.mus.length < C.opens
    swap; · rw [if_neg h, if_neg h]; exact (PMF.pure_map (carry t X) none).symm
    rw [if_pos h, if_pos h]
    simp only [down_map, down_opening C new g hC _ pk msg aw sh h, fixed_bind, fixed_sample, fixed_pure, fixed_digest, fixed_steer,
      PMF.map_bind, PMF.map_comp, PMF.pure_map]
    rfl
theorem code_eq (s) : code C (mode new) s = late C (mode new) s := by cases new <;> rfl
include hC in
theorem host_eq (x : Ask) (σ : Pair × State) :
    (down C.opens ePoint new g (host C x (proj σ).1) (proj σ).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode new) σ.1) x σ.2)).map
        fun r => (r.1, proj r.2) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y =>
    simp only [host, reply, down_map, down_askLow, fixed_map, PMF.pure_map]
    rw [show fixed _ (read set y) = _ from fixed_peek _ set y]
    simp only [PMF.pure_map]; rfl
  | opens cls rho =>
    simp only [host, reply, down_pure, map_pure, fixed_pure, PMF.pure_map]
    cases named <;> rfl
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · simp only [host, reply, proj, down_pure, map_pure, fixed_pure, PMF.pure_map]
    · simp only [host, reply, proj, down_map, code_eq, tries_eq C new g hC, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
theorem close_eq (o : Claim) (σ : Pair × State) :
    (down C.opens ePoint new g (close o (proj σ).1) (proj σ).2).map Prod.fst =
      fixed (fun y => g (.inr y)) ((· && kept σ) <$> ending o σ.2) := by
  rw [close, down_map, down_via, fixed_map, ← via_ending o σ.2, fixed_read, PMF.map_comp, PMF.map_comp]; rfl
include hC in
theorem chance_eq (T : Tools) (B : Inner) :
    (Redraw.game Out new C.opens ePoint).chance ((layer begin (host C) close).run B) = (core C (mode new) true).chance B := by
  refine chance_proj T proj (fun G => ?_) (fun g => host_eq C new g hC) (close_eq C new) B
  refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (PMF.map_bind ..).symm)
  refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  exact congrArg keyLaw.bind (funext fun s => (PMF.pure_map (fun y : Mat × Pair × State => (y.1, proj y.2)) (A, s, State.start A (image A s))).symm)

theorem calls_opening (f pk msg aw sh) : Law.Calls asks (opening f pk msg aw sh) 34 :=
  calls_add (n := 2) (m := 32) (calls_digest asks_one ..) fun _ =>
    ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (calls_steer asks_one ..)⟩
attribute [local irreducible] opening
theorem tries_counts (s r pk T) (u : Use) (t : Attempts) : ∃ c, Law.Calls asks (tries C s r pk T u t) c ∧
    c ≤ (C.opens - t.mus.length) * 34 ∧ Leaves (fun y => (C.opens - (y.elim t Prod.snd).mus.length) * 34 + c ≤
      (C.opens - t.mus.length) * 34) (tries C s r pk T u t) := by
  cases u with
  | draw no => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | block no a => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | test no i c => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | release no i => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | commit no i msg aw sh =>
    simp only [tries]
    rcases t.get no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    · dsimp only; split_ifs with h
      · refine ⟨34, Law.calls_map.2 (calls_opening _ pk msg aw sh), by omega, leaves_map _ fun x => ?_⟩
        simp only [Option.elim, List.length_cons]; omega
      · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    all_goals exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
theorem host_counts (x : Ask) (σ : Pair × State) (hx : ¬ x.isOra) : ∃ c, Law.Calls asks (host C x σ) c ∧ c ≤ left C σ ∧
    Leaves (fun y => left C y.2 + c ≤ left C σ) (host C x σ) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y => exact (hx rfl).elim
  | opens cls rho => exact ⟨0, trivial, Nat.zero_le _, by cases named <;> exact le_rfl⟩
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    obtain ⟨c, a, b, d⟩ := tries_counts C s (rowOf (number u)) ⟨rho, A, high T⟩ T u t
    refine ⟨c, Law.calls_map.2 a, b.trans (Nat.le_add_right ..), leaves_bind d fun y hy => ?_⟩
    cases y <;> simp only [Option.elim] at hy <;> (show _ + 6 + c ≤ _ + 6; dsimp only; omega)
theorem close_counts (o : Claim) (σ : Pair × State) : Law.Calls asks (close o σ) (left C σ) :=
  Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (calls_ending o σ.2) asks_one) (Nat.le_add_left ..))
end Fresh
open Fresh Moulin.Proof.Lines.Chain.SetAt in
theorem sets (T : Tools) : Sets := fun hC C B v bounds => by
  have := near (m := C.opens) (ε := ePoint) (new := false) (f := begin) (h := Fresh.host C) (l := Fresh.close) T Ask.isOra (left C)
    (34 * C.opens + 6) (by unfold ePoint; positivity) (fun x s hx => ?_) (fun y _ => by unfold left; omega) (Fresh.host_counts C)
    (Fresh.close_counts C) B v bounds
  · rw [Fresh.chance_eq C false hC T, Fresh.chance_eq C (!false) hC T] at this; exact this
  · cases x with
    | f y => exact ⟨y, id, rfl⟩
    | opens => cases hx
    | use => cases hx
end BlockSigner.Chain
