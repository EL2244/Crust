import Glaze.Game.Quantum.Proof.Tosses.StringsBase
/-! # Totals as seeds: names that are drawn early -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Seeding
open Common hiding box
open Common.Hop Classical Function
open MoulinUnaided.EngineWire.Tosses (Plan Hash Call State)
open Sessions.Desks
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {P : Plan} {n : ℕ}

/-- A handle reads the matrices at its name. -/
def naming : (z : Cel P n) → Prog (Cel P n) Cel.Ans z.Ans
  | .own h => ask (.name h) >>= fun m => ask (.base (.crs m))
  | z => ask z
def early : Cel P n → Bundle P ⊕ BoxCell P n
  | .base (.crs m) => .inr (.base m ()) | .base x => .inl x | .name h => .inr (.name h) | .own h => .inr (.own h ())
def early' : (z : Cel P n) → Two (Bundle.Ans P) BoxAns (early z) → z.Ans
  | .base (.site _), y | .base (.toss ..), y | .base (.crs _), y | .name _, y | .own _, y => y
theorem embeds_early : Embeds Cel.law (laws (Bundle.law P) (Keyed.Cell.law fun _ => P.ν)) (early (n := n)) early' where
  inj := by rintro ((_ | _ | _) | _ | _) ((_ | _ | _) | _ | _) e <;> simp_all [early]
  law := by rintro ((_ | _ | _) | _ | _) <;> exact PMF.map_id _
theorem embeds_base : Embeds (Bundle.law P) (Cel.law (n := n)) .base fun _ y => y := ⟨fun _ _ => Cel.base.inj, fun _ => PMF.map_id _⟩
theorem early_eq (B : Caller (Call.Ans P)) : (Keyed.early Any fun _ => P.ν).chance ((routed P n).run B) =
    (won Cel.law (fun x s => (counted (n := n) x s).via naming) (fun _ => True) (B ()) (.init P, 0)).toReal := by
  rw [Keyed.early, routed, through_still embeds_early naming (by rintro ((_ | _ | _) | _ | _) <;> rfl) trivial]
/-- Under a host that answers the private oracles from a table, code on them runs on that table. -/
theorem lawWith_up {τ β : Type} {D : (z : Cel P n) → τ → PMF (z.Ans × τ)} {t : τ} {g : (x : Bundle P) → x.Ans}
    (e : ∀ x, D (.base x) t = .pure (g x, t)) (p : Prog (Bundle P) (Bundle.Ans P) β) : lawWith D (p.via up) t = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (congrArg (PMF.bind · _) (e x)).trans ((PMF.pure_bind ..).trans (ih _))
theorem leaves_fixed {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {E : β → Prop} {p : Prog Z V β} (h : Leaves E p) : ∀ a ∈ (fixed g p).support, E a := by
  induction p with
  | ret a => exact fun b hb => (PMF.mem_support_pure_iff ..).1 hb ▸ h
  | draw q k ih => exact fun b hb => let ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff ..).1 hb; ih y (h y) b hy
  | ask x k ih => exact ih _ (h _)
theorem leaves_seq {Z β γ : Type} {V : Z → Type} {E : γ → Prop} {f : β → Prog Z V γ} (h : ∀ a, Leaves E (f a)) (p : Prog Z V β) : Leaves E (p >>= f) := by
  show Leaves E (p.bind f)
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_ite {Z γ : Type} {V : Z → Type} {E : γ → Prop} {c : Prop} [Decidable c] {p q : Prog Z V γ} (h : Leaves E p) (h' : Leaves E q) :
    Leaves E (if c then p else q) := by split_ifs <;> assumption
/-- No matrices are written. -/
theorem leaves_staged {Z : Type} {V : Z → Type} (σ : Source P V) (x : Call P) (z : State P) : Leaves (·.2.crs = z.crs) (staged σ true false x z) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact leaves_seq (fun _ => by exact rfl) _
  · simp only [staged, host]
    rcases z.vowed (s, j) with _ | c
    · exact leaves_ite (leaves_seq (fun _ => leaves_seq (fun _ => leaves_seq (fun _ => by exact rfl) _) _) _) fun _ => by exact rfl
    · exact rfl
  · simp only [staged]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · exact rfl
    swap; · exact rfl
    refine leaves_seq (fun r => leaves_ite (leaves_seq (fun o => leaves_seq (fun m => ?_) _) _) fun _ => by exact rfl) _
    simp only [if_true, Bool.false_eq_true, if_false, false_and]
    refine leaves_seq (fun v => leaves_ite (leaves_seq (fun u => ?_) _) ?_) _ <;> exact rfl
  · exact leaves_seq (fun _ => by exact rfl) _
theorem staged_crs {g : (x : Bundle P) → x.Ans} {x : Call P} {z : State P} {a} (h : a ∈ (fixed g (staged (bundles P) true false x z)).support) :
    a.2.crs = z.crs := leaves_fixed (leaves_staged _ x z) a h
def isName : Cel P n → Prop | .name _ => True | _ => False
theorem up_naming {β : Type} (p : Prog (Bundle P) (Bundle.Ans P) β) : (p.via up).via (naming (n := n)) = p.via up := by
  rw [via_via]; exact congrArg p.via (funext fun x => via_call ..)
theorem mean_ite {β : Type} (c : Prop) [Decidable c] (p q : PMF β) (F) : mean (if c then p else q) F = if c then mean p F else mean q F := by
  split_ifs <;> rfl
theorem mean_seeding {τ : Type} {D : (z : Cel P n) → τ → PMF (z.Ans × τ)} {t : τ} {g : (x : Bundle P) → x.Ans}
    (e : ∀ x, D (.base x) t = .pure (g x, t)) (h s j k c z) (F : (P.Rnd × State P) × τ → ℝ≥0∞) :
    mean (lawWith D (seeding h s j k c z) t) F = mean (Common.unif P.Rnd) fun r => if Settles (shown z s j k c r 0) s k then
      mean (fixed g (pieces (bundles P) z s k (others s j))) fun o => mean (D (.name h) t) fun m => mean P.μ fun v =>
        mean (D (.own h) m.2) fun u => F ((r, sown z s j k c r o m.1 v u.1), u.2)
      else mean (Common.unif P.W) fun pad => F ((r, shown z s j k c r pad), t) := by
  rw [seeding, lawWith_sample_seq, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  split_ifs
  · rw [lawWith_seq, lawWith_up e, mean_bind, mean_map]
    refine congrArg _ (funext fun o => ?_)
    erw [lawWith_call_seq, mean_bind]
    refine congrArg _ (funext fun m => ?_)
    rw [lawWith_sample_seq, mean_bind]
    refine congrArg _ (funext fun v => ?_)
    erw [lawWith_call_seq, mean_bind]
    exact congrArg _ (funext fun u => mean_pure ..)
  · rw [lawWith_map, lawWith_sample, mean_map, mean_map]
/-- The state with these matrices written. -/
def put (z : State P) (W : P.M → Option P.U) : State P := { z with crs := W }
theorem settling_seeded {Z : Type} {V : Z → Type} (σ : Source P V) (b : Bool) {s} (sd : P.seeded s) (j k c z) : settling σ true b s j k c z =
    sample (Common.unif P.Rnd) >>= fun r => if Settles (shown z s j k c r 0) s k then
      pieces σ z s k (others s j) >>= fun o => sample (Common.unif P.M) >>= fun m => sample P.μ >>= fun v =>
        (if b then sample P.ν else answer σ z (.crs m)) >>= fun u =>
          pure (r, put (sown z s j k c r o m v u) (if b ∧ z.crs m = none then update z.crs m (some u) else z.crs))
      else (fun pad => (r, shown z s j k c r pad)) <$> sample (Common.unif P.W) := by
  cases b <;> simp only [settling, sd, if_true, if_false, Bool.false_eq_true, true_and, false_and] <;> rfl
theorem mean_settling (g : (x : Bundle P) → x.Ans) (b : Bool) {s} (sd : P.seeded s) (j k c z) (F : P.Rnd × State P → ℝ≥0∞) :
    mean (fixed g (settling (bundles P) true b s j k c z)) F = mean (Common.unif P.Rnd) fun r => if Settles (shown z s j k c r 0) s k then
      mean (fixed g (pieces (bundles P) z s k (others s j))) fun o => mean (Common.unif P.M) fun m => mean P.μ fun v =>
        mean (if b then P.ν else .pure ((z.crs m).getD (g (.crs m)))) fun u =>
          F (r, put (sown z s j k c r o m v u) (if b ∧ z.crs m = none then update z.crs m (some u) else z.crs))
      else mean (Common.unif P.W) fun pad => F (r, shown z s j k c r pad) := by
  have draw {β γ : Type} (p : PMF β) (f : β → Prog (Bundle P) (Bundle.Ans P) γ) (F) :
      mean (fixed g (sample p >>= f)) F = mean p fun a => mean (fixed g (f a)) F := mean_bind ..
  rw [settling_seeded _ b sd, draw]
  refine congrArg _ (funext fun r => ?_)
  by_cases l : Settles (shown z s j k c r 0) s k
  swap
  · rw [if_neg l, if_neg l]; exact draw ..|>.trans (congrArg _ (funext fun _ => mean_pure ..))
  rw [if_pos l, if_pos l, fixed_bind, mean_bind]
  refine congrArg _ (funext fun o => (draw ..).trans (congrArg _ (funext fun m => (draw ..).trans (congrArg _ (funext fun v => ?_)))))
  cases b
  · simp only [Bool.false_eq_true, if_false, mean_pure, answer]
    cases z.crs m <;> exact mean_pure ..
  · simp only [if_true]
    exact (draw ..).trans (congrArg _ (funext fun u => mean_pure ..))
/-- No name from the counter on is drawn, and no matrices are written. -/
def Unnamed (z : State P) (u : (State P × ℕ) × Tab (Cel.Ans (P := P) (n := n))) : Prop := u.1.1 = z ∧ ∀ h : Fin n, u.1.2 ≤ h → u.2 (.name h) = none
theorem early_step (g : (z : Cel P n) → z.Ans) (x : Call P) (z : State P) (u) (F : x.Ans × State P → ℝ≥0∞) (F' : x.Ans × _ → ℝ≥0∞) (r : Unnamed z u ∧ z.crs = fun _ => none)
    (le : ∀ a z u, Unnamed z u ∧ z.crs = (fun _ => none) → F (a, z) ≤ F' (a, u)) :
    mean (fixed (fun x => g (.base x)) (staged (bundles P) true false x z)) F ≤
      mean (Common.under (half isName Cel.law g) (fun x s => (counted (n := n) x s).via naming) x u) F' := by
  obtain ⟨⟨_, c⟩, T⟩ := u
  obtain ⟨⟨rfl, r⟩, blank⟩ : (_ = z ∧ _) ∧ _ := r
  have base (T) (x : Bundle P) : half isName Cel.law g (.base x) T = .pure (g (.base x), T) := half_off (c := isName) id
  rw [Common.under]
  dsimp only
  rcases counted_cases (n := n) x (_, c) with ⟨e, -⟩ | ⟨s, j, k, cm, h, rfl, v, sd, e⟩ <;> rw [e]
  · rw [plainly, Common.via_map, up_naming, lawWith_map, lawWith_up (base T), mean_map, mean_map, mean_map]
    exact mean_mono _ fun a ha => le _ _ _ ⟨⟨rfl, r⟩, (staged_crs ha).trans blank⟩
  dsimp only at v h r blank
  have later (m) (h' : Fin n) (l : c + 1 ≤ h') : update T (.name ⟨c, h⟩) (some m) (.name h') = none :=
    (update_of_ne (fun e => by cases Cel.name.inj e; exact absurd l (by simp)) ..).trans (r h' (Nat.le_of_succ_le l))
  rw [Common.via_map, lawWith_map, mean_map, mean_map, lawWith_via, mean_seeding (g := fun x => g (.base x)) fun x => (lawWith_call ..).trans (base T x)]
  simp only [staged, v]
  rw [mean_settling _ false sd]
  refine mean_mono _ fun a _ => ?_
  split_ifs with l l
  · cases l
  · refine mean_mono _ fun o _ => ?_
    erw [lawWith_call, half_none (c := isName) (z := .name ⟨c, h⟩) trivial (r ⟨c, h⟩ le_rfl), mean_map]
    refine mean_mono _ fun m _ => mean_mono _ fun v _ => ?_
    have e : half isName Cel.law g (.name ⟨c, h⟩) (update T (.name ⟨c, h⟩) (some m)) = .pure (m, update T (.name ⟨c, h⟩) (some m)) :=
      half_some (c := isName) trivial (update_self ..)
    erw [lawWith_call_seq, e, PMF.pure_bind, lawWith_call, base]
    simp only [mean_pure, blank, Option.getD_none, Bool.false_eq_true, false_and, if_false]
    exact le _ _ _ ⟨⟨by simp only [put, sown, shown, blank], later m⟩, rfl⟩
  · exact mean_mono _ fun pad _ => le _ _ _ ⟨⟨rfl, fun h' l => r h' (Nat.le_of_succ_le l)⟩, blank⟩
theorem early_le [Countable P.V] [Countable P.U] (p : Prog (Call P) (Call.Ans P) Bool) :
    won (Bundle.law P) (staged (bundles P) true false) (fun _ => True) p (.init P) ≤
      won Cel.law (fun x s => (counted (n := n) x s).via naming) (fun _ => True) p (.init P, 0) :=
  ((averages_won ..).read embeds_base.reads).le' (averages_kept' isName ..) fun g =>
    val_le_rel (fin := good fun _ => True) (fin' := good fun _ => True) (fun z u => Unnamed z u ∧ z.crs = fun _ => none) (fun _ _ _ _ => le_rfl) (early_step g) p _ _ ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩
end Glaze.Game.Quantum.Tossing.Seeding
