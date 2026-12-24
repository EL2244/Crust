import ExactSeeds.SlotSpecified.Witness.SignsPlan
import ExactSeeds.SlotSpecified.Proof.TopReduces
import ExactSeeds.SlotSpecified.Proof.Late
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsGuess
import ExactSeeds.SlotSpecified.Proof.Seat
/-! # A failure under a key is as rare as in the game for one ideal key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real hiddenKeys)
open SeedEngine.Specified (Lots Sizes behind layerCost)
open Joined.Proof.Keys (truePoints oneKey)
open Joined.Proof.Whole (Quiet kidOf)
open Joined.Proof.Whole.Single (Fine step_fine step_view first values ro_eager fixed_serve oneAt view named given_named tableEquiv)
open Specified.Proof (Handed Tally Lobby lodge settled settledWorld)
open Specified.Proof.Seat
open _root_.ExactSeeds.Joined.Specified.Proof.Seat
open scoped ENNReal

namespace Typed
theorem few_unmap {Q α β γ : Type} {R : Q → Type} {g : (c : Q) → R c → Option γ} {f : α → β} {p : Prog Q R α} {n : ℕ} {T : Finset γ}
    (h : SeedEngine.Setting.Few g n (f <$> p) T) : SeedEngine.Setting.Few g n p T := by
  induction p generalizing T with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun r => ih r (h r)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} (H : Bytes → Out) {rho : Rho} (s : Pair)
  (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig))
/-- The run fails, with the named points beside the state. -/
def fails (r : Bytes × Sig) (b : (kidOf S rho s).J.State × (G.H → G.Wires)) : ℝ≥0∞ :=
  ind ¬ Done H (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s b.2) r b.1
/-- The program with the parties, which tells a failure. -/
def failing : (Z.low (S.K.expandA rho)).Holder Prop :=
  (fun r => ¬ Done H (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s r.2.2.2) r.1 r.2.1) <$>
    D.serve (lodge ∅ H s) (.start _, fun _ => none, 0)

theorem keeps {n c} (t : Tally D n c) :
    SeedEngine.Specified.Keeps (failing H s D) (raw n.batch) n.batch.hashes (n.streams G 1 + c) := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, b₁, b₂⟩ := Specified.Proof.envKeeps Γ G S Z H ∅ 0 false rho s D n c t
  exact ⟨⟨a₁.of_map.map, a₂.of_map.map, a₃.of_map.map, a₄.of_map.map, Joined.Proof.few_map (few_unmap a₅)⟩, b₁.of_map.map, b₂.of_map.map⟩

theorem keyed_eq : cellFails H rho s D = SeedEngine.Specified.keyed (S.J (S.K.expandA rho)).X (filling (Z.fill _))
    {(S.J (S.K.expandA rho)).E.plus} (Classical.arbitrary _) (hiddenKeys {(S.J (S.K.expandA rho)).E.plus}) (failing H s D) True := by
  simp only [cellFails, SeedEngine.Specified.keyed, ← mean_ind_true, mean_bind]
  refine (mean_const _ _).symm.trans (congrArg _ (funext fun k => congrArg _ (funext fun r => ?_)))
  have c := lawWith_abs (Specified.Proof.Keyed.see s r) (Specified.Proof.Keyed.step_see H ∅ s r (fun l =>
    if (Z.low _).short.keyOf l ∈ hiddenKeys {(S.J (S.K.expandA rho)).E.plus} then r l
    else (Classical.arbitrary (Z.low _).short.Fn) (k ((Z.low _).short.keyOf l)) l) fun l h => if_pos h) D
    ((.start _, fun _ => none, 0), (.first (Classical.arbitrary _), none), fun _ => none)
  refine (congrArg (mean · _) c.symm).trans ((mean_map _ _ _).trans (Eq.symm ?_))
  rw [Env.mean_law, SeedEngine.Specified.exposed, failing, via_map, via_serve]
  refine (mean_pure _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  exact (mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)

open _root_.ExactSeeds.Joined.Specified.Proof.Later in
theorem late {z : Sizes} {n c} (fits : Z.Fits S.K.expandA ∅ z) (t : Tally D n c) :
    let A := S.K.expandA rho
    let J := S.J A
    behind J.X (filling (Z.fill A)) {J.E.plus} (Classical.arbitrary _) (real J.X) (failing H s D) True ≤
      mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => settledWorld x.1 x.2 (failing H s D)) + .ofReal
        (((((Z.Y A).first.keys + z.most * (2 ^ 16 * Fintype.card J.E.Sets)) * (n.batch.hashes + n.batch.steps) : ℕ) : ℝ) ^ 2 /
          Fintype.card J.E.Dg) := by
  intro A J
  have k := keeps H s D t
  have start : Joined.Proof.Long.AllFine ∅ J.D.n ∅ (.start J) := fun _ =>
    ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
  have named : Named (Specified.Proof.Settle.Seeded Z A) (failing H s D) ∅ fun _ _ => True :=
    (Named.serve (Inv := fun T (w : Lobby S A) => Specified.Proof.Settle.Inv ∅ T w.1) Specified.Proof.Settle.lodge_named D
      ⟨∅, by simp, start⟩).map fun _ _ _ _ => trivial
  have a := _root_.ExactSeeds.Joined.Specified.Proof.Later.near (X := J.X) (I := filling (Z.fill A)) (C := {J.E.plus}) (F := Classical.arbitrary _)
    (Specified.Proof.Settle.few Z A (fits.batches A).2.2.2.2) (N := n.batch.hashes + n.batch.steps) ((k.2.1.or k.1.2.1).of_le fun c h => by
      rcases c with c | _ | _ | _ | _ | _ <;> try first | rfl | cases h
      cases c <;> first | rfl | cases h) (k.1.1.of_le fun c h => by
      rcases c with c | _ | _ | _ | _ | _ <;> try cases h
      cases c <;> first | rfl | cases h) named
  rw [behind_eq]
  refine a.trans (add_le_add (le_of_eq ?_) le_rfl)
  unfold world
  refine congrArg (mean _) (funext fun x => ?_)
  have : lay J.X (filling (Z.fill A)) {J.E.plus} (Classical.arbitrary _) x.2 false x.1.1 = settled J.X (filling (Z.fill A)) x.1 x.2 := by
    funext c u; cases c <;> rfl
  rw [this]
  rfl

theorem fine_first {e} (he : e ∈ (real (kidOf S rho s).J.X).start.support) : Fine (first (kidOf S rho s) e) := fun _ => by
  obtain ⟨t, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩

variable {O : (l : Use G) → l.Ans} {ω : Lots (Z.Y (S.K.expandA rho))} {g g' : (Z.low (S.K.expandA rho)).long.Streams}
theorem moved (hg : ∀ u, g (.inl u) = g' (.inl u)) (hO : ∀ u, O u = Z.read _ u (g (Z.spot _ u)))
    (hid : ∀ u, Z.keyAt (S.K.expandA rho) u ∈ hiddenKeys {(kidOf S rho s).J.E.plus} ↔ Quiet ∅ u) :
    settledWorld ω g (failing H s D) ≤ mean (real (kidOf S rho s).J.X).start fun e =>
      mean (fixed O (queried H ∅ s ω g' D e)) fun r => fails H s r.1 (r.2.1, r.2.2.2.2) := by
  rw [settledWorld, ← mean_ind_true, Env.mean_law]
  refine mean_mono _ fun e he => ?_
  have c := couple_calm (o := fun _ => false) (P := fun _ => True) (Rel := fun (a : _ × _ × _) (b : _ × Hub (kidOf S rho s)) =>
      Near (kid := kidOf S rho s) a.1 a.2.1 a.2.2 b.1 b.2 ∧ Fine b.2)
    (h := under (under (real (kidOf S rho s).J.X).answer (settled (kidOf S rho s).J.X (filling (Z.fill _)) ω g)) (lodge ∅ H s))
    (h' := under (seatR H ∅ (kidOf S rho s) s O) (Specified.Proof.Hand.host ω g'))
    (fun c a b _ k => (couple_right (P := fun r => Fine r.2.2) (near_step hg hO hid c k.1 k.2) fun r hr => by
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact lawWith_inv (Inv := Fine) (fun x u i => step_fine rfl x u i) _ k.2 z hz).mono
        (fun _ _ k => ⟨k.1.1, k.1.2, k.2⟩) le_rfl le_rfl) (Prog.Calls.none D 0) (SeedEngine.Keyed.Proof.Ends.triv _)
    (s := ((.start _, fun _ => none, 0), notes₀ _ ω.2, e)) (t := ((notes₀ _ ω.2, fun _ => []), first (kidOf S rho s) e))
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun k => absurd rfl k, fun _ => rfl⟩, fine_first s he⟩
  have := c (fun r => fails H s r.1 (r.2.1.1, r.2.1.2.2)) (fun r => fails H s r.1 (r.2.2.1, r.2.2.2.2.2)) (fun _ => ind_le_one _)
    fun a b ⟨e₁, _, k, _⟩ => by rw [e₁, k.state, k.points]
  rw [one_mul, add_zero] at this
  rw [mean_lawWith_map, mean_lawWith_serve, failing, mean_lawWith_map, mean_lawWith_serve, queried, fixed_serve]
  refine this.trans_eq (Eq.symm ?_)
  exact (mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)

section One
variable (B : Prog (Joined.Proof.Whole.Handed (kidOf S rho s).J) Joined.Proof.Whole.Handed.Ans (Bytes × Sig))
  {e : (real (kidOf S rho s).J.X).σ}
theorem on_table (he : e ∈ (real (kidOf S rho s).J.X).start.support) :
    mean (fixed O (B.serve (Joined.Proof.Whole.Single.step H ∅ (kidOf S rho s) s) (first (kidOf S rho s) e)))
        (fun r => fails H s r.1 (r.2.1, r.2.2.2.2)) ≤
      mean (lawWith (oneAt H ∅ (kidOf S rho s) s) B ((.start _, fun _ => none, e), Use.table O))
        fun r => ind ¬ DoneAlone H (rho, S.K.expandA rho) s r.1 r.2.1.1 := by
  have c := Coupled.run (Inv := fun _ u w => w = view O u ∧ Fine u) (c := fun _ => 0) (κ := 1) (δ := 0)
    (h := fun x u => fixed O (Joined.Proof.Whole.Single.step H ∅ (kidOf S rho s) s x u)) (h' := oneAt H ∅ (kidOf S rho s) s) le_rfl
    (fun x u w _ _ i => by
      rw [i.1, ← step_view rfl x u i.2, pow_zero, mul_zero]
      exact (Joined.Proof.Keys.One.coupled_map _ (step_fine rfl x u i.2)).mono (fun a b e => by rw [e.1]; exact ⟨rfl, rfl, e.2⟩)
        le_rfl le_rfl)
    (p := B) (n := 0) (by clear * -; induction B with
      | ret => trivial
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ⟨le_rfl, ih⟩) (s := first (kidOf S rho s) e) (t := view O (first (kidOf S rho s) e)) ⟨rfl, fine_first s he⟩
  rw [fixed_serve]
  have := c (fun r => fails H s r.1 (r.2.1, r.2.2.2.2)) (fun r => ind ¬ DoneAlone H (rho, S.K.expandA rho) s r.1 r.2.1.1)
    (fun _ => ind_le_one _) fun a b ⟨e₁, _, e₂, f⟩ => by
      rw [← e₁, e₂]
      exact ind_mono fun n ⟨⟨r, q⟩, given, ok⟩ => n ⟨⟨r, q⟩,
        given_named (k := (a.2.2.2.1.2, a.2.2.2.2)) (st := a.2.1) (fun k => (f k).1) given, ok⟩
  rwa [pow_zero, one_mul, mul_zero, add_zero] at this
theorem on_values (he : e ∈ (real (kidOf S rho s).J.X).start.support) :
    mean (lawWith (under values (Joined.Proof.Whole.Single.step H ∅ (kidOf S rho s) s)) B (first (kidOf S rho s) e, fun _ => none))
        (fun r => fails H s r.1 (r.2.1.1, r.2.1.2.2.2)) ≤
      mean (unif G.Streams) fun hid => mean (lawWith (oneAt H ∅ (kidOf S rho s) s) B ((.start _, fun _ => none, e), hid))
        fun r => ind ¬ DoneAlone H (rho, S.K.expandA rho) s r.1 r.2.1.1 := by
  have z := ro_eager (B.serve (Joined.Proof.Whole.Single.step H ∅ (kidOf S rho s) s) (first (kidOf S rho s) e))
    (fun r => fails H s r.1 (r.2.1, r.2.2.2.2)) fun _ => none
  rw [lawWith_serve, mean_map] at z
  refine z.trans_le ?_
  rw [← mean_unif_congr tableEquiv]
  exact mean_mono _ fun O _ => on_table H s B he
end One

/-- The ask that names streams already holds the points that come with it. -/
theorem host_law (c : Handed Z (S.K.expandA rho)) (v) (u : (kidOf S rho s).J.World) :
    lawWith (oneAt H ∅ (kidOf S rho s) s) (Specified.Proof.Hand.host ω g c v) u =
      lawWith (oneKey H ∅ (rho, S.K.expandA rho) s) (handOn ω g c.1 c.2.1 c.2.2 v) u := by
  obtain ⟨told, y, x⟩ := c
  let o : (S.J (S.K.expandA rho)).Calls → Bool := fun x => decide (∃ a b y', x = .inr (.fix a b y') ∧ y' ≠ y)
  have one (x) (hx : ∀ a b y', x = .inr (.fix a b y') → y' = y) : (call (R := (S.J (S.K.expandA rho)).Answers) x).Calls o 0 :=
    Prog.Calls.call_zero (show o x = false from decide_eq_false fun ⟨a, b, y', e, n⟩ => n (hx a b y' e)) _
  have via {α : Type} (p : Prog _ (Call.Ans (S.J (S.K.expandA rho)).E) α) (streams b a) : (p.serve (relay y streams b) a).Calls o 0 :=
    (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun c a => by
      cases c
      case store | aside | result | peek => trivial
      case fix => exact (one _ fun _ _ _ e => by cases e; rfl).map
      all_goals exact (one _ fun _ _ _ e => by cases e).map) (Prog.Calls.none p 0) a).mono le_rfl
  have q : (handOn ω g told y x v).Calls o 0 := by
    cases x with
    | oracle z => exact (one _ fun _ _ _ e => by cases e).map
    | clock i b l => simp only [handOn]; cases (v.2 i)[b]?; exacts [trivial, (via ..).map]
    | ask x =>
      cases x
      case draw => trivial
      case fix | start | join | round | verdict => exact (via ..).map
      all_goals exact (one _ fun _ _ _ e => by cases e).map
    | _ => exact (via ..).map
  refine (lawWith_via _ _ _).trans (law_calm (fun x u k => ?_) q u)
  refine (lawWith_call (oneAt H ∅ (kidOf S rho s) s) (y, x) u).trans ?_
  rcases x with _ | x
  · rfl
  · cases x
    case fix a b y' =>
      obtain rfl : y' = y := by_contra fun n => by simp [o, n] at k
      rfl
    all_goals rfl

variable (ω g) in
theorem typed_mean : typedFails H (rho, S.K.expandA rho) s (typed ω g D) =
    mean (real (kidOf S rho s).J.X).start fun e => mean (unif G.Streams) fun hid =>
      mean (lawWith (oneAt H ∅ (kidOf S rho s) s) (behindSeat ω g D) ((.start _, fun _ => none, e), hid))
        fun r => ind ¬ DoneAlone H (rho, S.K.expandA rho) s r.1 r.2.1.1 := by
  rw [typedFails, Joined.Proof.Keys.Ends.mean_play H ∅ s (rho, S.K.expandA rho) _ fun a st => ind ¬ DoneAlone H (rho, S.K.expandA rho) s a st]
  refine (mean_bind _ _ _).trans (congrArg _ (funext fun e => (mean_bind _ _ _).trans (congrArg _ (funext fun h => (mean_pure _ _).trans ?_))))
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans (Eq.symm ?_))
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  exact congrArg (mean · _) (congrArg (lawWith · D _) (funext fun c => funext fun u => congrArg (PMF.map _) (host_law H s c u.1 u.2)))

theorem seat {z : Sizes} {n c} (fits : Z.Fits S.K.expandA ∅ z) (tally : Tally D n c) :
    let A := S.K.expandA rho
    mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => settledWorld x.1 x.2 (failing H s D)) ≤
      mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => typedFails H (rho, A) s (typed x.1 x.2 D)) +
        .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) * z.δ) := by
  intro A
  have δ₀ := fits.keys.2.1.1.pos
  have e : ((2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) : ℕ) * .ofReal z.δ : ℝ≥0∞) =
      .ofReal (2 * (G.most + 4 * Γ.N ^ 3 + #G.family) * (n.steps + n.approvals) * z.δ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  obtain ⟨put, here, away, split⟩ := mean_patch (V := (Z.low A).long.Ans) (f := fun u : Use G => Z.spot A u)
    fun _ _ q => (Z.label A).injective (congrArg Prod.snd (Sum.inr.inj q))
  rw [← mean_add_const]
  refine (mean_unif_prod _).trans_le (le_trans (mean_mono _ fun ω _ => ?_) (mean_unif_prod _).ge)
  refine (split _).trans_le (mean_mono _ fun g _ => ?_)
  refine (mean_mono _ fun t _ => moved H s D (O := fun u => Z.read A u (t u)) (g' := g) (fun u => away g t _ nofun)
    (fun u => congrArg _ (here g t u).symm) (hidden_iff fits A)).trans ?_
  rw [mean_comm, typed_mean, ← mean_add_const]
  refine mean_mono _ fun w hw => ?_
  refine le_trans ?_ (add_le_add (on_values H s (behindSeat ω g D) hw) e.le)
  have a := lazy_near (Z.read A) (fits.runs.2 A) (queried_calls (H := H) (C := ∅) (s := s) ω g D tally w)
    (φ := fun r => fails H s r.1 (r.2.1, r.2.2.2.2)) fun _ => ind_le_one _
  have b := ro_eager ((queried H ∅ s ω g D w).via fun l => Z.read A l <$> call (R := fun u => (Z.low A).long.Out (Z.label A u)) l)
    (fun r => fails H s r.1 (r.2.1, r.2.2.2.2)) fun _ => none
  simp only [lawWith_via, lawWith_map, lawWith_call, Option.getD_none, fixed_read] at b
  refine (le_of_eq ?_).trans ((b.symm.le.trans a).trans (add_le_add (mean_lawWith_serve _ _ _ _ _ _).le le_rfl))
  exact congrArg (mean · _) (SeedEngine.Keyed.Proof.unif_irrel _ _ _ _)
end Typed

theorem toTyped : ToTyped := by
  intro Γ G S Z H z rho s D n c fits tally A
  obtain ⟨fit, reads, timed, enough, most⟩ := fits.batches A
  have a := Specified.Proof.le_of_near (SeedEngine.Specified.toPlain _ _ _ _ (fun x y e => (fit.programs x y e).2.2.1) _ z reads timed
    enough most (mem_singleton_self _) (filling (Z.fill _)) (Classical.arbitrary _) _ _ _ _ _ (Typed.keeps H s D tally))
  rw [Specified.Proof.typed_eq] at a
  have δ0 := reads.pos
  have η0 := _root_.ExactSeeds.Joined.Specified.Proof.share_pos enough
  rw [Typed.keyed_eq]
  refine a.trans ((add_le_add ((Typed.late H s D fits tally).trans (add_le_add (Typed.seat H s D fits tally) le_rfl)) le_rfl).trans ?_)
  rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by unfold layerCost SeedEngine.Setting.readCost; positivity),
    ← ENNReal.ofReal_add (by positivity) (by unfold layerCost SeedEngine.Setting.readCost; positivity)]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  simp only [reading, raw]
  ring
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
