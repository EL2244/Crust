import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsCalls
import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesDrive
/-! # The parties under one key keep to the counts of the engine as specified -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Few)
open SeedEngine.Specified.Streaming (Act.mark Act.reads Act.hashes)
open SeedEngine.Keyed.Proof (calls_serve_inv)
open Joined.Proof (toNat_le few_map few_serve isStart quiet_rules)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (kidOf)
open Joined.Proof.Whole.ToReal (onNeeds calls_asking calls_lift)
open Joined.Proof.WholeCounts (Brief isAct isStep readStep reads_asking steps_asking brief_asking quiet_fetch quiet_serve)
open Joined.Proof.Label (leaves_map leaves_all leaves_mono leaves_serve_result)

namespace CountEnv
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H}

section Acts
variable {kid : S.Kid} {told : Told Z (mat kid)} {salt : Option (Z.Y (mat kid)).Beside}
theorem toActs_mark {o w : kid.J.E.Call → Bool} (h : ∀ c, o c → w c ∨ (salt = none ∧ ∃ j, c = .draw j)) (c T) :
    (toActs kid told salt c T).Calls (Act.mark o) (1 * (onNeeds w c).toNat) := by
  rcases c with (c | z) | ⟨i, u⟩
  · have run (e : ∀ j, c ≠ .draw j) : (Act.mark (S := Z.low (mat kid)) o (.run c)).toNat ≤ 1 * (onNeeds w (.inl (.inl c))).toNat :=
      toNat_le fun k => (h c k).resolve_right fun ⟨_, j, q⟩ => e j q
    cases c
    case fix => exact (Prog.Calls.call_zero rfl _).map
    case draw j =>
      cases salt with
      | none => trivial
      | some z =>
        exact ((Prog.Calls.call (o := Act.mark o) (.draw j z)).mono
          (toNat_le fun k => (h (.draw j) k).resolve_right fun q => nomatch q.1)).map
    all_goals exact ((Prog.Calls.call _).mono (run nofun)).map
  · exact quiet_fetch ..
  · exact (Prog.Calls.call_zero rfl _).map
theorem toActs_hashes (c T) : (toActs kid told salt c T).Calls Act.hashes 0 := by
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case draw j => cases salt; exacts [trivial, (Prog.Calls.call_zero rfl _).map]
    all_goals exact (Prog.Calls.call_zero rfl _).map
  · exact quiet_fetch ..
  · exact (Prog.Calls.call_zero rfl _).map
theorem toActs_reads (c T) :
    (toActs kid told salt c T).Calls Act.reads ((readStep kid c).toNat + (Sum.isRight c).toNat) := by
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case fix => exact (Prog.Calls.call_zero rfl _).map
    case draw j => cases salt; exacts [trivial, (Prog.Calls.call_zero rfl _).map]
    all_goals exact ((Prog.Calls.call _).mono (Nat.le_add_right ..)).map
  · exact quiet_fetch ..
  · exact ((Prog.Calls.call_one _).mono (Nat.le_add_left ..)).map
theorem asking_reads (key) (x : kid.J.Calls) {st : kid.J.State} (b : Brief st) (T) :
    ((asking H C kid key x st).serve (toActs kid told salt) T).Calls Act.reads ((isStep x).toNat +
      2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (isAct x).toNat) := by
  have := Prog.Calls.serve_sum (o' := Act.reads) (univ : Finset Bool) (fun a => if a then readStep kid else Sum.isRight)
    (fun _ => 1) (h := toActs kid told salt) (fun c T => (toActs_reads c T).mono (by simp)) (p := asking H C kid key x st)
    (m := fun a => if a then (isStep x).toNat else
      2 * (G.most * #(univ : Finset (SeedEngine.Sets G.H Γ.f)) + 4 * Γ.N ^ 3 + #G.family) * (isAct x).toNat) ?_ T
  · exact this.mono (by simp)
  · rintro (_ | _) -
    exacts [reads_asking (fun _ => rfl) univ (fun _ _ _ _ => mem_univ _) x b, steps_asking x b]
end Acts

variable {rho : Rho} {s : Pair}
theorem lodge_mark {o w : (kidOf S rho s).J.E.Call → Bool} {u : (kidOf S rho s).J.Calls → Bool} (U : Joined.Proof.Under w u)
    (h : ∀ c, o c → w c ∨ ∃ j, c = .draw j) (fix : ∀ t, o (.fix t) = false) (res : ∀ j n, o (.result j n) = false)
    {m : Handed Z (S.K.expandA rho) → Bool} (ask : ∀ a b x, u (.inr x) → m (a, b, .ask x))
    (draw : ∀ a b i z j, o (.draw j) → m (a, b, .draw i z)) (c w') :
    (lodge C H s c w').Calls (Act.mark o) (1 * (m c).toNat) := by
  obtain ⟨a, b, x⟩ := c
  cases x with
  | hash z => exact (Prog.Calls.call_zero rfl _).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z =>
    refine (((calls_asking (u := fun | .inr (.draw _) => m (a, b, .draw i z) | _ => true) ?_ _ (.inr (.draw i)) _).serve
      (toActs_mark (w := o) fun _ k => .inl k) _).mono (by simp)).map
    exact ⟨fun _ _ => rfl, fix, fun _ j k => draw a b i z j k, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, res⟩
  | ask x =>
    exact (((calls_asking U _ (.inr x) _).serve (toActs_mark fun c k => (h c k).imp_right fun q => ⟨rfl, q⟩) _).mono
      ((Nat.one_mul _).le.trans ((Nat.one_mul _).le.trans (toNat_le (ask a b x))))).map
  | clock i n v =>
    refine .map ?_
    cases (w'.1.party i).books[n]?
    exacts [trivial, Prog.Calls.call_zero rfl _]
/-- The calls of the hash in raw form. -/
def isHash {A : Mat} : Handed Z A → Bool
  | (_, _, .hash _) => true
  | _ => false
theorem lodge_hashes (c : Handed Z (S.K.expandA rho)) (w) : (lodge C H s c w).Calls Act.hashes (1 * (isHash c).toNat) := by
  obtain ⟨a, b, x⟩ := c
  cases x with
  | hash z => exact (Prog.Calls.call_one _).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z => exact (quiet_serve (toActs_hashes (kid := kidOf S rho s)) _ _).map
  | ask x => exact (quiet_serve (toActs_hashes (kid := kidOf S rho s)) _ _).map
  | clock i n v =>
    refine .map ?_
    cases (w.1.party i).books[n]?
    exacts [trivial, Prog.Calls.call_zero rfl _]
/-- The asks that a mark on calls of `SlotBatch.Statement.Parties` marks. -/
def onAsk {A : Mat} (o : (S.J A).Calls → Bool) : Handed Z A → Bool
  | (_, _, .ask x) => o (.inr x)
  | _ => false
/-- The calls for time. -/
def isClock {A : Mat} : Handed Z A → Bool
  | (_, _, .clock ..) => true
  | _ => false
theorem lodge_reads (c : Handed Z (S.K.expandA rho)) {w} (k : Brief w.1) :
    (lodge C H s c w).Calls Act.reads ((onAsk isStep c).toNat +
      2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (onAsk isAct c).toNat + (isClock c).toNat) := by
  obtain ⟨a, b, x⟩ := c
  cases x with
  | hash z => exact (Prog.Calls.call_zero rfl _).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z => exact ((asking_reads (kid := kidOf S rho s) _ (.inr (.draw i)) k _).mono (Nat.le_add_right ..)).map
  | ask x => exact ((asking_reads (kid := kidOf S rho s) _ (.inr x) k _).mono (Nat.le_add_right ..)).map
  | clock i n v =>
    refine .map ?_
    cases (w.1.party i).books[n]?
    exacts [trivial, (Prog.Calls.call_one _).mono (Nat.le_add_left ..)]
theorem lodge_brief (c : Handed Z (S.K.expandA rho)) {w} (k : Brief w.1) : Leaves (fun r => Brief r.2.1) (lodge C H s c w) := by
  obtain ⟨a, b, x⟩ := c
  cases x with
  | draw i z => exact leaves_map.2 (leaves_serve_result (brief_asking (kid := kidOf S rho s) (.inr (.draw i)) k) _ _)
  | ask x => exact leaves_map.2 (leaves_serve_result (brief_asking (kid := kidOf S rho s) (.inr x) k) _ _)
  | _ => exact leaves_map.2 (leaves_all (fun _ => k) _)

theorem act_starts {E : SeedEngine.Setting} {Y : SeedEngine.Specified.Hashing E} {K : SeedEngine.Specified.Streaming Y}
    {o : E.Call → Bool} (ho : ∀ j x p, o (.start j x p)) (c : K.Act) (r)
    (h : (SeedEngine.Specified.Streaming.Act.taken c r).isSome) : Act.mark o c := by
  cases c
  case run c => cases c <;> first | exact ho .. | exact absurd h (by simp [SeedEngine.Specified.Streaming.Act.taken, Call.taken])
  all_goals exact absurd h (by simp [SeedEngine.Specified.Streaming.Act.taken])
/-- The input of a start that the party takes. -/
def takenAsk {A : Mat} : (c : Handed Z A) → c.Ans → Option (S.J A).E.Name
  | (_, _, .ask (.start _ x)), .named .. => some x
  | _, _ => none
theorem few_same {Q α β : Type} {R : Q → Type} {f g : (c : Q) → R c → Option β} {m : ℕ} {p : Prog Q R α} {T : Finset β}
    (h : Few f m p T) (e : ∀ c r, f c r = g c r) : Few g m p T := (funext fun c => funext (e c) : f = g) ▸ h
theorem lodge_few {α : Type} {m : ℕ} (c : Handed Z (S.K.expandA rho)) (w T)
    (k : c.Ans × Lobby S (S.K.expandA rho) → (Z.low (S.K.expandA rho)).Holder α)
    (hk : ∀ r, Few SeedEngine.Specified.Streaming.Act.taken m (k r) (T ∪ (takenAsk c r.1).toFinset)) :
    Few SeedEngine.Specified.Streaming.Act.taken m (lodge C H s c w >>= k) T := by
  have less (r) : Few SeedEngine.Specified.Streaming.Act.taken m (k r) T := (hk r).mono subset_union_left le_rfl
  by_cases e : ∃ a b i z, c = (a, b, .ask (.start i z))
  · obtain ⟨a, b, i, z, rfl⟩ := e
    simp only [lodge, asking, Setup.hostOn, Setup.host]
    cases Setup.request _ z _ _
    · exact less _
    · simp only [Option.elim, via_bind, serve_seq, bind_map_left]
      erw [LawfulMonad.bind_assoc]
      refine Few.bind (o := Act.mark isStart) (act_starts fun _ _ _ => rfl)
        (((calls_lift (kid := kidOf S rho s) (o := isStart) (quiet_rules ..)).serve
          (toActs_mark (kid := kidOf S rho s) fun _ k => .inl k) _).mono le_rfl) fun r => ?_
      split
      · rintro (_ | ⟨rid, macs⟩)
        · exact (less _).mono (by simp [SeedEngine.Specified.Streaming.Act.taken, Call.taken]) le_rfl
        · exact hk _
      · exact less _
  · refine Few.bind (o := Act.mark isStart) (act_starts fun _ _ _ => rfl) ((lodge_mark (w := isStart)
      (u := fun c => decide (∃ i z, c = .inr (.start i z))) (m := fun c => decide (∃ a b i z, c = (a, b, .ask (.start i z)))) ?_
      (fun _ k => .inl k) (fun _ => rfl) (fun _ _ => rfl) (fun a b x k => ?_) (fun _ _ _ _ _ k => nomatch k) c w).mono ?_) less
    · constructor <;> simp [isStart]
    · obtain ⟨i, z, q⟩ := of_decide_eq_true k
      cases q
      exact decide_eq_true ⟨a, b, i, z, rfl⟩
    · rw [decide_eq_false e]; rfl
end CountEnv
open CountEnv

theorem envKeeps : EnvKeeps := by
  intro Γ G S Z H C cap strong rho s D n c K
  have one {o w : (kidOf S rho s).J.E.Call → Bool} {u} (U : Joined.Proof.Under w u) (h : ∀ c, o c → w c ∨ ∃ j, c = .draw j)
      (fix : ∀ t, o (.fix t) = false) (res : ∀ j n, o (.result j n) = false) {m : Handed Z (S.K.expandA rho) → Bool} {l : ℕ}
      (hD : D.Calls m l) (ask : ∀ a b x, u (.inr x) → m (a, b, .ask x)) (draw : ∀ a b i z j, o (.draw j) → m (a, b, .draw i z)) :
      (env C H cap strong s D).Calls (Act.mark o) l :=
    ((hD.serve (lodge_mark U h fix res ask draw) _).mono (Nat.one_mul _).le).map
  refine ⟨⟨one (u := fun | .inl _ => true | _ => false) ?_ (fun _ k => .inl k) (fun _ => rfl) (fun _ _ => rfl) (Prog.Calls.none D 0)
      (fun _ _ _ k => k) (fun _ _ _ _ _ k => k),
    one (u := fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) ?_ (fun _ k => .inl k) (fun _ => rfl)
      (fun _ _ => rfl) K.batchSteps (fun _ _ x k => by cases x <;> first | rfl | cases k) (fun _ _ _ _ _ k => nomatch k),
    one (w := fun _ => false) (u := fun _ => false) ?_ (fun c k => by cases c <;> first | exact .inr ⟨_, rfl⟩ | cases k) (fun _ => rfl)
      (fun _ _ => rfl) K.salts (fun _ _ _ k => nomatch k) (fun _ _ _ _ _ _ => rfl),
    one (u := fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) ?_ (fun _ k => .inl k) (fun _ => rfl)
      (fun _ _ => rfl) K.batchTests (fun _ _ x k => by cases x <;> first | rfl | cases k) (fun _ _ _ _ _ k => nomatch k),
    few_map (few_serve lodge_few (few_same K.names ?_) _)⟩, (((K.batchHashes.of_le (by
      rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> first | rfl | cases h)).serve lodge_hashes _).mono (Nat.one_mul _).le).map, ?_⟩
  iterate 4 constructor <;> simp
  · rintro ⟨a, b, _ | _ | _ | x | _⟩ r <;> rfl
  let γ := 2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family)
  have := calls_serve_inv (o' := Act.reads) (univ : Finset (Fin 3)) ![onAsk isStep, onAsk isAct, isClock] ![1, γ, 1]
    (I := fun w : Lobby S (S.K.expandA rho) => Brief w.1) (h := lodge C H s)
    (fun x w k => (lodge_reads x k).mono (by simp [Fin.sum_univ_three, γ])) (fun x w k => lodge_brief x k) (p := D)
    (m := ![n.batch.steps + n.batch.tests, n.steps + n.approvals, c]) ?_ (s := (.start _, fun _ => none, 0)) fun _ _ _ h => nomatch h
  · exact .map (this.mono (by simp [Fin.sum_univ_three, Counts.streams, γ]))
  · intro i _
    fin_cases i
    · refine (K.batchSteps.or K.batchTests).of_le ?_
      rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> try cases h
      cases x <;> first | rfl | cases h
    · refine (K.steps.or K.approvals).of_le ?_
      rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> try cases h
      cases x <;> first | rfl | cases h
    · refine K.clocks.of_le ?_
      rintro ⟨a, b, _ | _ | _ | x | _⟩ h <;> first | rfl | cases h
end ExactSeeds.SlotBatch.Joined.Specified.Proof
