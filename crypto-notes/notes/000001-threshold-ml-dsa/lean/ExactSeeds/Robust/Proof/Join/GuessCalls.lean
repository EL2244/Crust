import ExactSeeds.SlotBatch.Proof.Joined.GuessSim
import RobustTools.Statement.BatchSimulator
/-! # The simulator of batches: its calls of the chain, and the acts that leave the simulator of the engine as it is -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Guess
open Classical Function Common SeedEngine.Setting
open RobustTools (Extra)
open SlotBatch.Joined.Proof.Guess
open Common.Prog.Calls hiding none

variable {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching)

theorem spoil_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (spoils M P t rid T).Calls advChains 0 := by
  unfold spoils
  refine ite (bind_le (b := 0) (quiet rfl) (fun y => ?_) le_rfl) (pure _ _)
  split
  · exact pure _ _
  · split
    exacts [(sample _ _).map, pure _ _]
theorem spoil_coin (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    Leaves (fun T' => T'.record = T.record) (spoils M P t rid T) := by
  unfold spoils
  split
  · refine leaves_any fun y => ?_
    split
    · exact leaves_pure rfl
    · split
      exacts [leaves_map (leaves_all (fun _ => rfl) _), leaves_pure rfl]
  · exact leaves_pure rfl
theorem join_calls (s : G.Sim) (i n y) : (simulator X M (.join i n y) s).Calls advChains 0 := by
  unfold simulator; dsimp only; split
  · split
    exacts [ite (bind_le (b := 0) (quiet rfl) (fun _ => sends_calls ..) le_rfl) (fails_calls ..).map, pure _ _]
  · exact pure _ _
theorem verdict_calls (s : G.Sim) (i n y) : (simulator X M (.verdict i n y) s).Calls advChains 0 := by
  unfold simulator; dsimp only; split
  · split
    · exact bind_le (b := 0) (quiet rfl) (fun _ => ite (bind_le (b := 0) (quiet rfl) (fun _ => pure _ _) le_rfl)
        (fails_calls ..).map) le_rfl
    · exact pure _ _
  · exact pure _ _
theorem started_calls (s : G.Sim) (i n x rid) : (simulator X M (.started i n x rid) s).Calls advChains 0 := by
  unfold simulator; dsimp only; split
  exacts [pure _ _, sample_bind fun _ => pure _ _]

theorem redraws_calm (y rid T) (s : E.Sim) : (Extra.redraws X M y rid T s).Calls advChains 0 ∧
    Leaves (fun s' => s'.base = s.base) (Extra.redraws X M y rid T s) := by
  unfold Extra.redraws
  split
  · exact ⟨pure _ _, rfl⟩
  · refine ⟨bind_le (b := 0) (spoil_calls ..) (fun _ => ?_) le_rfl, leaves_any fun _ => ?_⟩ <;> split
    exacts [pure _ _, sample_bind fun _ => pure _ _, rfl, leaves_any fun _ => rfl]
theorem closes_calm (i u) (s : E.Sim) : (Extra.closes X M i u s).Calls advChains 0 ∧
    Leaves (fun o => o.2.base = s.base) (Extra.closes X M i u s) := by
  unfold Extra.closes
  dsimp only
  split
  · exact ⟨pure _ _, rfl⟩
  · cases s.track u.req.prog u.view.rid with
    | none => exact ⟨pure _ _, rfl⟩
    | some T =>
      dsimp only [Option.elim]
      split
      · exact ⟨pure _ _, rfl⟩
      · exact ⟨(redraws_calm ..).1.map, leaves_map (leaves_mono (redraws_calm ..).2 fun _ e => e)⟩
theorem relays_calm (i n) (s : E.Sim) (o) : (Extra.relays i n s o).Calls advChains 0 ∧
    Leaves (fun r => r.2.base = o.2) (Extra.relays i n s o) := by
  unfold Extra.relays
  split
  · dsimp only
    split
    · exact ⟨bind_le (b := 0) (grow_calls hash_calls _ _ (fun _ _ => pure _ _) _).map (fun _ => pure _ _) le_rfl, leaves_any fun _ => rfl⟩
    · exact ⟨pure _ _, rfl⟩
  · exact ⟨pure _ _, rfl⟩
  · exact ⟨pure _ _, rfl⟩
theorem speaks_calls (L : G.Live) (t j) : (Extra.speaks (E := E) X L t j).Calls chains 0 := by
  unfold Extra.speaks Live.send
  dsimp only
  split
  · exact Prog.Calls.map (ite (bind_le (b := 0) (grow_calls (fun z => call z) _ _ (fun _ _ => pure _ _) _).map (fun _ => pure _ _) le_rfl)
      (pure _ _))
  · exact pure _ _
theorem hears_calls (L : G.Live) (t j e) : (Extra.hears (E := E) X L t j e).Calls chains 1 := by
  unfold Extra.hears
  refine bind_le (b := 0) (advance_calls (fun z => call z) ..) (fun o => ?_) le_rfl
  cases o with
  | none => exact pure _ _
  | some v => exact (speaks_calls ..).map

/-! ## The order of acts -/

variable {Q : Type} {R : Q → Type} {o : Q → Bool} {up : (c : G.Both) → Prog Q R (Both.Ans G c)} {down : E.Hash → Prog Q R G.Dg}
  (hu : ∀ c, (up c).Calls o (bothChains c).toNat) (hd : ∀ z, (down z).Calls o 0)
/-- The calls of the batches that may reach the chain. -/
def reach : E.Call → Bool | .inl (.inl _) | .inr (.reply ..) => true | _ => false

section Up
include hu
theorem adv_calls {α : Type} {p : G.Acts α} {m : ℕ} (hp : p.Calls advChains m) : (p.via fun c => up (.inr c)).Calls o m := by
  simpa using via (k := 1) (o' := o) (g := fun c => up (.inr c)) (fun c => by rw [one_mul]; exact hu (.inr c)) hp
theorem hash_via {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {m : ℕ} (hp : p.Calls chains m) :
    (p.via fun z => up (.inr (.hash z))).Calls o m := by
  simpa using via (k := 1) (o' := o) (g := fun z => up (.inr (.hash z))) (fun z => by rw [one_mul]; exact hu (.inr (.hash z))) hp
theorem entry_calm (m i n c u) (s : E.Sim) : ((Extra.simulator X M up).entry m i n c u s).Calls o 0 ∧
    Leaves (fun r => r.2.base = s.base) ((Extra.simulator X M up).entry m i n c u s) := by
  unfold Extra.simulator
  dsimp only
  split
  · exact ⟨bind_le (b := 0) (adv_calls hu (closes_calm ..).1) (fun _ => sample_bind fun _ => pure _ _) le_rfl,
      leaves_seq (leaves_mono (leaves_via (closes_calm ..).2 _) fun _ e => leaves_any fun _ => e)⟩
  · exact ⟨sample_bind fun _ => pure _ _, fun _ => rfl⟩
end Up
include hd
theorem down_via {Z α : Type} {p : Prog Z (fun _ => G.Dg) α} (f : Z → E.Hash) : (p.via fun z => down (f z)).Calls o 0 := by
  simpa using via (k := 0) (o := fun _ => false) (o' := o) (g := fun z => down (f z)) (fun z => by simpa using hd (f z))
    (Prog.Calls.none p 0)
include hu
theorem commits_calm (m i n c u) (s : E.Sim) : (Extra.commits' X down (Extra.simulator X M up) m i n c u s).Calls o 0 ∧
    Leaves (fun r => r.2.2.base = s.base) (Extra.commits' X down (Extra.simulator X M up) m i n c u s) := by
  unfold Extra.commits'
  dsimp only
  split
  · exact ⟨bind_le (b := 0) (entry_calm X M hu ..).1 (fun _ => bind_le (b := 0) (down_via hd _) (fun _ => pure _ _) le_rfl) le_rfl,
      leaves_seq (leaves_mono (entry_calm X M hu ..).2 fun _ e => leaves_any fun _ => e)⟩
  · exact ⟨pure _ _, rfl⟩
theorem order_calls (c : E.Call) (hc : ∀ i n e, c ≠ .inr (.reply i n e)) (m : E.Mem) (s : E.Sim) :
    (Extra.front X (fun z => up (.inr (.hash z))) down (Extra.simulator X M up) True c (m, s)).Calls o (reach c).toNat := by
  have run {y : Option (Extra.Course G)} {k : Extra.Course G → Prog Q R (E.Answer × E.Mem × E.Sim)} (hk : ∀ u, (k u).Calls o 0) :
      (y.elim (Pure.pure (.refused, m, s)) k).Calls o 0 := by
    cases y
    exacts [pure _ _, hk _]
  have latch (m a) : (Extra.latches down True m a).Calls o 0 := (down_via hd _).map
  rcases c with (z | z) | c
  · exact ((hu (.inr (.hash z))).mono (Bool.toNat_le _)).map
  · exact (hd z).map
  cases c with
  | fix k k' => exact (adv_calls hu (quiet (c := .fix _) rfl).map).map.map
  | draw i => exact (hu (.inl (.draw i))).map.map
  | result i n => exact (hu (.inl (.result i n))).map
  | start i x p =>
    refine bind_le (a := 0) (b := 0) (bind_le (b := 0) (hu (.inl (.start i x p))) (fun a => ?_) le_rfl) (fun y => ?_) le_rfl
    · split
      exacts [(adv_calls hu (started_calls ..)).map, pure _ _]
    · rcases y with ⟨_ | ⟨n, q, rid⟩, s'⟩
      exacts [pure _ _, (commits_calm X M hu hd ..).1.map]
  | root | pads | entry => exact run fun u => ite (pure _ _) (pure _ _)
  | reply i n e => exact absurd rfl (hc i n e)
  | list i n l =>
    refine run fun u => ite (bind_le (b := 0) (down_via hd _) (fun r => ite (pure _ _) (ite (pure _ _) (ite (latch ..).map
      (bind_le (b := 0) (latch ..) (fun _ => bind_le (a := 0) (b := 0) ?_ (fun _ => pure _ _) le_rfl) le_rfl)))) le_rfl) (pure _ _)
    unfold Extra.simulator
    dsimp only
    split
    · exact (hash_via hu (speaks_calls ..)).map
    · exact ite (pure _ _) (bind_le (b := 0) (hu (.inl _)) (fun _ => (adv_calls hu
        (bind_le (b := 0) (join_calls ..) (fun _ => (relays_calm ..).1) le_rfl)).map) le_rfl)
    · exact pure _ _
  | ready i n pre =>
    refine run fun u => ite (bind_le (b := 0) (latch ..) (fun r => ite (Prog.Calls.map ?_) (pure _ _)) le_rfl) (pure _ _)
    unfold Extra.simulator
    dsimp only
    split
    exacts [ite (adv_calls hu (verdict_calls ..)).map (pure _ _), pure _ _]
  | «open» i n =>
    refine run fun u => ite (Prog.Calls.map ?_) (pure _ _)
    unfold Extra.simulator
    dsimp only
    refine bind_le (a := 0) (b := 0) ?_ (fun _ => sample_bind fun _ => pure _ _) le_rfl
    cases s.track u.req.prog u.view.rid with
    | none => exact pure _ _
    | some T => exact adv_calls hu (redraws_calm ..).1
end ExactSeeds.Robust.Join.Proof.Guess
