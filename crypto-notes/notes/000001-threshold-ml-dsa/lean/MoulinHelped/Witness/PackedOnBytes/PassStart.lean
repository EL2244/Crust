import MoulinHelped.Witness.PackedOnBytes.PassOnPlan
import MoulinHelped.Witness.PackedOnBytes.PassWalkReply
import MoulinHelped.Witness.PackedOnBytes.ReachZWalkAll
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.Pass.Start
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte
open MoulinHelped.ByteMove.PkWit.R5 (Tri Sit kit at' Keys rosterOf)
open MoulinHelped.ByteMove.PkWit.R5.Walk (Can can_get can_need can_down can_calm can_calm0 can_modify can_put keeps_refl calm_sec calm_sec' calm_mapM0 calm_keyHash set_last sorted sit)
open MoulinHelped.ByteMove.PkWit.R5.OnBytes (yOf)
open MoulinHelped.Approvals (Does hashOf keyOf)
open MoulinHelped.Linking.Keep (openRest short_parts)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h} {w : Wires Tri} {s : σ}

variable (L w s) in
def BegunP (j : Sit) (parts : List Bytes) (t : Task Tri) (keys : Sit → ℕ) (b : Message Tri) (z : GameState Tri) (_ : Bytes) (w' : Wires Tri)
    (s' : σ) : Prop :=
  ∃ l, let c := (L.core s).1.runs.length
    w' = { w with links := w.links ++ [l] } ∧ L.core s' = z ∧ L.Keeps 0 s s' ∧
    l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = b ∧ l.isOpen ∧
    l.nonce.length = 64 ∧ l.keys = keys ∧ l.seeds.length = (if j ∈ t.rounders then t.candidates else 0) ∧ ∀ x ∈ l.seeds, L.named s' x

theorem restP {j : Sit} {parts : List Bytes} {keys : Sit → ℕ} {b : Message Tri} {z : GameState Tri} {key : KeyInfo}
    (d : Does o (.start j (tP key)) (L.core s) (.sent b) z) :
    Can L.toLow (openRest kit w j parts (tP key) keys) w s (BegunP L w s j parts (tP key) keys b z) := by
  unfold openRest
  obtain ⟨s₁, a₁, c₁, r₁, n₁⟩ := L.start _ _ _ _ _ d
  refine can_down (L.count s) (can_down a₁ ?_)
  refine can_calm0 (calm_sec' _ _) fun _ s₂ c₂ k₂ _ => ?_
  have tg : (((at' (tP key) 0).filter (j ∈ ·.senders (tP key))).flatMap (·.targets (tP key) j)) = [] := by
    rw [tP_zero]; simp [Field.targets]
  erw [tg]
  refine can_calm0 (calm_mapM0 (V := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) [] fun i m => (List.not_mem_nil m).elim)
    fun sent s₃ c₃ k₃ v => ?_
  obtain rfl : sent = [] := List.forall₂_nil_left_iff.1 v
  have tries : (tP key).attempts ≠ 0 := by simp [Task.attempts]
  dsimp only
  rw [if_neg tries]
  obtain ⟨ν, s₅, a₅, c₅, k₅, n₅, f₅⟩ := L.sec .nonce rfl s₃ (by simp)
  refine can_down a₅ (can_calm0 (calm_mapM0 (V := fun _ x N => N x) (fun _ _ _ _ a v => a _ v) _ fun _ _ => calm_sec .seed rfl)
    fun seeds s₆ c₆ k₆ v₆ => can_modify (can_put _ _ _ fun _ b' op s₇ c₇ k₇ e => ?_))
  obtain ⟨eb, go⟩ := e b rfl
  refine ⟨_, congrArg (fun x => { w with links := x }) (set_last ..),
    c₇.trans (c₆.trans (c₅.trans (c₃.trans (c₂.trans c₁)))), ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eb,
    go ⟨rfl, fun _ _ _ _ _ m => ?_, rfl, rfl, fun h => by simp at h⟩, by exact f₅, rfl, by simpa using v₆.length_eq.symm, fun x m => ?_⟩
  · have := ((((show L.Keeps 0 s s₁ from ⟨r₁.ge, n₁⟩).trans k₂).trans k₃).trans (show L.Keeps 0 s₃ s₅ from
      ⟨by simpa using k₅, n₅⟩)).trans (k₆.trans k₇)
    simpa using this
  · exact absurd m (by simp [Link.fields, Task.rounds])
  · obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
    exact k₇.2 _ (v₆.get (v₆.length_eq ▸ u) u)
theorem keepers_pass : ((counted [1, 2, 3]).tail.map (·.val)).toFinset = ({1, 2, 3} : Finset ℕ) := by decide
theorem counted_pass : counted [1, 2, 3] = counted ((((counted [1, 2, 3]).tail.map (·.val)).toFinset).sort (· ≤ ·)) := by
  rw [keepers_pass, Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 1) (s := insert 2 {3})
      (fun b hb => by simp at hb; omega) (by decide),
    Finset.sort_insert (r := fun x1 x2 => x1 ≤ x2) (a := 2) (s := {3}) (fun b hb => by simp at hb; omega) (by decide),
    Finset.sort_singleton]

theorem pkStarts : PkStarts := by
  intro σ o h L w s j key name keys b z ky r hn home hrec d
  suffices Can L.toLow (startRun kit j (encode (packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t)))) w s
      (BegunP L w s j (packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t)) (tP key) keys b z) from
    let ⟨y, _, s', p, l, a, c⟩ := this; ⟨y, l, s', a ▸ p, c⟩
  have hl (x p) : (hashOf h x p).length = 64 := List.length_ofFn
  have dec (p : List Bytes) (n : p.length ≤ 9) (v : ∀ x ∈ p, x.length ≤ 512) : decodeParts (encode p) = some p :=
    decode_encode _ ((short_parts n v).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have ver : (text "moulin-h-1").length = 10 := by decide
  have all : ((Tri.members 0).filter fun i => (counted [1, 2, 3, 4, 5]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [R5.tri_on_zero]; exact Finset.filter_true_of_mem fun i _ => by rcases sit i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have nums : counted [1, 2, 3, 4, 5] = counted (((univ : Finset Sit).sort (· ≤ ·)).map Tri.point) := by rw [sorted]; rfl
  have de : decodeParts (encode (packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t))) =
      some (packParts (yOf h w.pk) name (Approvals.keyOf o h key.rho key.t)) :=
    dec _ (by simp [packParts]) (by simp [packParts, hl, ver, counted, le, hn, Approvals.keyOf, yOf])
  unfold startRun
  refine can_get ?_
  rw [de]
  dsimp only [packParts]
  split
  swap
  · rename_i no; exact (no 0 (by simp [r])).elim
  rename_i ρ hρ
  obtain rfl : ρ = 0 := by simpa [r] using hρ.symm
  rw [all]
  rw [hrec]
  refine can_calm0 (calm_keyHash _) fun y s₁ c₁ k₁ e => can_need ⟨by decide, nums, counted_pass, e.symm⟩ (can_need rfl ?_)
  rw [keepers_pass]
  refine (restP (s := s₁) (c₁ ▸ d)).mono ?_
  rintro _ _ s' ⟨l, v₁, v₂, v₃, v⟩
  exact ⟨l, v₁, v₂, by simpa using k₁.trans v₃, c₁ ▸ v⟩

end MoulinHelped.ByteMove.PkWit.Pass.Start
