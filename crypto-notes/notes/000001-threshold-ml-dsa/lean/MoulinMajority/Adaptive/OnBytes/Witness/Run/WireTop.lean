import MoulinMajority.Adaptive.OnBytes.Witness.Run.WireReply
import MoulinMajority.Proof.ByteApart
/-! # The moves of a key generation, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.ByteMove.Run (Tri Sit)
variable {σ : Type} {o : MoulinMajority.Oracles} {h : Bytes → Dig} {L : MoulinMajority.ByteMove.Run.Low σ o h} {act' : (x : Vault three) → σ → x.Reply → σ → Prop}
  {mover : σ → Sit}

variable (T : Tied L act' mover)
include T
theorem al_begin (j : Sit) {k : MoulinMajority.Response Tri → MoulinMajority.W Tri Bytes} {k' : Response three → W three Bytes} (h₁ : k .quiet = failure)
    (h₂ : ∀ i, k (.complaint i) = failure) (h₃ : ∀ a b, k (.disclosed a b) = failure)
    (u : ∀ b, Al L act' (mover · = j) Any Eq (k (.sent b)) (k' (.sent (upM b)))) :
    Al L act' Any Any Eq (MoulinMajority.down (.start j tS) >>= k) (down (.start j tA) >>= k') := by
  intro w w' z a w₁ z₁ r _ ⟨y, z₀, c₁, c₂⟩
  change MoulinMajority.Approvals.Path _ (k y w) _ _ _ at c₂
  rcases y with _ | b | i | ⟨x, y⟩
  · rw [h₁] at c₂; cases c₂.1
  · obtain ⟨d₁, m₁⟩ := T.start j z b z₀ c₁
    obtain ⟨a', w₁', d, m⟩ := u b w w' z₀ a w₁ z₁ r m₁ c₂
    exact ⟨a', w₁', ⟨_, _, d₁, d⟩, m⟩
  · rw [h₂] at c₂; cases c₂.1
  · rw [h₃] at c₂; cases c₂.1
theorem al_start (j : Sit) (d : Bytes) (hc : d.length = 64) :
    Al L act' Any Any Eq (MoulinMajority.startRun MoulinMajority.ByteMove.Run.kit j (encode (MoulinMajority.ByteMove.Run.keyTask d))) (startRun kit j (encode (MoulinMajority.ByteMove.Run.keyTask d))) := by
  have de : decodeParts (encode (MoulinMajority.ByteMove.Run.keyTask d)) = some (MoulinMajority.ByteMove.Run.keyTask d) := by
    refine MoulinMajority.Byte.decode_encode _ ((MoulinMajority.Byte.encode_length_le _ fun p m => MoulinMajority.Byte.small_lt ?_).trans_lt (MoulinMajority.Byte.small_lt ?_))
    · simp only [MoulinMajority.ByteMove.Run.keyTask, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc, MoulinMajority.ByteMove.Run.version, text, counted, le]
    · simp [MoulinMajority.ByteMove.Run.keyTask, hc, MoulinMajority.ByteMove.Run.version, text, counted, le]
  unfold MoulinMajority.startRun startRun
  refine Al.get.bind fun s s' rs => ?_
  rw [de]
  unfold MoulinMajority.ByteMove.Run.keyTask
  dsimp only
  rw [rs.committees]
  generalize List.find? _ s.committees = home
  rcases home with _ | ⟨ρ, home⟩
  · exact .failure
  refine Al.bind (Al.need id) fun _ _ q => ?_
  obtain rfl : ρ = 0 := by
    by_contra ne
    have z : Tri.members ρ = ∅ := eq_empty_of_forall_notMem fun i m => ne ((mem_filter.1 m).2.symm.trans (MoulinMajority.Adaptive.Witness.three_home i))
    have := congrArg List.length q.2.2.2
    rw [q.2.2.1, z] at this
    simp [counted, le] at this
  obtain ⟨armed, sec⟩ := T.sec
  have st : Steady mover armed fun s => mover s = j ∧ armed s := fun s s' i m a => ⟨m.trans i.1, a i.2⟩
  refine Al.bind (R := fun a a' => a = (tS, 0) ∧ a' = (tA, 0)) (.pure ⟨rfl, rfl⟩) fun a a' e => ?_
  obtain ⟨rfl, rfl⟩ := e
  clear q
  generalize [MoulinMajority.ByteMove.Run.version, [1], [0], d, counted [1, 2, 3], []] = parts
  refine (Al.need id).bind fun _ _ _ => Al.bind (R := Eq) (Al.down (x := .count) (x' := .count) fun s y s' _ c => ⟨y, T.count s y s' c, rfl, trivial⟩) fun c c' e => ?_
  subst e
  refine al_begin T j rfl (fun _ => rfl) (fun _ _ => rfl) fun b => ?_
  let l₀ : MoulinMajority.Link Tri := { party := j, task := tS, parts := parts, runBelow := .inl c, first := c, keys := 0 }
  have e₀ : LinkRel l₀ (upLink l₀ none none) := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  refine (al_source sec j).bind fun _ _ _ => Al.bind (R := Eq) (Al.mapM_eq' id ?_ fun i _ => ?_) fun sent sent' e => ?_
  · rw [List.map_id]
    refine (congrArg (fun F : List (Field three) => (F.filter _).flatMap _) e₀.fields.1).trans ?_
    rw [List.filter_map, List.flatMap_map]
    exact congrArg₂ List.flatMap (funext fun f => up_targets f j) (List.filter_congr fun f _ => decide_eq_decide.2 (by rw [up_senders]; rfl))
  · rw [rs.fallen]
    refine (Al.need id).bind fun _ _ _ => ?_
    erw [if_neg (notMem_empty _)]
    refine (al_enc sec st (fun _ i => i.2) _).bind fun y y' e => ?_
    subst e
    cases y
    exacts [.failure, .pure rfl]
  subst e
  erw [if_pos rfl, if_pos rfl]
  refine ((al_source sec j).mono (fun _ i => i.1) (fun _ => id) fun _ _ => id).bind fun _ _ _ => (al_nonce sec st).bind fun nonce nonce' e => ?_
  subst e
  refine (Al.mapM_same _ fun _ _ => al_seed sec st).bind fun seeds seeds' e => ?_
  subst e
  let l₁ : MoulinMajority.Link Tri := { l₀ with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  have e₁ : LinkRel l₁ (upLink l₁ none none) := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  refine Al.bind (Al.modify fun w w' r => ⟨r.pk, List.rel_append r.links (.cons e₁ .nil), r.committees, r.barred, r.stored, r.fallen⟩) fun _ _ _ => ?_
  rw [← rs.links.length_eq]
  exact (al_put sec st e₁ _ (.sent b)).mono (fun _ => id) (fun _ _ => trivial) fun _ _ => id
theorem al_committee (d : Bytes) : Al L act' Any Any Eq (MoulinMajority.act MoulinMajority.ByteMove.Run.kit (.committee 0 d)) (act kit (.committee 0 d)) := by
  obtain ⟨armed, sec⟩ := T.sec
  refine Al.bind Al.get fun s s' rs => Al.bind (al_hash sec any_steady _ rfl) fun y y' e => ?_
  subst e
  refine Al.bind (Al.need fun q => ?_) fun _ _ _ => Al.bind (Al.set ⟨rs.pk, rs.links, congrArg _ rs.committees, rs.barred, rs.stored, rs.fallen⟩) fun _ _ _ => .pure rfl
  rw [rs.committees, rs.barred, rs.fallen, rs.pk]
  refine ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, fun j m => ?_⟩
  have := q.2.2.2.2.2 j m
  erw [if_neg (notMem_empty _)] at this ⊢
  exact this
theorem al_move (c : ℕ) (a b : Bytes) : Al L act' Any Any Eq (MoulinMajority.act MoulinMajority.ByteMove.Run.kit (.reply c a b)) (act kit (.reply c a b)) := by
  refine Al.bind Al.get fun s s' rs => ?_
  rcases hl : s.links[c]? with _ | l
  · exact .failure
  · obtain ⟨l', hl', e⟩ := forall₂_get rs.links c l hl
    rw [hl', e.1]
    exact al_reply T (e.1 ▸ e) c a b
omit T
theorem wiresTied : WiresTied := fun σ o h L act mover T x y x' y' w s w₁ s₁ w' m r c => by
  cases m with
  | committee d y => obtain ⟨_, w₁', d, e, rfl, -⟩ := al_committee T d w w' s y w₁ s₁ r trivial c; exact ⟨w₁', d, e⟩
  | start j d y hd => obtain ⟨_, w₁', d, e, rfl, -⟩ := al_start T j d hd w w' s y w₁ s₁ r trivial c; exact ⟨w₁', d, e⟩
  | reply n a b y => obtain ⟨_, w₁', d, e, rfl, -⟩ := al_move T n a b w w' s y w₁ s₁ r trivial c; exact ⟨w₁', d, e⟩
end MoulinMajority.Adaptive.OnBytes.Witness.Run
