import Nunatak.Whole.Bytes.Proof.Calls
import Nunatak.Engine.Keygen.Proof.Wire.Counts
import Nunatak.Engine.Keygen.Proof.Wire.Plan
import Nunatak.Engine.Keygen.Proof.Coupling.Counts
/-! # The tags of one run

Each honest party checks at most one tag of the other in each of its last seven steps, and makes at most one in each of the
rounds 2 to 8. So the solver against the MAC asks for at most 28 tags in a run. -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Wire (Code Link LProg MacCall bodyOf travel linkHost linkAt isTag asksTag askMac macPlay)
open Nunatak.Engine.Keygen.Couple (partyLeft runLeft)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {Yb : Type} {L : ℕ}

/-- The tags of the honest pair that a party asks for in its step at a stage: one to check and one to send. -/
def tagsAt (s : ℕ) : ℕ := (if s ≤ 2 then 0 else 1) + if 2 ≤ s ∧ s ≤ 8 then 1 else 0
/-- A step raises the stage by one, and sends bodies in the rounds 2 to 8 alone. -/
def Stepped (st : PState G κ) (x : Outbox G κ × PState G κ) : Prop :=
  x.2.stage = st.stage + 1 ∧ x.2.stopped = st.stopped ∧ (2 ≤ st.stage ∧ st.stage ≤ 8 ∨ ∀ j, bodyOf (x.1 j) = none)
theorem post_silent (st : PState G κ) (ext : Over) (A : Rho → Mat) (ib : Outbox G κ) :
    Sound.Post (fun o => ∀ j, bodyOf (o.1 j) = none) (st.last ext A ib) := by
  unfold PState.last
  open Sound in
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals exact fun _ => rfl
theorem post_stepped (st : PState G κ) (ext : Over) (A : Rho → Mat) (ib : Outbox G κ) :
    Sound.Post (Stepped st) (st.step ext A ib) := fun τ o h => by
  obtain ⟨b, s, -⟩ := Sound.post_step _ _ _ _ τ o h
  refine ⟨s, b.2.2.2, (Keygen.Wire.post_sendable st ext A ib τ o h).elim (fun e => ?_) .inr⟩
  by_cases l : st.stage ≤ 8
  · exact .inl ⟨by omega, l⟩
  unfold PState.step at h
  split at h
  any_goals omega
  · exact .inr (post_silent _ _ _ _ _ _ h)
  · exact (Sound.ok_fail.1 h).elim
theorem left_after (c : Party) (w : ℕ → ℕ) {r r' : Keygen.Run G κ Yb} {i : Party} (h : ¬ (i = c ∨ (r.party i).done))
    (e : r'.party = r.party) {o : Option (Outbox G κ × PState G κ)} (ho : ∀ a, o = some a → Stepped (r.party i) a) (s : ℕ) :
    w (r.party i).stage + ∑ j ∈ univ.erase c, partyLeft w ((r'.after i s o).party j) ≤ runLeft c w r := by
  simp only [PState.done, not_or, not_le] at h
  have hi : i ∈ univ.erase c := by simp [h.1]
  have key : ∀ st', w (r.party i).stage + partyLeft w st' ≤ partyLeft w (r.party i) →
      w (r.party i).stage + ∑ j ∈ univ.erase c, partyLeft w (update r.party i st' j) ≤ runLeft c w r := fun st' e => by
    rw [runLeft, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, update_self,
      sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
    omega
  have e₁ : partyLeft w (r.party i) = w (r.party i).stage + ∑ j ∈ Ico ((r.party i).stage + 1) 10, w j := by
    rw [partyLeft, if_neg h.2.1, sum_eq_sum_Ico_succ_bot h.2.2]
  rcases o with _ | ⟨out, st'⟩ <;> simp only [Keygen.Run.after, e]
  · exact key _ (by rw [e₁]; simp [partyLeft, PState.stop])
  · have n := ho _ rfl
    exact key _ (by rw [e₁, partyLeft, n.2.1, if_neg h.2.1, n.1])

variable [Fintype Yb] [Nonempty Yb] (D : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
omit [Fintype Yb] [Nonempty Yb] in
theorem travel_few (sid : Str64) (o : Option (Msg G κ)) {p : Prop} [Decidable p] (h : p ∨ bodyOf o = none) :
    (travel D nm sid o).Calls isTag (if p then 1 else 0) := by
  split
  · exact Keygen.Wire.travel_tags D nm sid o
  · unfold travel
    split
    · exact nomatch h.resolve_left ‹_›
    · trivial
theorem link_few {α : Type} (k : ℕ) (r : Keygen.Run G κ (Yb × Link L)) (i : Party) (rd : ℕ) (j w : Party) {q : LProg G L α} {n : ℕ}
    (hq : q.Calls isTag n) (T) :
    (q.serve (linkHost Mac F c ⟨.uniform, .random, .outer fun s x => askMac (.inl ((k, s), x))⟩
      (.outer (fun s pl y => askMac (.inr (.inr ((k, s, pl), y)))) fun s pl x => askMac (.inr (.inl ((k, s, pl), x)))) r i rd j w) T).Calls
      asksTag ((if third i j = c then 1 else 0) * n) := by
  refine Prog.Calls.serve (fun x T => ?_) hq T
  rcases x with y | y | b
  · by_cases e : third i j = c <;> simp only [linkHost, linkAt, e, if_true, if_false, map_pure]
    exacts [.map (.call _), trivial]
  · by_cases e : third i j = c <;> simp only [linkHost, linkAt, e, if_true, if_false, map_pure]
    exacts [.map (.call _), trivial]
  · exact (Keygen.Wire.answer_tags F c (fun _ _ => .call _) r i _ T).mono (Nat.zero_le _)
theorem deliver_few (k : ℕ) (r : Keygen.Run G κ (Yb × Link L)) {i : Party} (h : ¬ (i = c ∨ (r.party i).done)) (bad honest xs) :
    let p := Keygen.Wire.deliver D nm Mac F c expandA ⟨.uniform, .random, .outer fun s x => askMac (.inl ((k, s), x))⟩
      (.outer (fun s pl y => askMac (.inr (.inr ((k, s, pl), y)))) fun s pl x => askMac (.inr (.inl ((k, s, pl), x)))) r i bad honest xs
    p.Calls asksTag (tagsAt (r.party i).stage) ∧ Leaves (fun y => tagsAt (r.party i).stage + runLeft c tagsAt y.2 ≤ runLeft c tagsAt r) p := by
  have n₁ : third i c ≠ c := (by decide : ∀ i c : Party, i ≠ c → third i c ≠ c) _ _ fun e => h (.inl e)
  intro p
  let m : Mode G κ (Yb × Link L) MacCall (MacCall.Reply G Yb L) := ⟨.uniform, .random, .outer fun s x => askMac (.inl ((k, s), x))⟩
  have got (src) : Leaves (fun y => y.2.party = r.party) (Keygen.Wire.receive D nm Mac F c m src r i bad honest xs) := by
    unfold Keygen.Wire.receive
    dsimp only
    split
    · rfl
    · exact leaves_bind (any_leaves _) fun _ _ => leaves_bind (any_leaves _) fun _ _ => rfl
  have step (r' : Keygen.Run G κ (Yb × Link L)) (e : r'.party = r.party) (ib : Option (Outbox G κ)) :
      Leaves (fun z => z.2.party = r.party ∧ ∀ a, z.1 = some a → Stepped (r.party i) a)
        (ib.elim (pure (none, r')) (runStep F c expandA m r' i fun _ => none)) := by
    rcases ib with _ | ib
    · exact ⟨e, nofun⟩
    · exact leaves_map _ (leaves_mono (Keygen.Wire.leaves_ev _ _ _) fun o v => ⟨e, fun a ha =>
        e ▸ post_stepped _ _ _ _ _ a (by rw [Sound.Ok, ← ha]; exact v)⟩)
  refine ⟨calls_bind_leaves ?_ (got _) fun ⟨ib, r'⟩ e => ?_, leaves_bind (got _) fun ⟨ib, r'⟩ e =>
    leaves_bind (step r' e ib) fun ⟨o, r''⟩ z => ?_⟩
  · unfold Keygen.Wire.receive
    dsimp only
    split
    · trivial
    · exact Prog.Calls.bind_le ((link_few Mac F c k r i _ c c (Keygen.Wire.arrive_tags D nm ..) _).mono (b := 0) (by simp [n₁]))
        (fun _ => Prog.Calls.bind_le ((link_few Mac F c k r i _ _ _ (Keygen.Wire.arrive_tags D nm ..) _).mono (b := 1)
          (by split <;> omega)) (b := 0) (fun _ => trivial) le_rfl) le_rfl
  · refine (calls_bind_leaves (a := 0) ?_ (step r' e ib) fun ⟨o, r''⟩ z => ?_).mono (Nat.zero_add _).le
    · rcases ib with _ | ib
      exacts [trivial, .map (Keygen.Wire.answer_tags F c (fun _ _ => .call _) ..)]
    · rcases o with _ | x
      · trivial
      have s := (z.2 x rfl).2.2
      exact .map (Prog.Calls.bind_le ((link_few Mac F c k _ i _ c i (travel_few D nm _ _ (s.imp_right (· c))) _).mono (b := 0)
        (by simp [n₁])) (fun _ => Prog.Calls.bind_le ((link_few Mac F c k _ i _ _ i
          (travel_few D nm _ _ (s.imp_right (· (third i c)))) _).mono
          (b := if 2 ≤ (r.party i).stage ∧ (r.party i).stage ≤ 8 then 1 else 0) (by split <;> simp)) (b := 0) (fun _ => trivial) le_rfl)
        (Nat.zero_add _).le)
  · have l := left_after c tagsAt h z.1 z.2 (r.party i).stage
    rcases o with _ | x
    · exact l
    · exact leaves_map _ (leaves_bind (any_leaves _) fun _ _ => leaves_bind (any_leaves _) fun _ _ => l)
theorem mac_few {A : Keygen.Wire.Adversary G κ Yb} {n : ℕ} (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (macPlay D nm Mac F c expandA A).Calls asksTag (28 * n) := by
  refine .map ((Couple.calls_serve (Inv := fun _ => True) (pot := fun s => (s.map (runLeft c tagsAt)).sum) ?_
    (Couple.spent_two 28 0 hn hn) (s := []) trivial).mono (by simp))
  rintro (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) s -
  · exact ⟨0, Nat.zero_le _, .map (.call _), fun _ => ⟨trivial, by simp⟩⟩
  · exact ⟨0, Nat.zero_le _, fun _ _ _ => trivial,
      leaves_bind (Couple.leaves_draw c tagsAt roles) fun r e => ⟨trivial, by simp [e]; decide⟩⟩
  · simp only [Keygen.Wire.host]
    split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i r hr
    split_ifs with h
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    have l := Couple.le_sum_map (runLeft c tagsAt) hr
    obtain ⟨a, b⟩ := deliver_few D nm Mac F c expandA k r h bad honest xs
    refine ⟨tagsAt (r.party i).stage, ?_, .map a, leaves_map _ (leaves_mono b fun y hy => ⟨trivial, ?_⟩)⟩
    · have := left_after c tagsAt h rfl (o := none) nofun 0
      omega
    · have := Couple.sum_map_set (runLeft c tagsAt) hr y.2
      dsimp only; omega
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · simp only [Keygen.Wire.host, Keygen.host]
    split
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    rename_i r hr
    split_ifs
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
    · refine ⟨0, Nat.zero_le _, .map (bind0 (.map (.call _)) fun _ => trivial),
        leaves_map _ (leaves_bind (any_leaves _) fun v _ => ⟨trivial, ?_⟩)⟩
      have := Couple.sum_map_set (runLeft c tagsAt) hr { r with tables := v.2 }
      have e : runLeft c tagsAt { r with tables := v.2 } = runLeft c tagsAt r := rfl
      dsimp only; omega
    · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
  · exact ⟨0, Nat.zero_le _, trivial, trivial, by simp⟩
theorem toPrfMac_few {A : Keygen.Wire.Adversary G κ Yb} {n : ℕ} (hn : A.Calls (fun x => x matches .inr (.start _)) n) :
    (Keygen.Wire.toPrfMac D nm Mac F c expandA A).Calls Sum.isRight (28 * n) := by
  rw [← one_mul (28 * n), ← one_mul (1 * (28 * n))]
  refine .map (Prog.Calls.serve (o := Sum.isLeft) (fun x T => ?_) (Prog.Calls.via ?_ (mac_few D nm Mac F c expandA hn)) _)
  · rcases x with x | x
    · exact .map (.call_one _)
    · simp only [keeps]
      split
      exacts [trivial, .map (.sample _ _)]
  · rintro (x | x | x | x) <;> exact .call _
omit [Fintype Yb] [Nonempty Yb] in
theorem fewTags : FewTags := fun _ expandA _ _ _ _ _ _ _ _ _ D nm Mac _ prf c _ _ j =>
  toPrfMac_few D nm Mac prf c expandA (n := 1) (Prog.Calls.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)
    ((others_starts c D nm Mac prf expandA j _ []).mono (b := 1) (by simp)).map)
end Nunatak.Whole.Bytes
