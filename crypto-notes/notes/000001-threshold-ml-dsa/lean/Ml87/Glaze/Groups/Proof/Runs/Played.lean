import Ml87.Glaze.Groups.Proof.Honest.Runs
import Ml87.Glaze.Groups.Proof.Runs.Replies
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Played` for keys on small groups.
/-! # The honest run over the argument: the model allows each step, so the game is a direct run -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α β : Type} {J : Job Γ} {Qa Qs : ℕ}

variable (J) in
/-- The inputs that the coordinator sends over the board. -/
def Posted : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.list id _ B) => id = J.id ∧ B = J.B | .inr (.answer id b ..) => id = J.id ∧ b < J.B.blocks | _ => True
variable (J) in
/-- The same, with the proofs. -/
def Sent₃ (x : Command (types Γ) ⊕ In₃ Γ) : Prop := Posted J (x.map id (·.1))
theorem blocks_le (fits : J.Fits Qa Qs) {s : Finset (Sid × ℕ)} (h : ∀ p ∈ s, p.1 = J.id ∧ p.2 < J.B.blocks) : #s ≤ Qs :=
  (card_le_card (t := (range J.B.blocks).image (J.id, ·)) fun p hp => Finset.mem_image.2 ⟨p.2, mem_range.2 (h p hp).2, Prod.ext (h p hp).1.symm rfl⟩).trans
    (card_image_le.trans (by simpa using fits.2.2.2.1))
theorem posted_allowed {τ S} (fits : J.Fits Qa Qs) {x} (hx : Posted J x) {w : Log (scheme₂ Γ τ S)} (tr : ∀ i run x o n, .step i run x o n ∈ w.events → Posted J x) (i) :
    (model₂ Γ τ S Qa Qs).allows w i 0 x := by
  rcases x with _ | x; · trivial
  cases x <;> try trivial
  · obtain ⟨rfl, rfl⟩ := hx
    have one (p) (hp : p ∈ w.events.filterMap fun | .step _ _ (.inr (.list id _ B)) _ _ => some (id, B) | _ => none) : p = (J.id, J.B) := by
      obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 hp
      split at hp <;> cases hp
      obtain ⟨rfl, rfl⟩ := tr _ _ _ _ _ he
      rfl
    exact ⟨le_trans (sum_le_sum_of_subset (t := {(J.id, J.B)}) (insert_subset (mem_singleton_self _) fun p hp => mem_singleton.2 (one p (List.mem_toFinset.1 hp))))
      (by simpa using fits.2.2.1), fun p hp _ => by rw [one p hp]⟩
  · refine blocks_le fits fun p hp => (mem_insert.1 hp).elim (fun e => e ▸ hx) fun hp => ?_
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp <;> cases hp
    exact tr _ _ _ _ _ he
theorem sent₃_allowed {bad} (fits : J.Fits Qa Qs) {x} (hx : Sent₃ J x) {w} (tr : Trace (𝒮 := scheme₃ Γ (early Γ)) bad (Sent₃ J) J.S w) (i) :
    (model₃ Γ (early Γ) Qa Qs).allows w i 0 x := posted_allowed fits hx (fun _ _ _ _ _ m => by
  obtain ⟨_ | _, he, e⟩ := List.mem_map.1 m <;> cases e
  exact (tr _ _ _ _ _ he).2.2) i
theorem led_posted {τ step} (pub last) : Led (𝒮 := stepped τ step) (Posted J) (J.lead₂ pub last).run := by
  refine .inr ⟨.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩), _, rfl, trivial, fun y => ?_⟩
  change Only _ (OptionT.run (m := Prog _ _) (ite _ _ _ >>= _))
  split_ifs
  swap; · trivial
  refine only_seq trivial fun _ => only_seq ⟨trivial, fun _ => trivial⟩ fun _ => only_seq (only_round ⟨⟨rfl, rfl⟩, rfl⟩) fun _ => ?_
  iterate 4 refine only_seq (only_round ⟨trivial, rfl⟩) fun _ => ?_
  refine only_via (only_blocks (ok := Later (Sent J)) fun b m => only_block (fun _ => trivial)
    (fun x e => ⟨by cases x <;> first | trivial | exact e.elim, rfl⟩) (fun _ => ⟨⟨rfl, List.mem_range.1 m⟩, rfl⟩) pub) ?_
  rintro ((x | x) | x | (x | x)) h
  iterate 2 exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · cases h.2
  · exact ⟨⟨by cases x <;> exact h.1, rfl⟩, fun _ => trivial⟩
theorem only_opened {p : Prog (Act (scheme₂ Γ realTest (early Γ))) Act.Ans α} (h : Only (Later (Posted J)) p) (m) :
    Only (Later (𝒮 := scheme₃ Γ (early Γ)) (Sent₃ J)) (Prod.fst <$> p.serve opened m) := by
  refine only_bind (only_serve h ?_ m) fun _ => trivial
  rintro ((x | x) | (x | x) | (x | x)) m h
  iterate 3 exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · cases h.2
  · exact ⟨⟨h.1, rfl⟩, fun _ => trivial⟩
/-- The first act of the coordinator is the command, and the later ones name the job. -/
theorem lead₃_eq (pub last) : ∃ k, J.lead₃ last pub = call (R := Act.Ans) (.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩))) >>= k ∧
    ∀ y, Only (Later (𝒮 := scheme₃ Γ (early Γ)) (Sent₃ J)) (k y) := by
  obtain h | ⟨x, k, e, -, h⟩ := led_posted (J := J) (τ := realTest) (step := step₂ false) pub last
  · cases h.1.2
  obtain ⟨rfl, -⟩ : x = .inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩) ∧ True := ⟨by injection e with e _; injection e with e; exact e.symm, trivial⟩
  exact ⟨_, by rw [Job.lead₃, e]; rfl, fun y => only_opened (h _) _⟩
/-- **The game over the argument is the direct run.** -/
theorem play₃_direct (G : Table₄ Γ) (fits : J.Fits Qa Qs) (C : Finset (Party Γ.ρ)) (last) :
    fixed G ((fun r => (r.2.log.pub.1, r.1)) <$> (model₃ Γ (early Γ) Qa Qs).play C (J.network₃ last)) = (fixed G (scheme₃ Γ (early Γ)).setup).bind fun x =>
      (lawWith (direct G (· ∈ C) ((scheme₃ Γ (early Γ)).step · 0) J.S) (J.lead₃ last x.1) x.2).map fun r => (x.1.1, r.1) := by
  have := Cpl.map_eq (f := fun r => (r.2.log.pub.1, r.1)) (f' := fun r => (r.1.1, r.2)) ((play_cpl G (model₃ Γ (early Γ) Qa Qs) C (code := ((scheme₃ Γ (early Γ)).step · 0))
    (fun _ => (ite_self _).symm) (ok := fun _ => Sent₃ J) (fun _ x hx w tr i => sent₃_allowed fits hx tr i) (J.lead₃ last) fun pub =>
      let ⟨k, e, h⟩ := lead₃_eq (J := J) pub last; .inr ⟨_, k, e, trivial, h⟩).imp fun _ _ e => by rw [e.1, e.2.1])
  exact (fixed_map ..).trans (this.trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..))))

end Glaze.Game.Joined.Run
