import ExactSeeds.Joined.Statement.Votes
import ExactSeeds.Joined.Proof.KeysApproved
import ExactSeeds.Joined.Proof.RelabelTools
import ExactSeeds.Proof.Alike
/-! # A forgery on a message with too few approvals wins the whole game -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Suite
open Shares (Engine)
open Shares.Proof.Approval (Fair)
open SeedEngine.Setup.Setting (wired client above)
open ExactSeeds.Proof (leaves_all leaves_then leaves_map leaves_serve Alike)

namespace Votes
variable {Γ : Profile} {G : Engine Γ} {H : Bytes → Out} {C : Finset G.H} {Q : Type} {R : Q → Type}
theorem fair_on {J : Setup Γ G} {pk key} (lift) (read : J.State → G.H → G.Sight → Prog Q R G.Streams) (x : J.Calls) {st : J.State}
    (h : AllFair st) : Leaves (fun y => AllFair y.2) (Setup.hostOn lift H C pk key read x st) := by
  have K (i) : Shares.Proof.Approval.Keeps (Fair i) (Setup.sideOn lift H C pk key read st i) :=
    ⟨fun x _ f => Keys.leaves_via _ (fair_rules i _ x f), fun _ _ _ _ f => leaves_then fun _ => f,
      fun _ _ _ _ _ f => leaves_then fun _ => f, fun _ _ _ _ _ f => leaves_then fun _ => f,
      fun _ _ _ _ _ f => leaves_then fun _ => f⟩
  rcases x with x | x
  · exact Keys.leaves_via _ (fair_host _ st h)
  cases x
  case run i r =>
    simp only [Setup.hostOn]
    cases Setup.own _ r
    exacts [h, leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f]
  case approved i n z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
  case reply i n e z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
  all_goals exact Keys.leaves_via _ (fair_host _ st h)
variable {S : Suite Γ G}
theorem fair_asking {kid : S.Kid} (key) (x : kid.J.Calls) {st : kid.J.State} (h : AllFair st) :
    Leaves (fun r => AllFair r.2) (asking H C kid key x st) := by
  have step (x : kid.J.Calls) :=
    fair_on (H := H) (C := C) (pk := kid.pk) (key := key) (fun c => call (R := Needs.Ans kid) (.inl c)) (gathers kid) x h
  rcases x with x | y
  · exact step _
  cases y
  case fix => exact step (.inr (.fix (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0))
  all_goals exact step _
theorem fair_store {Y : S.Keyring} (kid : S.Kid) (stream : S.E.H → (l : Label kid) → Prog Q R (Y.Raw kid l)) (key x) (w : S.Stores)
    (i : ∀ kid, AllFair (w kid).1) : Leaves (fun r => ∀ kid, AllFair (r.2 kid).1) (onStore Y H C kid stream key x w) := by
  refine leaves_map (Label.leaves_serve_result (fair_asking key x (i kid)) _ _) fun y f kid' => ?_
  by_cases e : kid' = kid
  · subst e; simpa only [update_self] using f
  · simpa only [update_of_ne e] using i kid'
theorem host_keeps {τ : Type} {I : τ → Prop} {engine below} (hb : ∀ kid key x t, I t → Leaves (fun r => I r.2) (below kid key x t))
    (c : S.Calls) {s : S.Memory × τ} (i : I s.2) : Leaves (fun r => I r.2.2) (host (Q := Q) (R := R) engine C below c s) := by
  obtain ⟨m, t⟩ := s
  rcases c with z | c
  · exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
  cases c <;> simp only [host]
  case under kid x =>
    split
    exacts [Label.leaves_map.2 (hb _ _ _ _ i), i]
  case verdict =>
    split
    exacts [Label.leaves_seq.2 (Label.leaves_all (fun _ => Label.leaves_seq.2 (Label.leaves_all (fun o => by cases o <;> exact i) _)) _), i]
  case join => split; exacts [Label.leaves_map.2 (Label.leaves_all (fun o => by cases o <;> exact i) _), i]
  case round => split; exacts [Label.leaves_map.2 (Label.leaves_all (fun o => by cases o <;> exact i) _), i]
  case draw => exact Label.leaves_map.2 (Label.leaves_all (fun o => by cases o <;> exact i) _)
  case start => exact Label.leaves_map.2 (Label.leaves_all (fun o => by rcases o with _ | ⟨_, _⟩ <;> exact i) _)
  all_goals exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
/-- With too few approvals the message is not signed. -/
theorem unsigned {J : Setup Γ G} {st : J.State} (f : AllFair st) {k : ℕ} (hk : k + #C ≤ Γ.approvers) {m : Bytes}
    (few : #{j | j ∉ C ∧ m ∈ (st.party j).mind.approves} < k) : ¬ st.Signed C m := by
  rintro ⟨r, rfl, sub, card, ran, -⟩
  have : #(r.S \ C) ≤ #{j | j ∉ C ∧ r.msg ∈ (st.party j).mind.approves} := card_le_card fun j hj => by
    obtain ⟨hj, hc⟩ := mem_sdiff.1 hj
    obtain ⟨x, ⟨u, hu, rfl⟩, rfl⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    exact mem_filter.2 ⟨mem_univ _, hc, (f j u hu).2 hj⟩
  have := le_card_sdiff C r.S
  omega
theorem wired_le {P : SeedEngine.Setup.Setting} {W : P.Wiring} {A A' : SeedEngine.Setup.Setting.Network W Prop}
    (h : Alike (· → ·) A A') : wired A ≤ wired A' :=
  (Alike.same _ fun _ => (((h.serve _ _).serve _ _).map (r' := (· → ·)) fun _ _ => id).aside.via _).pr_le _
end Votes
open Votes

theorem wholeVotes : WholeVotes := by
  intro H Γ G S Y P T F W C cap k B hk
  refine wired_le (Alike.aside (Alike.map (Alike.serve (Alike.serve (r := (· → ·)) ?_ _ _) _ _) fun _ _ => id))
  refine Alike.after (leaves_serve (I := fun s : S.Memory × S.Stores => ∀ kid, AllFair (s.2 kid).1) (fun c s i => ?_) B
    fun _ _ _ hx => absurd hx List.not_mem_nil) fun y f => .ret fun w => ⟨w.1, w.2.1, w.2.2.1, unsigned (f _) hk w.2.2.2⟩
  rcases c with (c | ⟨j, m⟩) | c
  · exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
  · exact Label.leaves_map.2 (Label.leaves_all (fun _ => i) _)
  · exact host_keeps (C := C) (I := fun w : S.Stores => ∀ kid, AllFair (w kid).1)
      (engine := fun c => call (R := Above.Ans Y W) (.inr (.run c))) (below := fun kid => onStore Y H C kid (streamed Y W kid)) (fun kid key x w => fair_store kid _ key x w) c i
theorem votesUnforgeable_of (hw : WholeUnforgeable) : VotesUnforgeable := by
  intro H expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n a b c d e f g i j l
  have few : #C ≤ Γ.f := (card_le_card d.corrupt).trans_eq G.plus.2
  have := d.profile.approvers
  exact (wholeVotes H Γ G S Y P T F W C Q _ B (by omega)).trans
    (hw H expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n a b c d e f g i j l).1
end ExactSeeds.Joined.Proof
