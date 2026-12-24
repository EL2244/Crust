import Rime.Reasons.Proof.Wanted.Tie
import Rime.Reasons.Witness.Frame
import Rime.Reasons.Witness.Met
open Rime.Model Rime.Model.Adaptive Rime.Reasons.Witness
noncomputable section
namespace Rime.Reasons.Wanted
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Reasons.Aside
variable {ρ : Row} {W : World ρ.n}

theorem chance_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) :
    chance x Φ k least true A = Reasons.chance (reasons W) x Φ k least true (dropped A) :=
  (tie x st k least _).trans (by rw [dropped_map]; rfl)
theorem printed_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) :
    printed x Φ k least true A = Reasons.printed (reasons W) x Φ k least true (dropped A) :=
  (tie x st k least _).trans (by rw [dropped_tallied]; rfl)
theorem equal : Equal := fun ρ W =>
  have s := steadies ρ W
  have e {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) := And.intro (chance_eq st x k least A) (printed_eq st x k least A)
  ⟨e s.1, fun w hw => ⟨fun whole => e ((s.2 w hw).1 whole), e (s.2 w hw).2, e (Narrow.full_steady _)⟩⟩
theorem each_of {P : Premise}
    (keep : ∀ ρ W (Φ : Face (signer ρ W)) (A : Player Φ (Output ρ W)) v, P Sum.isLeft A v → P Sum.isLeft (dropped A) v)
    (H : Reasons.Each P) : Each P := fun ρ hρ W C' ld y f oy m x k v N om ok u => by
  obtain ⟨a, b⟩ := H ρ hρ W C' ld y f oy m x k true v N om ok u
  have s := steadies ρ W
  have n (Φ A) := (passes ρ W Φ (Output ρ W) A).2.1 N
  refine ⟨fun A p c => ?_, fun w hw => ⟨fun whole A p c => ?_, fun A p c => ?_, fun A p c => ?_⟩⟩
  · exact (chance_eq s.1 ..).trans_le (a _ (keep _ _ _ A v p) (n _ A c))
  · exact (chance_eq ((s.2 w hw).1 whole) ..).trans_le ((b w hw).1 whole _ (keep _ _ _ A v p) (n _ A c))
  · have e := (b w hw).2.1 _ (keep _ _ _ A v p) (n _ A c)
    exact ⟨(chance_eq (s.2 w hw).2 ..).trans_le e.1, (chance_eq (s.2 w hw).2 ..).trans_le e.2⟩
  · exact (chance_eq (Narrow.full_steady _) ..).trans_le ((b w hw).2.2 _ (keep _ _ _ A v p) (n _ A c))
theorem three_of (H : Three Reasons.Each) : Three Each :=
  ⟨each_of (fun ρ W Φ A v p => ⟨p.1, (passes ρ W Φ _ A).1 v p.2⟩) H.1,
    each_of (fun ρ W Φ A _ ⟨q, e, c⟩ => ⟨q, e, (passes ρ W Φ _ A).2.2 q c⟩) H.2.1,
    each_of (fun ρ W Φ _ _ ⟨F, q, d, h, e, a, c⟩ => let ⟨_, s₀, host, fin, _, _, b⟩ := lifts ρ W Φ; let b := b F q d h c
      ⟨⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree i) s₀⟩, q, d, h, e, a ▸ b.1.symm, b.2.1⟩) H.2.2⟩
theorem printed_of (H : Reasons.Printed) : Printed := fun ρ hρ W C' ld y f oy m x k N om ok u w hw A d c =>
  (printed_eq ((steadies ρ W).2 w hw).2 ..).trans_le
    (H ρ hρ W C' ld y f oy m x k true N om ok u w hw _ d ((passes ρ W _ _ A).2.1 N c))
theorem closed_of (H : Reasons.Closed) : Closed := fun ρ h W C' ld f cap m x k q N w A om ok u hw c n => by
  have st := ((steadies ρ W).2 w hw).2
  have p := passes ρ W _ _ A
  simp only [chance_eq st]
  exact H ρ h W C' ld f cap m x k true q N w _ om ok u hw (p.2.2 q c) (p.2.1 N n)
section
variable {Φ : Face (signer ρ W)} {α : Type}
theorem calls_raised {c : Bool → Bool} {p : Prog (Φ.O ⊕ Model.Move ρ W) (Reasons.Replies Φ (Option Why)) α} {n}
    (h : Law.Calls (fun y => c y.isLeft) p n) : Law.Calls (fun y => c y.isLeft) (p.via (wanting Φ)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask y k ih => cases y <;> exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem raised_tallied (B : Reasons.Player Φ (Option Why) α) : tallied (raised B) = raised (Reasons.tallied B) := by
  funext i
  rw [tallied, raised, raised, Reasons.tallied]
  generalize 0 = n
  induction B i generalizing n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => cases y <;> exact congrArg _ (funext fun r => ih _ _)
open Rime.Model.Hosted in
theorem foe_raised (A : Reasons.QuantumAdversary Φ (Option Why)) (caps : A.Caps Sum.isLeft 1 1 1 0) :
    ∃ F : QuantumAdversary Φ, F.Caps Sum.isLeft 1 1 1 0 ∧ F.shadow = raised A.shadow ∧
      ∀ N, Sends Sum.isLeft (fun i => (A.tree i).skel) N → Sends Sum.isLeft (fun i => (F.tree i).skel) N := by
  let up (y : Φ.O ⊕ Model.Move ρ W) (s : Unit) := Functor.map (f := Prog _ (Replies Φ)) (·, s) (wanting Φ y)
  have one : ∀ (x : Φ.O ⊕ Model.Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Replies Φ z → Reasons.Replies Φ (Option Why) x, Sum.isLeft z ∧
      up x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Model.Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (up x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨⟨A.S, A.start, fun i => tree up (fun a _ => .ret a) (A.tree i) ()⟩, ⟨caps.1, fun i =>
    tree_caps _ _ one msg (fun _ _ => by trivial) (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (caps.2 _)⟩,
    funext fun i => (tree_shadow ..).trans ?_, fun N hN i => Law.calls_mono (Lifting.under_skel up id (c := (!Sum.isLeft ·))
      (a := 0) (w := 1) ?_ ?_ (fun f s k => (plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 k).1) _ _ _ _ _ N (caps.2 _)
      (hN _)) (by omega)⟩
  · rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
    exact bind_pure _
  all_goals rintro (z | y) s c <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact absurd rfl c | cases c
end
theorem met : Met := Witness.each_of fun ρ hρ C h _ hh Φ g st fo _ x => by
  refine ⟨capped_toy C h, hedged_toy C h, fun least weak => ?_⟩
  obtain ⟨A, N, caps, n, sk, one, ⟨pos, -⟩, c₁, c₂⟩ := met_of st (Witness.met_toy hρ hh Φ g fo x least weak)
  obtain ⟨F, caps', e, sk'⟩ := foe_raised A caps
  have one' (i) : Law.Calls Sum.isLeft (F.shadow i) 1 := e ▸ calls_raised (c := id) (one i)
  refine ⟨F, N, caps', fun i => e ▸ calls_raised (c := not) (n i), sk' N sk, one', ⟨pos, (tools.meets _ _ _ _ _).1 _ 1 one'⟩, ?_, ?_⟩
  · refine c₁.trans_eq ((raises ρ _ Φ x _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))
    rw [e, raised, raised, Hop.via_map]
  · rw [printed, e, raised_tallied]
    exact c₂.trans_eq (raises ρ _ Φ x _ _ _).symm
theorem claims_of (H : Reasons.Claims) : Claims :=
  ⟨raises, equal, passes, forgets, three_of H.2.2.2.2.2.2.1, printed_of H.2.2.2.2.2.2.2.1, closed_of H.2.2.2.2.2.2.2.2, hosts, lifts, met⟩
end Rime.Reasons.Wanted
