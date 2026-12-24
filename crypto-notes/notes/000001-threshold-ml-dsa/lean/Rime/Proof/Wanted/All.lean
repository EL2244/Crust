import Rime.Proof.Game.All
import Rime.Proof.Wanted.Tie
import Rime.Witness.Game
open Rime.Witness
noncomputable section
namespace Rime.Model.Wanted
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

theorem chance_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) :
    chance x Φ k least true A = Model.chance x Φ k least true (dropped A) :=
  (tie x st k least _).trans (by rw [dropped_map]; rfl)
theorem printed_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) :
    printed x Φ k least true A = Model.printed x Φ k least true (dropped A) :=
  (tie x st k least _).trans (by rw [dropped_tallied]; rfl)
theorem equal : Equal := fun ρ W =>
  have s := steadies ρ W
  have e {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least A) := And.intro (chance_eq st x k least A) (printed_eq st x k least A)
  ⟨e s.1, fun w hw => ⟨fun whole => e ((s.2 w hw).1 whole), e (s.2 w hw).2⟩⟩
theorem each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (keep : ∀ ρ W (Φ : Face (signer ρ W)) (A : Player Φ (Output ρ W)) v, P Sum.isLeft A v → P Sum.isLeft (dropped A) v)
    (H : Model.Each P) : Each P := fun ρ hρ W C' ld y f oy x k v N ok u => by
  obtain ⟨a, b⟩ := H ρ hρ W C' ld y f oy x k true v N ok u
  have s := steadies ρ W
  have n (Φ A) := (passes ρ W Φ (Output ρ W) A).2.1 N
  refine ⟨fun A p m => ?_, fun w hw => ⟨fun whole A p m => ?_, fun A p m => ?_⟩⟩
  · exact (chance_eq s.1 ..).trans_le (a _ (keep _ _ _ A v p) (n _ A m))
  · exact (chance_eq ((s.2 w hw).1 whole) ..).trans_le ((b w hw).1 whole _ (keep _ _ _ A v p) (n _ A m))
  · have c := (b w hw).2 _ (keep _ _ _ A v p) (n _ A m)
    exact ⟨(chance_eq (s.2 w hw).2 ..).trans_le c.1, (chance_eq (s.2 w hw).2 ..).trans_le c.2⟩
theorem calls_raised {Φ : Face (signer ρ W)} {α : Type} {c : Bool → Bool} {p : Prog (Φ.O ⊕ Model.Move ρ W) (Model.Replies Φ) α} {n}
    (h : Law.Calls (fun y => c y.isLeft) p n) : Law.Calls (fun y => c y.isLeft) (p.via (wanting Φ)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask y k ih => cases y <;> exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem raised_tallied {Φ : Face (signer ρ W)} {α : Type} (B : Model.Player Φ α) : tallied (raised B) = raised (Model.tallied B) := by
  funext i
  rw [tallied, raised, raised, Model.tallied]
  generalize 0 = n
  induction B i generalizing n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => cases y <;> exact congrArg _ (funext fun r => ih _ _)
open Rime.Model.Hosted in
theorem met_at {Φ : Face (signer ρ W)} (A : QuantumAdversary Φ) (caps : A.Caps Sum.isLeft 1 1 1 0) :
    ∃ F : Foe Φ, F.Caps Sum.isLeft 1 1 1 0 ∧ F.shadow = raised A.shadow := by
  let up (y : Φ.O ⊕ Model.Move ρ W) (s : Unit) := Functor.map (f := Prog _ (Replies Φ)) (·, s) (wanting Φ y)
  have one : ∀ (x : Φ.O ⊕ Model.Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Replies Φ z → Model.Replies Φ x, Sum.isLeft z ∧
      up x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Model.Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (up x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨⟨A.S, A.start, fun i => tree up (fun a _ => .ret a) (A.tree i) ()⟩, ⟨caps.1, fun i =>
    tree_caps _ _ one msg (fun _ _ => by trivial) (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (caps.2 _)⟩,
    funext fun i => (tree_shadow ..).trans ?_⟩
  rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
  exact bind_pure _
theorem met : Met := fun ρ m C h few hh => by
  obtain ⟨W, a, b, c, d, f, u, w, p⟩ := Witness.met.2.2.2 ρ m C h few hh
  refine ⟨W, a, b, c, d, f, u, w, ?_⟩
  have key {Φ : Face (signer ρ W)} {x least weak} : (∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
      (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < Model.chance x Φ (Witness.counts ρ) least weak F.shadow ∧ 0 < Model.printed x Φ (Witness.counts ρ) least weak F.shadow) →
      ∃ (F : Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
      (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
      0 < chance x Φ (Witness.counts ρ) least weak F.shadow ∧ 0 < printed x Φ (Witness.counts ρ) least weak F.shadow := by
    rintro ⟨A, N, caps, n, one, ⟨pos, -⟩, c₁, c₂⟩
    obtain ⟨F, caps', e⟩ := met_at A caps
    have one' (i) : Law.Calls Sum.isLeft (F.shadow i) 1 := e ▸ calls_raised (c := id) (one i)
    refine ⟨F, N, caps', fun i => e ▸ calls_raised (c := not) (n i), one', ⟨pos, (tools.meets _ _ _ _ _).1 _ 1 one'⟩, ?_, ?_⟩
    · refine c₁.trans_eq ((raises ρ W Φ x _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))
      rw [e, raised, raised, Hop.via_map]
    · rw [printed, e, raised_tallied]
      exact c₂.trans_eq (raises ρ W Φ x _ _ _).symm
  exact ⟨fun x least weak => key (p.1 x least weak), fun w hw => ⟨fun whole x least weak => key ((p.2 w hw).1 whole x least weak),
    fun x least weak => key ((p.2 w hw).2 x least weak)⟩⟩
theorem claims : Claims :=
  have H := Model.claims
  ⟨full, drops, raises, equal, passes, each_of (fun ρ W Φ A v p => ⟨p.1, (passes ρ W Φ _ A).1 v p.2⟩) H.2.1,
    each_of (fun ρ W Φ A _ ⟨q, e, c⟩ => ⟨q, e, (passes ρ W Φ _ A).2.2 q c⟩) H.2.2.1,
    each_of (fun ρ W Φ _ _ ⟨F, q, d, h, e, a, c⟩ =>
      let ⟨_, s₀, host, fin, _, _, b⟩ := lifts ρ W Φ; let b := b F q d h c
      ⟨⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree i) s₀⟩, q, d, h, e, a ▸ b.1.symm, b.2.1⟩) H.2.2.2.1,
    fun ρ hρ W C' ld y f oy x k N ok u w hw A d m => (printed_eq ((steadies ρ W).2 w hw).2 ..).trans_le
      (H.2.2.2.2.1 ρ hρ W C' ld y f oy x k true N ok u w hw _ d ((passes ρ W _ _ A).2.1 N m)), hosts, lifts, met⟩
end Rime.Model.Wanted
