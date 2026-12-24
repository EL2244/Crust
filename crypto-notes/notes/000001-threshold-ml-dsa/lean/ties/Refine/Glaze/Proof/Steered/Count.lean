import Refine.Glaze.Proof.Bytes.Masks
/-! # The calls of the hash in a step of the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Ladder (calls_mono calls_bind law_calls_of_calls)
variable {Y : Setup}

def atHash : Y.Point → Bool | .inl (.inl _) => true | _ => false
def hashOp : Op Y.G → Bool | .hash _ => true | _ => false
def hash₁ : (Bytes ⊕ Ora Y.G) ⊕ Glaze.Game.Ask Y.G → Bool | .inl (.inl _) => true | _ => false
def hash₂ : (Bytes ⊕ Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ask₂ Y.G → Bool | .inl (.inl _) => true | _ => false
def hash₅ : Y.Point ⊕ Ask₃ Y.G → Bool | .inl z => atHash z | _ => false
theorem control_hashes (hK : Y.ρ.K ≤ 375) (k i run x l) : (Glaze.Game.control (Γ := Y.G) k i run x l).Calls hashOp 48002 := by
  have op₀ {x : Op Y.G} (h : hashOp x = false) : (op x).Calls hashOp 0 := c_call (by simp [h])
  have dig (pk M) : (Common.digest (fun x => op (Γ := Y.G) (.hash x)) pk M).Calls hashOp 2 :=
    calls_bind (m := 1) (c_call le_rfl) fun _ => c_then (c_call le_rfl) fun _ => trivial
  have st (mu w) : (steer (Γ := Y.G) k mu w).Calls hashOp (64 * 1 + 64 * 1) :=
    calls_bind (c_each fun _ => c_call le_rfl) fun _ => c_then (c_each fun _ => c_map (c_call le_rfl)) fun _ => trivial
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)
  case inr.reveal =>
    simp only [Glaze.Game.control]
    repeat' split
    any_goals trivial
    exact calls_mono (c_then (dig _ _) fun _ => c_bind (op₀ rfl) fun _ => c_bind (op₀ rfl) fun _ => trivial) (by omega)
  case inr.score =>
    simp only [Glaze.Game.control]
    repeat' split
    any_goals trivial
    refine c_bind (c_members fun _ => op₀ rfl) fun _ => ?_
    split
    swap; · trivial
    refine calls_mono (calls_bind (dig _ _) fun _ => c_then (c_each (m := 128) fun _ => c_bind (c_members fun _ => op₀ rfl) fun _ =>
      c_then (st _ _) fun c => c_map ?_) fun _ => trivial) (show 2 + Y.ρ.K * 128 ≤ _ by omega)
    cases c
    exacts [trivial, op₀ rfl]
  all_goals
    refine calls_mono (n := 0) ?_ (Nat.zero_le _)
    simp only [Glaze.Game.control, Option.elim, op]
    spare_walk
theorem operate_hashes (u : Streams.Supply (Γ := Y.G) Y.N) (k i x s) : (Streams.operate u k i x s).Calls hash₁ (1 * (hashOp x).toNat) := by
  obtain ⟨⟨s, t⟩, m⟩ := s
  cases x
  case hash z => exact c_map (c_map (c_map (c_call le_rfl)))
  case join => exact c_map (c_feed _ _ _ _ (by simp only [Draws.operate, ask, hashOp]; spare_walk))
  all_goals simp only [Streams.operate, Draws.operate, Glaze.Game.operate, ask, ora, masks, Option.elim, hashOp]; spare_walk
theorem adapt_hashes (i pair sent x p) : (adapt (Γ := Y.G) i pair sent x p).Calls hash₂ (1 * (hash₁ x).toNat) := by
  rcases x with (_ | z) | x
  · exact c_map (c_call le_rfl)
  · exact c_map (c_call le_rfl)
  · rcases hp : p x.pool with _ | r <;> cases x <;> simp only [Ask.pool] at hp <;>
      simp only [adapt, Ask.pool, hp, ask₂, ora₂, Option.elim, hash₁] <;> spare_walk
theorem step₂_hashes (hK : Y.ρ.K ≤ 375) (u : Streams.Supply (Γ := Y.G) Y.N) (i run x s t) : (Streams.step₂ u i run x s t).Calls hash₂ (48002 * 2) := by
  refine c_serve (c := 48002) (o := fun y => y.elim hash₂ fun _ => true) (fun y t => ?_) _ 2 t (c_feed _ _ _ _ ?_)
  · rcases y with y | ⟨sent, y, s⟩
    · exact c_map (c_call (by show (hash₂ y).toNat ≤ 48002 * (hash₂ y).toNat; omega))
    · exact c_map (c_serve (c := 1) (o := hash₁) (h := fun z p => feed u.secrets (adapt i s.1.2.2.pair sent z p) 0)
        (fun z p => c_feed _ _ _ _ (adapt_hashes _ _ _ z p)) _ 48002 _ (c_serve (c := 1) (operate_hashes u _ i) _ 48002 _ (control_hashes hK ..)))
  have pool (id x) : (Prog.via (fun y => call (R := Steps.Ans Y.G) (.inl y)) (roundProg i s id x)).Calls (fun y => y.elim hash₂ fun _ => true) 1 := by
    refine c_via (o := hash₂) (h := fun y => call (R := Steps.Ans Y.G) (.inl y)) (fun y => ⟨le_rfl, fun _ => trivial⟩) _ 1 ?_
    unfold roundProg
    cases s.2 id
    · trivial
    refine c_then (c_map (c_call le_rfl)) fun _ => ?_
    cases x <;> simp only [Round.next, ora₂, ask₂, Option.elim] <;> spare_walk
  rcases x with _ | x
  · exact c_map (c_call (by decide : 1 ≤ 2))
  cases x
  case pool7 => exact calls_bind (m := 1) (pool ..) fun _ => c_map (c_call le_rfl)
  all_goals first | exact calls_mono (pool _ _) (by omega) | exact c_map (c_call (by decide : 1 ≤ 2))
theorem argue_hashes (u : Streams.Supply (Γ := Y.G) Y.N) (i os y s) : (Streams.argue u i os y s).Calls hash₅ (1 * (hash₂ y).toNat) := by
  have up {γ : Type} (p : Calls₃ Y.G γ) (n) (h : p.Calls (fun | .inl (.inl _) => true | _ => false) n) :
      (Streams.raised Y.N p).Calls hash₅ n := c_via (fun y => by rcases y with (_ | _) | _ <;> exact c_call le_rfl) _ _ h
  have pr {γ : Type} (p : Code₃ Y.G γ) : (proving p).Calls (fun | .inl (.inl _) => true | _ => false) 0 :=
    c_via (o := fun _ => false) (fun _ => c_call le_rfl) _ _ (c_none p)
  rcases y with (_ | z | _) | y
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  cases y
  case commit => exact c_bind (c_each₀ fun _ => c_call le_rfl) fun _ => up _ _ (c_feed _ _ _ _ (c_feed _ _ _ _ (c_map (pr _))))
  all_goals
    refine up _ _ (c_feed _ _ _ _ ?_)
    simp only [Glaze.Game.argue, Option.elim, hash₂]
    repeat' first | exact pr _ | exact c_ret _ _ | exact c_call le_rfl | (refine c_map ?_) | split
theorem answer_hashes (hK : Y.ρ.K ≤ 375) (x c) :
    Common.Law.Calls atHash (Y.model.answer x c) (x.isOracle.toNat + 2 ^ 17 * (!x.isOracle).toNat) := by
  refine law_calls_of_calls ?_
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩ <;> unfold Common.Threshold.Model.answer
  · exact c_map (c_call (Bool.toNat_le _))
  · dsimp only
    split
    swap; · trivial
    refine c_bind (c_sample _ _) fun seed => c_then (calls_mono (c_serve (c := 1) (o := hash₅) (fun y z => ?_) _ (48002 * 2) _ ?_)
      (show _ ≤ 0 + 2 ^ 17 * 1 by norm_num)) fun _ => trivial
    · rcases y with y | y
      · exact c_map (c_call (by simp [hash₅]))
      · exact c_sample _ _
    · split
      · trivial
      · refine c_bind ?_ fun u => c_map (c_serve (c := 1) (argue_hashes u i _) _ (48002 * 2) _ (step₂_hashes hK ..))
        unfold Streams.supply
        split <;> first | exact c_map (c_call le_rfl) | trivial
  · trivial
  · dsimp only
    split
    · exact c_map (c_sample _ _)
    · trivial

end Refine.Glaze.Play
