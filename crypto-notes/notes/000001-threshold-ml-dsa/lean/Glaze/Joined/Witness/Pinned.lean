import Glaze.Joined.Statement.Pinned
import Glaze.Pins.Proof
import Common.Hops.Proof.ExpandA.Exact
import Common.Threshold.Proof.Simulate
/-! # The joined form: the games are pinned -/
noncomputable section
namespace Glaze.Game.Joined.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical
open Finset hiding image
variable {Γ : Setting} {O σ : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {M : Model 𝒮} {hash : Bytes → Prog O RO Out}

/-- What the claims read of scheme and model. -/
structure Plain (M : Model 𝒮) : Prop where
  card : ∀ pub i, 𝒮.card pub i = i
  given : ∀ pub, 𝒮.given pub (holding pub.1)
  still : ¬ M.mobile
  bears : ∀ B : Finset (Party Γ.ρ), #B < Γ.ρ.T → ∀ k, M.tolerates (holding k).com B
theorem wins (p : Plain M) (ver : ∀ pub k m g, 𝒮.verify pub k m g = accepts hash 55 k m g) : Wins M hash := fun g C m s bad few still => by
  refine (win_eq (p.given _) (fun _ => mem_univ _) ?_ still).trans (congrArg _ (ver ..))
  have : ({c ∈ (holding (Γ := Γ) g.log.pub.1).com.parties | ¬ M.Honest g.log (holding g.log.pub.1) c} : Finset _) = C := by
    ext c; simp [Model.Honest, Log.Party, p.card, p.still, bad, holding]
  exact (congrArg (M.tolerates _) this).mpr (p.bears C few _)
theorem sure_probe {h : (x : O) → σ → PMF (RO x × σ)} {tab : σ → Bytes → Option Out} (w : Wins M hash) (hh : Tabled h hash tab) {C : Finset (Party Γ.ρ)} {i x m' m b s}
    (few : #C < Γ.ρ.T) (hi : i ∉ C) (signs : ∀ w r, M.allows w i 0 (.inl (.sign r))) (first : ∀ pub, M.allows ⟨pub, C.toList.map .corrupt⟩ i 1 (.inr x) ↔ b)
    (weak : Sure h 𝒮.setup s fun y _ => y.1.1.2 = 0) : Sure h (M.game C (M.unapproved 0) (probe hash i x m' m)) s fun a _ => a ↔ b ∧ m' ≠ m :=
  sure_unapproved (S := 𝒮) (r := fun pub => ⟨holding pub.1, univ, m', ()⟩) (sign := fun pub m => zeroSigned hash pub.1.pk m) (Weak := fun pub => pub.1.2 = 0) hi signs first weak
    (fun g m _ z bad still => (sure_signed hh).bind fun s _ e => w g C m s bad few still ▸
      sure_map.2 ((sure_accepts hh ((congrArg high z).trans high_zero) e).mono fun _ _ ok => and_iff_right ok)) fun _ => rfl

theorem some_start (𝒮 : Scheme (types Γ) O RO) : Nonempty ((types Γ).Pub × (Party Γ.ρ → Option 𝒮.State)) := ⟨((Classical.arbitrary _, 0), 0), fun _ => none⟩

theorem pins {P : Below Γ} {B : Begins (scheme₇ P)} {read : P.In → In₂ Γ} {n : Numbers} {oneKey} (ans : ∀ x, (P.answer x).isSome = (read x matches .answer ..)) :
    Fixes P B read n oneKey fun _ => seededAdvantage (model₇ P n.Qa n.Qs) (.random (laws₇ P)) := by
  unfold Fixes
  intro M chance hash
  let h := Common.under (ro (laws₇ P)) (Common.keeps (Ora₄.law (ρ := Γ.ρ)))
  have hh : Tabled h hash fun T b => T.2 (.inl (.inl b)) := fun b T =>
    sure_under.2 (sure_map.2 ((tabled_ro _ (Sum.inl (.inl b)) T.2).mono fun _ _ c => ⟨fun _ _ => c.1 _ _, c.2⟩))
  have won d : Wins (M d) (hash) := wins ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl
  refine ⟨fun d => ⟨fun _ _ => rfl, won d,
    fun w i run => ⟨fun _ => trivial, fun x room => ?_⟩, fun f l => ?_⟩, fun C i x m' m few hi => pr_sure _ fun t => sure_map.2 (sure_serve.2
      (sure_probe (won 0) hh few hi (fun _ _ => trivial) (fun pub => ?_) ?_))⟩
  · cases x
    case install => trivial
    case request id S b sn =>
      refine le_trans ?_ room
      simp only [requests, sameLog, List.filterMap_map]
      refine sum_insert_le (g := fun p : Sid × ℕ × Sn => p.2.1 * (Γ.line p.2.2.1).K) ?_ _
      rintro (⟨_, _, _ | _ | _ | _, _, _⟩ | _) a e <;> cases e
      exact le_rfl
    case other x =>
      intro y m
      refine le_trans ?_ ((Nat.add_comm 1 _).trans_le (Nat.succ_le_of_lt (room ((ans x).symm.trans (Option.isSome_of_mem m)))))
      simp only [responses, sameLog, List.filterMap_map]
      refine card_insert_le ?_ _
      rintro (⟨_, _, _ | _ | _ | x, _ | _, _⟩ | _) a e <;> try cases e
      simp only [Function.comp] at e
      split_ifs at e
      exact (if_pos ((ans x).symm.trans (Option.isSome_of_mem e))).ge
  · have := some_start (B.seeded oneKey d)
    exact counts (fun x _ => Pins.replies (fun | .inl z => laws₇ P z | .inr z => z.law) x) fun x => by cases x <;> exact ⟨rfl, rfl⟩
  · have q : Quiet (sameLog (S := scheme₇ P) (setup := B.dealer oneKey 0) ⟨pub, C.toList.map .corrupt⟩) := quiet_start.map fun j => ⟨j, rfl⟩
    cases x
    case install => exact .rfl
    case request => simp only [M, sameModel, model₇, requests]; rw [q.none _ fun _ => rfl]; simp [Room, attempts]
    case other x =>
      simp only [M, sameModel, model₇, responses, Room]
      rw [q.none _ fun _ => rfl]
      refine .trans ?_ (imp_congr_left (.of_eq (congrArg (· = true) (ans x))))
      cases P.answer x <;> simp [Nat.succ_le_iff]
  · refine sure_via.2 (sure_bind.2 (sure_pure.2 (sure_true.bind fun A _ _ => sure_true.bind fun _ _ _ => sure_pure.2 ?_)))
    exact (congrArg (image A) (by simp [Deal.secret])).trans (image_zero _)
theorem games : Games := fun _ _ _ _ => ⟨pins fun ⟨x, _⟩ => by cases x <;> rfl, fun _ => pins fun ⟨x, _⟩ => by cases x <;> rfl⟩
theorem reaches : Reaches := fun _ _ _ _ _ _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem win_still {τ : Types} {S : Scheme τ O RO} {M : Model S} {g : Config S} {f : Forgery τ} (born : S.given g.log.pub f.origin) (all : ∀ i, S.card g.log.pub i ∈ f.origin.com.parties)
    (fit : M.Fit g.log f.origin) (no : ∀ h new, ¬ M.Agreed g.log (strictAt 0) h new) :
    M.unapproved 0 f g = (· ∧ Unasked g.log f.origin f.msg) <$> S.verify g.log.pub f.origin.key f.msg f.sig := by
  rw [Model.unapproved, Model.forged, Model.valid, LawfulMonad.bind_assoc, map_eq_pure_bind]
  refine _root_.bind_congr fun ok => (LawfulMonad.pure_bind ..).trans (congrArg (pure (f := Prog O RO)) (propext ?_))
  refine ⟨fun w => ⟨w.1.1, fun i run r s e c => w.2 _ .first ⟨r, ⟨e, c⟩, _, all i, i, rfl, run, s⟩⟩, fun w => ⟨⟨w.1, .inl born, fun h d => ?_⟩, fun h d t => ?_⟩⟩
  · cases d with
    | first => exact fit
    | next _ a => exact (no _ _ a).elim
  · obtain ⟨r, ⟨e, c⟩, _, -, i, -, run, s⟩ := t
    cases d with
    | first => exact w.2 i run r s e c
    | next _ a => exact no _ _ a
theorem started_voided {w : Log 𝒮} {i run r} : w.voided.Started i run (.sign r) ↔ w.Started i run (.sign r) := by
  simp only [Log.Started, Log.voided, List.mem_map]
  refine ⟨fun ⟨o, n, e, m, c⟩ => ⟨o, n, ?_⟩, fun ⟨o, n, m⟩ => ⟨o, n, _, m, rfl⟩⟩
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases c
  exact m
theorem corrupt_voided {w : Log 𝒮} {i} : w.voided.Corrupt i ↔ w.Corrupt i := by
  simp only [Log.Corrupt, Log.voided, List.mem_map]
  refine ⟨fun ⟨e, m, c⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩
  rcases e with _ | _ <;> cases c
  exact m
theorem winsStrictly (p : Plain M) (ver : ∀ pub k m g, 𝒮.verify pub k m g = accepts hash 55 k m g) : WinsStrictly M hash := fun g C m s bad few => by
  have fit : M.Fit g.log.voided (holding g.log.pub.1) := by
    have : ({c ∈ (holding (Γ := Γ) g.log.pub.1).com.parties | ¬ M.Honest g.log.voided (holding g.log.pub.1) c} : Finset _) = C := by
      ext c; simp [Model.Honest, Log.Party, p.card, p.still, corrupt_voided, bad, holding]
    exact (congrArg (M.tolerates _) this).mpr (p.bears C few _)
  have no {h new} : ¬ M.Agreed g.log.voided (strictAt 0) h new := fun ⟨_, c, mem, _, _, _, _, _, d⟩ => by
    obtain ⟨e, -, q⟩ := List.mem_map.1 d
    rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> cases q
    exact notMem_empty _ mem
  exact (win_still (g := { g with log := g.log.voided }) (f := ⟨holding g.log.pub.1, m, s⟩) (p.given _) (fun _ => mem_univ _) fit fun _ _ => no).trans
    (congrArg₂ (fun U v => (· ∧ U) <$> v) (propext (forall₃_congr fun _ _ _ => imp_congr_left started_voided)) (ver ..))
theorem aside_eq {P : Below Γ} {ν : (z : Hash₇ P ⊕ Ora₄ Γ.ρ) → PMF (Two (Hashes₇ P) Ora₄.Ans z)} (l : ∀ z, ν (.inl z) = laws₇ P z) (r : ∀ z, ν (.inr z) = z.law) (p : Prog _ _ Prop) :
    (Env.random ν).Pr p = (Env.random (laws₇ P)).Pr (aside Ora₄.law p) := by
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) ?_
  refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (laws₇ P) Ora₄.law p)).symm)
  exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => l _ | .inr _ => r _)
theorem strict : Strict := fun Γ S _ _ _ =>
  ⟨⟨fun _ _ => aside_eq (fun _ => rfl) (fun _ => rfl) _, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩,
    fun D => ⟨fun _ _ => aside_eq (P := D.argued S) (ν := Refused.laws Γ S) (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl) (fun _ => rfl) _, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩⟩
theorem direct : Direct := fun _ _ _ => ⟨fun _ _ => rfl, winsStrictly ⟨fun _ _ => rfl, fun _ => rfl, id, fun _ few _ => ⟨few, Nat.le_sub_one_of_lt few⟩⟩ fun _ _ _ _ => rfl⟩

theorem leaves_first {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R (Option α)} (h : Leaves (∀ a ∈ ·, P a) p) : ∀ n, Leaves (∀ a ∈ ·, P a) (firstSome p n)
  | 0 => fun _ e => nomatch e
  | n + 1 => Leaves.bind h fun | none, _ => leaves_first h n | some _, c => c
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret => exact h
  | draw μ f ih => exact fun b => ih b (h b)
  | ask y f ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) (k y)) fun r _ => ih r (h r)
theorem dealer_hands (B : Begins 𝒮) {vault : 𝒮.State → Vault Γ} (v : ∀ s, vault (B.load s) = s.2.2) (oneKey d) :
    Leaves (fun y => Shared y.1 fun i => vault (y.2.1 i).1) (B.seeded oneKey d).setup := by
  refine leaves_via (Leaves.bind (leaves_first (P := fun r => Γ.Δ.pass r.1) (Leaves.map _ (Leaves.of_forall (fun r a e => ?_) _)) d) fun r ok => ?_) _
  · split_ifs at e with c <;> cases e
    exact c
  have ok : Γ.Δ.pass (r.getD (⟨0, 0⟩, 0)).1 ∨ (r.getD (⟨0, 0⟩, 0)).1 = ⟨0, 0⟩ := by
    cases r with
    | none => exact .inr rfl
    | some a => exact .inl (ok a rfl)
  generalize r.getD (⟨0, 0⟩, 0) = x at ok
  obtain ⟨e, s, _, rho, K⟩ := x
  refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun A _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun z _ => ⟨e, ok, rfl, rfl, fun i => ⟨?_, fun j => ?_⟩⟩
  · exact congrArg Vault.key (v _)
  · simp only [v, dealt, min_comm i j, max_comm i j]
theorem hands : Hands := fun Γ S D _ _ => ⟨dealer_hands (begins Γ S) (vault := (·.1.1.1.2.2)) (fun _ => rfl) .., dealer_hands (D.begins S) (vault := (·.1.1.1.1.2.2)) (fun _ => rfl) ..⟩

end Glaze.Game.Joined.Pinned
