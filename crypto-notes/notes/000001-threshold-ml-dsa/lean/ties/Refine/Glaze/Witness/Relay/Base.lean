import Refine.Glaze.Witness.Relay.Rounds
import Refine.Glaze.Witness.Relay.Draws
import Refine.Glaze.Witness.Relay.Guard
import Refine.Glaze.Witness.Relay.Proves
import Refine.Glaze.Proof.Untailed.Ends
import Refine.Glaze.Proof.Honest
import Refine.Glaze.Proof.Parts.Latent
import Refine.Glaze.Proof.Parts.Score
import Refine.Glaze.Proof.Rotation
import Refine.Glaze.Witness.Carried.Hash
/-! # The run as a session of the text -/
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
namespace Relay
open Reach (row Y₀ table)
abbrev Y₁ : Setup := { Y₀ with L := 43568, Qr := 8 }
variable (o : Out) (w : Twist .spec) (z : Sealed)
def table₁ : Y₁.Tables
  | .inl y => table o w z (.inl y)
  | .inr (.commit ..) => fun n : Fin 43568 => tapeAt n
  | .inr (.pool a b c d) => table o w z (.inr (.pool a b c d)) | .inr (.salt a b c) => table o w z (.inr (.salt a b c))
  | .inr (.score a b) => table o w z (.inr (.score a b)) | .inr (.start a b c) => table o w z (.inr (.start a b c))
  | .inr (.block a b) => table o w z (.inr (.block a b))
theorem drawn₁ (hw : w ∈ Rotation.spec.twist.support) (hz : z ∈ (sealing 0).support) : Y₁.Drawn (table₁ o w z) := by
  have h := Reach.drawn (o := o) hw hz
  rintro (y | y)
  · exact h (.inl y)
  · cases y
    case commit => exact Reach.mem_unif (α := Fin 43568 → Fin 256) _
    case pool a b c d => exact h (.inr (.pool a b c d))
    case salt a b c => exact h (.inr (.salt a b c))
    case score a b => exact h (.inr (.score a b))
    case start a b c => exact h (.inr (.start a b c))
    case block a b => exact h (.inr (.block a b))
/-- The key zero under the matrix zero. -/
def key₀ : Public := (0, Common.image 0 (Deal.secret (ρ := row) ⟨0, 0⟩))
def pairs₈ (a b : Party row) : B32 := fun _ => Fin.ofNat 256 (a.val + b.val + 1)
def dl (i : Party row) : Public × Ledger Y₁.G × Vault Y₁.G := dealt (Γ := Y₁.G) key₀ ⟨0, 0⟩ pairs₈ i
theorem share_zero (i : Party row) : (dl i).2.2.key.share Finset.univ i = 0 := by simp [dl, dealt, Deal.share, Deal.heldBy]
theorem all_sign (i : Party row) (_ : i ∈ Finset.univ) : HasSigner (Y := Y₁) i Finset.univ := ⟨Finset.notMem_empty _, Finset.mem_univ _, rfl, trivial⟩
def at8 (j : ℕ) : Party row := Fin.ofNat 8 j
theorem at8_val (i : Party row) : at8 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
abbrev set₈ : List ℕ := across (G := Y₁.G) Finset.univ (·.val)
theorem mem_set {j} (h : j ∈ set₈) : ∃ i : Party row, j = i.val := let ⟨i, _, e⟩ := mem_across.1 h; ⟨i, e.symm⟩
theorem set_mem (i : Party row) : i.val ∈ set₈ := mem_across.2 ⟨i, Finset.mem_univ _, rfl⟩

/-! ## One family of outside functions -/
section
variable (X : Outer) (tail : Party row → Flow)
def whose (y : Bytes) : Party row := (anyOf fun i : Party row => ∃ a : B32, y = Glaze.strings [str a, str (0 : B32), two i, two 0]).getD 0
theorem whose_at (a : B32) (i : Party row) : whose (Glaze.strings [str a, str (0 : B32), two i, two 0]) = i := by
  unfold whose
  rcases e : anyOf _ with _ | j
  · exact (anyOf_none e i ⟨a, rfl⟩).elim
  obtain ⟨b, e⟩ := anyOf_some e
  have := Reader.parts e (by simp [two, le_length]) (by simp [two, le_length])
  simp only [List.cons.injEq, and_true, true_and] at this
  exact (Reader.party_same (G := Y₁.G) (by decide) this.2).symm
def spliced (f : Flow) (y : Bytes) : Flow := fun n => if 43568 ≤ n then f n else X.H "glaze/commit" y n
def bare (i : Party row) : Outside := { programsFor (Y := Y₁) X (dl i) i Finset.univ fun _ => 0 with H := X.H }
theorem programs_eq (i f) : programsFor (Y := Y₁) X (dl i) i Finset.univ f = withCommit (bare X i) (spliced X f) := by
  simp only [programsFor, withCommit, bare]
  congr 1
  funext l y j
  by_cases c : l = "glaze/commit" <;> simp [c, spliced]
/-- The prover refuses a proof that is long or that the verifier refuses. -/
def sifted (O : Outside) : Outside := { O with
  prove := fun st x r s s' => (O.prove st x r s s').map (·.filter fun π => π.length < 2 ^ 30 ∧ O.verify st π ≠ some false) }
def common : Outside := sifted (withCommit (bare X 0) fun y => spliced X (tail (whose y)) y)
abbrev Γ₀ : Setting := Y₁.numbers X key₀
theorem common_eq (i) : { common X tail with nonce := (bare X i).nonce } = sifted (withCommit (bare X i) fun y => spliced X (tail (whose y)) y) := by
  simp only [common, sifted, withCommit, bare, programsFor, dl, dealt]
theorem step_plain (i f Γ κ) (σ : Signer) (x : Request) (n : ¬ (x matches .commit _ | .prove _)) (seed) :
    σ.step (programsFor (Y := Y₁) X (dl i) i Finset.univ f) Γ κ (x.call seed) = σ.step { common X tail with nonce := (bare X i).nonce } Γ κ (x.call seed) := by
  rw [programs_eq, step_other _ _ _ _ _ _ fun c => n (by cases x <;> first | rfl | cases c), common_eq, ← step_other (bare X i) (fun y => spliced X (tail (whose y)) y) _ _ _ _
    fun c => n (by cases x <;> first | rfl | cases c)]
  generalize withCommit _ _ = O
  cases x
  case prove => exact (n rfl).elim
  all_goals rfl
theorem step_commit (i : Party row) (Γ) {κ : Key} (hκ : κ.id = i) (σ : Signer) (seed : B32) :
    σ.step (programsFor (Y := Y₁) X (dl i) i Finset.univ (tail i)) Γ κ (.commit (str (0 : B32) ++ two 0) (str seed)) =
      σ.step { common X tail with nonce := (bare X i).nonce } Γ κ (.commit (str (0 : B32) ++ two 0) (str seed)) := by
  have hd := Honest.head_app (f := fun id b => pure (id, b)) (s := []) (b := 0) (str_length (0 : B32)) (by norm_num) rfl
  rw [List.append_nil] at hd
  rw [programs_eq, common_eq]
  refine congrArg σ.onPool (funext fun p => congrArg (Run.keep p) ?_)
  unfold Pool.commit
  rw [hd]
  simp only [Honest.lift_bind, hκ]
  rw [show stream (sifted (withCommit (bare X i) fun y => spliced X (tail (whose y)) y)).H "glaze/commit" [str seed, str (0 : B32), two i, two 0] =
    spliced X (tail i) (Glaze.strings [str seed, str (0 : B32), two i, two 0]) from congrArg (fun j => spliced X (tail j) _) (whose_at seed i)]
  rfl
theorem step_prove {O : Outside} {Γ κ} {σ : Signer} {p m seed k sent drawn bd pick t} (hp : σ.pool = some p) (c : p.called Γ m = .ok (0, k, sent, drawn, bd))
    (h1 : bd.picks[k]! = some pick) (ht : p.toss = some t)
    (h : ∀ values st, O.leaf (context p.id κ.id 0) p.seeds[0]! (κ.before p.fixed[0 * Γ.perBlock + k]! p.coins[0 * Γ.perBlock + k]!) = some (some values) →
      p.statement O Γ t κ.id 0 k pick.c bd.content bd.scores[k]! (p.coins[0 * Γ.perBlock + k]!.link t.lambda) p.digests[0]! values = some st →
      ∃ π, O.prove st (κ.before p.fixed[0 * Γ.perBlock + k]! p.coins[0 * Γ.perBlock + k]!) ((drawn[k]!.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32).toNat
        p.seeds[0]! seed = some (some π) ∧ π.length < 2 ^ 30 ∧ O.verify st π = some true) :
    σ.step O Γ κ (.prove m seed) = σ.step (sifted O) Γ κ (.prove m seed) := by
  simp only [Signer.step, Signer.onPool, hp, Pool.prove, c]
  suffices e : p.openLeaf O Γ κ 0 k drawn[k]!.1.rho bd sent seed = p.openLeaf (sifted O) Γ κ 0 k drawn[k]!.1.rho bd sent seed by rw [e]
  unfold Pool.openLeaf
  simp only [h1, ht, orElse, Option.elim_some, Honest.lift_bind, show (sifted O).leaf = O.leaf from rfl,
    show ∀ a b c d e u v w x y z, p.statement (sifted O) a b c d e u v w x y z = p.statement O a b c d e u v w x y z from
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl]
  congr 1; funext _
  revert h
  rcases O.leaf _ _ _ with _ | _ | values <;> intro h
  · rfl
  · rfl
  have cb {α β : Type} (a : α) (e) (u : α → Run β) : (Run.call (some (some a)) e >>= u) = u a := rfl
  replace h := h values
  simp only [cb]
  revert h
  rcases p.statement _ _ _ _ _ _ _ _ _ _ _ _ with _ | st <;> intro h
  · rfl
  obtain ⟨π, a, b, v⟩ := h st rfl rfl
  show (Run.call (O.prove _ _ _ _ _) _ >>= _) = (Run.call (Option.map _ (O.prove _ _ _ _ _)) _ >>= _)
  rw [a, Option.map_some, Option.filter_some, if_pos (decide_eq_true ⟨b, by rw [v]; nofun⟩)]
  rfl
/-- The ranges of the crate, with any tag of a rotation. -/
def loose : Ranges := { ranges with rotation := fun r => ranges.rotation { r with tag := [] } }
theorem key_in (i : Party row) : Nonce.KeyIn 5 6 ⟨polys (Y₁.Δ.rest (dl i).2.2.key Finset.univ i), 1, 0, 0, v₁, v₂, v₂⟩ := by
  have e : Y₁.Δ.rest (dl i).2.2.key Finset.univ i = 0 := by
    have := share_zero i
    simp only [dl, dealt] at this
    simp only [Dealer.rest, dl, dealt, held_twice (Y := Y₁), this]; exact sub_zero _
  have z (j : ℕ) : sq (polys 0)[j]!.toList = 0 := by
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    by_cases c : j < 11
    · rw [polys, getElem!_pos _ _ (by simpa using c), List.getElem_ofFn, Vector.toList_ofFn] at hu
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hu
      simp [Spec.poly, Spec.flat]
    · rw [getElem!_neg _ _ (by simpa [polys] using c)] at hu
      rw [List.eq_of_mem_replicate (show u ∈ List.replicate 256 0 from hu)]; rfl
  have y : sq (0 : R).toList = 0 := List.sum_eq_zero fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    rw [List.eq_of_mem_replicate (show u ∈ List.replicate 256 0 from hu)]; rfl
  rw [e]
  refine ⟨by simp [polys], by norm_num, by decide +kernel, by decide +kernel, fun j _ => ?_, ?_, ?_, ?_, .inl rfl⟩ <;> simp only [z, y] <;> simp
theorem keep {α : Type} {P : α → Bool} {x : Option (Option α)} {y} (h : y ∈ (x.map (·.filter P)).join) : P y := by
  rcases x with _ | _ | a
  · cases h
  · cases h
  exact (Option.filter_eq_some_iff.1 (show Option.filter P (some a) = some y from h)).2
theorem shaped (X : Outer) (i : Party row) : Shaped { common (guarded X) tail with nonce := (bare (guarded X) i).nonce } (Γ₀ (guarded X)) loose := by
  rw [common_eq]
  refine ⟨fun f i x hx => (fixes.2 f i x (by simpa only [sifted, withCommit, bare, programsFor] using hx)).1, fun x h => h.2.2, fun s i k x hx => ?_, fun r _ x hx => Option.some.inj hx ▸ matrix_length _ _,
    fun x s r f i h1 h2 y e => ?_, fun x h => ⟨h.1, by have := h.2; rw [abs_lt]; omega⟩, fun x f j h y e => ?_, fun kc x h1 h2 => ?_,
    fun θ f i h y e => (dithers.2 θ f i h y e).1, fun mu x t y e => of_decide_eq_true (Option.filter_eq_some_iff.1 e).2,
    fun c s x y h => of_decide_eq_true (keep (P := fun v : List F => decide (v.length = 1035)) h), fun st x r s s' y h =>
      (of_decide_eq_true (keep (P := fun π : Bytes => decide (π.length < 2 ^ 30 ∧ X.verify X.H st π ≠ some false)) h)).1⟩
  · obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨a, b, c, d, -, u⟩ := expand_range (H := fun l _ => X.H l (Glaze.strings [s, eight i, eight k])) (s := .replicate 64 0) (i := i) (k := k)
      List.length_replicate (congrArg (Option.map _) e)
    exact ⟨a, b, c, d, by norm_num, u⟩
  · cases e; exact (drawsLatent.2 x s { r with tag := [] } f i h1 h2).1
  · obtain ⟨-, a, b, -, -, -, c, d⟩ := Nonce.yields _ _ _ _ 8184 10 x f j (key_in i) (by norm_num) h y e
    exact ⟨a, b, c, d⟩
  · refine (padded_range (b := row.b) (by rw [Reach.row_b]; norm_num) (by rw [Reach.row_b]; norm_num) (by decide +kernel) (by decide +kernel) h1 h2).trans_lt (by norm_num)
end
end Relay

end Refine.Glaze.Play
