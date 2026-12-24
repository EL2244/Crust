import Refine.GlazeNamed.Proof.Carried.StartArg
import Refine.GlazeNamed.Proof.Carried.Early.Base
import Refine.GlazeNamed.Proof.Game.Prove
import Refine.Glaze.Proof.Honest.Read
import Refine.Glaze.Proof.History.Requests
/-! # The prover on a table, and wiped blocks -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {α β γ : Type}

section
variable {Q : Type} {A : Q → Type}
/-- The program draws values of the type γ alone. -/
def Only (γ : Type) : Prog Q A α → Prop
  | .ret _ => True | .draw (β := δ) _ k => γ = δ ∧ ∀ b, Only γ (k b) | .ask _ k => ∀ r, Only γ (k r)
theorem still_fed (v : ℕ → γ) (p : Prog Q A α) (h : Only γ p) (n : ℕ) : Common.NoDraw (feed v p n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => rw [feed, dif_pos h.1]; exact ih _ (h.2 _) _
  | ask x k ih => exact fun r => ih r (h r) n
theorem only_still {p : Prog Q A α} (h : Common.NoDraw p) : Only γ p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem only_bind {p : Prog Q A α} {f : α → Prog Q A β} (h : Only γ p) (hf : ∀ a, Only γ (f a)) : Only γ (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact fun r => ih r (h r)
theorem only_sample (p : PMF γ) : Only γ (sample p : Prog Q A γ) := ⟨rfl, fun _ => trivial⟩
end
theorem still_work (t : Start Y.G) (q v) : ∀ tries n, Common.NoDraw (work t q v tries n)
  | 0, _ => trivial
  | tries + 1, n => by
    rw [work]
    refine noDraw_bind (still_ora _) fun w => ?_
    split
    · trivial
    · exact still_work t q v tries _
attribute [local irreducible] Only work Common.NoDraw
theorem only_prove (m : Glaze.Game.Made) (id i) (s : FullClaim Y.G) (r) : Only (Fin (2 ^ 63)) (m.prove id i s r) := by
  unfold Made.prove
  dsimp only
  split
  · cases m.block _ with
    | none => exact only_still (still_pure _)
    | some z =>
      refine only_bind ?_ fun _ => only_still (still_pure _)
      unfold Sealed.prove
      refine only_bind (only_still (still_ora (.mix _))) fun _ => only_bind (only_still (still_ora (.points ..))) fun _ => ?_
      exact only_bind (only_sample _) fun _ => only_bind (only_still (still_work ..)) fun _ => only_still (still_pure _)
  · exact only_still (still_pure _)
attribute [local irreducible] Made.prove
theorem ev₂_prove (g : Y.Tables) (i u os) (r : Root Y.G) (s : FullClaim Y.G) (radius) (k : Glaze.Game.Kept × Option Opening) (z) {m o}
    (hm : k.1.2 r.1 = some m) (ho : fixed (argued g) (feed (fun _ => u.start) (m.prove r.1 i s radius) 0) = .pure o) :
    ev₂ g i u os (ask₂ (.prove r s radius)) k z = .pure ((o.isSome, k.1, o), z) := by
  rw [ev₂, ask₂, Common.serve_call]
  show ev g i (Streams.raised Y.N (feed _ (_ <$> Option.elim (k.1.2 r.1) _ _) 0)) z = _
  rw [hm, Option.elim_some, feed_map, feed_proving, raised_map, ev_map, ev_proving, ho, PMF.pure_map, PMF.pure_map]

variable {g : Y.Tables} {H : Hash} {B : Order Y.G} {i : Party Y.ρ} {S : Finset (Party Y.ρ)} {t : Notes Y}
theorem mapIdx_out [Inhabited α] (l : List α) (P : ℕ → Prop) [DecidablePred P] (d : α) {n : ℕ} (h : ¬ P n) :
    (l.mapIdx fun k x => if P k then d else x)[n]! = l[n]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, if_neg h]
  cases l[n]? <;> rfl
/-- A block that was proved or used is wiped. -/
theorem Live.wiped {st : Y.S.State} {id h r m p} (L : Live g H i S B t st id h r m p) {Γ : Setting} (hK : Γ.perBlock = B.K) {b}
    (hb : p.state[b]! matches .proved .. | .used) : Live g H i S B t st id h r m (p.wipe Γ b) := by
  refine ⟨L.named, ⟨List.length_mapIdx.trans L.lengths.1, List.length_mapIdx.trans L.lengths.2.1, List.length_mapIdx.trans L.lengths.2.2.1,
    (List.length_set ..).trans L.lengths.2.2.2.1, L.lengths.2.2.2.2⟩, L.own, L.paths, L.lines, ?_, L.sent, L.tag, L.early, L.retired,
    fun b' hb' => ?_⟩
  · have := L.link
    show Linked (p.wipe Γ b) r p.link
    cases e : p.link <;> rw [e] at this <;> exact this
  have := L.stages b' hb'
  show AtStage g H i B _ _ id r _ _ m _ _ _ b' p.state[b']! _
  by_cases e : b = b'
  · subst e
    revert this hb
    cases p.state[b]! <;> cases h.stage b <;> first | exact fun _ a => a | exact fun a => (Bool.false_ne_true a).elim
  have out (k) (hk : k < B.K) : ¬ (b * Γ.perBlock ≤ b' * B.K + k ∧ b' * B.K + k < (b + 1) * Γ.perBlock) := by
    rw [hK]
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne e with c | c <;> nlinarith
  have Q {κ} (a : Stored g i B κ p id r st.1.2 m b') : Stored g i B κ (p.wipe Γ b) id r st.1.2 m b' := by
    obtain ⟨⟨seed, f, a1, a2⟩, a3⟩ := a
    refine ⟨⟨seed, f, Eq.trans (by simp [Pool.wipe, List.getElem!_eq_getElem?_getD, e]) a1, a2⟩, fun k hk => ?_⟩
    have := a3 k hk
    have o {α : Type} [Inhabited α] (l : List α) (d : α) :=
      mapIdx_out l (fun k => b * Γ.perBlock ≤ k ∧ k < (b + 1) * Γ.perBlock) d (out k hk)
    dsimp only [Pool.wipe]
    rw [o, o, o]
    exact this
  revert this
  cases p.state[b']! <;> cases h.stage b' <;> first | exact Q | exact fun a => ⟨Q a.1, a.2⟩ | exact fun a => a

end Refine.Glaze.Play
