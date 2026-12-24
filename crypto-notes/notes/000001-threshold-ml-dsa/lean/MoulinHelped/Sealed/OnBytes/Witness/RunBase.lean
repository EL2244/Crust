import MoulinHelped.Sealed.OnBytes.Witness.RunPlan
import MoulinHelped.Witness.Runs.WaveLock
import MoulinHelped.Witness.Runs.Load
import MoulinHelped.Witness.Fast.VerKeeper
import MoulinHelped.Witness.Fast.VerField
import MoulinHelped.Witness.Fast.VerWave
/-! # Programs at a fixed table, and the values of four rounds -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out In Batch Phase hear send asked answered proceed share holding)
open MoulinHelped.Witness (servedW servedLog EveryL)
open MoulinHelped.Fast.Witness (zeroPick chOf_zero chOf pickAt)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {t : Task G} {i : Party G} {x : OutputShares}

theorem eval_mem {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (p : Prog Z W α) : eval g p ∈ (fixed g p).support := by
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw q k ih => exact (PMF.mem_support_bind_iff ..).2 ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem eval_mapM {Z : Type} {W : Z → Type} (g : (z : Z) → W z) (f : α → Prog Z W β) (l : List α) : eval g (l.mapM f) = l.map fun a => eval g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, eval_bind, eval_bind, ih]; rfl
section
variable {O Q : Type} {R : Q → Type} (n : (x : Need G) → x.Ans) (t : Task G) (late : Bool) (a : Run G O O Q R β)
theorem eval_send (s k) : eval n (send t late a (.send s k)) = ((.sent (s.body a.own), if a.party ∈ s.echo then
    fun j => n (.tag t j late a.transcript.past ((s.body a.own).entry j)) else 0), { a with wait := some k, log := (s, s.body a.own) :: a.log }) := by
  unfold send; dsimp only; split_ifs
  · rw [eval_bind, eval_each]; rfl
  · rfl
theorem eval_asked (p : PostCommit G β) : eval n ((asked p).via fun z => call (Need.ora z)) = (Witness.servedW (fun z => n (.ora z)) p).2 := by
  rw [eval_via]
  induction p with
  | ask x k ih => rw [asked, eval_bind, ih, Witness.servedW]; cases x <;> rfl
  | _ => rfl
end
theorem served_same (g) {P} {p : PostCommit G β} (h : EveryL P MoulinHelped.Witness.Served p) : (servedLog g p).2 = (servedW g p).2 := by
  induction p with
  | ask x k ih => cases x <;> first | exact ih _ (h.2 _) | exact h.1.elim
  | _ => rfl
/-- The run of party i after its deal. -/
def dealt (t : Task G) (T : Table G) (i : Party G) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) : Batch G :=
  ⟨i, ⟨t, [{}]⟩, ⟨fun j => (T i j, T j i), 0, 0⟩, [(s, s.body ⟨fun j => (T i j, T j i), 0, 0⟩)], some k, none⟩
attribute [local irreducible] Plan.party Task.plan in
theorem eval_start (n : (x : Need G) → x.Ans) {l} (adm : Admits i l t) {T : Table G} (hT : ∀ j, n (.stream t j true) = T i j ∧ n (.stream t j false) = T j i)
    {s k K₀} (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send s k) : (eval n (Sessions.begin t i l {})).1.1 = .sent (s.body (dealt t T i s k).own) ∧
      (eval n (Sessions.begin t i l {})).2 = { batch := some (dealt t T i s k) } := by
  unfold Sessions.begin
  rw [if_pos ⟨rfl, adm⟩, eval_bind, e]
  dsimp only
  generalize hk : eval n (each G.n _) = ks
  obtain rfl : ks = fun j => (T i j, T j i) := by
    rw [← hk, eval_each]; funext j; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, (hT j).1, (hT j).2]
  rw [e', eval_bind, eval_send, eval_pure]
  exact ⟨rfl, rfl⟩
abbrev Next (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
def blank (p : PostCommit G Unit) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> p
theorem asked_blank (g : Oracles) (p : PostCommit G Unit) : eval g (asked (blank p)) = blank (eval g (asked p)) := by
  induction p with
  | ask z k ih =>
    rw [asked, eval_bind, ← ih]
    exact eval_bind g (answered z) fun y => asked (blank (k y))
  | _ => rfl
theorem cut_zero (n) : cut n (0 : Vals) = 0 := funext fun k => by simp [cut]
theorem sum_true {s : Finset (Party G)} {n} {z : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, z j + y = 0) (hy : cut n y = y) :
    ∑ j ∈ s, leaves s n false j (z j) + y = 0 := by
  have e (j) : leaves s n false j (z j) = cutL n (z j) := by simp [leaves, cutL_apply]
  simp only [e]
  rw [← hy, ← cutL_apply, ← map_sum, ← map_add, h, map_zero]
theorem verdict_true {s : Finset (Party G)} {n} {z : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, z j + y = 0) (hi : i ∈ s) (k) (own : Owns s n i k) :
    (cut n (∑ j ∈ s, leaves s n true j (z j) + y) k).2 + (z i k).2 = 0 := by
  have e (j) (m : j ∈ s.erase i) : (leaves s n true j (z j) k).2 = (z j k).2 := by
    have : ¬ Owns s n j k := fun u => ne_of_mem_erase m
      ((List.idxOf_inj ((mem_sort _).2 (mem_of_mem_erase m))).1 (u.2.symm.trans own.2))
    simp [leaves, cut, own.1, this]
  have := congrArg (fun v : Vals => (v k).2) h
  simp only [Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum, Pi.zero_apply, Prod.snd_zero] at this
  simp only [cut, if_pos own.1, Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum]
  rw [← add_sum_erase _ _ hi] at this ⊢
  rw [sum_congr rfl e, show (leaves s n true i (z i) k).2 = 0 by simp [leaves, cut, own]]
  linear_combination this
theorem asked_first (g : Oracles) (p : ReadyBatch) (m) : ∃ mu, eval g (asked (fastSigning t i p [0] m)) =
    .send (sentW p.A [0] (p.on [0])) fun r _ => shortGv t i p [0] mu r.sum := by
  rw [short_eq]; exact ⟨_, (eval_bind ..).trans rfl⟩
attribute [local irreducible] pickOffset least in
theorem asked_second {g : Oracles} (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (p : ReadyBatch) (mu w) : eval g (asked (shortGv t i p [0] mu w)) =
    .send (sentGv t p.maskedKey zeroPick [0] [0] w) fun r _ => shortAcc t i zeroPick [0] r.sum := by
  have c := chOf_zero g hH t.row p.A mu p w
  have l : [0].filter (zeroPick · ≠ none) = [0] := List.filter_cons_of_pos (by simp [zeroPick])
  rw [shortGv, asked, eval_bind, show eval g (answered (.offsets t.row p.A mu (tildes p [0] w))) = pickAt g t.row p.A mu (tildes p [0] w) from eval_map ..]
  generalize pickAt g t.row p.A mu (tildes p [0] w) = pick at c
  change eval g (asked (let live := [0].filter (chOf pick · ≠ none)
    if live ≠ [] then .send (sentGv t p.maskedKey (chOf pick) [0] live w) fun r _ => shortAcc t i (chOf pick) live r.sum else .fail)) = _
  rw [c]; dsimp only; rw [l, if_pos (List.cons_ne_nil _ _)]; rfl
theorem parts_cancel {L : OutputShares → Vals} (hL : IsLinearMap Twin L) {s : Finset (Party G)} {τ : Party G → Vals} {y : Vals} (h : ∑ j ∈ s, τ j + y = 0) :
    ∑ j ∈ s, L (Pi.single .part (τ j)) + L (Pi.single .part y) = 0 := by
  let φ : Vals →+ Vals := (hL.mk' L).toAddMonoidHom.comp (AddMonoidHom.single (fun _ : Output => Vals) .part)
  show ∑ j ∈ s, φ (τ j) + φ y = 0
  rw [← map_sum, ← map_add, h, map_zero]
theorem acc_part (j c live y) (hg : x .macKeys = 0) : ((sentAcc t i c live y).body x).sum = ((sentAcc t j c live y).body (Pi.single .part (x .part))).sum := by
  simp only [sentAcc, briefSent_sum]
  exact rows_congr fun τ _ => by rw [fieldAcc_congr t c live y τ (o' := Pi.single .part (x .part)) ⟨hg.trans (by simp), by simp⟩]
theorem shut_part (v y) (hg : x .macKeys = 0) (hn : x (.nonce 0) = 0) :
    ((sentShut t i zeroPick [0] v y).body x).sum = Brief.rows [0] (1280, 0) (shutter t [0] y (Pi.single .part (x .part))) := by
  simp only [sentShut, briefSent_sum]
  refine rows_congr fun τ hτ => ?_
  obtain rfl := List.mem_singleton.1 hτ
  have : lifted ((zeroPick 0).getD 0) 0 x = 0 := by
    rw [show (zeroPick 0).getD 0 = 0 from rfl, lifted_congr 0 0 (o' := 0) fun k => by rw [hn, Fast.Witness.scale_chal_zero, Fast.Witness.scale_chal_zero]; rfl]
    exact lifted_zero _ _ ⟨rfl, rfl⟩
  rw [fieldShut_eq, this, zero_add, shutter_congr t [0] y 0 (o' := Pi.single .part (x .part)) ⟨hg.trans (by simp), by simp⟩]
end MoulinHelped.Sealed.OnBytes.Run
