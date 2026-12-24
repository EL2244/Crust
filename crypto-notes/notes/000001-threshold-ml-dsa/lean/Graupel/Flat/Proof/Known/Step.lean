import Graupel.Flat.Proof.Floods.Ask
import Graupel.Flat.Proof.Known.Law
import Graupel.Flat.Proof.Known.Tied
/-! # Flat Graupel: each ideal sum has the law of the reply that the layer toSigner forms over the ideal signer -/
noncomputable section
namespace Graupel.Flat.Known
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Up.Sums (summed_wide rest_pos)
open Graupel.Flat.Signer (Named Try)
open Graupel.Flat.Sums (Tries Ready below calling steerAt matricesAt)
open Graupel.Flat.Asks (wValues kValues vValues lValues zValues lastReply)
open scoped ENNReal
variable {E : Evaluator} {K : Caps} {T : ℕ} {C : Finset Party} (name : Published → Digest) {g : (z : Top) → z.Ans} {d : Dealt}
  {t : Tries (Vec 5 Fq)} {u : Signer.Tries Named Try} (s : Tied g d t u) {τ : Name} {h : Sums.Kept (Vec 5 Fq)} {μ : Bytes}
  {W : Rounded} {r : Report} {o : Pick}
include s

theorem shown_le {x b A} (a : Ready E K T C d.table x t b) (pos : 0 < #(x.signers \ C))
    (f : Ideal K.bits #(x.signers \ C) .w A (Sums.known C x.signers d.z .w (wValues E C d x b.2)) (d.plainW b.2 x.k))
    (F : Vec 6 Fq → Vec 5 Fq → ℝ≥0∞) (F')
    (go : ∀ w y u, Tied g d (t.after x b y) u → F w y ≤ F' (w, ()) (inside d, u, ())) :
    avg A (fun y => F (Common.image d.table.A (halved y)) (modq (halved y).1)) ≤
      val (boxed K name g) F' ((calling E C d.table d.z).shown x b.2) (inside d, u, ()) := by
  refine (Ideal.w pos (c := scaledNonce (nonce (d.clear b.2).1 x.k)) f fun y e => F (d.table.A.app y + e) y).trans_le ?_
  refine le_of_le_of_eq ?_ ((congrArg (val _ _ · _) (dif_pos (summed_wide pos))).trans ((val_bind ..).trans (val_sample ..))).symm
  refine Hyb.avg_mono _ fun v => le_of_le_of_eq ?_ ((val_map ..).trans (box_fix K name g (b := (b.1, d.clear b.2))
    (by rw [s.blocks, List.getElem?_map, a.1]; rfl) (by exact s.at a.2.1) (by exact s.used ▸ ⟨a.2.2.1, a.2.2.2.1⟩) _)).symm
  refine Hyb.avg_mono _ fun y => ?_
  rw [← add_assoc]; exact go _ _ _ (s.after x b y)
theorem keyed_le {k msg A} (e : t.stage τ = .fixed h) (pos : 0 < #(h.x.signers \ C)) (f : Ideal K.bits #(h.x.signers \ C) .key A
      (Sums.known C h.x.signers d.z .key (kValues E C d h.x h.α)) (d.plainKey h.α h.x.k)) (F : KeyShare → ℝ≥0∞) (F')
    (go : ∀ y u, Tied g d (t.put τ (.opened h (muOf (shakeAt g) d.table.pk msg) W)) u → F y ≤ F' y (inside d, u, ())) :
    avg A (fun y => F fun i => y i) ≤
      val (boxed K name g) F' ((calling E C d.table d.z).keyed (bare h) k msg W) (inside d, u, ()) := by
  obtain ⟨rfl, y, hy, a⟩ := s.at e
  refine (Ideal.key pos f F).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun _ => go _ _ (s.put ⟨rfl, y, hy, rfl⟩)) ?_)
  exact ((val_bind ..).trans ((box_opens K name g a ..).trans ((val_map ..).trans (val_sample ..)))).symm
theorem box_told (e : t.stage τ = .opened h μ W) (f : r.Formed) (p : steerAt g d.table μ W r = some o) :
    ∃ u', Tied g d (t.put τ (.told h μ r o)) u' ∧ ∀ fin, val (boxed K name g) fin (below (.use (.tell h.x.τ r))) (inside d, u, ()) =
      fin (some (d.armed h.α h.x.k o.2).v) (inside d, u', ()) := by
  obtain ⟨rfl, y, hy, a⟩ := s.at e
  have v : (heldAt d (tryOf d h y) o).2.1 = d.armed h.α h.x.k o.2 := rfl
  exact ⟨_, s.put ⟨rfl, y, W, hy, rfl⟩, v ▸ box_tell K name g a f p⟩
theorem told_le {k A} (e : t.stage τ = .opened h μ W) (formed : r.Formed) (p : steerAt g d.table μ W r = some o)
    (pos : 0 < #(h.x.signers \ C)) (f : Ideal K.bits #(h.x.signers \ C) .value A
      (Sums.known C h.x.signers d.z .value (vValues E C d h.x h.α o.2)) (d.plainValue h.α h.x.k o.2)) (F : ValueShare → ℝ≥0∞) (F')
    (go : ∀ y u, Tied g d (t.put τ (.told h μ r o)) u → F y ≤ F' y (inside d, u, ())) :
    avg A (fun y => F (y 0)) ≤ val (boxed K name g) F' ((calling E C d.table d.z).told (bare h) k r o) (inside d, u, ()) := by
  obtain ⟨u', s', a⟩ := box_told (K := K) name s e formed p
  refine (Ideal.value pos f F).trans_le (le_of_le_of_eq (Hyb.avg_mono _ fun _ => go _ _ s') ?_)
  exact ((val_bind ..).trans ((a _).trans ((val_map ..).trans (val_sample ..)))).symm
theorem closed_le {m : Mark} {agreed : Prop} {A A'} (e : t.stage τ = .told h μ m.report m.pick)
    (mark : agreed → m.μ = μ ∧ m.streams = h.α ∧ m.lock.attempt = τ.2) (pos : 0 < #(h.x.signers \ C)) :
    let B := matricesAt g h.x.τ h.id m.pick.1 m.report m.value
    Ideal K.bits #(h.x.signers \ C) .lock A (Sums.known C h.x.signers d.z .lock
      (lValues E C d h.x h.α B m.pick.2 m.report m.value)) (d.plainLock h.α h.x.k #h.x.signers B m.pick.2 m.report m.value) →
    Ideal K.bits #(h.x.signers \ C) .response A' (Sums.known C h.x.signers d.z .response (zValues E C d h.x h.α m.pick.2))
      (d.plainZ h.α h.x.k m.pick.2) → ∀ (F : LockShare × ResponseShare → ℝ≥0∞) F',
    (∀ y u, Tied g d (t.shut τ m agreed) u → F y ≤ F' y (inside d, u, ())) →
    (avg (if agreed then A else .pure 0) fun f => avg A' fun z => F (lastReply h f z)) ≤
      val (boxed K name g) F' ((calling E C d.table d.z).closed (bare h) m agreed) (inside d, u, ()) := by
  intro B f f' F F' go
  obtain ⟨rfl, y, W, hy, a⟩ := s.at e
  have w := And.intro (rest_pos pos) (split_pos pos)
  let x (v : Fin 1408 → ℝ) (v' : Vec 5 ℝ) : Signer.Close :=
    ⟨h.x.τ, m.value, agreed, #h.x.signers, _, _, w, fun π => v (π.castLE (lockLength_le _)), v'⟩
  let b := toldTry d (openedTry g d (tryOf d h y) μ W) m.report m.pick
  let k := heldAt d (tryOf d h y) m.pick
  let spread (l : Fin (lockLength #h.x.signers) → Lock.Symbol) : LockShare := fun π =>
    if c : π.val < lockLength #h.x.signers then l ⟨π, c⟩ else 0
  let G (l : Fin (lockLength #h.x.signers) → Lock.Symbol) := avg A' fun z => F (spread l, fun i => (2 ^ 8 * (h.y i).val : ℕ) + z i)
  have lock : (avg (if agreed then A else .pure 0) fun f => avg A' fun z => F (lastReply h f z)) = avg (Sums.known C h.x.signers d.z
      .lock (lValues E C d h.x h.α B m.pick.2 m.report m.value)) fun v => avg (symbols K g d (x v 0) b k) G := by
    refine Eq.trans (congrArg _ (funext fun f => show _ = G fun π => f (π.castLE (lockLength_le _)) from rfl)) ?_
    by_cases n : agreed
    · rw [if_pos n]
      refine (Ideal.lock pos f (lockLength_le _) G).trans (congrArg _ (funext fun v => congrArg (avg · G) ?_))
      refine Eq.trans (congrArg _ (funext fun π => congrArg (fun c => (wrappedDraw _ _ c).map _) ?_)) (if_pos n).symm
      exact add_sub_assoc ..
    · rw [if_neg n, avg_pure]
      refine ((Hyb.avg_const ..).symm.trans (congrArg _ (funext fun v => ?_)))
      exact ((congrArg (avg · G) (if_neg n)).trans ((avg_pure ..).trans (congrArg G (funext fun _ => Int.cast_zero.symm)))).symm
  refine lock.trans_le (le_of_le_of_eq ?_ ((congrArg (val _ _ · _) (dif_pos w)).trans ((Sums.yields_matrices
    ((reads_below K name g).yields _ _) _ _ _ _ _ _).trans ((val_bind ..).trans (val_sample ..)))).symm)
  refine Hyb.avg_mono _ fun v => le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm
  refine (congrArg _ (funext fun l => Ideal.response pos f' h.y fun z => F (spread l, z))).trans_le ((Hyb.avg_comm ..).trans_le ?_)
  refine Hyb.avg_mono _ fun v' => le_of_le_of_eq ?_ ((val_bind ..).trans (box_close K name g (x := x v v') (h := k) a rfl _)).symm
  refine Hyb.avg_mono _ fun l => le_of_le_of_eq (Hyb.avg_mono _ fun _ => ?_) (Hyb.avg_bind' ..).symm
  refine le_of_le_of_eq (Hyb.avg_mono _ fun _ => ?_) (Hyb.avg_map ..).symm
  rw [show k.2.2 = h.y + modq (scale m.pick.2 d.κ.s.1) from hy ▸ funext fun _ => Int.cast_add ..]
  refine (go _ _ (s.shut fun r => ?_)).trans_eq (val_pure ..).symm
  exact ⟨r.1, holds rfl (mark r.1).2.1 (mark r.1).2.2 r, (mark r.1).1⟩
end Graupel.Flat.Known
