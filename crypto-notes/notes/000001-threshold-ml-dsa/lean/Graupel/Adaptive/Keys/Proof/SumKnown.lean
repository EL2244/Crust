import Graupel.Adaptive.Keys.Proof.SumShift
import Graupel.Adaptive.Whole.Proof.SumKnown
/-! # After influenced keys: the simulator on shifted requests is the layer toSign over the ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums.Offset
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Adaptive.After (shift gain known)
open Graupel.Proof.Up (maskOf multOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable (v : Party → RQ) (g : (z : Top) → z.Ans engine) (E : Evaluator) (κ : Up.Keys engine) (n : ℕ) (rel : Bool)

/-- One request over the simulator, and in the layer over the signer, where the rest keeps the order on tied states. -/
def Known (x : Call) : Prop := ∀ t φ K fr share chains W m u s T F F', Sound E (.above κ.table) n t → Tied κ t φ K fr share m u s →
  (∀ r t φ K fr share chains W m u s T, Sound E (.above κ.table) n t → Tied κ t φ K fr share m u s →
    F (r, t, ⟨W, K, fr⟩) (T, ⟨share, chains, W, fun _ => none⟩) ≤
      F' (r, t.put φ, ⟨share, chains, W, m⟩) (T, (κ.k, engine.key κ.x), (u, ()), s)) →
  val (withCoins (moved n (ringElement κ.x') v E)) F ((boxed g E κ).serve E (.above κ.table) n x (t, ⟨W, K, fr⟩))
      (T, ⟨share, chains, W, fun _ => none⟩) ≤
    val (withCoins (signer g rel)) F' ((After.calling E v (.above κ.table)).serve E (.above κ.table) n x (t.put φ, ⟨share, chains, W, m⟩))
      (T, (κ.k, engine.key κ.x), (u, ()), s)
variable {E κ n}
theorem known_fall (i) : Known v g E κ n rel (.fall i) := fun t φ K fr share chains W m u s T F F' sound c go => by
  by_cases a : i ∉ t.fallen ∧ #t.fallen + 1 < n
  swap
  · rw [Code.serve, Code.serve, if_neg a, if_neg (show ¬ (i ∉ (t.put φ).fallen ∧ #(t.put φ).fallen + 1 < n) from a), val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  rw [Code.serve, Code.serve, if_pos a, if_pos (show i ∉ (t.put φ).fallen ∧ #(t.put φ).fallen + 1 < n from a), val_map, val_map]
  refine ((val_map ..).trans (val_left ..)).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm)
  simp only [moved, simBox, (c.share i).2 a.1, Option.elim, Common.avg_eq_mean, mean_bind, mean_map]
  refine avg_le_avg fun v _ => le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm
  exact avg_le_avg fun r _ => (go _ { t with fallen := insert i t.fallen } _ _ _ _ _ _ _ _ _ _ (sound.fall a) (c.fall i v)).trans_eq
    (Eq.symm (val_pure ..))
theorem known_look (z) : Known v g E κ n rel (.look z) := fun t φ K fr share chains W m u s T F F' sound c go => by
  have same (r T) := go r _ _ _ _ _ chains W _ _ _ T sound c
  by_cases a : z.j ∈ t.fallen
  swap
  · rw [Code.serve, Code.serve, if_neg a, if_neg (show ¬ z.j ∈ (t.put φ).fallen from a), val_pure, val_pure]; exact same ..
  rw [Code.serve, Code.serve, if_pos a, if_pos (show z.j ∈ (t.put φ).fallen from a), val_map, val_map]
  simp only [boxed, After.calling, calling]
  cases W z with
  | some v => exact (val_pure _ _ v _).trans_le ((same ..).trans_eq (Eq.symm (val_pure _ _ v _)))
  | none =>
    obtain ⟨e, e'⟩ | ⟨τ, H, sd, h, e, e', d, a1, a2, a3, a4⟩ := c.strings z
    · rw [e, e']
      refine (val_right _ z ..).trans_le (le_of_le_of_eq (b := val _ _ (call (Sum.inr z)) _) (le_of_le_of_eq ?_ (val_right _ z ..).symm)
        (congrArg (val _ _ · _) (by obtain ⟨j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> rfl)))
      cases T z
      exacts [avg_le_avg fun v _ => same .., same ..]
    · obtain ⟨j, w, _, x⟩ := z
      cases d
      obtain ⟨i, hi⟩ := sound.honest (sound.kept τ h a3).1.1
      have ne : i ∉ t.fallen := (mem_sdiff.1 hi).2
      rw [e, e']
      refine (val_pure _ _ (sd j) _).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (signer_string g rel T a1
        ⟨a2, i, mem_erase.2 ⟨fun q => ne (q ▸ a), a4 hi⟩, fun q => ne (c.shown τ q)⟩ _)).symm)
      refine go _ _ _ _ _ _ _ _ _ _ _ _ sound { c with shown := fun τ' => ?_ }
      by_cases q : τ' = τ
      · subst q; simp only [update_self]; exact insert_subset a (c.shown _)
      · simp only [update_of_ne q]; exact c.shown _
theorem known_more (pre nb) : Known v g E κ n rel (.more pre nb) := fun t φ K fr share chains W m u s T F F' sound c go => by
  rw [val_more (reads_boxed g E κ _), val_more (c := After.calling E v _) (reads_signer g rel)]
  by_cases room : t.blocks.length + nb < caps.blocks
  swap; · exact (if_neg room).trans_le ((go _ _ _ _ _ _ _ _ _ _ _ _ sound c).trans_eq (if_neg room).symm)
  refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
  refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
    (signer_more g rel T (by rw [c.blocks, List.length_map]; exact room) _)).symm)
  refine avg_le_avg fun d _ => go _ (t.grown g pre nb d) _ _ _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ => id)
    { c with blocks := ?_ }
  simp only [Tries.grown, List.map_append, List.map_ofFn, c.blocks]; rfl
theorem known_le {k : Kind} {s s' : Held} (e : s.share = s'.share) {y : Family k} {H F F'} (h : ∀ a, F a ≤ F' a) :
    mean (known v s y H) F ≤ mean (known v s' y H) F' := by unfold known Held.known; rw [e]; exact avg_le_avg fun a _ => h a
variable (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ) (pk : κ.k.pk = κ.table.pk)
include n1 n2 ex
theorem known_tell (τ j x) : Known v g E κ n rel (.tell τ j x) := fun t φ K fr share chains W m u s T F F' sound c go => by
  by_cases a : ∃ h, Tells E (.above κ.table) t τ j x h
  swap
  · rw [no_tell _ (not_exists.1 a), no_tell _ fun h' b => (of_put b.1).elim fun h d => a ⟨h, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  obtain ⟨ok, -⟩ := sound.kept τ h a.1
  obtain ⟨_, _, -, hv, -⟩ := c.held τ h a.1
  rw [val_tell _ _ a, val_tell (h := h.put (φ τ)) _ _ ⟨put_kept a.1, a.2⟩]
  refine ((val_map ..).trans (val_plain v (z := fun _ => (2 ^ 8 * (pickOf κ h).v.val : ℕ)) (good_value n1 n2 ex ok j x) (fun _ => rfl)
    c.share (sound.honest ok.1) ..)).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm)
  refine avg_le_avg fun e _ => le_of_le_of_eq ?_ (((val_bind ..).trans (val_sample ..)).trans (mean_draw ..)).symm
  refine avg_le_avg fun r _ => le_of_le_of_eq ?_ (Eq.symm (val_pure ..))
  refine le_of_eq_of_le (congrArg (fun w => F (some w, _) _) ?_) (go _ (t.telling E _ τ j x h) _ _ _ _ _ _ _ _ _ _
    (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m)) { c with })
  refine (cast_mod _).trans ((Int.cast_add ..).trans ((add_comm ..).trans (congrArg (· + _) ?_)))
  simp only [Kept.put, hv, Option.getD_some, Int.cast_natCast]; rfl
theorem known_seal (τ x keys) : Known v g E κ n rel (.seal τ x keys) := fun t φ K fr share chains W m u s T F F' sound c go => by
  by_cases a : ∃ h, Seals (.above κ.table) t τ x keys h
  swap
  · rw [no_seal _ (not_exists.1 a), no_seal _ fun h' b => (of_put b.1).elim fun h d => a ⟨h, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  obtain ⟨ok, rfl, -⟩ := sound.kept τ h a.1
  obtain ⟨_, z, stage, -, sum, -⟩ := c.held _ h a.1
  have ne := sound.honest ok.1
  rw [val_seal _ _ a, val_seal (h := h.put (φ h.x.τ)) _ _ ⟨put_kept a.1, a.2⟩]
  simp only [boxed, After.calling, calling, val_bind, val_sample, val_pure, Common.avg_eq_mean, put_x, put_y, put_response]
  refine (val_plain v (k := .response) (z := fun i => 2 ^ 8 * scale h.c κ.k.s.1 i) (good_response n1 n2 ex ok x) (fun _ => rfl) c.share ne ..).trans_le
    (known_le v rfl fun e => le_of_le_of_eq (avg_le_avg fun r _ => ?_) (mean_draw ..).symm)
  refine le_of_le_of_eq (avg_le_avg fun sd _ => ?_) (signer_seal g rel T stage (c.unsealed _ a.2.1) ne _).symm
  have e : Up.fine (fun i => (r i + 2 ^ 8 * scale h.c κ.k.s.1 i) % Kind.response.m) = Up.fine r + raised (modq (scale h.c κ.k.s.1)) :=
    raised_modq _ ▸ funext fun _ => (cast_mod _).trans (Int.cast_add ..)
  have e' := congrArg raised sum
  rw [Up.Ground.raised_add, Up.Ground.raised_add] at e'
  have e'' (M) : raised h.y + Up.fine (fun i => (r i + 2 ^ 8 * scale h.c κ.k.s.1 i) % Kind.response.m) + M =
      raised z + M + raised (φ h.x.τ).2 + Up.fine r := by
    rw [e, add_comm (Up.fine r), ← add_assoc, e', add_right_comm _ _ M, add_right_comm _ _ M]
  rw [e'']
  exact go _ (t.sealing _ _ x keys h) _ _ _ _ _ _ _ _ _ _ (sound.sealing a) (c.sealing sound a sd)
theorem known_lock (τ j l' x) : Known v g E κ n rel (.lock τ j l' x) := fun t φ K fr share chains W m u s T F F' sound c go => by
  by_cases a : ∃ h keys, Locks E (.above κ.table) t τ j l' x h keys
  swap
  · rw [no_lock _ (by simpa using a), no_lock _ fun h' keys b => (of_put b.1).elim fun h d => a ⟨h, keys, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, keys, a⟩ := a
  obtain ⟨ok, rfl, -⟩ := sound.kept τ h a.1
  obtain ⟨i, z, stage, -, -, mu⟩ := c.held _ h a.1
  obtain ⟨H, sd, b1, b2, b3⟩ := c.sealed _ h keys a.1 a.2.1
  have ne := sound.honest ok.1
  rw [val_lock (reads_boxed g E κ _) _ _ a, val_lock (c := After.calling E v _) (h := h.put (φ h.x.τ)) (reads_signer g rel) _ _ ⟨put_kept a.1, a.2⟩]
  simp only [boxed, After.calling, calling, val_bind, val_map, val_sample, val_pure, Common.avg_eq_mean, lockError, Lock.each_pmf_map, mean_map,
    put_x, put_lock]
  refine (val_close v (good_lock n1 n2 ex ok j l' _ x) c.share ..).trans_le (known_le v rfl fun e =>
    le_of_le_of_eq ?_ (signer_lock g rel T stage b1 ⟨c.locked ▸ a.2.2.2, b2⟩ _).symm)
  have enc (π) : ∑ i ∈ t.honest h.x.S, encodeString h.x.S i ((K (h.string keys i)).getD 0) π =
      ∑ i ∈ t.honest h.x.S, encodeString h.x.S i (sd i) π := sum_congr rfl fun i m => by rw [b3 i m]; rfl
  refine le_of_le_of_eq ?_ (congrArg _ (funext fun w => congrArg _ (funext fun w' => mean_draw (k := .lock) ..))).symm
  have M : Lock.mask (multOf g h.x.τ h.name l') κ.k.D (({ pickOf κ h with pick := i } : Lock.Picked).delta l')
      (({ pickOf κ h with pick := i } : Lock.Picked).rejected l') = lockMask κ h l' (multOf g h.x.τ h.name l') := by
    simp only [lockMask, Lock.Picked.delta, Lock.Picked.rejected]
  simp only [enc, Option.getD_some, M, Kind.veil, lockError, Common.avg_eq_mean]
  refine lock_le (realError (2 ^ caps.bits)) (fun w => 2 ^ 11 * ((gridPoint w.1 + w.2) / 769)) (rest_ne (k := .lock) ne) _ e.2 _
    (fun w π => Centre.centre _ (answer caps (lockMask κ h l' (multOf g h.x.τ h.name l')) w h.x.S (t.honest h.x.S) sd π) (e.2 π)) _
    (fun w π d => by simp only [if_pos d]; exact centre_eq caps (by decide) ..) (fun _ d => if_neg d)
    (fun a d => F (some a, _) (T, Held.add _ _ _ _ d)) (fun a d => F' (some a, _, Held.add _ _ _ _ d) _) fun a d => ?_
  refine go _ (t.locking E _ _ j l' x h) _ _ _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m)) { c with
    held := fun τ k b => ?_, locked := congrArg (update · _ _) c.locked, freed := ?_ }
  · split_ifs <;> exact c.held τ k b
  · split_ifs with o1 o2 o2
    · exact mu ▸ List.cons_subset_cons _ c.freed
    · exact (o2 fun j _ => (Release.holds_iff (fits n1 n2).unit ex j l' ok.2.1 ok.2.2).2
        (Release.released (x := ⟨h.x.τ, 0, l', 1, 0, 0, one_pos, zero_le⟩) (c := h.name) (z := z) o1)).elim
    exacts [List.subset_cons_of_subset _ c.freed, c.freed]
include pk
theorem known_moment (x) : Known v g E κ n rel (.moment x) := fun t φ K fr share chains W m u s T F F' sound c go => by
  by_cases a : ∃ α, Ready E (.above κ.table) n x t α
  swap
  · rw [no_moment _ (not_exists.1 a), no_moment (t := t.put φ) _ (not_exists.1 a), val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨α, a⟩ := a
  obtain ⟨g1, g2⟩ := good_nonce n1 n2 ex a.2.2.2.2.2.1 a.2.2.2.2.2.2
  have ne := sound.honest a.2.2.2.2.2.1
  rw [val_moment (reads_boxed g E κ _) _ _ a, val_moment (c := After.calling E v _) (t := t.put φ) (reads_signer g rel) _ _ a]
  simp only [boxed, After.calling, calling, val_bind, val_sample, val_pure, Common.avg_eq_mean]
  refine (val_nonce v (k := .wide) g1 (fun _ => by simp only [Kind.veil]) c.share ne ⟨share, chains, W, m⟩ (by exact rfl) ..).trans_le (avg_le_avg fun e _ => ?_)
  refine ((congrArg _ (funext fun z => congrArg _ (funext fun r => val_nonce v (k := .narrow) g2 (fun _ => by simp only [Kind.veil]) c.share ne
    ⟨share, chains, W, m⟩ (by exact rfl) ..))).trans
    (reorder ..)).trans_le (avg_le_avg fun e' _ => le_of_le_of_eq (avg_le_avg fun r _ => ?_) (mean_draw ..).symm)
  refine le_of_le_of_eq (avg_le_avg fun r' _ => ?_) (mean_draw ..).symm
  refine le_of_le_of_eq ?_ (signer_moment g rel T (b := engine.generate (engine.key κ.x) α)
    ⟨by rw [c.blocks, List.getElem?_map, a.1]; rfl, c.new _ a.2.2.1, c.used ▸ a.2.2.2.1, c.used ▸ a.2.2.2.2.1⟩ _).symm
  simp only [nonceOf]
  refine le_of_le_of_eq (mean_le_mean fun z => mean_le_mean fun z' => ?_) ((Common.avg_eq_mean ..).trans (mean_dither ..)).symm
  obtain ⟨e1, e2⟩ := image_add κ.table.A (z, z') (r, r')
  have A : κ.k.pk.A = κ.table.A := congrArg (·.A) pk
  have t' := c.after sound a pk rfl (g := g) (7884, 1314) ⟨le_rfl, le_rfl⟩ (-e.2, -e'.2) (z, z') (r, r')
  refine le_of_eq_of_le (congrArg₂ (fun w v => F (some w, t.after g E (.above κ.table) x α w v, _) _) e1 e2)
    ((go _ _ _ _ _ _ _ _ _ _ _ _ (sound.after a _ _) t').trans_eq ?_)
  rw [← put_after, A]; rfl
theorem known_all : ∀ x, Known v g E κ n rel x
  | .ora z => fun _ _ _ _ _ _ _ _ _ _ _ _ _ sound c go => by
    rw [val_ora (reads_boxed g E κ _), val_ora (c := After.calling E v _) (reads_signer g rel)]; exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  | .more .. => known_more v g rel _ _
  | .moment x => known_moment v g rel n1 n2 ex pk x
  | .tell .. => known_tell v g rel n1 n2 ex _ _ _
  | .seal .. => known_seal v g rel n1 n2 ex _ _ _
  | .lock .. => known_lock v g rel n1 n2 ex _ _ _ _
  | .fall i => known_fall v g rel i
  | .look z => known_look v g rel z
end Graupel.Falls.Sums.Offset
