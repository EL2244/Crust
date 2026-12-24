import Graupel.Moves.Proof.SumSigner
/-! # Across resharing under adaptive corruption: the simulator is the layer toSign over the ideal signer -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Proof.Up (maskOf multOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (pickOf lockMask nonceOf rest_ne cast_mod raised_modq mean_le_mean lock_le centre_eq mean_dither reorder)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 500
variable {L : Line} (g : (z : Top) → z.Ans engine) {E : Evaluator} {κ : Up.Keys engine} (rel : Bool)

theorem known_fall (i : Seat L) : Known g E κ rel (.fall i) := fun t φ K fr st l W m u s T D F F' sound c go => by
  by_cases a : t.deal.Falls i
  swap
  · rw [no_fall _ a, no_fall (t := t.put φ) _ a, val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  rw [val_fall _ _ a, val_fall (t := t.put φ) _ _ a]
  refine ((val_map ..).trans ((val_falls a ..).trans (mean_comm ..))).trans_le (le_of_le_of_eq (avg_le_avg fun r _ => ?_)
    ((val_bind ..).trans (val_sample ..)).symm)
  refine le_of_le_of_eq ?_ ((val_bind ..).trans ((congrArg (val _ _ · _) (Deal.fall_via ..)).trans (split_cells ..))).symm
  exact avg_le_avg fun v _ => (go _ { t with deal := t.deal.fall i } _ _ _ _ _ _ _ _ _ _ _ (sound.fall a)
    (c.record fun _ _ b => mem_fall.2 (.inr b))).trans_eq (Eq.symm (val_pure ..))
theorem known_deal (y : Deal.Call L) : Known g E κ rel (.deal y) := fun t φ K fr st l W m u s T D F F' sound c go => by
  rw [val_deal, val_deal]
  refine ((val_map ..).trans (val_deals ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
    ((congrArg (val _ _ · _) (Deal.serve_via _ _ (some fun _ => Deal.flooding) ..)).trans (split_cells ..))).symm)
  refine avg_le_avg fun ⟨⟨v, r, st'⟩, D'⟩ b => ?_
  obtain rfl : r = Deal.onward y t.deal := (lawWith_leaves (Deal.serve_onward _ _ _ y t.deal st) D _ b).1
  have := go v { t with deal := Deal.onward y t.deal } φ K fr st' l W m u s T D' (sound.deal y)
    (c.record fun _ => by rw [Deal.onward_fallen])
  rwa [Deal.onward_fallen] at this
theorem known_look (z : Place L) : Known g E κ rel (.look z) := fun t φ K fr st l W m u s T D F F' sound c go => by
  have same (r T) := go r _ _ _ _ st l W _ _ _ T D sound c
  by_cases a : z.j ∈ t.deal.fallen z.c
  swap
  · rw [Code.serve, Code.serve, if_neg a, if_neg (show ¬ z.j ∈ (t.put φ).deal.fallen z.c from a), val_pure, val_pure]; exact same ..
  rw [Code.serve, Code.serve, if_pos a, if_pos (show z.j ∈ (t.put φ).deal.fallen z.c from a), val_map, val_map]
  simp only [boxed, calling]
  cases W z with
  | some v => exact (val_pure _ _ v _).trans_le ((same ..).trans_eq (Eq.symm (val_pure _ _ v _)))
  | none =>
    obtain ⟨e, e'⟩ | ⟨τ, H, sd, h, e, e', d, a1, a2, a3, a4, a5⟩ := c.strings z
    · rw [e, e']
      refine (val_right _ _ z ..).trans_le (le_of_le_of_eq (b := val _ _ (coins z) _) (le_of_le_of_eq ?_ (split_coins _ z ..).symm)
        (congrArg (val _ _ · _) (by obtain ⟨c, j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> rfl)))
      exact avg_le_avg fun v _ => same ..
    · obtain ⟨_, j, w, _, x⟩ := z
      cases d; cases a5
      obtain ⟨i, hi⟩ := sound.honest (sound.held τ h a3).1
      have ne : i ∉ t.deal.fallen h.x.c := (mem_sdiff.1 hi).2
      rw [e, e']
      refine (val_pure _ _ (sd j) _).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (signer_string g rel T D a1
        ⟨a2, i, mem_erase.2 ⟨fun q => ne (q ▸ a), a4 hi⟩, fun q => (c.shown τ i q).elim fun h' b =>
          ne (Option.some.inj (a3.symm.trans b.1) ▸ b.2)⟩ _)).symm)
      refine go _ _ _ _ _ _ _ _ _ _ _ _ _ sound { c with shown := fun τ' k b => ?_ }
      by_cases q : τ' = τ
      · subst q; simp only [update_self] at b
        exact (mem_insert.1 b).elim (fun e => ⟨h, a3, e ▸ a⟩) (c.shown _ k)
      · simp only [update_of_ne q] at b; exact c.shown _ k b
theorem known_more (pre nb) : Known (L := L) g E κ rel (.more pre nb) := fun t φ K fr st l W m u s T D F F' sound c go => by
  rw [val_more (reads_boxed E g κ _), val_more (c := calling E _) (reads_signer g rel)]
  by_cases room : t.blocks.length + nb < caps.blocks
  swap; · exact (if_neg room).trans_le ((go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c).trans_eq (if_neg room).symm)
  refine (if_pos room).trans_le (le_of_le_of_eq ?_ (if_pos room).symm)
  refine (val_sample ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
    (signer_more g rel T D (by rw [c.blocks, List.length_map]; exact room) _)).symm)
  refine avg_le_avg fun d _ => go _ (t.grown g pre nb d) _ _ _ _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ => id)
    { c with blocks := ?_ }
  simp only [Tries.grown, List.map_append, List.map_ofFn, c.blocks]; rfl
section
variable {Y Y' : Type} (T : Table) (h : Kept L Y) (y : Y')
theorem put_x : (h.put y).x = h.x := rfl
theorem put_y : (h.put y).y = y := rfl
theorem put_response (x) : (h.put y).response T x = h.response T x := rfl
theorem put_lock (j l' B x) : (h.put y).lock E T j l' B x = h.lock E T j l' B x := rfl
end
variable (ex : (Graupel.setup E 1 128 ∅).Exact κ) (pk : κ.k.pk = κ.table.pk)
include ex
theorem known_tell (τ j x) : Known (L := L) g E κ rel (.tell τ j x) := fun t φ K fr st l W m u s T D F F' sound c go => by
  by_cases a : ∃ h, Tells E (.above κ.table) t τ j x h
  swap
  · rw [no_tell _ (not_exists.1 a), no_tell _ fun h' b => (of_put b.1).elim fun h d => a ⟨h, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  obtain ⟨ok, -⟩ := sound.kept τ h a.1
  obtain ⟨_, _, -, v, -⟩ := c.held τ h a.1
  have able := sound.held τ h a.1
  rw [val_tell _ _ a, val_tell (h := h.put (φ τ)) _ _ ⟨put_kept a.1, a.2⟩]
  refine ((val_map ..).trans (val_plain (z := fun _ => (2 ^ 8 * (pickOf κ h.old).v.val : ℕ)) (fits_value ex ok j x) (fun _ => rfl)
    able (sound.honest able.1) ..)).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (val_sample ..)).symm)
  refine avg_le_avg fun e _ => le_of_le_of_eq ?_ (((val_bind ..).trans (val_sample ..)).trans (mean_draw ..)).symm
  refine avg_le_avg fun r _ => le_of_le_of_eq ?_ (Eq.symm (val_pure ..))
  refine le_of_eq_of_le (congrArg (fun v => F (some v, _) _) ?_) (go _ (t.telling E _ τ j x h) _ _ _ _ _ _ _ _ _ _ _
    (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m)) { c with })
  refine (cast_mod _).trans ((Int.cast_add ..).trans ((add_comm ..).trans (congrArg (· + _) ?_)))
  simp only [Kept.put, v, Option.getD_some, Int.cast_natCast]; rfl
theorem known_seal (τ x keys) : Known (L := L) g E κ rel (.seal τ x keys) := fun t φ K fr st l W m u s T D F F' sound c go => by
  by_cases a : ∃ h, Seals (.above κ.table) t τ x keys h
  swap
  · rw [no_seal _ (not_exists.1 a), no_seal _ fun h' b => (of_put b.1).elim fun h d => a ⟨h, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  have able := sound.held τ h a.1
  obtain ⟨ok, rfl, -⟩ := sound.kept τ h a.1
  obtain ⟨_, z, stage, -, sum, -⟩ := c.held _ h a.1
  have ne := sound.honest able.1
  rw [val_seal _ _ a, val_seal (h := h.put (φ h.x.τ)) _ _ ⟨put_kept a.1, a.2⟩]
  simp only [boxed, calling, val_bind, val_sample, val_pure, Common.avg_eq_mean, put_x, put_y, put_response, known_eq]
  refine (val_plain (k := .response) (z := fun i => 2 ^ 8 * scale h.c κ.k.s.1 i) (fits_response ex ok x) (fun _ => rfl) able ne ..).trans_le
    (mean_le_mean fun e => le_of_le_of_eq (avg_le_avg fun r _ => ?_) (mean_draw ..).symm)
  refine le_of_le_of_eq (avg_le_avg fun sd _ => ?_) (signer_seal g rel T D stage (c.unsealed _ a.2.1) ne _).symm
  have e : Up.fine (fun i => (r i + 2 ^ 8 * scale h.c κ.k.s.1 i) % Falls.Sums.Kind.response.m) =
      Up.fine r + raised (modq (scale h.c κ.k.s.1)) := raised_modq _ ▸ funext fun _ => (cast_mod _).trans (Int.cast_add ..)
  have e' := congrArg raised sum
  rw [Up.Ground.raised_add, Up.Ground.raised_add] at e'
  have e'' (M) : raised h.y + Up.fine (fun i => (r i + 2 ^ 8 * scale h.c κ.k.s.1 i) % Falls.Sums.Kind.response.m) + M =
      raised z + M + raised (φ h.x.τ).2 + Up.fine r := by
    rw [e, add_comm (Up.fine r), ← add_assoc, e', add_right_comm _ _ M, add_right_comm _ _ M]
  rw [e'']
  exact go _ (t.sealing _ _ x keys h) _ _ _ _ _ _ _ _ _ _ _ (sound.sealing a) (c.sealing sound a sd)
theorem known_lock (τ j l' x) : Known (L := L) g E κ rel (.lock τ j l' x) := fun t φ K fr st l W m u s T D F F' sound c go => by
  by_cases a : ∃ h keys, Locks E (.above κ.table) t τ j l' x h keys
  swap
  · rw [no_lock _ (by simpa using a), no_lock _ fun h' keys b => (of_put b.1).elim fun h d => a ⟨h, keys, d.1, by cases d.2; exact b.2⟩,
      val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, keys, a⟩ := a
  have able := sound.held τ h a.1
  obtain ⟨ok, rfl, -⟩ := sound.kept τ h a.1
  obtain ⟨i, z, stage, -, -, mu⟩ := c.held _ h a.1
  obtain ⟨H, sd, b1, b2, b3⟩ := c.sealed _ h keys a.1 a.2.1
  have ne := sound.honest able.1
  rw [val_lock (reads_boxed E g κ _) _ _ a, val_lock (c := calling E _) (h := h.put (φ h.x.τ)) (reads_signer g rel) _ _ ⟨put_kept a.1, a.2⟩]
  simp only [boxed, calling, val_bind, val_map, val_sample, val_pure, Common.avg_eq_mean, lockError, Lock.each_pmf_map, mean_map,
    put_x, put_lock, known_eq]
  refine (val_close (fits_lock ex ok j l' _ x) able ..).trans_le (mean_le_mean fun e =>
    le_of_le_of_eq ?_ (signer_lock g rel T D stage b1 ⟨c.locked ▸ a.2.2.2, b2⟩ _).symm)
  have enc (π) : ∑ i ∈ t.honest h.x, encodeString h.x.S i ((K (h.string keys i)).getD 0) π =
      ∑ i ∈ t.honest h.x, encodeString h.x.S i (sd i) π := sum_congr rfl fun i m => by rw [b3 i m]; rfl
  refine le_of_le_of_eq ?_ (congrArg _ (funext fun w => congrArg _ (funext fun w' => mean_draw (k := .lock) ..))).symm
  have M : Lock.mask (multOf g h.x.τ h.name l') κ.k.D (({ pickOf κ h.old with pick := i } : Lock.Picked).delta l')
      (({ pickOf κ h.old with pick := i } : Lock.Picked).rejected l') = lockMask κ h.old l' (multOf g h.x.τ h.name l') := by
    simp only [lockMask, Lock.Picked.delta, Lock.Picked.rejected]
  simp only [enc, Option.getD_some, M, Falls.Sums.Kind.veil, lockError, Common.avg_eq_mean]
  refine lock_le (realError (2 ^ caps.bits)) (fun w => 2 ^ 11 * ((gridPoint w.1 + w.2) / 769)) (rest_ne (k := .lock) ne) _ e.2 _
    (fun w π => Centre.centre _ (Falls.Sums.answer caps (lockMask κ h.old l' (multOf g h.x.τ h.name l')) w h.x.S (t.honest h.x) sd π) (e.2 π)) _
    (fun w π d => by erw [if_pos d]; exact centre_eq caps (by decide) ..) (fun _ d => if_neg d)
    (fun a d => F (some a, _) (T, (_, ⟨_, _, _, _, d⟩ :: l, W), _)) (fun a d => F' (some a, _, ⟨st, ⟨_, _, _, _, d⟩ :: l, W, m⟩) _) fun a d => ?_
  refine go _ (t.locking E _ _ j l' x h) _ _ _ _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m)) { c with
    held := fun τ k b => ?_, locked := congrArg (update · _ _) c.locked, freed := ?_ }
  · split_ifs <;> exact c.held τ k b
  · split_ifs with o1 o2 o2
    · exact mu ▸ List.cons_subset_cons _ c.freed
    · exact (o2 fun j _ => (Release.holds_iff (Falls.Sums.fits le_rfl (by norm_num)).unit ex j l' ok.2.1 ok.2.2).2
        (Release.released (x := ⟨h.x.τ, 0, l', 1, 0, 0, one_pos, zero_le⟩) (c := h.name) (z := z) o1)).elim
    exacts [List.subset_cons_of_subset _ c.freed, c.freed]
include pk
theorem known_moment (x : Moment L) : Known g E κ rel (.moment x) := fun t φ K fr st l W m u s T D F F' sound c go => by
  by_cases a : ∃ α, Ready E (.above κ.table) x t α
  swap
  · rw [no_moment _ (not_exists.1 a), no_moment (t := t.put φ) _ (not_exists.1 a), val_pure, val_pure]
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨α, a⟩ := a
  obtain ⟨g1, g2⟩ := fits_nonce ex (sound.one a.2.2.2.2.2.1) a.2.2.2.2.2.2.1
  have able : Able t.deal x.c x.S := ⟨a.2.2.2.2.2.1, a.2.2.2.2.2.2.2⟩
  have ne := sound.honest able.1
  rw [val_moment (reads_boxed E g κ _) _ _ a, val_moment (c := calling E _) (t := t.put φ) (reads_signer g rel) _ _ a]
  simp only [boxed, calling, val_bind, val_sample, val_pure, Common.avg_eq_mean]
  refine (val_nonce (k := .wide) g1 (fun _ => by simp only [Falls.Sums.Kind.veil]) able ne ..).trans_le (avg_le_avg fun e _ => ?_)
  refine ((congrArg _ (funext fun z => congrArg _ (funext fun r => val_nonce (k := .narrow) g2
    (fun _ => by simp only [Falls.Sums.Kind.veil]) able ne ..))).trans
    (reorder ..)).trans_le (avg_le_avg fun e' _ => le_of_le_of_eq (avg_le_avg fun r _ => ?_) (mean_draw ..).symm)
  refine le_of_le_of_eq (avg_le_avg fun r' _ => ?_) (mean_draw ..).symm
  refine le_of_le_of_eq ?_ (signer_moment g rel T D (b := engine.generate (engine.key κ.x) α)
    ⟨by rw [c.blocks, List.getElem?_map, a.1]; rfl, c.new _ a.2.2.1, c.used ▸ a.2.2.2.1, c.used ▸ a.2.2.2.2.1⟩ _).symm
  simp only [nonceOf]
  refine le_of_le_of_eq (mean_le_mean fun z => mean_le_mean fun z' => ?_) ((Common.avg_eq_mean ..).trans (mean_dither ..)).symm
  obtain ⟨e1, e2⟩ := Falls.Sums.image_add κ.table.A (z, z') (r, r')
  have A : κ.k.pk.A = κ.table.A := congrArg (·.A) pk
  have t' := c.after sound a pk rfl (g := g) (7884, 1314) ⟨le_rfl, le_rfl⟩ (-e.2, -e'.2) (z, z') (r, r')
  refine le_of_eq_of_le (congrArg₂ (fun w v => F (some w, t.after g E (.above κ.table) x α w v, _) _) e1 e2)
    ((go _ _ _ _ _ _ _ _ _ _ _ _ _ (sound.after a _ _) t').trans_eq ?_)
  rw [← put_after, A]; rfl
theorem known_all : ∀ x : Call L, Known g E κ rel x
  | .ora z => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sound c go => by
    rw [val_ora (reads_boxed E g κ _), val_ora (c := calling E _) (reads_signer g rel)]; exact go _ _ _ _ _ _ _ _ _ _ _ _ _ sound c
  | .more .. => known_more g rel _ _
  | .moment x => known_moment g rel ex pk x
  | .tell .. => known_tell g rel ex _ _ _
  | .seal .. => known_seal g rel ex _ _ _
  | .lock .. => known_lock g rel ex _ _ _ _
  | .fall i => known_fall g rel i
  | .look z => known_look g rel z
  | .deal y => known_deal g rel y
end Graupel.Reshare.Moves.Sums
