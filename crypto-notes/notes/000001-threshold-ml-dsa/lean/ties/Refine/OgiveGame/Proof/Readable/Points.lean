import Refine.OgiveGame.Proof.Readable.Streams
/-! # Bytes for each value of a point -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Finset Function Common
open Rust (le number fix le_length)
open Refine.Mldsa (read)
open _root_.Ogive (Point Hash Salt Resp padsOf below unless' shiftOf)
variable {f : Shape} {Y : Setup f}

theorem support_each {β : Type} : ∀ {n : ℕ} (p : Fin n → PMF β) (v : Fin n → β), v ∈ (each n p).support → ∀ i, v i ∈ (p i).support
  | 0, _, _, _, i => i.elim0
  | n + 1, p, v, h, i => by
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (support_each _ w hw) i
theorem range_mapM {β : Type} (F : ℕ → Option β) (d : β) : ∀ K, (List.range K).mapM F =
    if ∀ j < K, (F j).isSome then some (upTo K fun j => (F j).getD d) else none
  | 0 => by simp [upTo]
  | K + 1 => by
    rw [List.range_succ, List.mapM_append, range_mapM F d K]
    by_cases h : ∀ j < K, (F j).isSome
    · cases e : F K with
      | none => rw [if_neg (c := ∀ j < K + 1, (F j).isSome) fun k => by simpa [e] using k K (by omega)]; simp [e]
      | some x =>
        rw [if_pos h, if_pos fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun k => by simp [k, e]]
        simp [upTo, List.range_succ, e]
    · rw [if_neg h, if_neg fun k => h fun j hj => k j (by omega)]; rfl
theorem pads_eq {K : ℕ} (k : K ≤ 64) (p : Ogive.Pads Y.Γ) :
    ((List.range K).mapM fun j => (p (.ofNat _ j)).map vals) = (padsOf K p).map fun x => (first K x).map vals := by
  rw [range_mapM _ (vals (0 : Y.Γ.ρ.Half)), padsOf]
  have e : (∀ j < K, ((p (.ofNat _ j)).map vals).isSome) ↔ ∀ t : Fin 64, t.val < K → (p t).isSome :=
    ⟨fun h t ht => by have := h t ht; rwa [Fin.ofNat_val_eq_self, Option.isSome_map] at this, fun h j hj =>
      Option.isSome_map.trans (h (.ofNat _ j) (by simpa [Nat.mod_eq_of_lt (hj.trans_le k)] using hj))⟩
  split
  · rw [if_pos (e.1 ‹_›), Option.map_some, first_below, first_map]
    exact congrArg _ (upTo_eq_first k fun t _ => by rw [Fin.ofNat_val_eq_self, Option.getD_map])
  · rw [if_neg (mt e.2 ‹_›)]; rfl
theorem in_rows (hR : Rows) (fit : Y.Fit) : model Y.ρ ∈ _root_.Ogive.rows := hR.1 ▸ List.mem_map_of_mem fit.row
theorem pad_bytes (hR : Rows) (hC : Covers) (fit : Y.Fit) (u : Option Y.Γ.ρ.Half) (hu : u ∈ (unless' Y.Γ.D.noPad (unif _)).support) :
    ∃ b : Bytes, b.length = Y.ρ.padBytes ∧ Y.ρ.pad b = u.map vals := by
  rw [← (Ogive.Main.padded _ (in_rows hR fit)).1.1, _root_.Ogive.Row.padLaw] at hu
  have even (w) (hw : Y.ρ.w = w) (he : Y.ρ.Even) (B : Rime.B (96 * w)) :
      ∃ b : Bytes, b.length = Y.ρ.padBytes ∧ Y.ρ.pad b = (some ((model Y.ρ).plainPad w B)).map vals := by
    subst hw
    have l : (List.ofFn B).length = Y.ρ.padBytes := by rw [Row.padBytes, Row.h, if_pos he, if_pos he, List.length_ofFn]
    exact ⟨_, l, by rw [hC.1 _ fit.row _ l, if_pos he, Rust.fix_ofFn]⟩
  split at hu
  · obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    exact even 10 (if_pos ‹_›) (.inl ‹_›) B
  · split at hu
    · obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      exact even 9 (if_neg ‹_›) (.inr ‹_›) B
    · obtain ⟨⟨B, C⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      have odd : ¬ Y.ρ.Even := fun h => h.elim ‹_› ‹_›
      have l : (List.ofFn B ++ List.ofFn C).length = Y.ρ.padBytes := by rw [Row.padBytes, if_neg odd, List.length_append, List.length_ofFn, List.length_ofFn]
      refine ⟨_, l, ?_⟩
      rw [hC.1 _ fit.row _ l, if_neg odd, List.drop_left' (List.length_ofFn ..), Rust.fix_ofFn]
      congr 3
      funext i
      rw [fix, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2)]
      exact congrFun (Rust.fix_ofFn B) i
theorem commits (hR : Rows) (hC : Covers) (fit : Y.Fit) (v : Hash × Ogive.Pads Y.Γ) (hv : v ∈ (Ogive.commitLaw Y.Γ).support) :
    ∃ X : Stream, read X 0 64 = bits v.1 ∧ ∀ K ≤ 64, Y.ρ.pads X 64 K = (padsOf K v.2).map fun x => (first K x).map vals := by
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hv
  obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  choose b hb using fun t => pad_bytes hR hC fit (w t) (support_each _ w hw t)
  refine ⟨after (bits a) (cells Y.ρ.padBytes fun m => b (.ofNat _ m)), read_before _ _ (bits_length a), fun K k => ?_⟩
  rw [← pads_eq k, Row.pads]
  congr 1; funext j
  rw [read_after _ _ (bits_length a), read_cells _ _ (hb _).1, (hb _).2]
theorem masks (hC : Covers) (v : Resp) (hv : v ∈ Ogive.maskLaw.support) : ∃ X, mask X = vals v := by
  obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  refine ⟨cells 10 fun m => List.ofFn (B (.ofNat _ m)), (hC.2.2 _).trans (congrArg _ (funext fun i => ?_))⟩
  rw [cell_cells (fun m => B (.ofNat _ m)), Fin.ofNat_val_eq_self]
theorem shifts (hR : Rows) (fit : Y.Fit) (v : Option (Vec 5 ℤ)) (hv : v ∈ Y.Γ.D.shift.support) : ∃ X, shiftOf (cell X 1536 0) = v := by
  rw [← (Ogive.Main.padded _ (in_rows hR fit)).2.1] at hv
  obtain ⟨B, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  exact ⟨cells 1536 fun _ => List.ofFn B, by rw [cell_cells (fun _ => B)]⟩

/-- For each value that the oracle can give, some streams give it. -/
theorem points (hR : Rows) (hD : Draws) (hC : Covers) (fit : Y.Fit) (n : ℕ) (z : Point f Y.Γ) (v : z.Ans) (hv : v ∈ z.law.support) :
    ∃ X : Tag → List Bytes → Stream, ∀ φ : Fns, (∀ t F p, Owns n (.inl z) t F p → φ.flow F t.s p = X t p) → Gives φ n z v := by
  cases z with
  | stream key pid G x =>
    obtain ⟨X, hX⟩ := streams hR hD fit n x v hv
    exact ⟨fun t p => X t (p.drop 3), fun φ h => hX φ _ fun t p u => h _ _ _ (.stream key pid G x t p _ _ u rfl rfl)⟩
  | commit pid a K i sd =>
    obtain ⟨X, h1, h2⟩ := commits hR hC fit v hv
    refine ⟨fun _ _ => X, fun φ h ha hK => ?_⟩
    have e := h _ _ _ (.commit pid a K i sd _ _ ha hK rfl rfl)
    exact Prod.ext ((congrArg (read · 0 64) e).trans h1) ((congrArg (Y.ρ.pads · 64 K) e).trans (h2 K hK))
  | shift coin d k =>
    obtain ⟨X, e⟩ := shifts hR fit v hv
    exact ⟨fun _ _ => X, fun φ h hk => (hC.2.1 ..).trans ((congrArg (shiftOf <| cell · 1536 0) (h _ _ _ (.shift coin d k _ _ hk rfl rfl) :)).trans e)⟩
  | blind c lb => obtain ⟨X, e⟩ := masks hC v hv; exact ⟨fun _ _ => X, fun φ h => (congrArg mask (h _ _ _ (.blind c lb _ _ rfl rfl) :)).trans e⟩
  | mask pb i x => obtain ⟨X, e⟩ := masks hC v hv; exact ⟨fun _ _ => X, fun φ h => (congrArg mask (h _ _ _ (.mask pb i x _ _ rfl rfl) :)).trans e⟩
  | body ch i x =>
    refine ⟨fun _ _ => flowOf ((if v.1 = 1 then 1 else 0) :: bits v.2), fun φ h => ?_⟩
    have e : bodyPad φ (formOf f) (bits ch) (i + 1) (bits x) = (if v.1 = 1 then 1 else 0) :: bits v.2 :=
      (congrArg (read · 0 33) (h _ _ _ (.body ch i x _ _ rfl rfl) :)).trans (read_all _ (by simp))
    refine ⟨?_, by rw [e]; rfl⟩
    rw [e]; by_cases k : v.1 = 1 <;> simp [bitAt, k]
  | pool S J r => exact ⟨fun _ _ => flowOf (bits v), fun φ h a b => plain (h _ _ _ (.pool S J r _ _ a b rfl rfl) :)⟩
  | token pid a K i => exact ⟨fun _ _ => flowOf (bits v), fun φ h x y => plain (h _ _ _ (.token pid a K i _ _ x y rfl rfl) :)⟩
  | content pid S a K cm sum => exact ⟨fun _ _ => flowOf (bits v), fun φ h x y z w => plain (h _ _ _ (.content pid S a K cm sum _ _ x y z w rfl rfl) :)⟩
  | list pid S G w mu l => exact ⟨fun _ _ => flowOf (bits v), fun φ h a b c d => plain (h _ _ _ (.list pid S G w mu l _ _ a b c d rfl rfl) :)⟩
  | opened d coin => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.opened d coin _ _ rfl rfl) :)⟩
  | asked pb r => exact ⟨fun _ _ => flowOf (bits v), fun φ h id b s x y z => plain (h _ _ _ (.asked pb r id b s _ _ x y z rfl rfl) :)⟩
  | stage d m kit cts => exact ⟨fun _ _ => flowOf (bits v), fun φ h a b c e => plain (h _ _ _ (.stage d m kit cts _ _ a b c e rfl rfl) :)⟩
  | claim d o c cl pc => exact ⟨fun _ _ => flowOf (bits v), fun φ h x s y z => plain (h _ _ _ (.claim d o c cl pc s _ _ x y z rfl rfl) :)⟩
  | call d k => exact ⟨fun _ _ => flowOf (bits v), fun φ h x => plain (h _ _ _ (.call d k _ _ x rfl rfl) :)⟩
  | across lk d => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.across lk d _ _ rfl rfl) :)⟩
  | key lk d k b => exact ⟨fun _ _ => flowOf (bits v), fun φ h x => plain (h _ _ _ (.key lk d k b _ _ x rfl rfl) :)⟩
  | start lk d => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.start lk d _ _ rfl rfl) :)⟩
  | begin d G x y => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.begin d G x y _ _ rfl rfl) :)⟩
  | chain ch b x => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.chain ch b x _ _ rfl rfl) :)⟩
  | shows ch x => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.shows ch x _ _ rfl rfl) :)⟩
  | slot ch y i x => exact ⟨fun _ _ => flowOf (bits v), fun φ h => plain (h _ _ _ (.slot ch y i x _ _ rfl rfl) :)⟩
end Refine.Ogive.Play.Reading
