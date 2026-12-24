import Refine.MoulinMajorityFull.Proof.ClaimFedGame
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MoulinMajority.ByteMove
open Common (Layer Game Nothing)
variable {G : Setup} {α β : Type} (k : Kit G) (last last' : LayerOutput G β → State G → X Bool)

abbrev VC (last : LayerOutput G β → State G → X Bool) := (vault false (Party G → Bytes) (LayerOutput G β)).comp (core last)
theorem core_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (core last).inner V₀ = (core last').inner V₀ := by
  funext y s; cases y <;> rfl
theorem vc_host : (VC last).host = (VC last').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [core_inner last last']
theorem vc_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (VC last).inner V₀ = (VC last').inner V₀ := by
  funext y s
  cases y with
  | inl x => show right _ = right _; rw [vc_host last last']
  | inr z => rfl
theorem vc_first : (VC last).first = (VC last').first := by
  funext i
  show (right ((core last).first i) >>= _) = (right ((core last').first i) >>= _)
  rw [core_inner last last']
  rfl
theorem above_host : (above k last).host = (above k last').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [vc_inner last last']
theorem above_first : (above k last).first = (above k last').first := by
  funext i
  show (right ((VC last).first i) >>= _) = (right ((VC last').first i) >>= _)
  rw [vc_first last last', vc_inner last last']
  rfl
theorem obf_host : (onBytesFed k last).host = (onBytesFed k last').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [above_host k last last']
  rfl
theorem obf_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (onBytesFed k last).inner V₀ = (onBytesFed k last').inner V₀ := by
  funext y s
  cases y with
  | inl x => show right _ = right _; rw [obf_host k last last']
  | inr z => rfl
theorem ob_host : (onBytes k last).host = (onBytes k last').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [above_host k last last']
  rfl
theorem ob_inner {Z₀ : Type} (V₀ : Z₀ → Type) : (onBytes k last).inner V₀ = (onBytes k last').inner V₀ := by
  funext y s
  cases y with
  | inl x => show right _ = right _; rw [ob_host k last last']
  | inr z => rfl
theorem ob_first : (onBytes k last).first = (onBytes k last').first := by
  funext i
  show (right (((safe k true).comp (kemGame k)).first i) >>= _) = (right (((safe k true).comp (kemGame k)).first i) >>= _)
  rw [above_first k last last']
  rfl

section
variable (L : PlainRelay G α β) (out out' : β → D G (Bool × Win))
theorem gobf_inner {Z₀ : Type} (V₀ : Z₀ → Type) :
    ((approvalLayer k out).comp (onBytesFed k last)).inner V₀ = ((approvalLayer k out').comp (onBytesFed k last')).inner V₀ := by
  funext y s
  cases y with
  | inl x => show right (Law.nest _ _ x s) = right (Law.nest _ _ x s); rw [obf_inner k last last']; rfl
  | inr z => rfl
theorem gob_inner {Z₀ : Type} (V₀ : Z₀ → Type) :
    ((approvalLayer k out).comp (onBytes k last)).inner V₀ = ((approvalLayer k out').comp (onBytes k last')).inner V₀ := by
  funext y s
  cases y with
  | inl x => show right (Law.nest _ _ x s) = right (Law.nest _ _ x s); rw [ob_inner k last last']; rfl
  | inr z => rfl
theorem gob_first : ((approvalLayer k out).comp (onBytes k last)).first = ((approvalLayer k out').comp (onBytes k last')).first := by
  funext i
  show (right ((onBytes k last).first i) >>= _) = (right ((onBytes k last').first i) >>= _)
  rw [ob_first k last last', ob_inner k last last']
  rfl
theorem besideOn_host : (besideOn k L out last).host = (besideOn k L out' last').host := by
  show Law.nest _ _ = Law.nest _ _
  rw [gobf_inner k last last' out out']
theorem beside_first : (beside k L out last).first = (beside k L out' last').first := by
  funext i
  show (right (((approvalLayer k out).comp (onBytes k last)).first i) >>= _) =
    (right (((approvalLayer k out').comp (onBytes k last')).first i) >>= _)
  rw [gob_first k last last' out out', gob_inner k last last' out out']
  rfl
theorem toPoint_congr : toPoint k L out last = toPoint k L out' last' := by
  funext z
  rcases z with e | e | ((e | e | z) | f | e) <;> first | exact e.elim | rfl
theorem besideProg_step_congr : (besideProg k L out last).step = (besideProg k L out' last').step := by
  funext x u t
  show (fun r => (r.1, feedOut k L out last r.2)) <$>
      (raise ((besideOn k L out last).host x (feedIn k L out last t (List.ofFn u)))).via (toPoint k L out last) =
    (fun r => (r.1, feedOut k L out' last' r.2)) <$>
      (raise ((besideOn k L out' last').host x (feedIn k L out' last' t (List.ofFn u)))).via (toPoint k L out' last')
  rw [besideOn_host k last last' L out out', toPoint_congr k last last' L out out']
  rfl
theorem besideProg_first_congr : (besideProg k L out last).first = (besideProg k L out' last').first := by
  funext s
  show (fun r => r.1.2) <$> (popFeed (Party G → Dig) (raise ((beside k L out last).first ())) [s]).via (toPoint k L out last) =
    (fun r => r.1.2) <$> (popFeed (Party G → Dig) (raise ((beside k L out' last').first ())) [s]).via (toPoint k L out' last')
  rw [beside_first k last last' L out out', toPoint_congr k last last' L out out']
  rfl
end
end Refine.MoulinMajorityFull
