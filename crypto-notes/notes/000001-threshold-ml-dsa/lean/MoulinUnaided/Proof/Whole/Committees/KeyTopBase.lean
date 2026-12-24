import MoulinUnaided.Proof.Whole.Channels.KeyTop
import MoulinUnaided.Proof.Whole.Committees.KeyBridge
import MoulinUnaided.Proof.Whole.Committees.VaultKemHyb
import MoulinUnaided.Proof.Whole.Committees.VaultLazyNamed
open _root_.Common Common.Coin Common.Hop Shared.Gauss Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map val_sample val_aside avg_bind' avg_map odds_val)
variable {G : Setup} {T : Kinds} {α β γ ω Q Z : Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G}
  (K : Kem) (nb : ℕ) (f : Public N → Prf G T) {Λ : Layer I R₀ α (Public N) Nothing Bool} {B : Net G T I R₀} (S : Sight B Λ.σ)
  (A : I × (Host N → Bytes) → Common.Prog (Up B N) (Up.Reply B N) α)

theorem lawM_setup_bind (k : (Host N → Bytes × Bytes) × (Slot N → Block) → M Bool) : distM 0 (setup K >>= k) true =
    avg (Common.unif ((Host N → Wide) × (Slot N → Block))) fun w => distM 0 (k (K.gen ∘ w.1, w.2)) true := by
  rw [avg_pair, ← Cipher.lawM_setup K 0 fun y => distM 0 (k y) true, lawM_bind, PMF.bind_apply]; rfl
theorem keyed_eq : (keyed N K nb f Λ S).chance A = mixed K f 0 (called (N := N) K nb S A) 0 0 := by
  rw [Game.chance, odds_val, Cipher.mixed_eq, keyed, atop_eq (φ := fun _ _ => ()) (h := fun w => fun
    | .dec a y, _ => pure (K.dec (K.gen (w.1 a)).2 y, ())
    | .table s x, _ => pure (f (Drawn.of K w.1 w.2).pk ((Drawn.of K w.1 w.2).table s).2 x, ())
    | .named _ x, _ => pure (f (Drawn.of K w.1 w.2).pk 0 x, ())) (hs := rfl)
    (ha := fun w y t F₀ F g => by cases y <;> (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))), avg_pair]
  refine congrArg _ (congrArg _ (funext fun w => congrArg _ (funext fun m =>
    (mean_const (Common.unif (Slot N → Block)) _).symm.trans ?_)))
  refine congrArg _ (funext fun u => congrArg (fun h => distM 0 (Over.under _ Coin.call h ()) true) (funext₂ fun y _ => ?_))
  cases y <;> rfl
theorem kem_eq (s : Slot N) : K.cca ((toKem K nb f Λ S s).run A) = K.ccaM 0 (kemOn K f (called K nb S A) s) := by
  have e (key : Bytes) (c : Bytes × Block) (d : Bytes → Option Block) :
      Hop.val Tool.Hyb.nil (fun b _ => indB b) (((toKem K nb f Λ S s).run A (key, c)).via fun y => pure (d y)) () =
      distM 0 ((kemOn K f (called K nb S A) s key c).under Coin.call (fun y _ => pure (d y, ())) ()) true := by
    rw [Tool.Hyb.val_via, toKem, atop_eq (φ := fun _ _ => ()) (hs := rfl) (h := fun w => fun
      | .dec a y, _ => pure (if a = s.1 then (d y).getD 0 else K.dec (K.gen (w.1 a)).2 y, ())
      | .table s' x, _ =>
        let c' := K.enc (update (fun a => (K.gen (w.1 a)).1) s.1 key s'.1) (w.2.1 s')
        pure (f (update (fun a => (K.gen (w.1 a)).1) s.1 key) (if s' = s then c else (c'.1, if place s' < place s then w.2.2 s' else c'.2)).2 x, ())
      | .named _ x, _ => pure (f (update (fun a => (K.gen (w.1 a)).1) s.1 key) 0 x, ())) (ha := fun w y t F₀ F g => ?_)]
    · unfold kemOn
      rw [Cipher.under_bind, Cipher.under_setup, lawM_setup_bind, avg_pair, avg_pair]
      refine congrArg _ (funext fun w => ?_)
      rw [mean_flat_prod]
      refine congrArg _ (funext fun m => ?_)
      rw [Cipher.under_bind, Cipher.under_unif, lawM_unif_bind]
      refine congrArg _ (funext fun u => ?_)
      rw [Cipher.under_under]
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h ()) true) (funext₂ fun y _ => ?_)
      cases y with
      | dec a y => dsimp only; split_ifs <;> rfl
      | _ => rfl
    · cases y with
      | dec a y =>
        dsimp only
        split_ifs
        · exact (val_map ..).trans ((val_below ..).trans ((avg_pure _ _).trans (by symm; exact avg_pure _ _)))
        · (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
      | _ => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
  unfold Kem.cca Kem.ccaM
  simp only [odds_val, val_bind, val_sample, e, PrM, lawM_unif_bind, avg_pair, mean_flat_prod]
theorem table_eq : prf (joint N f) ((toTable N K nb f Λ S).run A) = prfM 0 (joint N f) (tableOn (N := N) K f (called K nb S A)) :=
  prf_eq (joint N f) fun ω h s => by
    rw [toTable, atop_eq (φ := fun t _ => t) (hs := rfl) (h := fun w => fun
      | .dec a y, t => pure (K.dec (K.gen (w.1 a)).2 y, t) | .table s x, t => h (s, (Drawn.of K w.1 w.2).pk, x) t
      | .named _ x, t => pure (f (Drawn.of K w.1 w.2).pk 0 x, t))
      (ha := fun w y t F₀ F g => ?_)]
    · unfold tableOn
      rw [under_setup, lawM_setup_bind]
      refine congrArg _ (funext fun w => ?_)
      rw [under_under]
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h s) true) (funext₂ fun y t => ?_)
      cases y with
      | table s x => simp only [inner_map, Functor.map_map]; exact ((id_map _).trans (inner_ask _ h t)).symm
      | _ => rfl
    · cases y with
      | table s x => exact val_below _ _ (s, _, x) ..
      | _ => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
theorem tabled_update {d d'} (F : Table N T) (s : Slot N) (x : Input G T) (v : x.Val) :
    (fun y : Slot N × Input G T => @update _ _ d F (.table s x) (some v) (.table y.1 y.2)) =
      @update _ _ d' (fun y : Slot N × Input G T => F (.table y.1 y.2)) (s, x) (some v) := by
  funext y
  by_cases e : y = (s, x)
  · subst e; simp only [update_self]
  · rw [update_of_ne e, update_of_ne fun h => e (by cases y; cases h; rfl)]
theorem pair_eq : prf (joint N f) ((toPair N K nb f Λ S).run A) = prfM 0 (joint N f) (pairOn (N := N) K f (called K nb S A)) :=
  prf_eq (joint N f) fun ω h s => by
    rw [toPair, atop_eq (φ := fun t F => (fun y : Slot N × Input G T => F (.table y.1 y.2), t)) (hs := rfl) (h := fun w => fun
      | .dec a y, t => pure (K.dec (K.gen (w.1 a)).2 y, t) | .table s x, t => (fun r => (r.1, r.2, t.2)) <$> lazily (s, x) t.1
      | .named n x, t => (fun r => (r.1, t.1, r.2)) <$> h (n, (Drawn.of K w.1 w.2).pk, x) t.2) (ha := fun w y t F₀ F g => ?_)]
    · unfold pairOn
      rw [under_setup, lawM_setup_bind]
      refine congrArg _ (funext fun w => ?_)
      rw [under_under']
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h _) true) (funext₂ fun y t => ?_)
      cases y with
      | dec => rfl
      | table s x => simp only [inner_lazily, Functor.map_map]
      | named n x => simp only [inner_map, Functor.map_map]; exact congrArg _ (inner_ask _ h t.2).symm
    · cases y with
      | dec => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
      | named n x => rw [lawM_map, Tool.Hyb.avg_map]; exact val_below _ _ (n, _, x) ..
      | table s x =>
        refine (val_table _ (sides Λ) (Sum.inr (Ora.table s x)) ..).trans ?_
        rw [tab_right, Tool.Hyb.avg_map, lawM_map, Tool.Hyb.avg_map, ← tab_lazily]
        unfold tab
        dsimp only
        cases F (.table s x) with
        | some v => exact (avg_pure _ _).trans (by symm; exact avg_pure _ _)
        | none =>
          exact (Tool.Hyb.avg_map ..).trans ((congrArg _ (funext fun v => congrArg (g v F₀ ⟨·, t⟩) (tabled_update (d' := fun _ _ => propDecidable _) F s x v))).trans
            (by symm; exact Tool.Hyb.avg_map ..))
end MoulinUnaided.Whole.Pairwise.OnHosts
