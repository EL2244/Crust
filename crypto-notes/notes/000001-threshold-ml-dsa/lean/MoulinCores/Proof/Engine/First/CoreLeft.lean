import MoulinCores.Proof.Engine.LateLeft
import MoulinCores.Proof.Engine.First.Core

/-! # Late draws on the left side, for callers with the further calls -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateLeft LateLeft.Streams Core
namespace CoreLeft
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s : F.Home C C'} {f : (F.setting C C').Func}

/-- The code of a host with the further calls. -/
def wide (N : Counts) (key : Key) (k : (x : F.Turn (F.setting C C').Adv) → Left F C C' → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C')) :
    (x : Core.Q F C C') → Left F C C' → O F C C' (Core.QV F C C' x × Left F C C')
  | .inl x, u => code k (·.1.desk.book) x u
  | .inr x, u => extraL N key x u
theorem odds_wide (A : Prog (Core.Q F C C') (Core.QV F C C') Prop) (k) (u : Left F C C') (T) :
    odds A (wider (host k (·.1.desk.book)) (extraL N key)) (u, T) = mean (lawWith (ro ν) (Prod.fst <$> A.serve (wide N key k) u) T) fun r => ind r.1 := by
  have : wider (host k (·.1.desk.book)) (extraL N key) = under (ro ν) (wide N key k) := funext₂ fun x u => by
    rcases x with ((z | x) | x) | x <;> rfl
  rw [mean_lawWith_map, mean_lawWith_serve, Core.odds, this]

/-- The further calls change the store or the book alone. -/
theorem extra_kept (h : Inv X f) (x) : Leaves (fun r => Kept X f r.2.2) (extraL N key x (s, f)) := by
  cases x
  case tags k d => show Kept X f (ite _ _ _); split_ifs; exacts [h.store _, h.kept]
  case book x => exact leaves_map (leaves_all _ fun _ => h.kept)
  all_goals exact h.kept
theorem extra_hid (x) (t) : extraL N key x (s, withHid t f) = moved t <$> extraL N key x (s, f) := by
  cases x
  case tags k d =>
    simp only [extraL, map_pure, moved]
    rw [show MayTag s.toFront (withHid t f) = MayTag s.toFront f from rfl]
    split_ifs <;> rfl
  case book x => simp only [extraL, Functor.map_map]; rfl
  all_goals rfl
theorem extra_good (h : Tied X s f) (x) :
    Leaves (fun r => Kept.Good X s f r.2.1 r.2.2 ∧ r.2.2.records = f.records ∧ r.2.1.orders = s.orders ∧ r.2.1.noise = s.noise) (extraL N key x (s, f)) := by
  cases x
  case tags k d =>
    show Kept.Good X s f s (ite _ _ _) ∧ Func.records (ite _ _ _) = _ ∧ _
    split_ifs
    · exact ⟨⟨Kept.tied_step h (Kept.same h.runs (h.runs.inv.store _).1 rfl rfl rfl rfl), fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨Kept.good_refl h, rfl, rfl, rfl⟩
  case book x =>
    refine leaves_map ?_
    unfold booked
    split_ifs with c
    · exact leaves_map (leaves_mono (leaves_via (Kept.late_moves c) _) fun r m => ⟨Kept.good_moves h m rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩)
    · exact ⟨Kept.good_refl h, rfl, rfl, rfl⟩
  all_goals exact ⟨Kept.good_refl h, rfl, rfl, rfl⟩
theorem extra_patch (h : Tied X s f) (x) (m) :
    extraL N key x (patch key (s, f) m) = (fun r => (r.1, patch key r.2 m)) <$> extraL N key x (s, f) := by
  cases x
  case tags k d =>
    simp only [extraL, LateLeft.patch, map_pure]
    by_cases c : MayTag s.toFront f
    · rw [if_pos c]; exact congrArg (fun y => pure ((), _, y)) (if_pos c)
    · rw [if_neg c]; exact congrArg (fun y => pure ((), _, y)) (if_neg c)
  case book x => simp only [extraL, LateLeft.patch, Functor.map_map]; rfl
  case signer j a ν κ =>
    simp only [extraL, LateLeft.patch, map_pure]
    refine congrArg (fun y => pure (y, _)) ?_
    unfold Core.guard
    by_cases c : Owns s.toFront j a .attempts
    · have : noiseAt (s, f) m a j = s.noise a j := by
        unfold noiseAt; dsimp only
        split
        · rename_i o ho; exact dif_neg fun d => h.passed j a.1 o c.1 ho d.1
        · rfl
      simp only [this]; rfl
    · simp only [if_neg c]; rfl
  all_goals rfl

theorem noise (g : Given X) (A : Prog (Core.Q F C C') (Core.QV F C C') Prop) (t) :
    (Prod.fst <$> A.serve (wide N key (Over.left N X key)) ({}, first t)).Same (Prod.fst <$> A.serve (wide N key (midLeft N X key)) ({}, first t)) :=
  serve_cells (k := wide N key (Over.left N X key)) (k' := wide N key (midLeft N X key)) (patch key) post (fun u => Tied X u.1 u.2)
    (fun x u hu => by
      rcases x with x | x
      exacts [(code_cells g keeps x u hu).1, leaves_mono (extra_good hu x) fun _ a => a.1.1])
    (fun x u hu => by
      rcases x with x | x
      · exact (code_cells g keeps x u hu).2
      · exact .inl ⟨leaves_mono (extra_good hu x) fun r a => post_congr (fun o j => by unfold LateLeft.Pending; rw [a.2.1]) a.1.2, extra_patch hu x⟩)
    A ({}, first t) 0 (tied_first t) fun a => if_neg fun ⟨_, _, e, _⟩ => nomatch e
end CoreLeft
open CoreLeft

theorem coreLeft : CoreLeft := by
  intro p F C C' X N key A g
  have no (t rid) : ¬ Born (first (F := F) (C := C) (C' := C') t) rid := fun ⟨_, _, e, _⟩ => nomatch e
  have a := serve_fill (k := wide N key (midLeft N X key)) (k' := wide N key (written N X key)) fill (fun u => Inv X u.2)
    (fun x u hu => by
      rcases x with x | x
      exacts [(code_step g key x u hu).1, leaves_mono (extra_kept hu x) fun _ a => a.1])
    (fun x u hu => by
      rcases x with x | x
      exacts [(code_step g key x u hu).2, idle (fun t => extra_hid x _) (extra_kept hu x)])
    A ({}, first fun _ => (default, 0)) (inv_first _)
  have b := (Prog.Same.serve_host A (k := wide N key (lateLeft N X key)) (k' := wide N key (written N X key)) (fun x u => by
      rcases x with x | x
      exacts [code_written key x u, .refl _]) ({}, first fun _ => (default, 0))).map Prod.fst
  simp only [odds_wide]
  rw [b _ _ _, ← ((fill_same _ _).symm.trans a) _ _ _, mean_lawWith_sample_seq]
  refine le_of_eq (congrArg _ (funext fun t => ?_))
  rw [show hidOf (first fun _ => (default, 0)) t = t from funext fun rid => if_neg (no _ rid), noise g A t _ _ _]
  rfl

end MoulinCores.Run
