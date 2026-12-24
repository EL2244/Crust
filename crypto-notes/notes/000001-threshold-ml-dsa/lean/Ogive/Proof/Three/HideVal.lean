import Ogive.Proof.Plan.ThreeHideInv
/-! # Three signers on the box of terms: the values of handles in the early world -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} (G : Tb Γ)

/-- The values of handles in the early world. -/
abbrev vl : Vals Γ := Terms.val false G
theorem val_at (h : Hd Γ) : vl G h = cast ((box Γ).same h (vl G)) (G.pub (h.point (vl G))) := (Terms.val_eq G h).trans (if_neg (by simp))
/-- The key of a stream, sd, the true coin and a seal, read off the table. -/
def keyOn (X : Finset Γ.Party) (pid : Hash) : Key := G.pub (atF (.pool X pid))
def sdOn (pid : Hash) (a K : ℕ) (i : Γ.Party) : Salt := G.pub (atF (.tag i (G.pub (atH (.token pid a K i)))))
def strOn (pid : Hash) (X : Finset Γ.Party) (x : Use Γ) : x.Ans := G.pub (atH (.stream (keyOn G X pid) pid X x))
def coinOn (pid : Hash) (S : Seats Γ) (d₁ : Hash) (g : Fin 3) : Key :=
  (strOn G pid (S.group g) (.half d₁ (S g)) : Key) + (strOn G pid (S.group g) (.half d₁ (S (g + 1))) : Key)
def sealOn (S : Seats Γ) (p : Fin 3) (lb : Hash) : Key := G.pub (atF (.seal (S p) (S (p + 1)) lb)) + G.pub (atF (.seal (S p) (S (p + 2)) lb))
variable (pid : Hash) (a K j : ℕ) (i l m : Γ.Party) (X : Finset Γ.Party) (S : Seats Γ) (d : Hash) (p : Fin 3)
@[simp] theorem val_tok : vl G (.tok pid a K i) = G.pub (atH (.token pid a K i)) := val_at G _
@[simp] theorem val_sd : vl G (.sd pid a K i) = sdOn G pid a K i := (val_at G _).trans (congrArg (fun t => G.pub (atF (.tag i t))) (val_tok ..))
@[simp] theorem val_cmt : vl G (.cmt pid a K i) = G.pub (atH (.commit pid a K i (sdOn G pid a K i))) :=
  (val_at G _).trans (congrArg (fun t => G.pub (atH (.commit pid a K i t))) (val_sd ..))
@[simp] theorem val_key : vl G (.key X pid) = keyOn G X pid := val_at G _
@[simp] theorem val_str (x : Use Γ) : vl G (.str pid X x) = strOn G pid X x :=
  (val_at G _).trans (congrArg (fun t => G.pub (atH (.stream t pid X x))) (val_key ..))
@[simp] theorem val_toss : vl G (.toss pid) = G.pub (.toss pid) := val_at G _
@[simp] theorem val_coins : vl G (.coins pid X j) = strOn G pid X (.nonce (G.pub (.toss pid)) j) :=
  (val_at G _).trans (congrArg₂ (fun t u => G.pub (atH (.stream t pid X (.nonce u j)))) (val_key ..) (val_toss ..))
@[simp] theorem val_noise : vl G (.noise pid X j) = strOn G pid X (.noise (G.pub (.toss pid)) j) :=
  (val_at G _).trans (congrArg₂ (fun t u => G.pub (atH (.stream t pid X (.noise u j)))) (val_key ..) (val_toss ..))
@[simp] theorem val_gate : vl G (.gate l m d) = G.pub (atF (.gate l m d)) := val_at G _
@[simp] theorem val_seal : vl G (.seal l m d) = G.pub (atF (.seal l m d)) := val_at G _
@[simp] theorem val_cmn : vl G (.cmn X pid) = G.pub (atF (.common X pid)) := val_at G _
@[simp] theorem coinAt_val : coinAt (vl G) pid S d = coinOn G pid S d := funext fun _ => congrArg₂ (· + ·) (val_str ..) (val_str ..)
@[simp] theorem sealAt_val : sealAt (vl G) S p d = sealOn G S p d := congrArg₂ (· + ·) (val_seal ..) (val_seal ..)
@[simp] theorem val_shf : vl G (.shf pid S d j) = G.pub (atH (.shift (coinOn G pid S d) d j)) :=
  (val_at G _).trans (congrArg (fun t => G.pub (atH (.shift t d j))) (coinAt_val ..))
@[simp] theorem val_msk (pb : Hash) : vl G (.msk pb S p d) = G.pub (atH (.mask pb (S p) (sealOn G S p d))) :=
  (val_at G _).trans (congrArg (fun t => G.pub (atH (.mask pb (S p) t))) (sealAt_val ..))
@[simp] theorem val_bld : vl G (.bld S pid d) = G.pub (atH (.blind (G.pub (atF (.common (univ.image S) pid))) d)) :=
  (val_at G _).trans (congrArg (fun t => G.pub (atH (.blind t d))) (val_cmn ..))

/-! ## Points -/
theorem point_tok (v : Vals Γ) : (Hd.tok pid a K i).point v = atH (.token pid a K i) := rfl
theorem point_sd : (Hd.sd pid a K i).point (vl G) = atF (.tag i (G.pub (atH (.token pid a K i)))) := congrArg (fun t => atF (.tag i t)) (val_tok ..)
theorem point_cmt : (Hd.cmt pid a K i).point (vl G) = atH (.commit pid a K i (sdOn G pid a K i)) := congrArg (fun t => atH (.commit pid a K i t)) (val_sd ..)
theorem point_str (x : Use Γ) : (Hd.str pid X x).point (vl G) = atH (.stream (keyOn G X pid) pid X x) :=
  congrArg (fun t => atH (.stream t pid X x)) (val_key ..)
theorem point_shf : (Hd.shf pid S d j).point (vl G) = atH (.shift (coinOn G pid S d) d j) := congrArg (fun t => atH (.shift t d j)) (coinAt_val ..)
theorem point_msk (pb : Hash) : (Hd.msk pb S p d).point (vl G) = atH (.mask pb (S p) (sealOn G S p d)) :=
  congrArg (fun t => atH (.mask pb (S p) t)) (sealAt_val ..)

/-! ## What honest code reads -/
variable (A : Mat)
@[simp] theorem inner_fips (y : Bytes) : inner G A (.inl y) = G.pub (atY y) := rfl
theorem inner_stream (k : Key) (x : Use Γ) :
    inner G A (.inr (.inl (.stream k pid X x))) = if Γ.u ∈ X then G.pub (atH (.stream k pid X x)) else strOn G pid X x := by
  unfold inner seen look; dsimp only
  split_ifs
  · rfl
  · cases x <;> rfl
theorem inner_pool : inner G A (.inr (.inr (.pool X pid))) = if Γ.u ∈ X then keyOn G X pid else 0 := by
  unfold inner seen look; dsimp only
  split_ifs <;> rfl
/-- At all other points honest code reads the table. -/
theorem inner_other {z : Ora .three Γ} (h : ∀ k pid X x, z ≠ .inr (.inl (.stream k pid X x))) (h' : ∀ X pid, z ≠ .inr (.inr (.pool X pid))) :
    inner G A z = G.pub (.ora z) := by
  unfold inner seen look; split
  · exact (h _ _ _ _ rfl).elim
  · exact (h' _ _ rfl).elim
  · rcases z with y | x | x <;> rfl
theorem eval_stream (g : Fin 3) (x : Use Γ) : Hop.eval (inner G A) (stream (f := .three) pid S g x) = strOn G pid (S.group g) x := by
  show inner G A (.inr (.inl (.stream (inner G A (.inr (.inr (.pool (S.group g) pid)))) pid (S.group g) x))) = _
  rw [inner_stream, inner_pool]
  split_ifs with c
  · rw [if_pos c]; rfl
  · rfl
theorem eval_sdOf : Hop.eval (inner G A) (sdOf (f := .three) i pid a K) = sdOn G pid a K i := rfl
theorem eval_sealOf : Hop.eval (inner G A) (sealOf S p d) = sealOn G S p d := rfl
theorem eval_halves (g : Fin 3) : Hop.eval (inner G A) (halves (f := .three) pid S d g) = coinOn G pid S d g := by
  have e (l : Fin 3) : Hop.eval (inner G A) (if Form.three.Holds l g then halfOf (f := .three) pid S d g l else pure 0) =
      if l = g ∨ l = g + 1 then (strOn G pid (S.group g) (.half d (S l)) : Key) else 0 := by
    by_cases c : l = g ∨ l = g + 1
    · rw [if_pos c, if_pos (show Form.three.Holds l g from c)]; exact eval_stream ..
    · rw [if_neg c, if_neg (show ¬ Form.three.Holds l g from c)]; rfl
  simp only [halves, eval_map, eval_each, e, coinOn, Fin.sum_univ_three]
  fin_cases g <;> simp
  exact add_comm (G := Key) _ _
end Ogive.Three.Proof.Hide
