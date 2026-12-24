import Ogive.Proof.Three.HideLateBase
/-! # The late vault on the box: what its code reads -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Late
open Classical Finset Common Common.Hop Terms Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} (G : (box Γ).Table) {s : (box Γ).State} {w : Written Γ} (A : Mat)

theorem sum_held {M : Type} [AddCommMonoid M] (y : Fin 3 → M) (g : Fin 3) (P : Fin 3 → Prop) [DecidablePred P] (h : ∀ l, P l ↔ l = g ∨ l = g + 1) :
    (∑ l, if P l then y l else 0) = y g + y (g + 1) := by
  simp only [h]; fin_cases g <;> simp [Fin.sum_univ_three, add_comm]
theorem sum_others {M : Type} [AddCommMonoid M] (y : Fin 3 → M) (p : Fin 3) : (∑ l, if l = p then 0 else y l) = y (p + 1) + y (p + 2) := by
  fin_cases p <;> simp [Fin.sum_univ_three, add_comm]

/-! ## Values of handles -/
theorem val_key (Q pid) : val true G (.key Q pid) = G.pub (atF (.pool Q pid)) := val_kept G (h := .key Q pid) nofun
theorem val_sd (pid a K i) : val true G (.sd pid a K i) = G.pub (atF (.tag i (val true G (.tok pid a K i)))) := val_kept G (h := .sd pid a K i) nofun
theorem val_gate (l m ct) : val true G (.gate l m ct) = G.pub (atF (.gate l m ct)) := val_kept G (h := .gate l m ct) nofun
theorem val_seal (l m lb) : val true G (.seal l m lb) = G.pub (atF (.seal l m lb)) := val_kept G (h := .seal l m lb) nofun
theorem val_toss (pid) : val true G (.toss pid) = tbl G (.toss pid) := val_kept G (h := .toss pid) nofun
theorem val_cmt (pid a K i) : val true G (.cmt pid a K i) = tbl G (.cmt pid a K i) := val_own G (h := .cmt pid a K i) rfl
theorem val_coins (pid Q j) : val true G (.coins pid Q j) = tbl G (.coins₀ pid Q j) := val_own G (h := .coins pid Q j) rfl
theorem val_noise (pid Q j) : val true G (.noise pid Q j) = tbl G (.noise₀ pid Q j) := val_own G (h := .noise pid Q j) rfl
theorem val_shf (pid S d₁ k) : val true G (.shf pid S d₁ k) = tbl G (.shf pid S d₁ k) := val_own G (h := .shf pid S d₁ k) rfl
theorem val_msk (pb S p lb) : val true G (.msk pb S p lb) = tbl G (.msk pb S p lb) := val_own G (h := .msk pb S p lb) rfl
theorem val_bld (S pid lb) : val true G (.bld S pid lb) = tbl G (.bld S pid lb) := val_own G (h := .bld S pid lb) rfl
theorem val_str {pid Q} (x) (m : Γ.u ∉ Q) : val true G (.str pid Q x) = tbl G (.str pid Q x) := val_own G (h := .str pid Q x) (decide_eq_true m)

/-! ## Public calls and calls of honest code -/
/-- The written values of the vault give the public answers of the box. -/
def Shows (w : Written Γ) (s : (box Γ).State) : Prop := ∀ x, (w x).getD (G.pub (atH x)) = s.now true G (atH x)
theorem seenPub_H (x : Point .three Γ) : seenPub (tbl G) w (.inr (.inl x)) = (w x).getD (G.pub (atH x)) := by
  unfold seenPub; simp only [Proof.pub]; cases w x <;> rfl
theorem seen_pool (Q pid) : seen .late A (tbl G) w (.inr (.inr (.pool Q pid))) = if Γ.u ∈ Q then G.pub (atF (.pool Q pid)) else 0 := by
  unfold seen; simp only [Proof.look]; split_ifs <;> rfl
theorem seen_stream (key pid Q x) : seen .late A (tbl G) w (.inr (.inl (.stream key pid Q x))) =
    if Γ.u ∈ Q then (w (.stream key pid Q x)).getD (G.pub (atH (.stream key pid Q x))) else tbl G (.str pid Q x) := by
  unfold seen; simp only [Proof.look]; split_ifs
  · exact seenPub_H G _
  · cases x <;> rfl
theorem eval_low (p : Three.Code Γ α) : eval (tbl G) (low .late A w p) = eval (seen .late A (tbl G) w) p := eval_via ..
theorem seen_sealOf (S p lb) : eval (seen .late A (tbl G) w) (sealOf S p lb) = sealAt (val true G) S p lb := by
  simp only [sealOf, eval_bind, eval_pure, sealAt, val_seal]; rfl
variable {G} (c : s.Sound true G) (W : Shows G w s)
include c W
theorem seenPub_now (z : Ora .three Γ) : seenPub (tbl G) w z = s.now true G (.ora z) := by
  have off (z : Ora .three Γ) (n : ∀ x, z ≠ .inr (.inl x)) : s.now true G (.ora z) = G.pub (.ora z) := State.now_of_none fun k => by
    obtain ⟨h, -, -, o, e⟩ := c.written _ k
    cases h <;> first | exact n _ (Cell.ora.inj e).symm | cases o
  rcases z with y | x | x
  · exact (off _ fun _ e => by cases e).symm
  · exact (seenPub_H G x).trans (W x)
  · exact (off _ fun _ e => by cases e).symm
theorem seen_str {pid : Hash} {S : Seats Γ} {g : Fin 3} {x : Use Γ} (m : Hd.str pid (S.group g) x ∈ s.made) :
    eval (seen .late A (tbl G) w) (stream pid S g x) = val true G (.str pid (S.group g) x) := by
  rw [eval_stream, seen_stream]
  split_ifs with k
  · rw [seen_pool, if_pos k, W, ← val_key]
    exact now_kept c m (by simp [Hd.own, k])
  · exact (val_str G x k).symm
theorem seen_sdOf {pid a K i} (m : Hd.tok pid a K i ∈ s.made) : eval (seen .late A (tbl G) w) (sdOf i pid a K) = val true G (.sd pid a K i) := by
  have : seen .late A (tbl G) w (.inr (.inl (.token pid a K i))) = val true G (.tok pid a K i) :=
    (seenPub_now c W (.inr (.inl (.token pid a K i)))).trans (now_kept c m nofun)
  rw [eval_sdOf, this, val_sd]; rfl
theorem seen_halves {pid S d₁} (m : ∀ h ∈ Hd.halves pid S d₁, h ∈ s.made) (g : Fin 3) :
    eval (seen .late A (tbl G) w) (halves pid S d₁ g) = coinAt (val true G) pid S d₁ g := by
  have e (l : Fin 3) (k : l = g ∨ l = g + 1) : eval (seen .late A (tbl G) w) (halfOf pid S d₁ g l) = val true G (.half pid S d₁ g l) :=
    seen_str A c W (m _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, by rcases k with rfl | rfl <;> simp⟩))
  refine (eval_halves ..).trans ((@sum_held _ _ _ g (Form.three.Holds · g) (fun _ => propDecidable _) fun _ => Iff.rfl).trans ?_)
  exact congrArg₂ (· + ·) (e g (.inl rfl)) (e (g + 1) (.inr rfl))
theorem seen_gated {i} {P : Pool Γ} {pid a K ct} (m : Hd.tok pid a K i ∈ s.made) : eval (seen .late A (tbl G) w) (gated i P pid a K ct) =
    (Gated.view ⟨i, P.S, P.p, pid, a, K, ct⟩ (val true G), fun l => if l = P.p then 0 else val true G (.gate i (P.S l) ct)) := by
  have e (l m : Γ.Party) : eval (seen .late A (tbl G) w) (F (.gate l m ct) : Three.Code Γ Salt) = val true G (.gate l m ct) := (val_gate G l m ct).symm
  simp only [gated, eval_bind, eval_pure, eval_each, eval_ite, seen_sdOf A c W m, e]
  exact Prod.ext ((congrArg _ (sum_others _ _)).trans (add_assoc ..).symm) rfl
end Ogive.Three.Proof.Hide.Late
