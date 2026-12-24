import Ogive.Proof.Three.RealToss
import Ogive.Proof.Three.BaseReads
/-! # The plain mode on fixed tables -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α γ : Type} (g : Table Γ) (A : Mat)

/-- The oracles in a table of cells. -/
def ora : Ogive.Table .three Γ := fun z => g (.ora z)
def W0 : Written Γ := fun _ => none
/-- What honest code reads in the plain mode. -/
def seen0 : Ogive.Table .three Γ
  | .inr (.inl (.stream key pid G x)) => if Γ.u ∈ G then ora g (pt (.stream key pid G x)) else ora g (pt (.stream (ora g (ky (.pool G pid))) pid G x))
  | .inr (.inr (.pool G pid)) => if Γ.u ∈ G then ora g (ky (.pool G pid)) else 0
  | z => ora g z
/-- The point is no stream and no key of a stream. -/
def Keyless : Ora .three Γ → Prop | .inr (.inl (.stream ..)) | .inr (.inr (.pool ..)) => False | _ => True
theorem seen0_keyless (z : Ora .three Γ) (h : Keyless z) : seen0 g z = ora g z := by
  rcases z with y | x | x
  · rfl
  · cases x <;> first | rfl | exact h.elim
  · cases x <;> first | rfl | exact h.elim
theorem blind_only {p : Three.Code Γ α} (h : Only Keyless p) : eval (seen0 g) p = eval (ora g) p := h.eval_congr (seen0_keyless g)
theorem eval_up' (p : Three.Code Γ α) : eval g (up p) = eval (ora g) p := eval_via g _ p
theorem noDraw_up' {p : Three.Code Γ α} (h : NoDraw p) : NoDraw (up p) := noDraw_via h fun _ => noDraw_call _
theorem look_plain (z : Ora .three Γ) : NoDraw (look .plain A W0 z) ∧ eval g (look .plain A W0 z) = seen0 g z := by
  rcases z with y | x | x
  · exact ⟨noDraw_call _, rfl⟩
  · cases x with
    | stream key pid G x =>
      simp only [look, seen0]; split_ifs
      · exact ⟨noDraw_call _, rfl⟩
      · cases x <;> exact ⟨noDraw_bind (noDraw_call _) fun _ => noDraw_call _, rfl⟩
    | _ => exact ⟨noDraw_call _, rfl⟩
  · cases x with
    | pool G pid => simp only [look, seen0]; split_ifs; exacts [⟨noDraw_call _, rfl⟩, ⟨trivial, rfl⟩]
    | _ => exact ⟨noDraw_call _, rfl⟩
theorem fixed_low {p : Three.Code Γ α} (h : NoDraw p) : fixed g (low .plain A W0 p) = .pure (eval (seen0 g) p) := by
  rw [low, fixed_via g fun z => (look_plain g A z).1, funext fun z => (look_plain g A z).2, fixed_eval _ h]

/-! ## Code that reads streams -/
section
variable (pid toss d₁ : Hash) (S : Seats Γ) (c : Fin 3) (j : ℕ)
theorem blind_stream (x : Use Γ) : eval (α := no_index x.Ans) (seen0 g) (stream pid S c x) = eval (ora g) (stream pid S c x) := by
  rw [eval_stream, eval_stream]
  by_cases h : Γ.u ∈ S.group c
  · rw [show seen0 g (.inr (.inr (.pool (S.group c) pid))) = ora g (.inr (.inr (.pool (S.group c) pid))) from if_pos h]; exact if_pos h
  · exact if_neg h
theorem blind_nonce : eval (seen0 g) (nonce A pid S toss j c) = eval (ora g) (nonce A pid S toss j c) := by rw [eval_nonce, eval_nonce, blind_stream]
theorem blind_drawn : eval (seen0 g) (drawn A pid S toss j c).run = eval (ora g) (drawn A pid S toss j c).run := by
  rw [eval_drawn, eval_drawn, blind_nonce, blind_stream]
theorem blind_count (s x k) : eval (seen0 g) (count A s S x k c) = eval (ora g) (count A s S x k c) := by
  simp only [count, eval_bind, eval_pure, blind_nonce, blind_stream]
theorem blind_halves : eval (seen0 g) (halves pid S d₁ c) = eval (ora g) (halves pid S d₁ c) := by simp only [eval_halves, eval_halfOf, blind_stream]
theorem eval_own [Zero α] (G : Ogive.Table .three Γ) (x : Fin 3 → Three.Code Γ α) : eval G (own c x) = fun k => if k = c + 1 then 0 else eval G (x k) := by
  simp only [own, eval_each, eval_ite, eval_pure]
theorem eval_staged [Zero α] (G : Ogive.Table .three Γ) (l : List γ) (x : Fin 64 → γ → Three.Code Γ α) :
    eval G (staged l x) = fun k => l[k.val]?.elim 0 fun y => eval G (x k y) := by simp only [staged, eval_each, eval_elim, eval_pure]
theorem blind_seal (lb) : eval (seen0 g) (sealOf S c lb) = eval (ora g) (sealOf S c lb) := blind_only g (only_sealOf fun _ => trivial)
theorem blind_covered (lb) : eval (seen0 g) (covered pid S c lb) = eval (ora g) (covered pid S c lb) := by
  simp only [covered, eval_each, eval_ite, eval_bind, eval_pure, blind_stream, eval_F]; rfl
theorem blind_veils (P : Pool Γ) (places kit) : eval (seen0 g) (veils pid P d₁ places kit c) = eval (ora g) (veils pid P d₁ places kit c) := by
  simp only [veils, eval_staged, blind_stream]
theorem blind_pieces (P : Pool Γ) (st) : eval (seen0 g) (pieces pid P st) = eval (ora g) (pieces pid P st) :=
  blind_only g (only_pieces fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩)
theorem blind_realO (P : Pool Γ) (r x₀ kit places) : eval (seen0 g) (realO A P pid r x₀ kit places c) = eval (ora g) (realO A P pid r x₀ kit places c) := by
  simp only [realO, eval_staged, eval_bind, eval_pure, blind_count, blind_only g (only_mask fun _ => trivial)]
end

/-! ## Calls that read a secret -/
/-- The answers to Sec in the plain mode. -/
def plainAns : (c : Sec Γ) → c.Ans
  | .look z => seen0 g z | .pub z => ora g z | .toss pid _ _ => g (.toss pid) | .cmt pid a K i => ownCell (ora g) i pid a K
  | .gated i P pid a K ct => eval (ora g) (gated i P pid a K ct) | .reveal .. | .opening .. | .note _ | .write _ => ()
  | .coin pid S p d₁ c => decide (update c (p + 1) 0 = eval (ora g) (own p (halves pid S d₁)))
  | .mask pb S p lb => ora g (pt (.mask pb (S p) (eval (ora g) (sealOf S p lb)))) | .unmask S lb _ => fun q => eval (ora g) (sealOf S q lb)
  | .blind S pid lb => ora g (pt (.blind (ora g (ky (.common (univ.image S) pid))) lb))
  | .guess S p lb v => decide (v = eval (ora g) (sealOf S p lb)) | .cell z => g z
def NoWrite : Sec Γ → Prop | .write _ => False | _ => True
theorem all (z : Ora .three Γ) : (fun _ => True) z := trivial
theorem fixed_sec (c : Sec Γ) (h : NoWrite c) : fixed g (serveSec .plain A c W0) = .pure (plainAns g c, W0) := by
  have T {β : Type} {p : Three.Code Γ β} (h : Only (fun _ => True) p) := fixed_low g A h.noDraw
  cases c with
  | write => exact h.elim
  | look z => simp only [serveSec]; rw [fixed_map, fixed_eval _ (look_plain g A z).1, (look_plain g A z).2, PMF.pure_map]; rfl
  | pub z => rcases z with y | x | x <;> rfl
  | toss | reveal | opening | note | cell => rfl
  | cmt pid a K i =>
    simp only [serveSec, if_true]
    rw [fixed_map, T, PMF.pure_map, blind_only g, eval_bind]
    exacts [rfl, only_bind (only_sdOf trivial fun _ => trivial) fun _ => only_H trivial, only_bind (only_sdOf trivial fun _ => trivial) fun _ => only_H trivial]
  | gated i P pid a K ct =>
    simp only [serveSec]
    rw [fixed_map, T (only_gated trivial (fun _ => trivial) fun _ _ => trivial), PMF.pure_map,
      blind_only g (only_gated trivial (fun _ => trivial) fun _ _ => trivial)]; rfl
  | coin pid S p d₁ c =>
    simp only [serveSec, if_true]
    rw [fixed_map, fixed_map, T (only_own fun _ _ => only_halves fun _ => ⟨trivial, fun _ => trivial⟩), PMF.pure_map, PMF.pure_map]
    simp only [plainAns, eval_own, blind_halves]
  | mask pb S p lb =>
    simp only [serveSec, if_true]
    rw [fixed_map, T, PMF.pure_map, blind_only g, eval_bind]
    exacts [rfl, only_bind (only_sealOf fun _ => trivial) fun _ => only_H trivial, only_bind (only_sealOf fun _ => trivial) fun _ => only_H trivial]
  | unmask S lb l =>
    simp only [serveSec]
    rw [fixed_bind, T (only_each fun _ => only_sealOf fun _ => trivial), PMF.pure_bind]
    simp only [eval_each, blind_seal]; rfl
  | blind S pid lb =>
    simp only [serveSec, if_true]
    rw [fixed_map, T, PMF.pure_map]
    exacts [rfl, only_bind (only_F trivial) fun _ => only_H trivial]
  | guess S p lb v =>
    simp only [serveSec, if_true]
    rw [fixed_map, fixed_map, T (only_sealOf fun _ => trivial), PMF.pure_map, PMF.pure_map, blind_seal]; rfl
theorem fixed_calm {p : C Γ α} (h : Only NoWrite p) : fixed g (p.serve (serveSec .plain A) W0) = .pure (eval (plainAns g) p, W0) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask c k ih =>
    show fixed g (serveSec .plain A c W0 >>= fun r => (k r.1).serve _ r.2) = _
    rw [fixed_bind, fixed_sec g A c h.1, PMF.pure_bind]; exact ih _ (h.2 _)
@[simp] theorem eval_sec (c : Sec Γ) : eval (α := no_index c.Ans) (plainAns g) (sec c) = plainAns g c := rfl
@[simp] theorem eval_run (p : Three.Code Γ α) : eval (plainAns g) (run p) = eval (seen0 g) p := eval_via _ _ p
@[simp] theorem eval_open' (p : Three.Code Γ α) : eval (plainAns g) (open' p) = eval (ora g) p := eval_via _ _ p
theorem calm_run {p : Three.Code Γ α} (h : Only (fun _ => True) p) : Only NoWrite (run p) := only_via h fun _ _ => only_call trivial
theorem calm_open' {p : Three.Code Γ α} (h : Only (fun _ => True) p) : Only NoWrite (open' p) := only_via h fun _ _ => only_call trivial
theorem calm_sec {c : Sec Γ} (h : NoWrite c) : Only NoWrite (sec c) := only_call h
end Ogive.Three.Proof.RealStep
