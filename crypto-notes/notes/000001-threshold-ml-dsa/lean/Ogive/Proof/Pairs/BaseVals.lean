import Ogive.Proof.Pairs.BaseOnly
/-! # The values of handles, as real code computes them -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
variable {slots : Bool} {Γ : Setting} {G : Table slots Γ} {v : Vals slots Γ}
/-- The handle has the value of G at its point. -/
def Fits (G : Table slots Γ) (v : Vals slots Γ) (h : Hd slots Γ) : Prop := v h = cast (h.same v) (G (h.point v))
/-- All handles with no cell of their own fit. -/
def Keeps (G : Table slots Γ) (v : Vals slots Γ) : Prop := ∀ h, h.own = false → Fits G v h
theorem Solves.keeps (h : Solves G v) : Keeps G v := fun x _ => h x
theorem Solves.fits (h : Solves G v) (x : Hd slots Γ) : Fits G v x := h x
theorem eval_both {α : Type} (c : Fin 2) (x : Fin 4 → Pairs.Code slots Γ α) : eval G (both c x) = (eval G (x (seat c 0)), eval G (x (seat c 1))) := by
  simp only [both, eval_bind, eval_pure]
theorem eval_read (u : Under) (lk : Key) : eval G (u.read lk) = cast (by cases u <;> rfl) (G (onH (u.at lk))) := by cases u <;> rfl
theorem eval_taken (pid) (S : Seats slots Γ) (p x) : eval G (taken pid S p x) = x + G (onF (.link (S (mateOf p)) (S p) pid)) := eval_map ..
theorem eval_halves₂ (pid) (S : Seats slots Γ) (d) (c : Fin 2) :
    eval G (halves pid S d c) = eval G (halfOf pid S d c (seat c 0)) + eval G (halfOf pid S d c (seat c 1)) := by
  rw [eval_halves]
  simp only [holds_iff]
  show ∑ l : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  fin_cases c <;> simp [groupOf, seat]
theorem key_add_self (x : Key) : x + x = 0 := by funext i; exact CharTwo.add_self_eq_zero _
namespace Keeps
variable (k : Keeps G v) (pid : Hash) (S : Seats slots Γ) (d : Hash)
include k
theorem key (J) : v (.key J pid) = G (onF (.pool J pid)) := k _ rfl
theorem tok (a K i) : v (.tok pid a K i) = G (onH (.token pid a K i)) := k _ rfl
theorem gate (l m ct) : v (.gate l m ct) = G (onF (.gate l m ct)) := k _ rfl
theorem pad (l m) : v (.pad l m pid) = G (onF (.link l m pid)) := k _ rfl
theorem tag (a K i) : v (.tag pid a K i) = eval G (sdOf i pid a K) := by
  rw [eval_sdOf, ← k.tok]; exact k _ rfl
theorem str_of {x : Use Γ} (h : Fits G v (.str pid S x)) : v (.str pid S x) = eval G (stream pid S (hidden Γ) x) := by
  rw [eval_stream, ← k.key]; exact h
theorem half (i) : v (.str pid S (.half d i)) = eval G (stream pid S (hidden Γ) (.half d i)) := k.str_of pid S (k _ rfl)
theorem mate (i) : v (.str pid S (.mate d i)) = eval G (stream pid S (hidden Γ) (.mate d i)) := k.str_of pid S (k _ rfl)
theorem link {l : Fin 4} (e : groupOf l ≠ hidden Γ) : v (.str pid S (.link (S l))) = eval G (link pid S l) := by
  rw [Pairs.link, ne_iff_succ.1 e, two_succ]; exact k.str_of pid S (k _ rfl)
theorem under {l : Fin 4} (e : groupOf l ≠ hidden Γ) (δ u) : v (.under pid S l δ u) = eval G (u.read (eval G (Pairs.link pid S l) + δ)) := by
  rw [← k.link pid S e, eval_read]; exact k _ rfl
theorem under₀ (b u) : v (.under pid S (inA Γ b) 0 u) = eval G (u.read (eval G (Pairs.link pid S (inA Γ b)))) := by
  rw [k.under pid S (group_inA_ne b), add_zero]
theorem pair (u : Under) : (v (.under pid S (inA Γ 0) 0 u), v (.under pid S (inA Γ 1) 0 u)) =
    eval G (both (hidden Γ + 1) fun j => do u.read (← Pairs.link pid S j)) := by rw [eval_both]; simp only [eval_bind, k.under₀]
theorem mates : (v (.str pid S (.mate d (S (inB Γ 0)))), v (.str pid S (.mate d (S (inB Γ 1))))) =
    eval G (both (hidden Γ) fun j => stream pid S (hidden Γ) (.mate d (S j))) := by rw [eval_both, k.mate, k.mate]
theorem keys (n b) : keysAt v pid S d n b = eval G (keys pid S (hidden Γ) d n b) := by
  simp only [keysAt, k.under₀, Pairs.keys, eval_both, eval_bind]; rfl
theorem piece : piece v pid S d = eval G (coinOf pid S d (hidden Γ)) := by
  simp only [Sym.piece, k.under₀, k.half, coinOf, eval_both, eval_bind, eval_pure, eval_halves₂]; rfl
theorem coin : coinWith Γ (eval G (coinOf pid S d (hidden Γ + 1))) (Sym.piece v pid S d) = eval G (each 2 (coinOf pid S d)) := by
  rw [k.piece, eval_each]; exact coinWith_self fun c => eval G (coinOf pid S d c)
/-- The string that the place p of B sends to its mate. -/
theorem string {p : Fin 4} (e : groupOf p = hidden Γ) (A s) : (Look.string pid S p).view A s v =
    eval G (Pairs.link pid S (mateOf p)) + G (onF (.link (S p) (S (mateOf p)) pid)) := by
  rw [Look.view, k.link pid S (by rw [group_mate, e]; exact succ_ne _), k.pad]
theorem salted (a K i l ct A s) : (Look.salted pid a K i l ct : Look slots Γ).view A s v = eval G (sdOf i pid a K) + G (onF (.gate l i ct)) := by
  rw [Look.view, k.tag, k.gate]
theorem sho_of {c n} (h : Fits G v (.sho pid S d c n)) :
    v (.sho pid S d c n) = G (onH (.shows (chainAt v pid S d c) (eval G (Pairs.keys pid S (hidden Γ) d n true)))) := by rw [← k.keys]; exact h
theorem sho (x n) : v (.sho pid S d (.inl x) n) = G (onH (.shows x (eval G (Pairs.keys pid S (hidden Γ) d n true)))) := k.sho_of pid S d (k _ rfl)
omit k in
theorem slo_of {c n p x} (h : Fits G v (.slo pid S d c n p x)) :
    v (.slo pid S d c n p x) = G (onH (.slot (chainAt v pid S d c) (v (.sho pid S d c n)) (S p) x)) := h
theorem slo (y n p x) : v (.slo pid S d (.inl y) n p x) = G (onH (.slot y (v (.sho pid S d (.inl y) n)) (S p) x)) := k _ rfl
theorem first (h : Fits G v (.ch pid S d .first)) : v (.ch pid S d .first) = eval G (Pairs.begin pid S (hidden Γ) d) := by
  simp only [Pairs.begin, eval_bind]
  rw [← k.mates]
  exact h.trans (congrArg (fun y => G (onH (.begin d _ _ y))) (k.pair pid S (.start d)))
theorem root {x n} (h : Fits G v (.ch pid S d (.root x n))) :
    v (.ch pid S d (.root x n)) = G (onH (.chain x true (eval G (Pairs.keys pid S (hidden Γ) d n false)))) := by rw [← k.keys]; exact h
theorem next {c f n} (h : Fits G v (.ch pid S d (.next c f n))) : v (.ch pid S d (.next c f n)) =
    G (onH (.chain (v (.ch pid S d c)) f (if f then eval G (Pairs.keys pid S (hidden Γ) d n false) else 0))) := by rw [← k.keys]; exact h
theorem com {p a K} (h : Fits G v (.com pid S p a K)) : v (.com pid S p a K) = ownCell G (S p) pid a K := by rw [ownCell, ← k.tag]; exact h
theorem shf {κ n} (h : Fits G v (.shf pid S d κ n)) :
    v (.shf pid S d κ n) = G (onH (.shift (coinWith Γ κ (eval G (coinOf pid S d (hidden Γ)))) d n)) := by rw [← k.piece]; exact h
end Keeps
theorem Fits.bod {pid S d c p x} (h : Fits G v (.bod pid S d c p x)) : v (.bod pid S d c p x) = G (onH (.body (v (.ch pid S d c)) (S p) x)) := h
namespace Solves
variable (h : Solves G v) (A : Mat) (s : Pair) (pid : Hash) (S : Seats slots Γ) (j : ℕ)
include h
theorem str (x : Use Γ) : v (.str pid S x) = eval G (stream pid S (hidden Γ) x) := h.keeps.str_of pid S (h _)
theorem nonce : nonceAt A v pid S j = eval G (nonce A pid S pid j (hidden Γ)) := by rw [eval_nonce, ← h.str]; rfl
/-- The flag and the response of B at an attempt whose toss is its pool. -/
theorem tested (s' : Fin 2 → Pair) (e : s' (hidden Γ) = s) {x : Attempt} (t : x.toss = x.pid) (c) : eval G (tested S A s' (hidden Γ) x c) =
    ((Look.flag x.pid S x.j c).view A s v, (Look.resp x.pid S x.j c).view A s v) := by
  simp only [Pairs.tested, eval_bind, eval_pure, Look.view, h.nonce, h.str, e, t]
end Solves
end Ogive.Pairs.Sym
