import Gyre.Party.Proof.SeedShape
import Gyre.Party.Proof.SeedTools
import Gyre.Links.Proof.SplitLate
/-! # Project: the right game is the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids : Fin p.N → Seed)

/-- The right game with the session seeds kept in the wallets. -/
abbrev DS (p : Setup) := Drawn.State p × Tab × ℕ
def dHash (x : Label × Input) (t : DS p) : PMF (x.1.Out × DS p) :=
  (unif (Pt → Seed32)).map fun s => (reply (merge g (fill t.2.1 s)) t.1 x, (t.1, touch t.2.1 (fill t.2.1 s) x, t.2.2))
def dMove (x : Move) (t : DS p) (e : Draw p) : Except Abort Bytes × DS p :=
  ((apply κ g H E Ends wide ids x t.1 e).1, ((apply κ g H E Ends wide ids x t.1 e).2, t.2.1, t.2.2 + 1))
def dk {a : ℕ} (k : Early p a) := both (σ := DS p) (dHash g) fun x t =>
  (unif (Seed × Draw p)).map fun w => dMove κ g H E Ends wide ids x t (timed k t.2.2 w).2
/-- The seeds of the processes that have dealt are the draws of the moves in which they dealt. -/
structure Tied {a : ℕ} (k : Early p a) (n : ℕ) (u : Right p) (t : DS p) : Prop where
  st : u.st = reseed 0 t.1
  τ : u.τ = t.2.1
  m : u.m = t.2.2
  budget : u.m + n ≤ a
  fit : ∀ y ∈ t.1.procs, Fit y.member
  calls : ∀ y ∈ t.1.procs, y.member.calls ≤ u.m
  seeds : ∀ (j : ℕ) y, t.1.procs[j]? = some y → ¬ Waits y.member → y.wallet.seed = (timed k (u.dealt j) 0).2 .session ∧ u.dealt j < u.m
theorem findSome_mapIdx {α β γ : Type} (l : List α) (F : ℕ → α → β) (φ : β → Option γ) (ψ : α → Option γ)
    (h : ∀ (n : ℕ) x, l[n]? = some x → φ (F n x) = ψ x) : (l.mapIdx F).findSome? φ = l.findSome? ψ := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapIdx_cons, List.findSome?_cons, List.findSome?_cons, h 0 a rfl, ih (fun n => F (n + 1)) fun n x hx => h (n + 1) x hx]
theorem opened_reseed {f : ℕ → Seed32} {s : Drawn.State p} (h : ∀ (n : ℕ) y, s.procs[n]? = some y → ¬ Waits y.member → f n = y.wallet.seed) (l b) :
    opened (reseed f s) l b = opened s l b := by
  unfold opened reseed
  congr 1
  refine findSome_mapIdx _ _ _ _ fun n y hy => ?_
  dsimp only
  split <;> rename_i r hr
  · have : ¬ Waits y.member := fun ⟨b, e⟩ => by simp [e] at hr
    rw [h n y hy this]
  · rfl
theorem reply_reseed {f : ℕ → Seed32} {s : Drawn.State p} (h : ∀ (n : ℕ) y, s.procs[n]? = some y → ¬ Waits y.member → f n = y.wallet.seed)
    (G : Table) (x) : reply G (reseed f s) x = reply G s x := by
  obtain ⟨l, b⟩ := x; cases l <;> simp only [reply, opened_reseed h]
def cost (x : Move) : ℕ := (!(x matches .hash _)).toNat
theorem reseed_waits {f : ℕ → Seed32} {s : Drawn.State p} {n : ℕ} : (∃ y ∈ (reseed f s).procs[n]?, Waits y.member) ↔ ∃ y ∈ s.procs[n]?, Waits y.member := by
  rw [reseed_get]; cases s.procs[n]? <;> simp
theorem tied_f {a : ℕ} {k : Early p a} {n : ℕ} {u : Right p} {t : DS p} (T : Tied k n u t) :
    ∀ (j : ℕ) y, t.1.procs[j]? = some y → ¬ Waits y.member → (fun j => (timed k (u.dealt j) 0).2 .session) j = y.wallet.seed :=
  fun j y h w => (T.seeds j y h w).1.symm
theorem full_eq {a : ℕ} {k : Early p a} {n : ℕ} {u : Right p} {t : DS p} (T : Tied k n u t) :
    u.full k = reseed (fun j => (timed k (u.dealt j) 0).2 .session) t.1 := by
  rw [Right.full, T.st, reseed_reseed]
def newDealt (x : Move) (u : Right p) : ℕ → ℕ := match x with
  | .deliver n _ => if ∃ y ∈ u.st.procs[n]?, Waits y.member then Function.update u.dealt n u.m else u.dealt | _ => u.dealt
theorem tied_next {a : ℕ} (ha : a < 2 ^ 64) {k : Early p a} {n : ℕ} {u : Right p} {t : DS p} (T : Tied k n u t) (hn : 1 ≤ n) (x : Move)
    (hx : ∀ y, x ≠ .hash y) :
    (apply κ g H E Ends wide ids x (u.full k) (timed k u.m 0).2).1 = (apply κ g H E Ends wide ids x t.1 (timed k u.m 0).2).1 ∧
    Tied k (n - 1) { u with st := reseed 0 (apply κ g H E Ends wide ids x u.st (timed k u.m 0).2).2, m := u.m + 1, dealt := newDealt x u }
      (dMove κ g H E Ends wide ids x t (timed k u.m 0).2).2 := by
  have hm : u.m < a := by have := T.budget; omega
  set e := (timed k u.m 0).2 with he
  have ap := apply_reseed (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (s := t.1)
    (f := fun j => (timed k (u.dealt j) 0).2 .session) x e
  have ap0 := apply_reseed (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) (s := t.1) (f := 0) x e
  refine ⟨by rw [full_eq T]; exact ap.2 (tied_f T), ?_⟩
  have eff := apply_effect (κ := κ) (g := g) (H := H) (E := E) (Ends := Ends) (wide := wide) (ids := ids) x e T.fit
  suffices key : (∀ y ∈ (apply κ g H E Ends wide ids x t.1 e).2.procs, Fit y.member) ∧
      (∀ y ∈ (apply κ g H E Ends wide ids x t.1 e).2.procs, y.member.calls ≤ u.m + 1) ∧
      ∀ (j : ℕ) y, (apply κ g H E Ends wide ids x t.1 e).2.procs[j]? = some y → ¬ Waits y.member →
        y.wallet.seed = (timed k (newDealt x u j) 0).2 .session ∧ newDealt x u j < u.m + 1 from
    ⟨by show reseed 0 _ = _; rw [T.st, ap0.1]; rfl, T.τ, by show u.m + 1 = t.2.2 + 1; rw [T.m], by show u.m + 1 + (n - 1) ≤ a; have := T.budget; omega,
      key.1, key.2.1, key.2.2⟩
  obtain ⟨-, -, eff⟩ := eff
  have ws {y : Drawn.Proc p} (hw : ¬ Waits y.member) (j : ℕ) (hy : t.1.procs[j]? = some y) : ¬ ∃ z ∈ u.st.procs[j]?, Waits (z : Drawn.Proc p).member := by
    rw [T.st, reseed_waits, hy]; simpa using hw
  have calls' : ∀ y ∈ t.1.procs, y.member.calls + 1 < 2 ^ 64 := fun y hy => by have := T.calls y hy; omega
  have old (j : ℕ) (y) (h : t.1.procs[j]? = some y) (w : ¬ Waits y.member) :
      y.wallet.seed = (timed k (newDealt x u j) 0).2 .session ∧ newDealt x u j < u.m + 1 := by
    have nd : newDealt x u j = u.dealt j := by
      unfold newDealt; split
      · split
        · rename_i n0 _ h'; exact Function.update_of_ne (fun (c : j = n0) => ws w j h (by subst c; exact h')) ..
        · rfl
      · rfl
    have := T.seeds j y h w; rw [nd]; exact ⟨this.1, by omega⟩
  have set {n' : ℕ} {y z : Drawn.Proc p} (hy : t.1.procs[n']? = some y) (G : Goes y z) (cz : z.member.calls ≤ u.m + 1)
      (nw : Waits y.member → ¬ Waits z.member → z.wallet.seed = (timed k (newDealt x u n') 0).2 .session ∧ newDealt x u n' < u.m + 1) :
      (∀ w ∈ t.1.procs.set n' z, Fit w.member) ∧ (∀ w ∈ t.1.procs.set n' z, w.member.calls ≤ u.m + 1) ∧
      ∀ (j : ℕ) w, (t.1.procs.set n' z)[j]? = some w → ¬ Waits w.member →
        w.wallet.seed = (timed k (newDealt x u j) 0).2 .session ∧ newDealt x u j < u.m + 1 := by
    refine ⟨fun w h => (List.mem_or_eq_of_mem_set h).elim (T.fit w) fun e => e ▸ G.fit,
      fun w h => (List.mem_or_eq_of_mem_set h).elim (fun h => (T.calls w h).trans (by omega)) fun e => e ▸ cz, fun j w h ww => ?_⟩
    by_cases c : j = n'
    · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1] at h; cases h
      by_cases wy : Waits y.member
      · exact nw wy ww
      · rw [(G.dealt wy).2.2]; exact old j y hy wy
    · rw [List.getElem?_set_ne (Ne.symm c)] at h; exact old j w h ww
  rcases eff with ⟨e1, -⟩ | ⟨i, job, y, -, -, -, -, e1, -, fy, wy, cy⟩ | ⟨n', c, m', y, z, -, hy, e1, G, cz, ph⟩ | ⟨n', b, y, z, ex, hb, hy, e1, G, W, -⟩
  · rw [e1]; exact ⟨T.fit, fun y h => (T.calls y h).trans (by omega), old⟩
  · rw [e1]
    refine ⟨fun z h => ?_, fun z h => ?_, fun j z h w => ?_⟩
    · rcases List.mem_append.1 h with h | h; exact T.fit z h; cases List.mem_singleton.1 h; exact fy
    · rcases List.mem_append.1 h with h | h; exact (T.calls z h).trans (by omega); cases List.mem_singleton.1 h; omega
    · rw [List.getElem?_append] at h; split at h
      · exact old j z h w
      · have := List.mem_of_getElem? h; cases List.mem_singleton.1 this; exact absurd wy w
  · rw [e1]
    exact set hy G (by have := T.calls y (List.mem_of_getElem? hy); omega) fun ⟨b, e⟩ ww => absurd ⟨b, by rw [ph, e]⟩ ww
  · rw [e1]
    obtain ⟨G, cz⟩ := G (calls' y (List.mem_of_getElem? hy))
    refine set hy G (by have := T.calls y (List.mem_of_getElem? hy); omega) fun wy ww => ?_
    have nd : newDealt x u n' = u.m := by
      subst ex; unfold newDealt; dsimp only
      rw [if_pos (by rw [T.st, reseed_waits]; exact ⟨y, hy, wy⟩), Function.update_self]
    have W := W wy
    rw [nd]; split at W
    · exact ⟨W.2.2.1, by omega⟩
    · exact absurd W ww
theorem right_dk_step {a : ℕ} (ha : a < 2 ^ 64) (k : Early p a) (x : Move) (u : Right p) (t : DS p) (n : ℕ) (hc : cost x ≤ n) (T : Tied k n u t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied k (n - cost x) r.2 r'.2) 1 0
      (right κ g H E Ends wide ids k x u) (dk κ g H E Ends wide ids k x t) := by
  cases x with
  | hash y =>
    simp only [right, dk, both, dHash]
    refine Coupled.map ((Coupled.refl _).mono (fun s s' e => ?_) le_rfl le_rfl); subst e
    refine ⟨by rw [full_eq T, reply_reseed (tied_f T), T.τ], ?_⟩
    exact ⟨T.st, by rw [T.τ], T.m, by simpa [cost] using T.budget, T.fit, T.calls, T.seeds⟩
  | _ =>
    have hm : u.m < a := by have := T.budget; simp [cost] at hc; omega
    have tm (w) : timed k u.m w = timed k u.m 0 := by simp only [timed, dif_pos hm]
    simp only [right, dk, both, ← T.m, tm]
    refine Coupled.map ((Coupled.refl _).mono (fun s s' _ => ?_) le_rfl le_rfl)
    exact tied_next κ g H E Ends wide ids ha T (by simpa [cost] using hc) _ (by simp)
theorem right_dk {a : ℕ} (ha : a < 2 ^ 64) (k : Early p a) {α : Type} {𝒜 : Prog Move Move.Reply α} (hc : 𝒜.Calls (fun x => !(x matches .hash _)) a)
    (kem : Fin p.N → Seed) (φ : α → Drawn.State p → Prop) (hφ : ∀ y s, φ y (reseed 0 s) → φ y s) :
    mean (lawWith (right κ g H E Ends wide ids k) 𝒜 (.start kem)) (fun r => ind (φ r.1 r.2.st)) ≤
      mean (lawWith (dk κ g H E Ends wide ids k) 𝒜 (blank kem, fun _ => none, 0)) fun r => ind (φ r.1 r.2.1) := by
  have c := Coupled.run (Inv := Tied k) (c := cost) (κ := 1) (δ := 0) le_rfl
    (fun x s t n hn T => by simpa using right_dk_step κ g H E Ends wide ids ha k x s t n hn T) (Prog.Spent.of_calls hc)
    (s := .start kem) (t := (blank kem, fun _ => none, 0)) ⟨rfl, rfl, rfl, by simp [Right.start], by simp [blank], by simp [blank], by simp [blank]⟩
  rw [one_pow, mul_zero] at c
  refine mean_le_of_coupled c (fun _ => ind_le_one _) fun x y ⟨e, _, T⟩ => ind_mono fun h => hφ _ _ ?_
  rw [← e, ← T.st]; exact h
end Gyre.Party.Seeds
