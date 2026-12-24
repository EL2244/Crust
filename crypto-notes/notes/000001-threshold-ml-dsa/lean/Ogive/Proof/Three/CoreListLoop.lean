import Ogive.Proof.Three.CoreListRight
/-! # The places of an opened list, in order -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} (g : Table Γ) (A : Mat) (x : Pair) (β : Books Γ) (mu : Bytes) (w : Written Γ) {P : Pool Γ} (s : Seated .three P.S)
  (r : Γ.Party → Pair) (pid d : Hash)

/-- The core can place the attempt. -/
structure Ready (T : Lazy Γ) (σ : CoreState Γ) (z : Attempt) : Prop where
  stage : ∃ kn, σ.attempts[number β z]? = some (⟨P.S, s⟩, kn, .complete (nonces A T P.S z.pid z.toss z.j) z.w) ∧ Knows g w P.S z.pid z.toss z.j kn ∧ Sound A P.S kn
  full : ∀ c, Hidden P.S c → (T (.coins A (z.pid, P.S.group c, z.toss, z.j))).isSome
  new : ∀ y, NoiseOf z y → T y = none
def liveOf (l : List Attempt) (y : List (Bool × Bool)) : List Attempt := ((l.zip y).filter (·.2.1)).map (·.1)
abbrev vec : Vec 6 Fq := Core.vector (M := model Γ) A x r
structure Looped (S : Seats Γ) (l : List Attempt) (us : List Shift) (T : Lazy Γ) (σ : CoreState Γ) (y : List (Bool × Bool)) (T' : Lazy Γ)
    (y' : List (Shift × Bool)) (σ' : CoreState Γ) : Prop where
  shifts : y'.map (·.1) = us
  bits : y'.map (·.2) = y.map (·.2)
  frame : Off (fun c => (∃ z ∈ liveOf l y, NoiseOf z c) ∨ ∃ n, c = .num d n) T T'
  key : σ'.key = σ.key
  length : σ'.attempts.length = σ.attempts.length
  placed : ∀ m ∈ σ'.placed, m = mu ∨ m ∈ σ.placed
  others : ∀ n, (∀ z ∈ liveOf l y, number β z ≠ n) → σ'.attempts[n]? = σ.attempts[n]?
  kinds : ∀ (n : ℕ) kd kn st, σ.attempts[n]? = some (kd, kn, st) → ∃ st', σ'.attempts[n]? = some (kd, kn, st')
  passed : ∀ n : ℕ, (y.map (·.2))[n]? = some true → ∃ z u pk kd kn, l[n]? = some z ∧ us[n]? = some u ∧ pickAt g A mu (vec A x r) z.w u = some pk ∧
    σ'.attempts[number β z]? = some (kd, kn, .passed ((∑ c, nonces A T S z.pid z.toss z.j c).1 + scale pk.c x.1))
/-- The verdict of one place. -/
def firstL (z : Attempt) (k : ℕ) (live : Bool) : C Γ Bool := if live then do
    let u : Option (Vec 5 ℤ) ← sec (.cell (.shf pid P.S d k))
    let p ← u.elim (pure none) fun u => open' (Γ.ρ.steer .three fips A (vec A x r) mu z.w u)
    p.elim (pure false) fun p => (fun b => decide (b = 1)) <$> verdictOf (direct 3) A (allOf r (some x)) P.S z p.c (sec (.cell (.num d k)))
  else pure false
theorem verdicts_cons (z l k live) : verdicts (direct 3) A P pid (allOf r (some x)) (vec A x r) d mu (z :: l) k live = firstL A x mu r pid d (P := P) z k live >>= fun b =>
    ((live, b) :: ·) <$> verdicts (direct 3) A P pid (allOf r (some x)) (vec A x r) d mu l (k + 1) (live && !b) := by
  cases live
  · rfl
  · simp only [verdicts, firstL, if_true, LawfulMonad.bind_assoc]
variable {g A x β mu w r pid d} {T T' : Lazy Γ} {σ : CoreState Γ}
theorem nonces_frame {S : Seats Γ} {U : Cell Γ → Prop} (o : Off U T T') (n : ∀ A y, ¬ U (.coins A y)) (pid toss j) : nonces A T' S pid toss j = nonces A T S pid toss j :=
  funext fun c => by simp only [nonces, o _ (n _ _)]
theorem le_first {z k u} (hk : σ.key = some r) (len : mu.length = 64) (rd : Ready g A β w s T σ z) (shf : T (.shf pid P.S d k) = some u) (num : T (.num d k) = none) :
    Le (lsem g A (firstL A x mu r pid d (P := P) z k true) w T) (placeWith g A x mu u (number β z) σ) fun y y' => y.1.2 = w ∧ y'.1 = (u, y.1.1) ∧
      Off (fun c => NoiseOf z c ∨ c = .num d k) T y.2 ∧ (y.1.1 = true → (pickAt g A mu (vec A x r) z.w u).isSome) ∧ ∃ kn, y'.2 = { σ with
        attempts := σ.attempts.set (number β z) (⟨P.S, s⟩, kn, nextStage x (nonces A T P.S z.pid z.toss z.j) (pickAt g A mu (vec A x r) z.w u) y.1.1)
        placed := mu :: σ.placed } ∧ ∃ st, σ.attempts[number β z]? = some (⟨P.S, s⟩, kn, st) := by
  obtain ⟨kn, st, kw, snd⟩ := rd.stage
  have p : lsem g A (u.elim (pure none) fun u => open' (Γ.ρ.steer .three fips A (vec A x r) mu z.w u)) w T = .pure ((pickAt g A mu (vec A x r) z.w u, w), T) := by
    cases u
    · rfl
    · rename_i u
      exact (lsem_open g A w T (noDraw_steer noDraw_fips Γ.ρ .three A (vec A x r) mu z.w u)).trans (by rw [steer_eq]; rfl)
  have c : lsem (α := Option (Vec 5 ℤ)) g A (sec (.cell (.shf pid P.S d k))) w T = .pure ((u, w), T) :=
    (lsem_cell ..).trans (by rw [lz_old g T (z := .shf pid P.S d k) trivial shf]; exact PMF.pure_map ..)
  simp only [firstL, if_true, lsem_bind, c, PMF.pure_bind, p, placeWith, hk, st, if_pos len]
  cases e : pickAt g A mu (Core.vector (M := model Γ) A x r) z.w u with
  | none => exact Le.mapRight (Le.pure ⟨rfl, rfl, Off.refl _ _, nofun, kn, rfl, _, rfl⟩)
  | some pk => exact Le.mapRight ((le_verdict s kw snd pk.c rd.full rd.new num).mono fun y b ⟨e', o⟩ => by
      rw [e']; exact ⟨rfl, rfl, o, fun _ => rfl, kn, rfl, _, rfl⟩)
theorem le_loop (len : mu.length = 64) (l : List Attempt) (us : Fin l.length → Shift) (k : ℕ) (live : Bool) (T : Lazy Γ) (σ : CoreState Γ) (hk : σ.key = some r)
    (shf : ∀ t : Fin l.length, T (.shf pid P.S d (k + t)) = some (us t)) (num : ∀ n, k ≤ n → T (.num d n) = none)
    (rd : ∀ z ∈ l, Ready g A β w s T σ z) (nd : (l.map (number β)).Nodup) :
    Le (lsem g A (verdicts (direct 3) A P pid (allOf r (some x)) (vec A x r) d mu l k live) w T) (loopWith g A x β mu l us live σ)
      fun y y' => y.1.2 = w ∧ Looped g A x β mu r d P.S l (List.ofFn us) T σ y.1.1 y.2 y'.1 y'.2 := by
  induction l generalizing k live T σ with
  | nil => exact Le.pure ⟨rfl, rfl, rfl, Off.refl _ _, rfl, rfl, fun _ => .inr, fun _ _ => rfl, fun _ _ _ _ h => ⟨_, h⟩, nofun⟩
  | cons z l ih =>
    have nz : ∀ z' ∈ l, number β z ≠ number β z' := fun z' m e => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨z', m, e.symm⟩)
    have tl : ∀ t : Fin l.length, T (.shf pid P.S d (k + 1 + t)) = some (Fin.tail us t) := fun t => by
      have := shf t.succ; rwa [Fin.val_succ, add_comm t.val, ← add_assoc] at this
    have of : List.ofFn us = us 0 :: List.ofFn (Fin.tail us) := List.ofFn_succ
    rw [verdicts_cons, lsem_bind, loopWith, of]
    cases live
    · simp only [firstL, Bool.false_eq_true, if_false, lsem_pure, PMF.pure_bind, Bool.false_and, lsem_map]
      refine Le.map ((ih _ (k + 1) false T σ hk tl (fun n h => num n (by omega)) (fun z' m => rd z' (by simp [m])) (List.nodup_cons.1 nd).2).mono fun y y' (h : _ ∧ _) => ⟨h.1, ?_⟩)
      replace h := h.2
      exact ⟨congrArg _ h.1, congrArg _ h.2, h.3, h.4, h.5, h.6, h.7, h.8, fun | 0, e => by simp at e | n + 1, e => h.passed n e⟩
    · refine (le_first (k := k) s hk len (rd z (by simp)) (shf 0) (num k le_rfl)).bind fun ⟨⟨b, w'⟩, T₁⟩ ⟨y₁, σ₁⟩ ⟨ew, ey, o, pk, kn, eσ, st, old⟩ => ?_
      dsimp only at ew ey o pk eσ ⊢
      subst ew ey
      have hk' : σ₁.key = some r := by rw [eσ]; exact hk
      have nn : ∀ pid toss j, nonces A T₁ P.S pid toss j = nonces A T P.S pid toss j := nonces_frame o fun _ _ h => by rcases h with ⟨_, h⟩ | h <;> cases h
      have lt : number β z < σ.attempts.length := (List.getElem?_eq_some_iff.1 old).1
      rw [lsem_map]
      refine Le.map ((ih _ (k + 1) _ T₁ σ₁ hk' (fun t => (o _ (by rintro (⟨_, h⟩ | h) <;> cases h)).trans (tl t))
        (fun n hn => (o _ (by rintro (⟨_, h⟩ | h) <;> cases h; exact Nat.not_succ_le_self _ hn)).trans (num n (by omega))) (fun z' m => ?_) (List.nodup_cons.1 nd).2).mono fun y y' (h : _ ∧ _) => ⟨h.1, ?_⟩)
      · have r' := rd z' (by simp [m])
        subst eσ
        refine ⟨by rw [nn]; simpa only [List.getElem?_set_ne (nz z' m)] using r'.stage, fun c hc => ?_, fun c hc => (o c ?_).trans (r'.new c hc)⟩
        · rw [o _ (by rintro (⟨_, h⟩ | h) <;> cases h)]; exact r'.full c hc
        · obtain ⟨G, rfl⟩ := hc
          rintro (⟨_, h⟩ | h)
          · simp only [Cell.noise.injEq, Prod.mk.injEq] at h
            exact nz z' m (by simp only [number, h.1, h.2.2.2])
          · cases h
      · replace h := h.2
        subst eσ
        have lv : liveOf (z :: l) ((true, b) :: y.1.1) = z :: liveOf l y.1.1 := rfl
        have sub : ∀ z' ∈ liveOf l y.1.1, z' ∈ l := fun z' m => by
          obtain ⟨⟨p, q⟩, m', rfl⟩ := List.mem_map.1 m; exact (List.of_mem_zip (List.mem_filter.1 m').1).1
        refine ⟨congrArg _ h.1, congrArg _ h.2, o.trans h.3 ?_ ?_, h.4, h.5.trans List.length_set, fun m hm => ?_, fun n hn => ?_, fun n kd kn' st' e => ?_, ?_⟩
        · rintro c (h | h); exacts [.inl ⟨z, by simp [lv], h⟩, .inr ⟨_, h⟩]
        · rintro c (⟨z', m, h⟩ | h); exacts [.inl ⟨z', by simp [lv, m], h⟩, .inr h]
        · exact (h.placed m hm).elim .inl fun h => List.mem_cons.1 h
        · rw [h.others n fun z' m => hn z' (by simp [lv, m])]; exact List.getElem?_set_ne (hn z (by simp [lv]))
        · by_cases en : number β z = n
          · subst en; cases old.symm.trans e; exact h.kinds _ _ _ _ (List.getElem?_set_self lt)
          · exact h.kinds n kd kn' st' ((List.getElem?_set_ne en).trans e)
        · rintro (_ | n) e
          · obtain rfl : b = true := by simpa using e
            obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 (pk rfl)
            refine ⟨z, us 0, p, ⟨P.S, s⟩, kn, rfl, rfl, ep, (h.others _ fun z' m => (nz z' (sub z' m)).symm).trans ((List.getElem?_set_self lt).trans ?_)⟩
            rw [ep]; rfl
          · obtain ⟨z', u, p, kd, kn', a, b', c, e'⟩ := h.passed n e
            exact ⟨z', u, p, kd, kn', a, b', c, by rw [← nn]; exact e'⟩
end Ogive.Three.Proof.CoreTie
