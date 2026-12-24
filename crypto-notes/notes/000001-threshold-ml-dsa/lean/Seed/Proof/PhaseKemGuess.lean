import Seed.Proof.PhaseKemTidy
import Seed.Proof.PhaseKemTree
/-! # Guesses of a hidden seed, and keys of ciphertexts that nobody made -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K)
abbrev Drawn (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn : Type) :=
  Secrets F Bs Sd Cn EK f × Oracles w.toCore
/-- The world of the game. -/
def RW (y : Drawn w Sd Cn) : World w Sd Cn :=
  ⟨y.1, fun a => (kem.keygen (y.1.2.1 a)).1, fun ek a => kem.encaps ek (y.1.2.2 a),
    fun _ a => kem.decaps (kem.keygen (y.1.2.1 a)).2, y.2⟩
abbrev krep : Tree.Rep (Drawn w Sd Cn) (KCall w.toCore) (KCall.Reply Sd Cn) := fun y => (RW kem y).ans
theorem kPlay_eq (𝒜 : KAdversary w.toCore Sd Cn α) (E) : kPlay kem 𝒜 E = (Tree.prob (krep kem) 𝒜 fun a y xs =>
    E a (host w y.1.1 (addressed kem y.1) y.2) ((RW kem y).after xs)).toReal := Tree.chance_any _ _ _ _

/-- The seed that a call names, with its address. -/
def KCall.seed : KCall w.toCore → Option ((Name F f × F) × Bs)
  | .peek (.dealt r i s) => some ((r.1, i), s) | .peek (.keySeed a) => some ((a.1, a.2.1), a.2.2)
  | .peek (.coins a) => some ((a.1.1, a.2.1), a.2.2.1) | _ => none
def Guess (W : World w Sd Cn) (σ : Scene F w.τ) (u : KCall w.toCore) : Prop :=
  ∃ a, u.seed = some (a, W.x.1 a.1 a.2) ∧ ¬ W.Read σ a.1 a.2
def Op.at : Op w → Option (Name F f × F × Bs)
  | .pk n i (some s) => some (n, i, s) | .vals r i (some s) => some (r.1, i, s) | .enc _ r i (some s) _ => some
      (r.1, i, s)
  | .dec n i (some s) _ => some (n, i, s) | _ => none
variable {kem} {W W' : World w Sd Cn} {σ : Scene F w.τ} {u : KCall w.toCore} {o : Op w} {xs ys : List (KCall w.toCore)}
  {y : Drawn w Sd Cn}
/-- A replay reads seeds that were read or shown. -/
theorem Reads.shown (h : Reads W σ u o) (ht : Sane W σ) {n i s} (e : o.at = some (n, i, s)) :
    i ∈ σ.exposed ∨ (i, .name n, .reveal s) ∈ σ.log := by
  cases h <;> cases e <;> exact (seeds_sig ht ‹_›).2

def sw (a : Name F f × F) (s g : Bs) (n : Name F f) (i : F) (t : Bs) : Bs := if (n, i) = a then Equiv.swap s g t else t
def reseed (t : Name F f → F → Bs → Bs) (y : Drawn w Sd Cn) : Drawn w Sd Cn :=
  ((fun n i => t n i (y.1.1 n i), fun b => y.1.2.1 (b.1, b.2.1, t b.1 b.2.1 b.2.2),
      fun b => y.1.2.2 (b.1, b.2.1, t b.1.1 b.2.1 b.2.2.1, b.2.2.2)),
    (fun r i s => y.2.1.1 r i (t r.1 i s), fun r i s => y.2.1.2 r i (t r.1 i s)), y.2.2)
def setSeed (a : Name F f × F) (y : Drawn w Sd Cn) (g : Bs) : Drawn w Sd Cn := reseed (sw a (y.1.1 a.1 a.2) g) y
theorem agree_enc {ek r i t j} (hz : W'.z.2.1 = W.z.2.1)
    (e : W'.enc ek (r, i, W'.at' r.1 i t, j) = W.enc ek (r, i, W.at' r.1 i t, j)) : Agree W W' u (.enc ek r i t j) :=
  ⟨congrArg (·.1) e, fun _ _ _ _ => by rw [hz, e], fun _ => congrArg (·.2) e⟩
theorem agree_dec {n j t c} (hz : W'.z.2.1 = W.z.2.1)
    (e : W'.dec u (n, j, W'.at' n j t) c = W.dec u (n, j, W.at' n j t) c) : Agree W W' u (.dec n j t c) :=
  ⟨fun _ _ _ _ => by rw [hz, e], fun _ => e⟩
theorem sw_sw {a : Name F f × F} {s g t : Bs} {n i} : sw a s g n i (sw a s g n i t) = t := by
  unfold sw; split_ifs <;> simp
theorem sw_comm {a : Name F f × F} {s g : Bs} : sw a s g = sw a g s := by
  funext n i t; rw [sw, sw, Equiv.swap_comm]
theorem get_setSeed (a : Name F f × F) (y : Drawn w Sd Cn) (g : Bs) : (setSeed a y g).1.1 a.1 a.2 = g :=
  (if_pos rfl).trans (Equiv.swap_apply_left _ _)
theorem setSeed_back (a : Name F f × F) (y : Drawn w Sd Cn) (g : Bs) :
    setSeed a (setSeed a y g) (y.1.1 a.1 a.2) = y := by
  rw [setSeed, get_setSeed, sw_comm]
  simp only [setSeed, reseed, sw_sw]
theorem alike_setSeed {a : Name F f × F} {g} (hl : ¬ (RW kem y).Read ((RW kem y).after (u :: ys)) a.1 a.2)
    (hu : u.seed ≠ some (a, y.1.1 a.1 a.2) ∧ u.seed ≠ some (a, g)) :
    Akin (RW kem y) (RW kem (setSeed a y g)) ((RW kem y).after ys) u := by
  have ht := tidy_after (W := RW kem y) (xs := ys)
  have h0 : ¬ (RW kem y).Read ((RW kem y).after ys) a.1 a.2 := fun b => hl (b.later later_step)
  have pk : ∀ n i s, u.seed = some ((n, i), s) → sw a (y.1.1 a.1 a.2) g n i s = s := fun n i s e => by
    unfold sw
    split_ifs with c
    · subst c
      exact Equiv.swap_apply_of_ne_of_ne (fun b => hu.1 (b ▸ e)) fun b => hu.2 (b ▸ e)
    · rfl
  refine ⟨fun o ho => ?_, ?_⟩
  · have k : ∀ n i t, (∀ s, t = some s → o.at = some (n, i, s)) → sw a (y.1.1 a.1 a.2) g n i
        ((RW kem (setSeed a y g)).at' n i t) = (RW kem y).at' n i t := fun n i t e => by
      rcases t with _ | s
      · exact sw_sw
      · exact if_neg fun c : (n, i) = a => h0 (c ▸ ht.read (ho.shown ht (e s rfl)))
    cases o with
    | pk n i t => exact congrArg (fun s => (kem.keygen (y.1.2.1 (n, i, s))).1) (k n i t fun _ e => e ▸ rfl)
    | vals r i t => exact ⟨congrArg (y.2.1.1 r i) (k r.1 i t fun _ e => e ▸ rfl),
        congrArg (y.2.1.2 r i) (k r.1 i t fun _ e => e ▸ rfl)⟩
    | enc ek r i t j =>
      exact agree_enc rfl (congrArg (fun s => kem.encaps ek (y.1.2.2 (r, i, s, j))) (k r.1 i t fun _ e => e ▸ rfl))
    | dec n i t c =>
      exact agree_dec rfl (congrArg (fun s => kem.decaps (kem.keygen (y.1.2.1 (n, i, s))).2 c)
        (k n i t fun _ e => e ▸ rfl))
    | val κ => exact fun _ _ _ _ => rfl
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun c => if_neg fun e : ((rn _ j x).1, j) = a => hl (e ▸ logs_reveal c)
    · exact ⟨congrArg (y.2.1.1 r i) (pk _ _ _ rfl), congrArg (y.2.1.2 r i) (pk _ _ _ rfl)⟩
    · exact congrArg (fun s => y.1.2.1 (b.1, b.2.1, s)) (pk _ _ _ rfl)
    · exact congrArg (fun s => y.1.2.2 (b.1, b.2.1, s, b.2.2.2)) (pk _ _ _ rfl)
    · by_cases e : (n, i) = a
      · subst e
        exact .inr ⟨h0, fun b => h0 (ht.read b)⟩
      · exact .inl (if_neg e)
theorem guess_le (𝒜 : KAdversary w.toCore Sd Cn α) (q : ℕ) (hq : 𝒜.Calls (fun _ => true) q) :
    (Tree.prob (krep kem) 𝒜 fun _ y xs => ∃ u ys, u :: ys <:+ xs ∧ Guess (RW kem y) ((RW kem y).after ys) u).toReal ≤
      2 * q / Fintype.card Bs := by
  have := Tree.guess_at (krep kem) (fun a (y : Drawn w Sd Cn) => y.1.1 a.1 a.2) setSeed KCall.seed
    (fun a y xs => ¬ (RW kem y).Read ((RW kem y).after xs) a.1 a.2) get_setSeed setSeed_back
    (fun _ _ _ _ h a b => a (b.later (later_after h))) (fun a y g xs hl hs u ys h =>
      ans_congr (W := RW kem y) (W' := RW kem (setSeed a y g)) rfl fun v zs h' =>
      alike_setSeed (fun b => hl (b.later (later_after (h'.trans h)))) (hs v ((h'.trans h).subset List.mem_cons_self)))
    𝒜 q hq
  exact this

/-! ## A ciphertext that nobody made -/
def Sent (σ : Scene F w.τ) (r : w.τ.Run) (i : F) : Prop := ∃ d, (i, .run r, .deal d) ∈ σ.log
variable (kem) in
def Stray (y : Drawn w Sd Cn) (xs : List (KCall w.toCore)) (u : KCall w.toCore) : Prop := ∃ r b i j κ ek, u = .hashStream r b i j κ ∧
  r.2 j = some ek ∧ (¬ (RW kem y).Read ((RW kem y).after xs) r.1 i ∧ (i ≠ j → ¬ Sent ((RW kem y).after xs) r i) ∧
    .peek (.coins (r, i, y.1.1 r.1 i, j)) ∉ xs) ∧ (kem.encaps ek (y.1.2.2 (r, i, y.1.1 r.1 i, j))).2 = κ
def setCoins (r : w.τ.Run) (i j : F) (y : Drawn w Sd Cn) (m : Cn) : Drawn w Sd Cn :=
  ((y.1.1, y.1.2.1, fun a => if a = (r, i, y.1.1 r.1 i, j) then m else y.1.2.2 a), y.2)
theorem setCoins_back {r : w.τ.Run} {i j m} :
    setCoins r i j (setCoins r i j y m) (y.1.2.2 (r, i, y.1.1 r.1 i, j)) = y :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun a => by
    simp only [setCoins]; split_ifs with e <;> [rw [e]; rfl]))) rfl
/-- No party that deals streams to itself. -/
theorem not_self {N B η} (hw : w.Ok N B η) (ht : Sane W σ) {j x} (h : W.Making σ j x) :
    ¬ Sends (pl w) (active (pl w) (σ.mem j)) j j := by
  rintro (a | ⟨b, a⟩)
  · exact a rfl
  have k : j ∈ active (pl w) (σ.mem j) ∧ #(σ.mem j).out ≤ f := h.elim
    (fun h => ⟨(joinsIn_mem h.2.2).1, ((ht.mem j).small (by rw [h.1]; nofun)).2⟩)
    fun h => ⟨((ht.mem j).dealt h).1, ((ht.mem j).small (by rw [h]; nofun)).2⟩
  have c := le_card_sdiff (σ.mem j).out w.base.committee
  have d := hw.sizes.1
  refine notMem_erase j _ ((hw.streamed _ _ j k.1 (lt_of_le_of_lt (b := 2 * f) ?_ ?_)).1 a)
  · cases b
    · exact Nat.le_mul_of_pos_left f two_pos
    · exact le_rfl
  · change _ < #(w.base.committee \ (σ.mem j).out)
    omega
theorem alike_setCoins {N B η} (hw : w.Ok N B η) {r : w.τ.Run} {i j m}
    (h1 : ¬ (RW kem y).Read ((RW kem y).after (u :: ys)) r.1 i)
    (h2 : i ≠ j → ¬ Sent ((RW kem y).after (u :: ys)) r i) (h3 : u ≠ .peek (.coins (r, i, y.1.1 r.1 i, j))) :
    Akin (RW kem y) (RW kem (setCoins r i j y m)) ((RW kem y).after ys) u := by
  have ht := tidy_after (W := RW kem y) (xs := ys)
  refine ⟨fun o ho => ?_, ?_⟩
  · cases o with
    | enc ek r' i' t j' =>
      have : (r', i', (RW kem y).at' r'.1 i' t, j') ≠ (r, i, y.1.1 r.1 i, j) := fun e => by
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, rfl⟩ := e
        rcases t with _ | s
        · generalize hu : Op.enc (w := w) ek r' i' none j' = o at ho
          cases ho <;> cases hu
          exact h2 (fun e => by subst e; exact not_self hw ht ‹_› ‹_›) (logs_deal ht ‹_› ‹_›)
        · exact h1 ((ht.read (ho.shown ht rfl)).later later_step)
      exact agree_enc rfl (congrArg (kem.encaps ek) (if_neg this))
    | pk => rfl
    | vals => exact ⟨rfl, rfl⟩
    | dec => exact ⟨fun _ _ _ _ => rfl, fun _ => rfl⟩
    | val => exact fun _ _ _ _ => rfl
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · exact if_neg fun e => h3 (by rw [e])
    · exact .inl rfl
theorem stray_le {N B η} (hw : w.Ok N B η) {γ : ℝ} (hγ : Spread kem γ) (𝒜 : KAdversary w.toCore Sd Cn α) (q : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) :
    (Tree.prob (krep kem) 𝒜 fun _ y xs => ∃ u ys, u :: ys <:+ xs ∧ Stray kem y ys u).toReal ≤ q * γ := by
  have g0 : 0 ≤ γ := le_trans (by unfold share; positivity) (hγ (kem.keygen (choice ‹_›)).1 (choice ‹_›))
  have b := Tree.hits_pot (krep kem) (Stray kem) (fun _ _ => 0) (fun _ => true) (ENNReal.ofReal γ) 0 (fun _ => le_rfl)
    (fun xs u A hA => by
      simp only [sum_const_zero, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
      by_cases c : ∃ r b i j κ ek, u = .hashStream r b i j κ ∧ r.2 j = some ek
      swap
      · rw [filter_eq_empty_iff.2 fun ω _ ⟨r, b, i, j, κ, ek, h1, h2, _⟩ => c ⟨r, b, i, j, κ, ek, h1, h2⟩]; simp
      obtain ⟨r, b, i, j, κ, ek, rfl, he⟩ := c
      let D := A.filter fun y => ¬ (RW kem y).Read ((RW kem y).after xs) r.1 i ∧
        (i ≠ j → ¬ Sent ((RW kem y).after xs) r i) ∧ .peek (.coins (r, i, y.1.1 r.1 i, j)) ∉ xs
      have h := Tree.card_meets_on (fun y : Drawn w Sd Cn => y.1.2.2 (r, i, y.1.1 r.1 i, j)) (setCoins r i j) D
        (fun _ _ _ => if_pos rfl) (fun y _ g => setCoins_back) (fun y hy g => ?_)
        (fun _ => {m | (kem.encaps ek m).2 = κ}) (fun _ _ _ => rfl) _ fun _ _ => le_rfl
      · have h2 := hγ ek κ
        have c0 : (0 : ℝ) < Fintype.card Cn := by exact_mod_cast Fintype.card_pos
        rw [share, div_le_iff₀ c0] at h2
        rw [sum_const, smul_eq_mul] at h
        have h3 : (#{y ∈ A | Stray kem y xs (.hashStream r b i j κ)} : ℝ) ≤ γ * #A := by
          refine le_of_mul_le_mul_right ?_ c0
          calc _ ≤ ((#D * #{m | (kem.encaps ek m).2 = κ} : ℕ) : ℝ) := by
                refine le_trans ?_ (Nat.cast_le.2 h)
                rw [Nat.cast_mul]
                refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun y hy => ?_)) c0.le
                obtain ⟨h1, r', b', i', j', κ', ek', e1, e2, e3, e4⟩ := mem_filter.1 hy
                cases e1
                cases he.symm.trans e2
                exact mem_filter.2 ⟨mem_filter.2 ⟨h1, e3⟩, mem_filter.2 ⟨mem_univ _, e4⟩⟩
            _ ≤ #A * (γ * Fintype.card Cn) := by
                rw [Nat.cast_mul]
                exact mul_le_mul (Nat.cast_le.2 (card_filter_le _ _)) (by convert h2) (by positivity) (by positivity)
            _ = _ := by ring
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul g0]
        exact ENNReal.ofReal_le_ofReal h3
      · obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 hy
        have al : ∀ v zs, v :: zs <:+ xs → Akin (RW kem y) (RW kem (setCoins r i j y g)) ((RW kem y).after zs) v :=
          fun v zs h => alike_setCoins hw (fun b => h1 (b.later (later_after h)))
            (fun a ⟨d, b⟩ => h2 a ⟨d, (later_after h).log b⟩) fun e => h3 (e ▸ h.subset List.mem_cons_self)
        refine mem_filter.2 ⟨hA y h0 _ fun v zs h => ans_congr (W := RW kem y) (W' := RW kem (setCoins r i j y g)) rfl
          fun v' zs' h' => al v' zs' (h'.trans h), ?_⟩
        rw [after_congr (W := RW kem y) (W' := RW kem (setCoins r i j y g)) rfl al]
        exact ⟨h1, h2, h3⟩) 𝒜 q hq
  refine (ENNReal.toReal_mono (by finiteness) b).trans_eq ?_
  simp [ENNReal.toReal_ofReal g0]
end Seed.Phase.Real
