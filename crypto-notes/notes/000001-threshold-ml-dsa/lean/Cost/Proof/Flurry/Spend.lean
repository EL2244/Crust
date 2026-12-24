import Cost.Proof.Flurry.Pure
import Cost.Proof.Flurry.Mems
/-! # Flurry on the machine: Commit, Give and Take -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Nilas (size_fn size_nat dig_size code_pair code_some code_of_sized sized_of_code)
open Cost.Range (rd up_num ev_same ev_and ev_not ev_get ev_left ev_le ev_load ev_store ev_update loaded stored)
variable {F : Form} {E : Library} {v : Val} {c c' : Code} {b m m' n n' W : ℕ} [h : Fine F]

variable (F) in
/-- The code plays the calls `f x` as acts on the secret state. -/
def Handles (k : Codes) {X : Type} (f : X → Call F.G) (c : Code) : Prop :=
  ∀ (Q σ : Type) (R : Q → Type) (J : Port Q R) (d : _root_.Flurry.Code F.G σ R) S W η φ φ', Parts d J S k W η φ φ' →
  ∀ n (a : Rho × Mat) u s v x, n < 2 ^ 66 → Tame (f x) → (code (f x)).size ≤ W → world a u → memory W n s v →
    Ac J (pair (code (f x)) (pair u v)) (S n s) (inner d a.1 a.2 s (f x)) (ends W n S (s.refused (f x))) c (stepFee F.N W η φ φ' - 2 ^ 12)
omit h in
theorem budget_read {G : Setting} {y : Key G} (p : Ev E v y asCode c m) (g : GoodKey n y) (hn : n < 2 ^ 66) :
    Ev E v y.budget purse (loaded 128 (.comp (nth 8) c)) (m + 10000) :=
  ((ev_load (N := 128) le_rfl (key_budget p)).as fun _ u j => ⟨u j, u j ▸ size_nat (k := 140) ((g.2.2.2.2 j).trans_lt (by omega))⟩).le (by norm_num [size_log]; omega)
omit h in
theorem budget_write {G : Setting} {y : Key G} {f : Fin 128 → ℕ} {w} (g : keyed' W n y w) (p : Ev E v y asCode c m) (p' : Ev E v f (table (sized b)) c' m') (e : n ≤ n')
    (hf : ∀ j, f j ≤ (n' + 1) * 2 ^ 72) : Ev E v { y with budget := f } (keyed' W n') (.comp (setAt 8) (.pair c (stored 128 c'))) (m + m' + 14000) :=
  ((set_budget p (ev_store (N := 128) le_rfl (p'.as fun _ u j => (u j).1))).as fun _ u => ⟨u, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, g.2.2.2.2.2.2.1, hf⟩).le
    (by norm_num [size_log]; omega)
omit h in
theorem late_fee (N W : ℕ) (η : ℕ → ℕ) (φ φ' : ℕ) : φ + N * φ' + N * (4 * η (2 * big W)) + 16 * η (2 * big W) + 2 ^ 33 + 2 ^ 11 * W ≤ stepFee N W η φ φ' - 2 ^ 12 := by
  have : (4 * N + 16) * η (2 * big W) = N * (4 * η (2 * big W)) + 16 * η (2 * big W) := by ring
  have : 2 ^ 10 * (N + 1) * big W = 2 ^ 10 * (N * big W) + 2 ^ 11 * W + 2 ^ 29 := by unfold big; ring
  unfold stepFee; omega
omit h in
/-- A refusal that leaves the public states as they are. -/
theorem stay {G : Setting} {Q σ α : Type} {R : Q → Type} {J : Port Q R} {d : _root_.Flurry.Code G σ R} {S k η φ φ'} [Data α] (P : Parts d J S k W η φ φ') {s : Mem G}
    (p : Ev lib v s (memory W n) c m) (t : σ) (w : Val) (ht : S n s t w) :
    Ev lib (pair v w) ((none : Option (α × Mem G)), t) (ends W n S s) (.pair (.num 0) (.pair (.comp c .fst) .snd)) (m + 6) :=
  ends_no (mem_up p (Nat.le_succ n)) (P.mono _ _ _ _ _ _ ht (Nat.le_succ n) Grown.rfl)
omit h in
/-- The value and the public states, computed together. -/
theorem ends_both {G : Setting} {σ α : Type} [Data α] {T : ℕ → Mem G → Rep σ} {y : α} {s s₀ : Mem G} (p : Ev lib v (y, s) (both (sized b) (memory W (n + 1))) c m)
    (hb : b + 3 ≤ 2 ^ 23) {t : σ} {w : Val} (ht : T (n + 1) s t w) : Ev lib (pair v w) (some (y, s), t) (ends W n T s₀)
      (.comp (.pair (.pair (.num 1) (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd)) (.pair (.comp c .fst) .snd)) (m + 18) :=
  ((ev_left p w).via (ev_snd (r := fun _ u => u = w) (x := ()) rfl) fun u _ q e => e ▸ ends_yes (rd .fst 1 q.1) hb (rd .snd 1 q.2) ht).le (by omega)

variable (F) in
theorem commit_made (k : Codes) : Made (k.commit.size + 1000) (Handles F k .commit) := by
  have : Sized k.commit k.commit.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u s v κ hn _ hx _ hm => ?_, ?_⟩
  · have l : (code κ).size ≤ W := (size_tagged 10 κ).1.le.trans hx
    let v₀ := pair (code (.commit κ : Call F.G)) (pair u v)
    have M : Ev lib v₀ s (memory W n) (.comp .snd .snd) 3 := rd _ _ hm
    have K : Ev lib v₀ κ (sized W) (.comp .snd .fst) 3 := rd _ _ ⟨rfl, l⟩
    have one : Ac J v₀ (S n s) (inner d a.1 a.2 s (.commit κ)) (ends W n S s) _ _ :=
      (ac_need (mem_key M K)).bind (fun y w ⟨hy, _⟩ => ((ac_part (ev_snd hy) (ev_left M w) fun _ _ p p' t z ht => p.1 ▸
          P.commit n s _ y t z hn p' ht (key_size hy (by omega)) hy.2.2.2).mono (fun _ _ => res_opt) le_rfl).bind
        (fun o z ho => ac_done fun t x ht => by
          obtain ⟨rfl, -⟩ := ho
          have M' := ev_left (ev_left M w) (code o)
          have tok : Ev lib (pair (pair v₀ w) (code o)) (some (⟨κ, o.1, o.2, none⟩ : Token F.G)) (maybe fun a u => sized (big W) a u ∧ ∀ ct ∈ a.bound, ct.mu.length = 64)
              (.pair (.num 1) (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.num 0))))) 20 :=
            ⟨_, _, rfl, ⟨rfl, ⟨rfl, by
              have := dig_size o.1; have := cover_size o.2
              change (code κ).size + ((code o.1).size + ((code o.2).size + 1 + 1) + 1) + 1 ≤ 2 * W + 2 ^ 19; omega⟩, nofun⟩, by decide⟩
          exact ends_yes (b := 2 ^ 17) (ev_snd ⟨rfl, by have := dig_size o.1; have := cover_size o.2; change (code o.1).size + (code o.2).size + 1 ≤ _; omega⟩) (by decide)
            (put_token (put_next M' hn) ((mem_next M' hn).as fun _ u => u.1) tok) (P.mono _ _ _ _ _ _ ht (Nat.le_succ n) Grown.rfl))
        (stay P (ev_left M w))) (stay P M)
    exact one.le (le_trans (by omega) (late_fee ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
omit h in
theorem gift_size (nu : Dig) {γ : ℕ} (e : γ < 2 ^ 64) : (code (.gift nu γ : Note)).size ≤ 600 := by
  have := dig_size nu; have := size_nat e; change 1 + ((code nu).size + (code γ).size + 1) + 1 ≤ _; omega
variable (F) in
theorem give_made (k : Codes) : Made (k.give.size + 2000) (Handles F k fun x : ℕ × Party F.G × Dig × ℕ => .give x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have : Sized k.give k.give.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u s v ⟨κ, j, nu, γ⟩ hn ht hx _ hm => ?_, ?_⟩
  · have l : (code κ).size ≤ W := by have := (size_tagged 14 (κ, j, nu, γ)).1.le.trans hx; rw [size_two] at this; omega
    have N := (ranges (F := F)).1.trans ranges.2.1
    have g := gift_size nu (γ := γ) ht
    let v₀ := pair (code (.give κ j nu γ : Call F.G)) (pair u v)
    have M : Ev lib v₀ s (memory W n) (.comp .snd .snd) 3 := rd _ _ hm
    have K : Ev lib v₀ κ (sized W) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, l⟩
    have Γ : Ev lib v₀ γ (sized 65) (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := rd _ _ ⟨rfl, size_nat ht⟩
    have X : Ev lib v₀ (j, (.gift nu γ : Note)) asCode (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.pair (.num 0) (.comp .snd (.comp .snd (.comp .snd .fst))))) 17 := rd _ _ rfl
    have one : Ac J v₀ (S n s) (inner d a.1 a.2 s (.give κ j nu γ)) (ends W n S s) _ _ :=
      (ac_need (mem_key M K)).bind (fun y w ⟨hy, _⟩ => by
        have Y : Ev lib (pair v₀ w) y asCode .snd 1 := ev_snd hy.1
        exact (ac_test (ev_and (key_checked Y) ((budget_read Y hy.2.2.2 hn).via (ev_left Γ w) (covers_made.spec lib _ _)))).bind (fun _ z _ =>
          ((ac_part (code_pair (ev_left Y z) (ev_left (ev_left X w) z)) (ev_left (ev_left M w) z) fun _ _ p p' t x ht => p ▸
            P.give n s _ y j _ t x hn p' ht (key_size hy (by omega)) hy.2.2.2 (by omega)).mono (fun _ _ => res_opt) le_rfl).bind
          (fun o x ho => ac_done fun t x' ht' => by
            have Y' := ev_left (ev_left Y z) x
            have key := budget_write hy Y' ((budget_read Y' hy.2.2.2 hn).via (ev_left (ev_left (ev_left Γ w) z) x) (spend_made.spec lib _ _)) le_rfl
              fun l => (Nat.sub_le ..).trans (hy.2.2.2.2.2.2.2 l)
            have G := sized_of_code (b := 1200) (code_pair (key_kid Y') (code_pair (key_party Y') (ev_left (ev_left (ev_left X w) z) x))) (by
              have := dig_size y.kid; have := size_party y.i; have := size_party j; simp only [size_two]; omega)
            exact ends_yes (ev_snd ho) (by decide) (mem_up ((put_key (ev_left (ev_left (ev_left M w) z) x) (ev_left (ev_left (ev_left K w) z) x) key).keep
              fun u' q => put_given (ev_snd q) (ev_left G u')) (Nat.le_succ n)) (P.mono _ _ _ _ _ _ ht' (Nat.le_succ n) Grown.rfl))
          (stay P (ev_left (ev_left M w) z))) (stay P (ev_left M w))) (stay P M)
    have := Nat.le_mul_of_pos_left φ' N
    exact one.le (le_trans (by omega) (late_fee ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem take_sum {W x a b c d z φ u v : ℕ} (h : a + b + c + d + 300 ≤ z) : 3 + 5 + 2 * W + 8 + 4 + max (1 + 20 + 4 +
    max (x + a + max (b + (c + (d + 2 * W + 45) + 1) + 1 + 18) (3 + 2 + 2 + 6) + 30) (3 + 2 + 6) + 30) (3 + 6) + 30 ≤
      φ + x + u + v + z + 2 ^ 11 * W := by omega
variable (F) in
theorem take_made (k : Codes) : Made (k.take.size + 4000)
    (Handles F k fun x : ℕ × Finset (Party F.G) × (Party F.G → ℕ) × (Party F.G → Tag) => .take x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have : Sized k.take k.take.size := ⟨le_rfl⟩
  obtain ⟨hT, hTN, hN, -⟩ := ranges (F := F)
  apply Exists.intro
  refine ⟨fun Q σ R J d S W η φ φ' P n a u s v ⟨κ, D, γ, tag⟩ hn ht hx _ hm => ?_, ?_⟩
  · have l : (code κ).size ≤ W := by have := (size_tagged 15 (κ, D, γ, tag)).1.le.trans hx; rw [size_two] at this; omega
    let v₀ := pair (code (.take κ D γ tag : Call F.G)) (pair u v)
    have M : Ev lib v₀ s (memory W n) (.comp .snd .snd) 3 := rd _ _ hm
    have K : Ev lib v₀ κ (sized W) (.comp .fst (.comp .snd .fst)) 5 := rd _ _ ⟨rfl, l⟩
    have A : Ev lib v₀ D asCode (.comp .fst (.comp .snd (.comp .snd .fst))) 7 := rd _ _ rfl
    have Γ : Ev lib v₀ γ asCode (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := rd _ _ rfl
    have T : Ev lib v₀ tag asCode (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 := rd _ _ rfl
    have one : Ac J v₀ (S n s) (inner d a.1 a.2 s (.take κ D γ tag)) (ends W n S s) _ _ :=
      (ac_need (mem_key M K)).bind (fun y w ⟨hy, _⟩ => by
        have Y : Ev lib (pair v₀ w) y asCode .snd 1 := ev_snd hy.1
        exact (ac_need (key_nu Y)).bind (fun nu z ⟨hz, _⟩ =>
          ((ac_each (N := F.N) (r := sized 10) (m := φ' + 6000) le_rfl fun j => by
            have I : Ev lib (pair (pair (pair v₀ w) z) (code j)) j asCode .snd 1 := ev_snd rfl
            have up {α : Type} {x : α} {r c m} (p : Ev lib v₀ x r c m) := ev_left (ev_left (ev_left p w) z) (code j)
            have note := ((code_pair (ev_left (ev_snd (E := lib) (v := pair v₀ w) hz) (code j)) (ev_entry (up Γ) I)).tag (r' := asCode) (y := (.gift nu (γ j) : Note)) 0
              fun _ q => by rw [q]; rfl)
            exact (ac_ite (ev_mem (up A) I) (fun _ => (ac_part (code_pair (ev_left (ev_left Y z) _) (code_pair I (code_pair note (ev_entry (up T) I)))) (up M)
              fun _ _ p p' t x ht' => p ▸ P.take n s _ y j _ _ t x hn p' ht' (key_size hy (by omega)) hy.2.2.2 ((gift_size nu (ht j)).trans (by decide))).mono
                (fun _ _ => res_opt) le_rfl) fun _ => ac_pure (rd (.num 0) 1 ⟨by simp [code], by decide⟩)).le (by simp; omega)).le (n' := F.N * φ' + 2 ^ 20) (by
              have := Nat.size_le_size hN; rw [show Nat.size 128 = 8 by decide +kernel] at this
              have := Nat.mul_le_mul hN (show 6000 + 4 * F.N.size + 65 ≤ 6100 by omega)
              rw [show φ' + 6000 + 4 * F.N.size + 65 = φ' + (6000 + 4 * F.N.size + 65) by omega, Nat.mul_add F.N]; omega)).bind
          (fun ok x ho => ac_done fun t x' ht' => by
            let v₃ := pair (pair (pair v₀ w) z) x
            have up {α : Type} {y : α} {r c m} (p : Ev lib v₀ y r c m) := ev_left (ev_left (ev_left p w) z) x
            have Y' : Ev lib v₃ y asCode _ _ := ev_left (ev_left Y z) x
            have le := gain_le F.T y.i {j | ok j} γ hN ht
            have e := gain_eq F.T y.i ok γ hT
            have gain : Ev lib v₃ (gainBy F.T y.i ok γ) (sized 80) _ _ :=
              (((((rd (r := fun _ u => u = pair (num F.N) (num F.T)) (x := ()) (.pair (.num F.N) (.num F.T)) _ rfl).two (key_party Y')).two
                (ev_snd (r := table (sized 2)) fun j => ⟨(ho j).1, (ho j).1 ▸ Small.out _⟩)).two ((ev_load hN (up Γ)).as (r' := table (sized 65))
                  fun _ q j => ⟨q j, q j ▸ size_nat (ht j)⟩)).comp fun _ ⟨_, _, e₁, ⟨_, _, e₂, ⟨_, _, e₃, p₁, p₂⟩, p₃⟩, p₄⟩ => by
                    subst e₁ e₂ e₃ p₁ p₂; exact gain_made.spec lib _ _ _ _ _ _ _ hN (hTN.trans hN) p₃ p₄).le (n := 2 ^ 25) (by
                have := Nat.size_le_size hN; have := Nat.size_le_size (hTN.trans hN); norm_num [size_log] at *; omega)
            have room : Ev lib v₃ (roomAfter y γ ok) (table (sized 142)) _ _ := ((budget_read Y' hy.2.2.2 hn).via gain (earn_made.spec lib _ _)).as
              fun _ q => by unfold roomAfter; rw [show F.G.T = F.T from rfl, e]; exact q
            have bound (l) : roomAfter y γ ok l ≤ (n + 1 + 1) * 2 ^ 72 := by have := hy.2.2.2.2.2.2.2 l; unfold roomAfter; change _ + _root_.Flurry.gain F.T _ _ _ ≤ _; omega
            have both := room.keep fun r q => by
              have key := budget_write hy (ev_left Y' r) (ev_snd q) (Nat.le_succ n) bound
              have key' := key.comp fun z q => (set_nu (d := none) (ev_id q.1) (rd (.num 0) 1 rfl)).as (e' := { y with budget := roomAfter y γ ok, nu := none })
                (r' := keyed' W (n + 1)) fun _ p => ⟨p, q.2⟩
              exact Short.ev_both (sized_of_code (b := 20000) (ev_store (N := 128) le_rfl (ev_snd fun l => (q l).1)) ((size_fn fun l => (q l).1 ▸ (q l).2).trans (by decide)))
                (put_key (ev_left (mem_up (up M) (Nat.le_succ n)) r) (ev_left (up K) r) key')
            exact ends_both both (by decide) (P.mono _ _ _ _ _ _ ht' (Nat.le_succ n) Grown.rfl))
          (stay P (ev_left (ev_left M w) z))) (stay P (ev_left M w))) (stay P M)
    exact one.le (le_trans (take_sum (by decide +kernel)) (late_fee ..))
  · exact Sized.out.trans (by norm_num [size_log]; omega)
end Cost.Flurry
