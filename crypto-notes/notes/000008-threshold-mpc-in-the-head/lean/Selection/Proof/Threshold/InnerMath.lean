import Selection.Proof.Threshold.Defs
/-! MAC keys given one MAC. -/
namespace Selection.Thr.Tick
open Faest
open Faest.Prog hiding pure bind
open Protocol
set_option linter.unusedSectionVars false

section
variable {ι X : Type} [DecidableEq ι]
def put (f : ι → X) (x : ι) (b : X) : ι → X := fun y => if y = x then b else f y
theorem put_same (f : ι → X) (x b) : put f x b x = b := ite_eq_left rfl
theorem put_ne (f : ι → X) {x y} (b) (h : y ≠ x) : put f x b y = f y := ite_eq_right h
theorem put_put (f : ι → X) (x b c) : put (put f x b) x c = put f x c := funext fun y => by
  unfold put; split <;> rfl
theorem put_comm (f : ι → X) {x y} (b c) (h : x ≠ y) : put (put f x b) y c = put (put f y c) x b := funext fun z => by
  unfold put; grind

variable [Enum X] [Inhabited X]

/-- Average over independent uniform values at the listed places. -/
def tape : List ι → ((ι → X) → Rat) → Rat
  | [], F => F fun _ => default
  | i :: l, F => tape l fun ω => avg fun c => F (put ω i c)

theorem tape_mono (l : List ι) {F G : (ι → X) → Rat} (h : ∀ ω, F ω ≤ G ω) : tape l F ≤ tape l G := by
  induction l generalizing F G with
  | nil => exact h _
  | cons i l ih => exact ih fun _ => avg_mono fun _ => h _
theorem tape_congr (l : List ι) {F G : (ι → X) → Rat} (h : ∀ ω, F ω = G ω) : tape l F = tape l G := congrArg _ (funext h)
theorem tape_le (l : List ι) {F : (ι → X) → Rat} {a} (h : ∀ ω, F ω ≤ a) : tape l F ≤ a := by
  induction l generalizing F with
  | nil => exact h _
  | cons i l ih => exact ih fun _ => avg_le fun _ => h _
theorem tape_add (l : List ι) (F G : (ι → X) → Rat) : tape l (fun ω => F ω + G ω) = tape l F + tape l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons i l ih => simp only [tape, avg_add, ih]
theorem tape_avg {Y : Type} [Enum Y] (l : List ι) (F : Y → (ι → X) → Rat) :
    tape l (fun ω => avg fun e => F e ω) = avg fun e => tape l (F e) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => simp only [tape]; rw [← ih]; exact tape_congr _ fun _ => avg_comm _
theorem tape_expect {Y : Type} (p : Prog Sig.empty Y) (l : List ι) (F : Y → (ι → X) → Rat) :
    tape l (fun ω => p.expect fun e => F e ω) = p.expect fun e => tape l (F e) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => simp only [tape]; rw [← ih]; exact tape_congr _ fun _ => (expect_avg_comm _ _).symm
theorem tape_again {l : List ι} {i} (h : i ∈ l) (F : (ι → X) → Rat) :
    tape l F = tape l fun ω => avg fun c => F (put ω i c) := by
  induction l generalizing F with
  | nil => cases h
  | cons j l ih =>
    simp only [tape]
    by_cases e : i = j
    · subst e; simp only [put_put, avg_const]
    · rw [ih ((List.mem_cons.1 h).resolve_left e)]
      refine tape_congr _ fun ω => ?_
      rw [avg_comm]; simp only [put_comm _ _ _ e]
end

variable {G : Protocol}

abbrev Cs (G : Protocol) := Vector (Coins G) G.n

/-- Choose `β` so that the MAC of `(a, Y)` is `m`. -/
def pin1 (a : G.S.Hidden) (Y : G.Digest) (m : G.K) (c : Coins G) : Coins G := { c with β := m + ip c.δ (a ++ Y) }
def pin (a : G.S.Hidden) (Y : G.Digest) (m : Vector G.K G.n) (c : Cs G) : Cs G := .ofFn fun i => pin1 a Y m[i] c[i]

theorem mac_pin (a Y m) (c : Cs G) (i : G.Party) : G.mac (pin a Y m c)[i] a Y = m[i] := by
  rw [pin, get_ofFn, mac, pin1, GF.add_assoc, GF.add_self, GF.add_zero]

theorem avg_pin (a Y) (F : Cs G → Rat) : avg F = avg fun m => avg fun c => F (pin a Y m c) := by
  have := avg_inj (fun x : Vector G.K G.n × Cs G => (Vector.ofFn fun i => x.2[i].β, pin a Y x.1 x.2)) (by
    rintro ⟨m, c⟩ ⟨m', c'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    refine Prod.ext (vext fun i => ?_) (vext fun i => ?_)
    · show m[i] = m'[i]
      rw [← mac_pin a Y m c, ← mac_pin a Y m' c', h2]
    · have e1 := congrArg (fun v : Vector G.K G.n => v[i]) h1
      have e2 := congrArg (fun v : Cs G => v[i]) h2
      simp only [pin, get_ofFn] at e1 e2
      show c[i] = c'[i]
      have k (m) (c : Coins G) : c = { pin1 a Y m c with β := c.β } := rfl
      rw [k m[i] c[i], e1, e2, ← k]) fun x => F x.2
  simpa only [avg_prod, avg_const] using this.symm

def tweak (δ : Vector G.K (G.S.k + 2)) (β : G.K) (c : Coins G) : Coins G := { c with δ := plus c.δ δ, β := c.β + β }

theorem tweak_inj {δ β} {c c' : Coins G} (h : tweak δ β c = tweak δ β c') : c = c' := by
  cases c; cases c'
  simp only [tweak, Coins.mk.injEq] at h ⊢
  exact ⟨h.1, plus_inj h.2.1, cancel h.2.2.1, h.2.2.2⟩

variable (hG : G.Valid)
include hG

theorem guess_le (L : Coins G → G.K) (δ : G.K → Vector G.K (G.S.k + 2)) (β : G.K → G.K) {w : G.K} (hw : w ≠ 0)
    (h : ∀ y c, L (tweak (δ y) (β y) c) = y * w + L c) (i : G.Party) (m : G.K) :
    (avg fun c : Cs G => ind (m = L c[i])) ≤ 1 / 2 ^ G.S.lam := by
  have := hG.isField
  have := avg_ind_le_of_shifts (p := fun c : Cs G => m = L c[i]) (q := fun (y : G.K) (c : Cs G) => y * w + m = L c[i])
    Enum.elems Enum.nodup (List.ne_nil_of_mem (Enum.complete 0)) (fun y c => .ofFn fun j => tweak (δ y) (β y) c[j])
    (fun y _ a b e => vext fun j => tweak_inj (δ := δ y) (β := β y)
      (by simpa only [get_ofFn] using congrArg (fun v : Cs G => v[j]) e))
    (fun y _ c e => by rw [get_ofFn, h, ← e])
    fun y _ y' _ c e e' => GF.mul_right_cancel hw (cancel (e.trans e'.symm))
  rwa [show (Enum.elems : List G.K).length = _ from card_gf _, Rat.natCast_pow] at this

omit hG in
/-- The MAC keys, given what has been issued. -/
def fix : Option (Issued G) → Cs G → Cs G
  | none, c => c
  | some x, c => pin x.a x.Y x.macs c

theorem forge_le {o : Option (Issued G)} {a Y} (h : ∀ x, o = some x → ¬(Y = x.Y ∧ a = x.a)) (i : G.Party) (m) :
    (avg fun c : Cs G => ind (m = G.mac (fix o c)[i] a Y)) ≤ 1 / 2 ^ G.S.lam := by
  cases o with
  | none =>
    refine guess_le hG (G.mac · a Y) (fun _ => zeros) id (w := 1) (Ne.symm (GF.zero_ne_one_of_pos hG.pos)) (fun y c => ?_) i m
    simp only [mac, tweak, plus_zeros, id, GF.mul_one]
    rw [GF.add_comm c.β, GF.add_assoc]
  | some x =>
    obtain ⟨j, hj⟩ : ∃ j : Fin (G.S.k + 2), (x.a ++ x.Y)[j] ≠ (a ++ Y)[j] := Classical.byContradiction fun n => by
      have e : x.a ++ x.Y = a ++ Y := vext fun j => Classical.byContradiction fun e => n ⟨j, e⟩
      have := Vector.append_inj e
      exact h x rfl ⟨this.2.symm, this.1.symm⟩
    simp only [fix, pin, get_ofFn, mac, pin1]
    refine guess_le hG (fun c => x.macs[i] + ip c.δ (x.a ++ x.Y) + ip c.δ (a ++ Y))
      (fun e => .ofFn fun l => if l = j then e else 0) (fun _ => 0)
      (fun z => hj (GF.add_eq_zero_iff.1 z)) (fun y c => ?_) i m
    simp only [tweak, ip_plus, ip_unit]
    exact aux _ _ _ _ _ _
where aux (m p q y u v : G.K) : m + (p + y * u) + (q + y * v) = y * (u + v) + (m + p + q) := by grind

end Selection.Thr.Tick
