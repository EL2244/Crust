import Model.PF2.Flat
/-! Two draws of a product law, mixed on a set of places. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF
attribute [local instance] Semiring.natCast

def Res {J α : Type} [DecidableEq J] (D : Dist (J → α)) (k : Dist α) (j : J) : Prop :=
  ∀ G, D.E G = k.E fun x => D.E fun e => G (setAt e j x)

theorem res_draws {α : Type} {d : Dist α} (hd : d.mass = 1) (a : α) {n j : Nat} (h : j < n) : Res (draws d a n) d j := fun G => by
  have ex := fun G => prodF_extract (fun _ : Nat => d) (fun _ => a) List.nodup_range (List.mem_range.2 h) a G
  unfold draws
  rw [ex G]
  refine E_congr _ fun x => ?_
  rw [ex]; simp only [setAt_setAt]; rw [E_one hd]

theorem mix {J α γ Γ : Type} [DecidableEq J] {D : Dist (J → α)} {C : Dist Γ} {k : Dist α} {c : Dist γ} (hC : C.mass = 1)
    (m : α → γ → α) (hm : ∀ g, k.E (fun x => c.E fun y => g (m x y)) = k.E g) (rd : Γ → J → γ) (wr : Γ → J → γ → Γ) (L : List J)
    (hc : ∀ j ∈ L, ∀ F, C.E F = c.E fun z => C.E fun y => F (wr y j z))
    (hr : ∀ y, C.Supp y → ∀ j ∈ L, ∀ z, ∀ i ∈ L, rd (wr y j z) i = if i = j then z else rd y i)
    (hD : ∀ j ∈ L, Res D k j) (l : List J) (hl : ∀ j ∈ l, j ∈ L) (G : (J → α) → Rat) :
    D.E (fun e => C.E fun y => G fun j => if j ∈ l then m (e j) (rd y j) else e j) = D.E G := by
  induction l generalizing G with
  | nil => exact E_congr _ fun e => by simp only [List.not_mem_nil, if_false]; exact E_one hC _
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    have ih' := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rw [hD j hj, hD j hj G, ← hm fun x => D.E fun e => G (setAt e j x)]
    refine E_congr _ fun x => ?_
    rw [E_congr D fun e => hc j hj _, E_comm]
    refine E_congr _ fun z => ?_
    rw [← ih' fun e => G (setAt e j (m x z))]
    refine E_congr _ fun e => E_congr_supp fun y hy => congrArg G (funext fun i => ?_)
    by_cases a : i = j
    · subst a; simp only [List.mem_cons_self, if_true, setAt_self, hr y hy i hj z i hj]
    · simp only [List.mem_cons, a, false_or, setAt_ne _ _ a]
      split
      · next b => rw [hr y hy j hj z i (hl i (List.mem_cons_of_mem _ b)), if_neg a]
      · rfl

theorem iid_mass {α : Type} {d : Dist α} (hd : d.mass = 1) : ∀ n, (iid d n).mass = 1
  | 0 => by simp [iid, mass]
  | n + 1 => mass_bind hd fun _ => (mass_map _ _).trans (iid_mass hd n)

attribute [local irreducible] unifT draws unifNat kitDraw dtLaw Lighter.Row.blockLaw

theorem mix_kit (T : Nat) (hT : T ≤ 128) (a₀ : KitDraw) (G : (Nat → KitDraw) → Rat) :
    (draws kitDraw a₀ T).E (fun a => (draws kitDraw kit0 128).E fun er => G fun t => if t < T then er t else a t) = (draws kitDraw a₀ T).E G := by
  have := mix (D := draws kitDraw a₀ T) (C := draws kitDraw kit0 128) (k := kitDraw) (c := kitDraw) (draws_mass kit_mass _ _)
    (fun _ y => y) (fun g => E_one kit_mass _)
    (fun y t => y t) setAt (List.range T) (fun j hj => res_draws kit_mass _ (by have := List.mem_range.1 hj; omega))
    (fun y _ j _ z i _ => rfl) (fun j hj => res_draws kit_mass _ (List.mem_range.1 hj)) _ (fun _ h => h) G
  simpa only [List.mem_range] using this

theorem mix_er (ts : List Nat) (h : ∀ t ∈ ts, t < 128) (G : (Nat → KitDraw) → Rat) :
    (draws kitDraw kit0 128).E (fun a => (iid kitDraw ts.length).E fun er =>
      G fun t => if t ∈ ts then er.getD (ts.idxOf t) kit0 else a t) = (draws kitDraw kit0 128).E G :=
  mix (k := kitDraw) (c := kitDraw) (iid_mass kit_mass _) (fun _ y => y) (fun g => E_one kit_mass _)
    (fun y t => y.getD (ts.idxOf t) kit0) (fun y t z => y.set (ts.idxOf t) z) ts
    (fun j hj => iid_resample kit_mass _ _ (List.idxOf_lt_length_of_mem hj))
    (fun y hy j hj z i hi => by
      have l := iid_length _ _ hy
      have a := List.idxOf_lt_length_of_mem hj
      by_cases e : i = j
      · subst e; simp [List.getD, l, a]
      · have : ts.idxOf j ≠ ts.idxOf i := fun x => e (by
          have b := List.getElem_idxOf a
          have c := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
          simp only [x] at b; exact c.symm.trans b)
        simp [List.getD, e, List.getElem?_set_ne this])
    (fun j hj => res_draws kit_mass _ (h j hj)) _ (fun _ h => h) G

theorem mix_slice (p o len : Nat) (hp : p < 32) (ho : o + len ≤ 8192) (G : (Nat → Nat) → Rat) :
    (draws unifP 0 262144).E (fun a => (draws unifP 0 len).E fun y =>
      G fun m => if m / 8192 = p ∧ o ≤ m % 8192 ∧ m % 8192 < o + len then y (m % 8192 - o) else a m) = (draws unifP 0 262144).E G := by
  have mem : ∀ m, m ∈ (List.range len).map (8192 * p + o + ·) ↔ m / 8192 = p ∧ o ≤ m % 8192 ∧ m % 8192 < o + len := fun m => by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨m % 8192 - o, by omega, by omega⟩⟩
  have := mix (D := draws unifP 0 262144) (C := draws unifP 0 len) (k := unifP) (c := unifP) (draws_mass uP_mass _ _)
    (fun _ y => y) (fun g => E_one uP_mass _) (fun y m => y (m % 8192 - o)) (fun y m z => setAt y (m % 8192 - o) z)
    ((List.range len).map (8192 * p + o + ·))
    (fun j hj => res_draws uP_mass _ (by have := (mem j).1 hj; omega))
    (fun y _ j hj z i hi => by
      have a := (mem j).1 hj; have b := (mem i).1 hi
      unfold setAt
      by_cases e : i = j
      · subst e; simp only [if_true]
      · rw [if_neg e, if_neg (by omega)])
    (fun j hj => res_draws uP_mass _ (by have := (mem j).1 hj; omega)) _ (fun _ h => h) G
  simpa only [mem] using this

theorem mix_lt (P : Ix → Prop) (G : (Ix → FP) → Rat) :
    (unifT (Ix → FP)).E (fun a => (unifT (Ix → FP)).E fun y => G fun x => if P x then y x else a x) = (unifT (Ix → FP)).E G := by
  have sh : ∀ (c : Ix → FP) (g : (Ix → FP) → Rat), (unifT (Ix → FP)).E (fun a => g fun x => a x + c x) = (unifT (Ix → FP)).E g :=
    fun c g => unifT_inj (fun a x => a x + c x) (fun a b e => funext fun x => by have := congrFun e x; grind) g
  rw [E_congr _ fun a => (sh a fun y => G fun x => if P x then y x else a x).symm, E_comm]
  refine (E_congr _ fun y => ?_).trans (E_one unifT_mass _)
  rw [← sh (fun x => if P x then y x else 0) G]
  refine E_congr _ fun a => congrArg G (funext fun x => ?_)
  split <;> grind

/-- Noise and masks of kits, uniform values and late streams of one batch. -/
abbrev Base := (Nat → KitDraw) × (Nat → Nat) × (Ix → FP)
noncomputable def baseLaw : Dist Base :=
  (draws kitDraw kit0 128).bind fun er => (draws unifP 0 262144).bind fun ex => (unifT (Ix → FP)).map fun lt => (er, ex, lt)
theorem E_base (g : Base → Rat) : baseLaw.E g =
    (draws kitDraw kit0 128).E fun er => (draws unifP 0 262144).E fun ex => (unifT (Ix → FP)).E fun lt => g (er, ex, lt) := by
  simp only [baseLaw, E_bind, E_map]
theorem base_mass : baseLaw.mass = 1 :=
  mass_bind (draws_mass kit_mass _ _) fun _ => mass_bind (draws_mass uP_mass _ _) fun _ => (mass_map _ _).trans unifT_mass
def mixP (p : Nat) (ts : List Nat) (ψ : Nat → Nat) (er : List KitDraw) (x : Base) : Base :=
  (fun t => if t ∈ ts then er.getD (ts.idxOf t) kit0 else x.1 t,
   fun m => if m / 8192 = p ∧ 0 ≤ m % 8192 ∧ m % 8192 < 0 + 10 then ψ (m % 8192 - 0) else x.2.1 m, x.2.2)
noncomputable def mixG (p : Nat) (al : Nat → Nat) (lt : Ix → FP) (x : Base) : Base :=
  (x.1, fun m => if m / 8192 = p ∧ 10 ≤ m % 8192 ∧ m % 8192 < 10 + 7680 then al (m % 8192 - 10) else x.2.1 m,
   fun y => if inPh p y then lt y else x.2.2 y)
theorem base_psi {p : Nat} (hp : p < 32) {ts : List Nat} (h : ∀ t ∈ ts, t < 128) (g : Base → Rat) : baseLaw.E g =
    (draws unifP 0 10).E fun ψ => (iid kitDraw ts.length).E fun er => baseLaw.E fun x => g (mixP p ts ψ er x) := by
  simp only [E_base, mixP]
  rw [← mix_er ts h, E_comm (draws kitDraw kit0 128), E_comm (draws unifP 0 10)]
  refine E_congr _ fun er => ?_
  rw [E_comm (draws unifP 0 10)]
  refine E_congr _ fun a => ?_
  rw [E_comm (draws unifP 0 10)]
  exact (mix_slice p 0 10 hp (by omega) fun ex => (unifT (Ix → FP)).E fun lt =>
    g (fun t => if t ∈ ts then er.getD (ts.idxOf t) kit0 else a t, ex, lt)).symm
theorem base_chalIx {p : Nat} (hp : p < 32) (g : Base → Rat) : baseLaw.E g =
    (draws unifP 0 7680).E fun al => (unifT (Ix → FP)).E fun lt => baseLaw.E fun x => g (mixG p al lt x) := by
  simp only [E_base, mixG]
  rw [E_congr (draws unifP 0 7680) fun al => E_comm (unifT (Ix → FP)) (draws kitDraw kit0 128) _, E_comm (draws unifP 0 7680)]
  refine E_congr _ fun er => ?_
  rw [E_congr (draws unifP 0 7680) fun al => E_comm (unifT (Ix → FP)) (draws unifP 0 262144) _, E_comm (draws unifP 0 7680),
    ← mix_slice p 10 7680 hp (by omega)]
  refine E_congr _ fun a => E_congr _ fun al => ?_
  rw [E_comm (unifT (Ix → FP))]
  exact (mix_lt (inPh p) fun lt => g (er, _, lt)).symm

def base0 : Base := (fun _ => kit0, fun _ => 0, fun _ => 0)
noncomputable def bases (n : Nat) : Dist (Nat → Base) := draws baseLaw base0 n
theorem bases_mass (n : Nat) : (bases n).mass = 1 := draws_mass base_mass _ _
theorem bases_res {n b : Nat} (h : b < n) : Res (bases n) baseLaw b := res_draws base_mass _ h
theorem lift_mix {Γ Δ : Type} {C : Dist Γ} {D : Dist Δ} (m : Γ → Δ → Base → Base)
    (h : ∀ g, baseLaw.E g = C.E fun c => D.E fun d => baseLaw.E fun x => g (m c d x)) {n b : Nat} (hb : b < n) (F : (Nat → Base) → Rat) :
    (bases n).E F = C.E fun c => D.E fun d => (bases n).E fun β => F (setAt β b (m c d (β b))) := by
  rw [bases_res hb F, h]
  refine E_congr _ fun c => E_congr _ fun d => ?_
  rw [bases_res hb fun β => F (setAt β b (m c d (β b)))]
  simp only [setAt_self, setAt_setAt]

/-- The batch with the values of a base. -/
def glue (B : HBat) (x : Base) : HBat :=
  { B with d := { B.d with nonceKit := fun t => if t < nKit B.K then x.1 t else B.d.nonceKit t, ex := x.2.1 }
           lt := x.2.2 }
theorem sample_law (f K : Nat) (H : List Id) (xk : Nat → FP) (G : HBat → Rat) :
    (batchDraw f K).E (fun d => (unifT (Ix → FP)).E fun lt => G ⟨f, K, H, xk, d, lt⟩) =
      (batchDraw f K).E fun d => baseLaw.E fun x => G (glue ⟨f, K, H, xk, d, fun _ => 0⟩ x) := by
  simp only [batchDraw, E_bind, E_map, E_base, glue]
  refine E_congr _ fun sh => E_congr _ fun x => E_congr _ fun dt => ?_
  rw [← mix_kit (nKit K) (by have := nKit_le (K := K); omega)]
  refine E_congr _ fun a => ?_
  rw [E_one (draws_mass (unifNat_mass (by decide : 0 < 16291530649)) _ _)]
  rfl

end E2E.PF2
