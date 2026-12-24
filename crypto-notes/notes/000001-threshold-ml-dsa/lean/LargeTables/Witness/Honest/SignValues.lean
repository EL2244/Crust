import LargeTables.Witness.Honest.SignStart
import LargeTables.Proof.Wire.Honest.StockKnows

/-! # Honest runs at one point: the values of a batch of attempts and of a batch of kits -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Sim
open MoulinTables (Row product)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {L : F.Layout} {key : KeyOnly.Key} {kid : Option F.Dg} {n m : ℕ} {s : F.Home} {t : F.setting.Store}
  {mem : Memory F}

/-! ## The key, as a batch of attempts reads it -/
theorem key_given (ok : F.Ok) (hC : #C' = p.f) (h : Keyed C' key kid n s t mem) (e : Entry) : let P := (F.attempts kid m).program L
    (∀ j, (P.given j t (mem j) .short (.key e)).isSome) ∧ F.short.Has (.id _) univ (p.f + Fintype.card F.σ - 1) (fun j => (P.given j t (mem j) .short (.key e)).getD 0)
      fun _ => ((coefficient key.2 e + if kid.isSome then 4 else 0 : ℤ) : F.short.P) := by
  have u (ρ) : (F.shape ρ .plain).used = univ := (ok.shapes ρ .plain).1
  have fill {ρ : Rg} (v : (F.kind ρ).P) : (F.kind ρ).Has (.id _) univ (p.f + Fintype.card F.σ - 1) ((F.kind ρ).fill univ C' (fun _ => v) 0) fun _ => v := by
    obtain ⟨m', a, b⟩ := (F.kind ρ).has_fill univ C' (fun _ => v) 0 univ
    rw [hC, card_univ] at b
    exact b.congr (fun _ _ => rfl) fun s => a s (mem_univ s)
  intro P
  cases kid with
  | none =>
    have g (j) : P.given j t (mem j) .short (.key e) = some (F.short.fill univ C' (fun _ => (coefficient key.2 e : ℤ)) 0 j) := by
      show (if univ = (F.shape .short .plain).used then (t .short e).map (· j) else none) = _
      rw [if_pos (u _).symm, h.wires e j]; rfl
    simp only [g, Option.isSome_some, Option.getD_some, implies_true, true_and]
    simpa using fill (ρ := .short) _
  | some d =>
    have g (j) : P.given j t (mem j) .short (.key e) = some (F.cut.map (F.long.fill univ C' (fun _ => (coefficient key.2 e + 4 : ℤ)) 0 j)) := by
      show ((mem j d .long (.equal e)).bind fun o => if o.1 = (F.shape .short .plain).used then some (F.cut.map o.2) else none) = _
      rw [h.wires e j, Option.bind_some, if_pos (u _).symm]; rfl
    simp only [g, Option.isSome_some, Option.getD_some, implies_true, true_and, if_true]
    exact ((fill (ρ := .long) _).moved F.cut).congr (fun _ _ => rfl) fun _ => ok.cut _
/-- The wire is stored or carried. -/
def Outer {G : Setting} {ρ : G.Rg} : G.Role ρ → Prop | .stored _ | .carried .. => True | _ => False
theorem outer_of {G : Setting} {ρ : G.Rg} {a : G.Role ρ} (h : (∃ l, a = .stored l) ∨ ∃ ρ' g x' m, a = .carried ρ' g x' m) : Outer a := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> trivial
theorem outer_made {z : F.Sketch} {ρ x} (h : Outer ((z.program L).role ρ x)) : ∃ sh a o, z.made ρ x = some (sh, .source a, o) ∧ Outer a := by
  simp only [Sketch.program] at h
  split at h <;> first | exact h.elim | exact ⟨_, _, _, ‹_›, h⟩
theorem not_outer {c : Prop} [Decidable c] {ρ : Rg} {y : Shaped × F.Made ρ × Bool} (hy : ∀ a, y.2.1 = .source a → ¬ Outer a) :
    ¬ ∃ sh a o, (if c then some y else none) = some (sh, .source a, o) ∧ Outer a := by
  rintro ⟨_, a, _, e, h⟩
  split_ifs at e
  exact hy a (by cases e; rfl) h
theorem attempts_given (ok : F.Ok) (hC : #C' = p.f) (h : Keyed C' key kid n s t mem) : Given ((F.attempts kid m).program L) t mem := by
  refine given_of fun ρ x hx => ?_
  have hx := outer_made (outer_of hx)
  have key' (e) : (∀ j, (((F.attempts kid m).program L).given j t (mem j) .short (.key e)).isSome) ∧ F.short.Fits univ
      ((((F.attempts kid m).program L).shape .short (.key e)).deg p.f) fun j => (((F.attempts kid m).program L).given j t (mem j) .short (.key e)).getD 0 := by
    obtain ⟨a, b⟩ := key_given (m := m) (L := L) ok hC h e
    have : (((F.attempts kid m).program L).shape .short (.key e)).deg p.f = p.f + Fintype.card F.σ - 1 := by
      show p.f + #(F.shape .short .plain).used - 1 = _
      rw [(ok.shapes .short .plain).1, card_univ]
    exact ⟨a, this ▸ b.fits⟩
  cases ρ with
  | bit => cases x <;> first | exact absurd hx (not_outer (by rintro _ ⟨⟩ <;> exact id)) | (obtain ⟨_, _, _, e, -⟩ := hx; cases e)
  | short =>
    rcases x with e | ⟨i, e | e⟩ | k
    exacts [key' e, absurd hx (not_outer nofun), absurd hx (not_outer nofun), by obtain ⟨_, _, _, e, -⟩ := hx; cases e]
  | long => cases x <;> (obtain ⟨_, _, _, e, -⟩ := hx; cases e)
  | res => cases x <;> first | exact absurd hx (not_outer (by rintro _ ⟨⟩ <;> exact id)) | (obtain ⟨_, _, _, e, -⟩ := hx; cases e)
theorem kits_given : Given ((F.kits m).program L) t mem := by
  refine given_of fun ρ x hx => False.elim ?_
  have hx := outer_made (outer_of hx)
  cases ρ <;> cases x <;> first | exact absurd hx (not_outer (by rintro _ ⟨⟩ <;> exact id)) | (obtain ⟨_, _, _, e, -⟩ := hx; cases e)

/-! ## Attempts with the nonce zero, the mask zero, and blinds and coins 1 -/
section Attempts
variable (m) (b₁ : Option (Fin F.wide.drawn) → Bit) (b₂ : Option (Fin F.narrow.drawn) → Bit)
def calmValues : (ρ : Rg) → F.Wires ρ → F.σ → (F.kind ρ).P
  | .bit, .wideIn _ _ b => flat F (b₁ (some b)) | .bit, .narrowIn _ _ b => flat F (b₂ (some b))
  | .bit, .toss a t | .bit, .blind a _ t => if a.val < m then wholeOne F t else 0
  | _, _ => 0
def calmBits : (ρ : Rg) → F.Lifts ρ → F.σ → F.bits.Lane → F.bits.A
  | .short, .sign _ (.inl _) => fun _ _ => up F (b₁ none) | .short, .sign _ (.inr _) => fun _ _ => up F (b₂ none) | _, _ => 0
variable {m}
theorem shape_if {z : F.Sketch} {ρ x} {c : Prop} [Decidable c] {y} (e : z.made ρ x = if c then some y else none) :
    (z.program L).shape ρ x = F.shape ρ (if c then y.1 else .laned) := by
  simp only [Sketch.program, e]; split_ifs <;> rfl
theorem calm_mem (ok : F.Ok) (ρ x) : calmValues m b₁ b₂ ρ x ∈ (((F.attempts kid m).program L).shape ρ x).domain := by
  have one (a : F.Index) (u) (x : F.BitWire) (e : (F.attempts kid m).made .bit x = if a.val < m then some (.whole, .source .drawn, true) else none) :
      (if a.val < m then wholeOne F u else 0) ∈ (((F.attempts kid m).program L).shape .bit x).domain := by
    rw [shape_if e]
    split_ifs
    exacts [((ok.shapes .bit .whole).2 _).2 ⟨_, rfl⟩, zero_mem _]
  cases ρ <;> cases x <;> first | exact zero_mem _ | exact one _ _ _ rfl | (rw [shape_if rfl, ite_self]; exact laned_mem ok .bit _)
variable (L kid t mem) in
def calmStart : F.setting.Vals := chosenStart ((F.attempts kid m).program L) t mem (calmValues m b₁ b₂) (calmBits b₁ b₂)
variable {b₁ b₂}
theorem role_if {z : F.Sketch} {ρ x} {c : Prop} [Decidable c] {sh a o} (e : z.made ρ x = if c then some (sh, .source a, o) else none) (hc : c) :
    (z.program L).role ρ x = a := by simp only [Sketch.program, e, if_pos hc]
theorem calm_nonce (h₁ : F.wide.value b₁ = 0) (h₂ : F.narrow.value b₂ = 0) {i} (hi : Has m i) (a) : nonceAt (calmStart L kid t mem (m := m) b₁ b₂) i a = 0 := by
  have x (e) : wideBits (calmStart L kid t mem (m := m) b₁ b₂) i e a = b₁ := funext fun b => by
    rcases b with _ | b
    · exact down_up _
    · rw [wideBits, bitAt, calmStart, chosen_drawn (P := (F.attempts kid m).program L) (ρ := Rg.bit) (x := BitWire.wideIn i e b) (role_if rfl hi)]; exact out_flat _ a.1 a.2
  have y (e) : narrowBits (calmStart L kid t mem (m := m) b₁ b₂) i e a = b₂ := funext fun b => by
    rcases b with _ | b
    · exact down_up _
    · rw [narrowBits, bitAt, calmStart, chosen_drawn (P := (F.attempts kid m).program L) (ρ := Rg.bit) (x := BitWire.narrowIn i e b) (role_if rfl hi)]
      exact out_flat _ a.1 a.2
  simp only [nonceAt, x, y, h₁, h₂]; rfl
theorem fill_wholeOne (ok : F.Ok) (j : p.Party) : F.toK (F.bits.glue fun u => F.bits.fill {F.base} C' (wholeOne F u) 0 j) = F.ptsK.fill F.rings.slotK C' 1 0 j := by
  have := fill_whole ok C' 1 0 j
  simp only [Pi.zero_apply] at this
  rw [show (fun _ : p.Party => F.toK (F.bits.glue 0)) = 0 from funext fun _ => (wholeK F).map_zero] at this
  refine Eq.trans (congrArg (fun v => F.toK (F.bits.glue v)) (funext fun u => ?_)) this
  exact congrFun (Ring.fill_congr (fun z hz => by rw [mem_singleton.1 hz, wholeOne, Pi.single_eq_same]) fun _ _ => rfl) j
/-- The points of an attempt and of its coin. -/
theorem calm_points (ok : F.Ok) (hC : #C' = p.f) (h : Keyed C' key kid n s t mem) (h₁ : F.wide.value b₁ = 0) (h₂ : F.narrow.value b₂ = 0) {a : F.Index}
    (ha : a.val < m) : let P := (F.attempts kid m).program L; let out := P.outs C' (P.last (calmStart L kid t mem (m := m) b₁ b₂)) 0
    (∃ u : Fin 256 → F.short.P, (∀ k, F.short.out (u k) ((placesOf a).u k) = product 0 key.2 k) ∧
      ∀ j k, (attemptOf (out j) a).u k = F.short.fill {F.base} C' (fun _ => u k) 0 j) ∧ ∀ j, (attemptOf (out j) a).μ = Wire.bundled (R := F.rings) C' 0 0 j ∧
      (∀ i, (attemptOf (out j) a).blind i = F.ptsK.fill F.rings.slotK C' 1 0 j) ∧
      F.toK (F.bits.glue fun u => point (out j) .bit (.toss a u)) = F.ptsK.fill F.rings.slotK C' 1 0 j := by
  intro P out
  let w := calmStart L kid t mem (m := m) b₁ b₂
  have hw : P.Begins w := chosen_begins (calm_mem b₁ b₂ ok)
  have hk (e) : w.1 .short (.key e) = fun _ => ((coefficient key.2 e + if kid.isSome then 4 else 0 : ℤ) : F.short.P) := by
    have hv := (key_given (m := m) (L := L) ok hC h e).2.values (h := P.shape .short (.key e)) subset_rfl (by
      have : 2 * (p.f + Fintype.card F.σ - 1) + 1 ≤ Fintype.card p.Party := ok.engine.holders
      show _ < Fintype.card p.Party
      omega)
    have : w.1 .short (.key e) = (P.shape .short (.key e)).values univ fun j => (P.given j t (mem j) .short (.key e)).getD 0 := by cases kid <;> rfl
    rw [this, hv]
    funext z; exact if_pos (show z ∈ (F.shape .short .plain).used from (ok.shapes .short .plain).1 ▸ mem_univ z)
  refine ⟨⟨fun k => (P.last w).1 .short (.u (F.uAt (a, k)).1) F.base, fun k => ?_, fun j k => ?_⟩, fun j => ⟨funext fun i => ?_, fun i => ?_, ?_⟩⟩
  · simp only [P]
    rw [attempts_u ok hw hk, Pi.single_eq_same]
    refine (out_mixed (ρ := .short) _ uAt_inj _ (i := (a, k)) ⟨ha, rfl⟩).trans ?_
    rw [calm_nonce h₁ h₂ ⟨a, ha, rfl⟩]
  · exact (point_outs _ .short _ .lanes (made_u _) (ok.shapes _ _).1 j).trans (congrFun (Ring.fill_congr (fun z hz => by rw [mem_singleton.1 hz]) fun _ _ => rfl) j)
  · have z : Wire.bundled (R := F.rings) C' 0 0 j i = 0 := by
      have : ∀ u, Wire.bundle (R := F.rings) 0 i u = 0 := by simp [Wire.bundle]
      simp [Wire.bundled, lagrange, this]
    rw [z]
    show F.toQ (point (out j) .res (.mu a i)) = 0
    by_cases hi : F.κz ∣ i.val
    · rw [point_outs _ .res _ .low ⟨_, (made_mu i).trans (if_pos ⟨ha, hi⟩)⟩ (ok.shapes _ _).1, calmStart, last_drawn (role_if (made_mu i) ⟨ha, hi⟩)]
      exact (congrArg _ (F.res.fill_zero ..)).trans (map_zero _)
    · rw [point, show out j .res (.mu a i) = none from if_neg ?_]
      · exact map_zero _
      rintro ⟨z, hz, -⟩
      exact absurd ((((made_mu i).trans (if_neg fun e => hi e.2))).symm.trans hz) (by simp)
  · refine Eq.trans (congrArg (fun v => F.toK (F.bits.glue v)) (funext fun u => ?_)) (fill_wholeOne ok j)
    rw [point_outs _ .bit _ .whole (made_blind ha i u) (ok.shapes _ _).1, calmStart, last_drawn (role_if rfl ha), calmValues, if_pos ha]
  · refine Eq.trans (congrArg (fun v => F.toK (F.bits.glue v)) (funext fun u => ?_)) (fill_wholeOne ok j)
    rw [point_outs _ .bit _ .whole (made_toss ha u) (ok.shapes _ _).1, calmStart, last_drawn (role_if rfl ha), calmValues, if_pos ha]
/-- The points of the nonce are zero. -/
theorem calm_zero (ok : F.Ok) (h₁ : F.wide.value b₁ = 0) (h₂ : F.narrow.value b₂ = 0) {a : F.Index} (ha : a.val < m) (j : p.Party) :
    let P := (F.attempts kid m).program L; let out := P.outs C' (P.last (calmStart L kid t mem (m := m) b₁ b₂)) 0
    (attemptOf (out j) a).x₁ = 0 ∧ (attemptOf (out j) a).x₂ = 0 := by
  intro P out
  have has : Has m (F.spot a).1 := ⟨a, ha, rfl⟩
  have zero (e : Entry) : point (out j) .short (.x (F.spot a).1 e) = 0 := by
    have hw : P.Begins (calmStart L kid t mem (m := m) b₁ b₂) := chosen_begins (calm_mem b₁ b₂ ok)
    rw [point_outs _ .short _ .laned (made_x has e) (ok.shapes _ _).1, attempts_x ok hw has e]
    refine Eq.trans (congrArg (F.short.fill _ C' · 0 j) (funext fun s => ?_)) (F.short.fill_zero ..)
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (map_zero _)
    rw [calm_nonce h₁ h₂ has]; cases e <;> simp [doubled]
  exact ⟨funext fun i => zero (.inl i), funext fun i => zero (.inr i)⟩
end Attempts

/-! ## Kits with chosen bits -/
section Kits
variable (o : Fin 64 → Bit) (u : Fin 20 → Bit) (c : Fin F.kit.drawn → Bit)
def kitValues : (ρ : Rg) → F.Wires ρ → F.σ → (F.kind ρ).P | .bit, .coinIn _ b => flat F (c b) | _, _ => 0
def kitBits : (ρ : Rg) → F.Lifts ρ → F.σ → F.bits.Lane → F.bits.A
  | .long, .o _ b => fun _ _ => up F (o b) | .long, .dither _ b => fun _ _ => up F (u b) | _, _ => 0
theorem kit_mem (ok : F.Ok) (ρ x) : kitValues c ρ x ∈ (((F.kits m).program L).shape ρ x).domain := by
  cases ρ <;> cases x <;> first | exact zero_mem _ | (rw [shape_if rfl, ite_self]; exact laned_mem ok .bit _)
variable (L m t mem) in
def kitStart : F.setting.Vals := chosenStart ((F.kits m).program L) t mem (kitValues c) (kitBits o u)
theorem kit_at {i} (hi : Has m i) (a) : kitAt (kitStart L m t mem o u c) i a = ⟨(number o : ℕ), ⟨number u, Over.number_lt _⟩, F.kit.coin c⟩ := by
  have x : (fun b => liftAt (kitStart L m t mem o u c) .long (.o i b) a) = o := funext fun _ => down_up _
  have y : (fun b => liftAt (kitStart L m t mem o u c) .long (.dither i b) a) = u := funext fun _ => down_up _
  have z : (fun b => bitAt (kitStart L m t mem o u c) (.coinIn i b) a) = c := funext fun b => by
    rw [bitAt, kitStart, chosen_drawn (P := (F.kits m).program L) (ρ := Rg.bit) (x := BitWire.coinIn i b) (role_if rfl hi)]; exact out_flat _ a.1 a.2
  simp only [kitAt, x, y, z]
/-- The points of a kit. -/
theorem kit_points (ok : F.Ok) {a : F.Index} (ha : a.val < m) {κ : Kit} (e : κ = ⟨(number o : ℕ), ⟨number u, Over.number_lt _⟩, F.kit.coin c⟩) :
    let P := (F.kits m).program L; let out := P.outs C' (P.last (kitStart L m t mem o u c)) 0
    ∃ rho, F.long.out rho (F.lane (F.rhoAt a).2 .long) = κ.mask.val ∧ ∀ j, (kitOf (out j) a).rho = F.long.fill {F.base} C' (fun _ => rho) 0 j ∧
      (kitOf (out j) a).cover = F.long.fill {F.base} C' (fun _ => 0) 0 j ∧
      ∀ i, (kitOf (out j) a).bit i = F.ptsK.fill F.rings.slotK C' (if κ.Passes i.val then 1 else 0) 0 j := by
  intro P out
  let w := kitStart L m t mem o u c
  have hw : P.Begins w := chosen_begins (kit_mem c ok)
  have at' : kitAt w (F.spot a).1 (F.spot a).2 = κ := e ▸ kit_at o u c ⟨a, ha, rfl⟩ _
  refine ⟨(P.last w).1 .long (.rho (F.rhoAt a).1) F.base, ?_, fun j => ⟨?_, ?_, fun i => ?_⟩⟩
  · simp only [P]
    rw [kits_rho ok hw, Pi.single_eq_same]
    exact (out_mixed (ρ := .long) _ rhoAt_inj _ (i := a) ⟨ha, rfl⟩).trans (by rw [at'])
  · exact (point_outs _ .long _ .lanes (made_rho _) (ok.shapes _ _).1 j).trans (congrFun (Ring.fill_congr (fun z hz => by rw [mem_singleton.1 hz]) fun _ _ => rfl) j)
  · show point (out j) .long (.cover a) = _
    rw [point_outs _ .long _ .traceless (made_cover ha) (ok.shapes _ _).1, kitStart, last_drawn (role_if rfl ha)]; rfl
  · show F.toK (algebraMap _ _ (point (out j) .bit (.verdict a i))) = _
    rw [point_outs _ .bit _ .one (made_verdict ha i) (ok.shapes _ _).1, kits_verdict ok hw ha, at',
      Ring.fill_congr (m' := fun _ => if κ.Passes i.val then 1 else 0) (y' := 0) (fun z hz => by rw [mem_singleton.1 hz, Pi.single_eq_same]) fun _ _ => rfl]
    refine (fill_one ok C' _ _ j).trans ?_
    congr 1
    · split_ifs; exacts [map_one _, map_zero _]
    · funext l; simp
end Kits

end LargeTables.Witness.Honest
