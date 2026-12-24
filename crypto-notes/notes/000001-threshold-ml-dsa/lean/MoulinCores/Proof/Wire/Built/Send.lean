import MoulinCores.Proof.Wire.Built.Tables

/-! # Built messages: one message, and one deposit -/
noncomputable section
namespace MoulinCores.Wire.First.Built
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical Mid.Lift
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β : Type} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {U T : Tb R}
attribute [-instance] instDecidableEqSum

/-- The pads that a build reads, from the tables of the model. -/
def poolOf (t : PoolPads R) : PoolPads R := fun h l => (even (t h l).1, (t h l).2)
def eta (o : PoolPads R) (t : KitPads R) (h l : p.Party) : R.Λ .pass := ∑ c, (t h l).2.1 c - (o h l).2.2
def kitOf (o : PoolPads R) (t : KitPads R) : KitPads R := fun h l => ((t h l).1, (t h l).2.1 - Pi.single 0 (eta o t h l), (t h l).2.2)
theorem read_pool {n o} (h : U (.inr (.hands (.pool n))) = some (toPool o)) : law (read (.inr (.hands (.pool n)))) U = .pure (poolOf o, U) := by
  simp only [read, law, lawWith_map, look_drawn h, PMF.pure_map, toPool, spread_halve]; rfl
theorem read_kit {κ : Name} {o t} (h : U (.inr (.hands (.pool κ.1))) = some (toPool o)) (h' : U (.inr (.hands (.kit κ))) = some (toKit t)) :
    law (read (.inr (.hands (.kit κ)))) U = .pure (kitOf o t, U) := by
  simp only [read, law, lawWith_seq, look_drawn h, look_drawn h', PMF.pure_bind, lawWith_pure, toPool, toKit, cells_zeta]; rfl
theorem Tabs.pool' (h : Tabs U T) {n o} (e : T (.inr (.hands (.pool n))) = some o) : U (.inr (.hands (.pool n))) = some (toPool o) := by
  rw [h.pool, e]; rfl
theorem Tabs.kit' (h : Tabs U T) {κ t} (e : T (.inr (.hands (.kit κ))) = some t) : U (.inr (.hands (.kit κ))) = some (toKit t) := by
  rw [h.kit, e]; rfl

/-- The reads of a message before its keys and pads. -/
def reads (κ ν : Name) : Code R (PoolPads R × KitPads R × (p.Party → p.Party → Fin 256 → R.Λ .mask)) := do
  pure (← look (.hands (.pool κ.1)), ← look (.hands (.kit κ)), ← look (.hands (.nonce ν)))
theorem step_reads (h : Tabs U T) (κ ν : Name) :
    Coupled (fun r r' => r.1 = (poolOf r'.1.1, kitOf r'.1.1 r'.1.2.1, r'.1.2.2) ∧ Keep U T r.2 r'.2 ∧
        r'.2 (.inr (.hands (.pool κ.1))) = some r'.1.1 ∧ r'.2 (.inr (.hands (.kit κ))) = some r'.1.2.1) 1 0
      (law ((reads κ ν).via read) U) (law (reads κ ν) T) := by
  have a : law (read (.inr (.hands (.pool κ.1)))) U = (law (look (.hands (.pool κ.1))) U).map
      fun r => ((fun h l => (spread (r.1 h l).1, (r.1 h l).2) : PoolPads R), r.2) := lawWith_map ..
  simp only [reads, look, via_bind, via_call, via_pure, law, lawWith_seq]
  rw [← law, a, PMF.bind_map]
  refine coupled_seq (step_pool h κ.1) ?_
  rintro ⟨_, U₁⟩ ⟨o, T₁⟩ ⟨rfl, k₁, e₁⟩
  have b : law (read (.inr (.hands (.kit κ)))) U₁ = (law (look (.hands (.kit κ))) U₁).map
      fun r => ((fun h l => ((r.1 h l).1, cells (o h l).2.2 (r.1 h l).2.1, (r.1 h l).2.2) : KitPads R), r.2) := by
    simp only [read, law, lawWith_seq, look_drawn (k₁.tabs.pool' e₁), PMF.pure_bind, lawWith_pure, toPool]; rfl
  dsimp only [comp_def]
  rw [← law, b, PMF.bind_map]
  refine coupled_seq (step_kit k₁.tabs κ) ?_
  rintro ⟨_, U₂⟩ ⟨t, T₂⟩ ⟨rfl, k₂, e₂⟩
  dsimp only [comp_def]
  rw [read_plain (z := .inr (.hands (.nonce ν))) trivial, lawWith_call, lawWith_call]
  refine coupled_seq (step_plain k₂.tabs (z := .inr (.hands (.nonce ν))) trivial) ?_
  rintro ⟨x, U₃⟩ ⟨_, T₃⟩ ⟨rfl, k₃, -⟩
  refine Coupled.pure ⟨?_, (k₁.trans k₂).trans k₃, k₃.grows _ _ (k₂.grows _ _ e₁), k₃.grows _ _ e₂⟩
  simp only [toPool, toKit, spread_halve, cells_zeta]; rfl

/-- The sums of the hand pads toward `j`. -/
def handOf (c : p.Crew) (j : p.Party) (d : PoolPads R × KitPads R × (p.Party → p.Party → Fin 256 → R.Λ .mask)) : Products R :=
  let H := (panel c \ p.signers c) \ C; joined (∑ i ∈ H, d.1 i j) (∑ i ∈ H, d.2.1 i j) (∑ i ∈ H, d.2.2 i j)
/-- What follows these reads. -/
def rest (c : p.Crew) (m : Named R) (o : R.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label R) (hand : Products R) : Code R l.Msg := do
  let ξ : Twin R ← match l with | .answer a v e => (· j) <$> look (.keys a v e) | _ => pure 0
  let t := term panel C' c m (← hidden l.kit) o y hand ξ j l
  let pads ← look (.pads l)
  cover c ξ j l (l.gather c j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))
theorem send_eq (c m o y ν j) (l : Label R) :
    send panel C C' c m o y ν j l = reads l.kit ν >>= fun d => rest panel C C' c m o y j l (handOf panel C c j d) := by
  simp only [send, reads, bind_assoc, pure_bind, bind_map_left]; rfl
theorem calm_rest (c m o y j) {l : Label R} (hl : ∀ a v, l ≠ .open a v) (hand) : Calm (rest panel C C' c m o y j l hand) := by
  cases l with
  | «open» a v => exact (hl a v rfl).elim
  | answer a v e => exact Calm.bind ⟨trivial, fun _ => trivial⟩ fun _ => (calm_hidden _).bind fun _ =>
      ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩
  | _ => exact (calm_hidden _).bind fun _ => ⟨trivial, fun _ => trivial⟩
theorem rest_other (c m o y j) {l : Label R} (hl : ∀ a v, l ≠ .open a v) {x x' : Products R} (e : x.screened = x'.screened) :
    rest panel C C' c m o y j l x = rest panel C C' c m o y j l x' := by
  cases l with
  | «open» a v => exact (hl a v rfl).elim
  | answer a v e' => simp only [rest, term, e]
  | _ => rfl
/-- All messages but Open are equal. -/
theorem send_other (h : Tabs U T) (c m o y ν j) {l : Label R} (hl : ∀ a v, l ≠ .open a v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Keep U T r.2 r'.2) 1 0
      (law ((send panel C C' c m o y ν j l).via read) U) (law (send panel C C' c m o y ν j l) T) := by
  simp only [send_eq, via_bind, (calm_rest panel C C' c m o y j hl _).via, law, lawWith_seq]
  refine coupled_seq (step_reads h _ ν) ?_
  rintro ⟨_, U₁⟩ ⟨d, T₁⟩ ⟨rfl, k, -⟩
  rw [rest_other panel C C' c m o y j hl (x' := handOf panel C c j d) (by simp only [handOf, joined, Prod.snd_sum, kitOf])]
  exact ((calm_rest panel C C' c m o y j hl _).run k.tabs).mono (fun _ _ e => ⟨e.1, k.trans e.2⟩) le_rfl le_rfl

/-! ## Open -/
def theta (R : Rings p) (v : View) : R.Λ .pass := if (0 - firstCell p.k v.mask) % 64 ≤ 32 then 1 else 0
/-- The excess of the pads toward a signer. -/
def toward (c : p.Crew) (o : PoolPads R) (t : KitPads R) (l : p.Party) : R.Λ .pass := ∑ h ∈ (panel c \ p.signers c) \ C, eta o t h l
theorem weigh_hand (c : p.Crew) (j : p.Party) (d : PoolPads R × KitPads R × _) (v : View) :
    (handOf panel C c j (poolOf d.1, kitOf d.1 d.2.1, d.2.2)).weigh v =
      (handOf panel C c j d).weigh v + (0, theta R v * toward panel C c d.1 d.2.1 j) := by
  refine Prod.ext ?_ ?_
  · simp only [handOf, joined, Products.weigh, Rings.Outputs.masked, Prod.fst_sum, Prod.snd_sum, poolOf, kitOf, ← even_sum, weigh_even,
      Prod.fst_add, add_zero]
  · simp only [handOf, joined, Products.weigh, Rings.Outputs.passes, Prod.fst_sum, Prod.snd_sum, poolOf, kitOf, Prod.snd_add, sum_sub_distrib,
      Pi.sub_apply, Finset.sum_apply, theta, toward]
    rw [sum_comm (f := fun (c : Fin 64) h => (Pi.single 0 (eta d.1 d.2.1 h j) : Fin 64 → R.Λ .pass) c)]
    simp only [sum_pi_single', mem_filter, mem_univ, true_and, Fin.val_zero, Nat.cast_zero]
    split_ifs
    · ring
    · simp
/-- The signed sum of the pads of `j` under an Open. -/
def padSum (c : p.Crew) (π : Sym2 p.Party → Twin R) (j : p.Party) : Twin R := ∑ i ∈ (p.signers c \ C).erase j, signed j i (π s(j, i))
/-- The term of an Open. -/
def openTerm (c : p.Crew) (m : Named R) (o : R.Values) (j : p.Party) (v : View) (s : Hidden R) (hand : Products R) : Twin R :=
  (products C' (panel c) m s o j).weigh v - twinWeight (p.signers c) j default * twinPoint C' j default m.screen s.screen - hand.weigh v
theorem rest_open (c m o y j a v hand) : rest panel C C' c m o y j (.open a v) hand = hidden v.kit >>= fun s =>
    (fun π : Sym2 p.Party → Twin R => openTerm panel C' c m o j v s hand + padSum C c π j) <$> look (R := R) (.pads (.open a v)) := by
  simp only [rest, pure_bind, cover, bind_pure_comp]; rfl
/-- An Open, up to its pads: both sides reach the cell of the pads with related tables. -/
theorem send_open {Rel : Twin R × Tb R → Twin R × Tb R → Prop} (h : Tabs U T) (c m o y ν j a v)
    (last : ∀ (U' T' : Tb R) (op : PoolPads R) (tk : KitPads R) (s : Hidden R) (x : Twin R), Keep U T U' T' →
      T' (.inr (.hands (.pool v.kit.1))) = some op → T' (.inr (.hands (.kit v.kit))) = some tk → Has T' v.kit s →
      Coupled Rel 1 0 ((ro (ν₀ R) (.inr (.pads (.open a v))) U').map
          fun r => (x - (0, theta R v * toward panel C c op tk j) + padSum C c r.1 j, r.2))
        ((ro (ν₀ R) (.inr (.pads (.open a v))) T').map fun r => (x + padSum C c r.1 j, r.2))) :
    Coupled Rel 1 0 (law ((send panel C C' c m o y ν j (.open a v)).via read) U) (law (send panel C C' c m o y ν j (.open a v)) T) := by
  simp only [send_eq, via_bind, rest_open, (calm_hidden _).via, via_map, look, via_call, law, lawWith_seq]
  refine coupled_seq (step_reads h _ ν) ?_
  rintro ⟨_, U₁⟩ ⟨d, T₁⟩ ⟨rfl, k, e₁, e₂⟩
  refine coupled_seq (step_hidden k.tabs v.kit) ?_
  rintro ⟨s, U₂⟩ ⟨_, T₂⟩ ⟨rfl, k₂, has⟩
  have := last U₂ T₂ d.1 d.2.1 s (openTerm panel C' c m o j v s (handOf panel C c j d)) (k.trans k₂) (k₂.grows _ _ e₁) (k₂.grows _ _ e₂) has
  simp only [lawWith_map, read, lawWith_call]
  convert this using 4
  simp only [openTerm, weigh_hand]; abel

/-! ## Deposits -/
variable {panel C C'}
theorem give_drawn {c m o κ j y s} {t : p.Party → p.Party → y.Msg R} (e : T (.inr (.hands y)) = some t) (has : Has T κ s) :
    law (give panel C C' c m o κ j y) T = .pure ((products C' (panel c) m s o j).part y + ∑ l ∈ p.signers c \ C, t j l, T) := by
  simp only [give, law, lawWith_seq, look_drawn e, hidden_drawn has, PMF.pure_bind, lawWith_pure]
theorem give_read {c m o κ j y s} {t : p.Party → p.Party → y.Msg R} (e : law (read (.inr (.hands y))) U = .pure (t, U)) (has : Has U κ s) :
    law ((give panel C C' c m o κ j y).via read) U = .pure ((products C' (panel c) m s o j).part y + ∑ l ∈ p.signers c \ C, t j l, U) := by
  simp only [give, look, via_bind, via_call, via_pure, (calm_hidden _).via, law, lawWith_seq] at e ⊢
  simp only [e, hidden_drawn has, PMF.pure_bind, lawWith_pure]

end MoulinCores.Wire.First.Built
