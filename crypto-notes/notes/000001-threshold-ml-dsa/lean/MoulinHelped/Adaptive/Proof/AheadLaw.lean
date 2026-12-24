import Common.Tools.Mean
import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.EarlyDith
/-! # Parts of the draws of a session that nobody has read may be drawn again -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open scoped ENNReal
/-- The draws of all sessions, and the values for the masks of the rounds of four. -/
abbrev AllDraws (G : Setup) := List (Coins G) × (Transcript G → Vals)
/-- One stream. -/
abbrev OneStream := Fin (2 ^ 21) → Twin
/-- The draws of a session for its rounds of four. -/
abbrev RoundDraws (G : Setup) := Party G → Fin 32 → Fin 4 → Table G × OneStream × OneStream
variable {G : Setup} {ν : PMF (AllDraws G)} {k k' n : ℕ}

/-- The parts of the draws of one session. At a place for a round, link names the streams and the mask, and word names the message. -/
inductive DrawPart (G : Setup)
  | table | dith (j : Party G) | wide (j : Party G) | late | link (x : Party G × Fin 32 × Fin 4) | word (x : Party G × Fin 32 × Fin 4)
/-- New streams and a new mask at the place x. -/
def RoundDraws.link (ρ : RoundDraws G) (x : Party G × Fin 32 × Fin 4) (v : Table G × OneStream) : RoundDraws G :=
  fun j τ r => if (j, τ, r) = x then (v.1, (ρ j τ r).2.1, v.2) else ρ j τ r
/-- A new message at the place x. -/
def RoundDraws.word (ρ : RoundDraws G) (x : Party G × Fin 32 × Fin 4) (v : OneStream) : RoundDraws G :=
  fun j τ r => if (j, τ, r) = x then ((ρ j τ r).1, v, (ρ j τ r).2.2) else ρ j τ r
/-- The draws at the place x. -/
def Coins.at (u : Coins G) (x : Party G × Fin 32 × Fin 4) : Table G × OneStream × OneStream := u.round x.1 x.2.1 x.2.2
/-- The draws ω with the part p taken from u. -/
def DrawPart.take : DrawPart G → Coins G → Coins G → Coins G
  | .table, u, ω => { ω with T := u.T }
  | .dith j, u, ω => { ω with dith := update ω.dith j (u.dith j) }
  | .wide j, u, ω => { ω with wide := update ω.wide j (u.wide j) }
  | .late, u, ω => { ω with π := u.π, u := u.u, R := u.R }
  | .link x, u, ω => { ω with round := RoundDraws.link ω.round x ((u.at x).1, (u.at x).2.2) }
  | .word x, u, ω => { ω with round := RoundDraws.word ω.round x (u.at x).2.1 }
/-- The same in session number k. -/
def DrawPart.put (p : DrawPart G) (k : ℕ) (u : Coins G) (c : AllDraws G) : AllDraws G := (c.1.modify k (p.take u), c.2)
/-- A new draw of part p of session k leaves ν as it is. -/
def PartRedrawn (ν : PMF (AllDraws G)) (k : ℕ) (p : DrawPart G) : Prop :=
  ∀ F : AllDraws G → ℝ≥0∞, avg ν F = avg (coinLaw G) fun u => avg (ν.map (p.put k u)) F
/-- A new session whose streams are those of u. -/
def drawsGrown (ν : PMF (AllDraws G)) (u : Coins G) : PMF (AllDraws G) :=
  ν.bind fun c => (coinLaw G).map fun ω => (c.1 ++ [DrawPart.table.take u ω], c.2)
/-- The value m for the mask of the transcript d. -/
def AllDraws.mask (d : Transcript G) (m : OneStream) (c : AllDraws G) : AllDraws G := (c.1, update c.2 d (Moulin.Engine.nth m))
/-- A new draw of the mask of d leaves ν as it is. -/
def MaskRedrawn (ν : PMF (AllDraws G)) (d : Transcript G) : Prop :=
  ∀ F : AllDraws G → ℝ≥0∞, avg ν F = avg (unif OneStream) fun m => avg (ν.map (AllDraws.mask d m)) F
/-- A uniform mask for d. -/
def maskGrown (ν : PMF (AllDraws G)) (d : Transcript G) : PMF (AllDraws G) := (unif OneStream).bind fun m => ν.map (AllDraws.mask d m)
variable {p p' : DrawPart G} {u : Coins G}

section
variable {α β : Type}
theorem ahead_bind (q : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (q.bind f) φ = avg q fun a => avg (f a) φ := avg_bind q f φ
theorem ahead_map (q : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (q.map f) φ = avg q fun a => φ (f a) := avg_map q f φ
theorem ahead_swap (q : PMF α) (q' : PMF β) (F : α → β → ℝ≥0∞) :
    avg q (fun a => avg q' fun b => F a b) = avg q' fun b => avg q fun a => F a b := MoulinMajority.Check.avg_swap q q' F
theorem ahead_congr {q : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a = F' a) : avg q F = avg q F' := congrArg _ (funext h)
theorem ahead_each {m : ℕ} (P : Fin m → PMF α) (j : Fin m) (F : (Fin m → α) → ℝ≥0∞) :
    avg (each m P) (fun v => avg (P j) fun x => F (update v j x)) = avg (each m P) F := @each_redraw ⟨fun _ => False⟩ α m P j F
theorem ahead_part {m : ℕ} (P : Fin m → PMF α) (j : Fin m) (H : α → ℝ≥0∞) : avg (each m P) (fun v => H (v j)) = avg (P j) H := by
  rw [← ahead_each P j fun v => H (v j)]
  simp only [update_self]
  exact avg_const _ _
theorem ahead_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype (α × β)] (F : α × β → ℝ≥0∞) :
    avg (unif (α × β)) F = avg (unif α) fun a => avg (unif β) fun b => F (a, b) := by
  obtain rfl : ‹Fintype (α × β)› = instFintypeProd α β := Subsingleton.elim ..
  exact mean_unif_prod F
/-- A part of a uniform value may be drawn again. -/
theorem ahead_lens [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (get : α → β) (set : α → β → α) (h₁ : ∀ a b, get (set a b) = b)
    (h₂ : ∀ a b, set (set a b) (get a) = a) (F : α → ℝ≥0∞) : avg (unif α) F = avg (unif β) fun b => avg (unif α) fun a => F (set a b) := by
  have inv : Involutive fun y : β × α => (get y.2, set y.2 y.1) := fun y => Prod.ext (h₁ ..) (h₂ ..)
  have e : avg (unif (β × α)) (fun y => F (set y.2 y.1)) = avg (unif (β × α)) fun y => F y.2 := mean_unif_equiv inv.toPerm fun y => F y.2
  rw [ahead_prod, ahead_prod] at e
  exact (e.trans (avg_const _ (avg (unif α) F))).symm
theorem ahead_modify_left (f : α → α) (x : α) : ∀ (c : List α) (k : ℕ), k < c.length → (c ++ [x]).modify k f = c.modify k f ++ [x]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | y :: c, k + 1, h => by
    simp only [List.cons_append, List.modify_succ_cons]
    rw [ahead_modify_left f x c k (Nat.lt_of_succ_lt_succ h)]
theorem ahead_modify_last (f : α → α) (x : α) : ∀ c : List α, (c ++ [x]).modify c.length f = c ++ [f x]
  | [] => rfl
  | y :: c => by
    simp only [List.cons_append, List.length_cons, List.modify_succ_cons]
    rw [ahead_modify_last f x c]
end

/-- The draws as seven means. -/
theorem ahead_coin (F : Coins G → ℝ≥0∞) : avg (coinLaw G) F = avg (unif (Table G)) fun T =>
    avg (each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) fun d =>
    avg (each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) fun w => avg (unif (Table G)) fun π =>
    avg (unif (Fin 3 → Fin 2968 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
      avg (unif (RoundDraws G)) fun ρ => F ⟨T, d, w, π, v, R, ρ⟩ := by
  unfold coinLaw
  refine (ahead_bind _ _ _).trans (ahead_congr fun T => (ahead_bind _ _ _).trans (ahead_congr fun d => (ahead_bind _ _ _).trans
    (ahead_congr fun w => (ahead_bind _ _ _).trans (ahead_congr fun π => (ahead_bind _ _ _).trans (ahead_congr fun v =>
      (ahead_bind _ _ _).trans (ahead_congr fun R => (ahead_bind _ _ _).trans (ahead_congr fun ρ => avg_pure _ _)))))))

theorem ahead_table (H : Table G → ℝ≥0∞) : avg (unif (Table G)) H = avg (coinLaw G) fun u => H u.T := by
  rw [ahead_coin]; simp only [avg_const]
theorem ahead_dith (j : Party G) (H : (Fin 64 → Pair) → ℝ≥0∞) :
    avg (each 64 fun _ => dither (G.roundingRow (G.committee j))) H = avg (coinLaw G) fun u => H (u.dith j) := by
  rw [ahead_coin]; simp only [avg_const]
  exact (ahead_part (fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) j H).symm
theorem ahead_wide (j : Party G) (H : (Fin 1301 → ℤ) → ℝ≥0∞) :
    avg (each 1301 fun _ => Moulin.Sampler.wide (13, 0)) H = avg (coinLaw G) fun u => H (u.wide j) := by
  rw [ahead_coin]; simp only [avg_const]
  exact (ahead_part (fun _ : Party G => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) j H).symm
theorem redraw_link (x : Party G × Fin 32 × Fin 4) (F : RoundDraws G → ℝ≥0∞) :
    avg (unif (RoundDraws G)) F = avg (unif (Table G × OneStream)) fun y => avg (unif (RoundDraws G)) fun ρ => F (ρ.link x y) :=
  ahead_lens (fun ρ => ((ρ x.1 x.2.1 x.2.2).1, (ρ x.1 x.2.1 x.2.2).2.2)) (fun ρ y => ρ.link x y) (fun _ _ => by simp [RoundDraws.link])
    (fun ρ y => by
      funext j τ r
      by_cases e : (j, τ, r) = x
      · subst e; simp [RoundDraws.link]
      · simp [RoundDraws.link, e]) F
theorem redraw_word (x : Party G × Fin 32 × Fin 4) (F : RoundDraws G → ℝ≥0∞) :
    avg (unif (RoundDraws G)) F = avg (unif OneStream) fun y => avg (unif (RoundDraws G)) fun ρ => F (ρ.word x y) := by
  have h₁ (ρ : RoundDraws G) (y : OneStream) : (ρ.word x y x.1 x.2.1 x.2.2).2.1 = y := by
    rw [RoundDraws.word, if_pos rfl]
  have h₂ (ρ : RoundDraws G) (y : OneStream) : (ρ.word x y).word x (ρ x.1 x.2.1 x.2.2).2.1 = ρ := by
    funext j τ r
    by_cases e : (j, τ, r) = x
    · subst e; simp only [RoundDraws.word, if_true]
    · simp only [RoundDraws.word, e, if_false]
  exact ahead_lens (fun ρ : RoundDraws G => (ρ x.1 x.2.1 x.2.2).2.1) (fun ρ y => ρ.word x y) h₁ h₂ F
theorem ahead_link (x : Party G × Fin 32 × Fin 4) (H : Table G × OneStream → ℝ≥0∞) :
    avg (unif (Table G × OneStream)) H = avg (coinLaw G) fun u => H ((u.at x).1, (u.at x).2.2) := by
  rw [ahead_coin]; simp only [avg_const, Coins.at]
  rw [redraw_link x]
  simp only [RoundDraws.link, if_true, avg_const]
theorem ahead_word (x : Party G × Fin 32 × Fin 4) (H : OneStream → ℝ≥0∞) : avg (unif OneStream) H = avg (coinLaw G) fun u => H (u.at x).2.1 := by
  rw [ahead_coin]; simp only [avg_const, Coins.at]
  rw [redraw_word x]
  simp only [RoundDraws.word, if_true, avg_const]
theorem ahead_round {β : Type} {q : PMF β} (set : RoundDraws G → β → RoundDraws G)
    (h : ∀ F, avg (unif (RoundDraws G)) F = avg q fun y => avg (unif (RoundDraws G)) fun ρ => F (set ρ y)) (F : Coins G → ℝ≥0∞) :
    avg (coinLaw G) F = avg q fun y => avg (coinLaw G) fun ω => F { ω with round := set ω.round y } := by
  simp only [ahead_coin]
  refine Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun T => (ahead_swap _ _ _).trans (ahead_congr fun d => (ahead_swap _ _ _).trans
    (ahead_congr fun w => (ahead_swap _ _ _).trans (ahead_congr fun π => (ahead_swap _ _ _).trans (ahead_congr fun v =>
      (ahead_swap _ _ _).trans (ahead_congr fun R => ?_)))))))
  exact (h fun ρ => F ⟨T, d, w, π, v, R, ρ⟩).symm
/-- Each part of the draws may be drawn again. -/
theorem DrawPart.redraw (p : DrawPart G) (F : Coins G → ℝ≥0∞) :
    avg (coinLaw G) F = avg (coinLaw G) fun u => avg (coinLaw G) fun ω => F (p.take u ω) := by
  cases p with
  | table =>
    refine Eq.trans ?_ (ahead_table fun T => avg (coinLaw G) fun ω => F { ω with T := T })
    simp only [ahead_coin, avg_const]
  | dith j =>
    refine Eq.trans ?_ (ahead_dith j fun x => avg (coinLaw G) fun ω => F { ω with dith := update ω.dith j x })
    simp only [ahead_coin]
    refine Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun T => (ahead_swap _ _ _).trans ?_))
    exact ahead_each (fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) j fun d =>
      avg (each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) fun w => avg (unif (Table G)) fun π =>
        avg (unif (Fin 3 → Fin 2968 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
          avg (unif (RoundDraws G)) fun ρ => F ⟨T, d, w, π, v, R, ρ⟩
  | wide j =>
    refine Eq.trans ?_ (ahead_wide j fun x => avg (coinLaw G) fun ω => F { ω with wide := update ω.wide j x })
    simp only [ahead_coin]
    refine Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun T => (ahead_swap _ _ _).trans (ahead_congr fun d => (ahead_swap _ _ _).trans ?_)))
    exact ahead_each (fun _ : Party G => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) j fun w => avg (unif (Table G)) fun π =>
      avg (unif (Fin 3 → Fin 2968 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
        avg (unif (RoundDraws G)) fun ρ => F ⟨T, d, w, π, v, R, ρ⟩
  | late =>
    rw [ahead_swap]
    simp only [ahead_coin, DrawPart.take, avg_const]
    refine ahead_congr fun T => ahead_congr fun d => ahead_congr fun w => ?_
    exact Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun π => (ahead_swap _ _ _).trans (ahead_congr fun v => ahead_swap _ _ _)))
  | link x =>
    refine Eq.trans ?_ (ahead_link x fun y => avg (coinLaw G) fun ω => F { ω with round := RoundDraws.link ω.round x y })
    exact ahead_round (fun ρ y => RoundDraws.link ρ x y) (redraw_link x) F
  | word x =>
    refine Eq.trans ?_ (ahead_word x fun y => avg (coinLaw G) fun ω => F { ω with round := RoundDraws.word ω.round x y })
    exact ahead_round (fun ρ y => RoundDraws.word ρ x y) (redraw_word x) F
/-- Different parts commute. -/
theorem DrawPart.take_comm (ne : p' ≠ p) (u u' ω : Coins G) : p.take u (p'.take u' ω) = p'.take u' (p.take u ω) := by
  cases p <;> cases p' <;> simp only [DrawPart.take] <;> first | rfl | exact absurd rfl ne | skip
  iterate 2 rw [update_comm fun e => ne (by rw [e])]
  all_goals
    rename_i x y
    congr 1
    funext j τ r
    simp only [RoundDraws.link, RoundDraws.word]
    split_ifs with e e'
  all_goals first | rfl | exact absurd (by rw [← e, ← e']) ne
theorem DrawPart.put_comm (ne : ¬ (k' = k ∧ p' = p)) (u u' : Coins G) (c : AllDraws G) :
    p.put k u (p'.put k' u' c) = p'.put k' u' (p.put k u c) := by
  unfold DrawPart.put
  refine Prod.ext ?_ rfl
  dsimp only
  by_cases e : k' = k
  · subst e
    rw [List.modify_modify_eq, List.modify_modify_eq]
    exact congrArg _ (funext fun ω => DrawPart.take_comm (fun x => ne ⟨rfl, x⟩) u u' ω)
  · exact List.modify_modify_ne _ _ _ e
theorem PartRedrawn.put (h : PartRedrawn ν k p) (ne : ¬ (k' = k ∧ p' = p)) (u : Coins G) : PartRedrawn (ν.map (p'.put k' u)) k p := fun F => by
  simp only [ahead_map, DrawPart.put_comm ne]
  have := h fun c => F (p'.put k' u c)
  simpa only [ahead_map] using this
theorem ahead_avg_grown (ν : PMF (AllDraws G)) (F : Table G → AllDraws G → ℝ≥0∞) :
    avg ν (fun c => avg (coinLaw G) fun ω => F ω.T (c.1 ++ [ω], c.2)) = avg (coinLaw G) fun u => avg (drawsGrown ν u) (F u.T) := by
  simp only [drawsGrown, ahead_bind, ahead_map]
  rw [ahead_swap (coinLaw G) ν]
  exact ahead_congr fun c => DrawPart.redraw .table fun ω => F ω.T (c.1 ++ [ω], c.2)
theorem PartRedrawn.grown (len : ∀ c ∈ ν.support, c.1.length = n) (h : PartRedrawn ν k p) (lt : k < n) (u : Coins G) : PartRedrawn (drawsGrown ν u) k p := fun F => by
  simp only [MoulinHelped.Adaptive.drawsGrown, ahead_bind, ahead_map]
  rw [h fun c => avg (coinLaw G) fun ω => F (c.1 ++ [DrawPart.table.take u ω], c.2)]
  refine ahead_congr fun v => ?_
  rw [ahead_map]
  refine MoulinMajority.Check.avg_congr_on fun c hc => ahead_congr fun ω => ?_
  rw [DrawPart.put, DrawPart.put, ahead_modify_left _ _ _ _ (by rw [len c hc]; exact lt)]
theorem ahead_redrawn_new (len : ∀ c ∈ ν.support, c.1.length = n) (hp : p ≠ .table) (u : Coins G) : PartRedrawn (drawsGrown ν u) n p := fun F => by
  simp only [drawsGrown, ahead_bind, ahead_map]
  rw [ahead_swap (coinLaw G) ν]
  refine MoulinMajority.Check.avg_congr_on fun c hc => ?_
  rw [p.redraw fun ω => F (c.1 ++ [DrawPart.table.take u ω], c.2)]
  refine ahead_congr fun v => ahead_congr fun ω => ?_
  rw [DrawPart.put, ← len c hc, ahead_modify_last, DrawPart.take_comm hp]
theorem ahead_mem_grown {c : AllDraws G} (h : c ∈ (drawsGrown ν u).support) : ∃ c₀ ∈ ν.support, ∃ ω, c = (c₀.1 ++ [ω], c₀.2) := by
  obtain ⟨c₀, h₀, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨ω, -, h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨c₀, h₀, _, h.symm⟩
variable {d d' : Transcript G}
theorem PartRedrawn.mask (h : PartRedrawn ν k p) (d : Transcript G) (m : OneStream) : PartRedrawn (ν.map (AllDraws.mask d m)) k p := fun F => by
  have := h fun c => F (c.mask d m)
  simp only [ahead_map] at this ⊢
  exact this
theorem PartRedrawn.maskGrown (h : PartRedrawn ν k p) (d : Transcript G) : PartRedrawn (maskGrown ν d) k p := fun F => by
  simp only [MoulinHelped.Adaptive.maskGrown, ahead_bind, ahead_map]
  rw [ahead_swap (coinLaw G)]
  refine ahead_congr fun m => ?_
  simpa only [ahead_map] using h.mask d m F
theorem MaskRedrawn.put (h : MaskRedrawn ν d) (p : DrawPart G) (k : ℕ) (u : Coins G) : MaskRedrawn (ν.map (p.put k u)) d := fun F => by
  have := h fun c => F (p.put k u c)
  simp only [ahead_map] at this ⊢
  exact this
theorem MaskRedrawn.grown (h : MaskRedrawn ν d) (u : Coins G) : MaskRedrawn (drawsGrown ν u) d := fun F => by
  have := h fun c => avg (coinLaw G) fun ω => F (c.1 ++ [DrawPart.table.take u ω], c.2)
  simp only [drawsGrown, ahead_bind, ahead_map] at this ⊢
  exact this
theorem MaskRedrawn.mask (h : MaskRedrawn ν d) (ne : d' ≠ d) (m : OneStream) : MaskRedrawn (ν.map (AllDraws.mask d' m)) d := fun F => by
  have := h fun c => F (c.mask d' m)
  simp only [ahead_map] at this ⊢
  refine this.trans (ahead_congr fun m' => ahead_congr fun c => ?_)
  simp only [AllDraws.mask, update_comm ne]
theorem MaskRedrawn.maskGrown (h : d' = d ∨ MaskRedrawn ν d) : MaskRedrawn (maskGrown ν d') d := fun F => by
  simp only [MoulinHelped.Adaptive.maskGrown, ahead_bind, ahead_map]
  by_cases e : d' = d
  · subst e
    simp only [AllDraws.mask, update_idem, avg_const]
  · rw [ahead_swap (unif OneStream) (unif OneStream)]
    refine ahead_congr fun m => ?_
    simpa only [ahead_map] using (h.resolve_left e).mask e m F
end MoulinHelped.Adaptive
