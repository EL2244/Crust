import SeedEngine.Setup.Proof.Ahead
/-! Runs on fixed functions, sure events, and one action for each holder. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

section Fixed
variable {Z Z' Q α β σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  show fixed g (p.bind k) = _
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_serve (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask c f ih => exact (fixed_seq g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_via {g : (z : Z) → V z} {g' : (z : Z') → V' z} {k : (z : Z') → Prog Z V (V' z)} (h : ∀ z, fixed g (k z) = .pure (g' z))
    (p : Prog Z' V' α) : fixed g (p.via k) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.via, fixed, ih]
  | ask c f ih => exact (fixed_seq g _ _).trans (by rw [h, PMF.pure_bind]; exact ih _)
/-- A result under a random oracle is a result under each function that fits the last table. -/
theorem ro_fixed (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) p T).support) {g}
    (hg : Fits g r.2) : r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; simp [fixed]
  | draw μ k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have gx : g x = y.1 := hg _ _ (run_grows ν _ _ r hb x y.1 (by rw [(mem_ro ν hy).1, update_self]))
    rw [fixed, gx]; exact ih _ hb
theorem fixed_keeps (a : (q : Q) → R q) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) :
    fixed a (p.serve (keeps ν) T) = lawWith (ro ν) (p.via fun | .inl q => pure (a q) | .inr z => call z) T := by
  rw [fixed_serve, lawWith_via]
  congr 1
  funext c T
  rcases c with q | z
  · rfl
  · rw [lawWith_call]
    cases e : T z with
    | some v => simp only [keeps, e, ro_some ν e]; rfl
    | none => simp only [keeps, e, ro_none ν e]; rfl
/-- The same for a private random function. -/
theorem aside_fixed [∀ z, Nonempty (V z)] (a : (q : Q) → R q) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) {x}
    (h : x ∈ (fixed a (aside ν p)).support) : ∃ g : (z : Z) → V z, x ∈ (fixed (V := Two R V) (Sum.rec a g) p).support := by
  rw [aside, fixed_map, fixed_keeps, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_fits r.2
  refine ⟨g, ?_⟩
  rw [← fixed_via (g := g) (k := fun | .inl q => pure (a q) | .inr z => call z) fun | .inl _ => rfl | .inr _ => rfl]
  exact ro_fixed ν _ hr hg
theorem apply_true {p : PMF Prop} (h : ∀ a ∈ p.support, a) : p True = 1 := by
  rw [← mean_ind_true]; exact le_antisymm (mean_le_one _ ind_le_one) (le_mean _ fun a ha => (ind_pos (h a ha)).ge)
end Fixed

section Sure
variable {Q α β σ ρ ι : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))

/-- Each run ends in `P`. -/
def Sure (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop := ∀ r ∈ (lawWith h p s).support, P r.1 r.2

variable {h}
theorem Sure.pure {a : α} {s : σ} {P} (k : P a s) : Sure h (pure a) s P := fun r hr => by rwa [mem_lawWith_pure.1 hr]
theorem Sure.bind {p : Prog Q R α} {f : α → Prog Q R β} {s P P'} (a : Sure h p s P) (b : ∀ x s', P x s' → Sure h (f x) s' P') :
    Sure h (p >>= f) s P' := fun r hr => let ⟨x, hx, k⟩ := mem_lawWith_seq.1 hr; b _ _ (a x hx) r k
theorem Sure.mono {p : Prog Q R α} {s P P'} (a : Sure h p s P) (b : ∀ x s', P x s' → P' x s') : Sure h p s P' :=
  fun r hr => b _ _ (a r hr)
theorem Sure.map {p : Prog Q R α} {f : α → β} {s P} (a : Sure h p s fun x => P (f x)) : Sure h (f <$> p) s P :=
  a.bind fun _ _ k => .pure k
theorem Sure.ask {x : Q} {s} {P : R x → σ → Prop} (a : ∀ r ∈ (h x s).support, P r.1 r.2) : Sure h (.ask x .ret) s P :=
  fun r hr => a r (lawWith_call h x s ▸ hr)

variable {D : ι → Prop} {view : ι → σ → ρ} {Pre : ι → ρ → Prop} {Post : ι → β → ρ → Prop} {f : ι → Prog Q R β}
theorem Sure.each (hf : ∀ i s, (D i → Pre i (view i s)) →
      Sure h (f i) s fun a s' => (D i → Post i a (view i s')) ∧ ∀ l ≠ i, D l → view l s' = view l s)
    {n : ℕ} (e : Fin n → ι) (he : Injective e) {s : σ} (hs : ∀ i, D (e i) → Pre (e i) (view (e i) s)) :
    Sure h (each n fun i => f (e i)) s fun v s' => (∀ i, D (e i) → Post (e i) (v i) (view (e i) s')) ∧
      ∀ l, (∀ i, l ≠ e i) → D l → view l s' = view l s := by
  induction n generalizing s with
  | zero => exact .pure ⟨fun i => i.elim0, fun _ _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : e i.succ ≠ e 0 := fun c => Fin.succ_ne_zero i (he c)
    refine (hf _ s (hs 0)).bind fun a s₁ k => Sure.bind (ih (fun i => e i.succ) (he.comp (Fin.succ_injective _)) fun i d => ?_)
      fun v s₂ k' => .pure ⟨fun i => ?_, fun l hl d => ?_⟩
    · rw [k.2 _ (ne i) d]; exact hs _ d
    · cases i using Fin.cases with
      | zero => intro d; rw [k'.2 _ (fun i => (ne i).symm) d]; exact k.1 d
      | succ i => exact k'.1 i
    · rw [k'.2 l (fun i => hl _) d, k.2 l (hl 0) d]
theorem Sure.eachOf [Fintype ι] (hf : ∀ i s, (D i → Pre i (view i s)) →
      Sure h (f i) s fun a s' => (D i → Post i a (view i s')) ∧ ∀ l ≠ i, D l → view l s' = view l s)
    {s : σ} (hs : ∀ i, D i → Pre i (view i s)) : Sure h (eachOf f) s fun v s' => ∀ i, D i → Post i (v i) (view i s') :=
  Sure.map ((Sure.each hf _ (Fintype.equivFin ι).symm.injective fun _ => hs _).mono fun v s' k i d => by
    simpa using k.1 (Fintype.equivFin ι i) (by simpa using d))

/-- One action for each holder, which reads and changes the view of this holder alone. -/
theorem Sure.holders {G : Setting} {τ : G.Terms} {view : G.H → σ → ρ} {Pre : G.H → ρ → Prop} {Post : G.H → Option β → ρ → Prop}
    {f : G.H → Prog Q R (Option β)} (hf : ∀ j ∈ G.holders τ, ∀ s, Pre j (view j s) →
      Sure h (f j) s fun a s' => Post j a (view j s') ∧ ∀ l ∈ G.holders τ, l ≠ j → view l s' = view l s)
    {s : σ} (hs : ∀ j ∈ G.holders τ, Pre j (view j s)) :
    Sure h (atHolders τ f) s fun v s' => ∀ j ∈ G.holders τ, Post j (v j) (view j s') := by
  refine Sure.eachOf (D := (· ∈ G.holders τ)) (Pre := Pre) (fun j s k => ?_) hs
  split_ifs with c
  · exact (hf j c s (k c)).mono fun _ _ a => ⟨fun _ => a.1, fun l ne d => a.2 l d ne⟩
  · exact .pure ⟨fun d => absurd d c, fun _ _ _ => rfl⟩
end Sure

variable {G : Setting} {L : Type} {g : Fn G L} {s s' : G.State L} {m : G.Id} {W}

theorem fixed_move {c r} (hr : r ∈ (fixed g (honest c s)).support) : ∃ W, Move g s c r.1 r.2 W := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    exact ⟨_, .start m i τ x a b d⟩
  · rw [fixed_eval g n, PMF.mem_support_pure_iff] at hr
    exact ⟨_, hr ▸ k g⟩

theorem move_of_start {i τ a} (h : Move g s (.inl (.start m i τ)) a s' W) (e : s m = .unused) (b : i ∉ G.corrupt)
    (d : i ∈ G.holders τ) : ∃ x, a = some x ∧ s' = update s m (.salted i τ x) := by
  cases h with
  | idle _ n => exact (n ⟨e, b, d⟩).elim
  | start => exact ⟨_, rfl, rfl⟩
theorem move_of_name {salts i τ a} (h : Move g s (.inl (.name m salts)) a s' W) (e : s m = .salted i τ (salts i)) :
    a = some ⟨i, τ, G.hashName (naming τ salts)⟩ ∧ s' = update s m (.named i (naming τ salts)) := by
  cases h with
  | idle _ n => exact (n ⟨_, _, e⟩).elim
  | name _ _ _ _ e' => cases e.symm.trans e'; exact ⟨rfl, rfl⟩
theorem move_of_deal {links i x a} (h : Move g s (.inl (.deal m links)) a s' W) (e : s m = .named i x) :
    a = some (padded g (derived g ⟨i, x, links, 0⟩)) ∧ s' = update s m (.dealt (derived g ⟨i, x, links, 0⟩)) := by
  cases h with
  | idle _ n => exact (n ⟨_, _, e⟩).elim
  | deal _ _ _ _ _ e' d => cases e.symm.trans e'; subst d; exact ⟨rfl, rfl⟩
theorem move_of_echo {got u a} (h : Move g s (.inl (.echo m got)) a s' W) (e : s m = .dealt u) :
    a = some (tags g (taken g u got)) ∧ s' = update s m (.echoed (taken g u got)) := by
  cases h with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | echo _ _ _ _ e' d => cases e.symm.trans e'; subst d; exact ⟨rfl, rfl⟩
theorem move_of_finish {macs r a} (h : Move g s (.inl (.finish m macs)) a s' W) (e : s m = .echoed r) (p : Passes g r macs) :
    s' = update s m (.stored r) := by
  cases h with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | finish _ _ _ e' => cases e.symm.trans e'; rw [if_pos p]
theorem move_of_result {r a} (h : Move g s (.inr (.result m)) a s' W) (e : s m = .stored r) : a = some r.result ∧ s' = s := by
  cases h with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | result _ _ e' => cases e.symm.trans e'; exact ⟨rfl, rfl⟩

end Net
end SeedEngine.Setup.Proof
