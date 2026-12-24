import GyreHelped.Links.Proof.Hide.Defs
/-! # Real code and symbolic code side by side

`Twin c c' v Q` says that the real code `c`, on the ideal KEM and the oracle's table, and the symbolic code `c'`, read at the real
inputs from the keys `v` of ends, end with one table and with results that `Q` relates, in the same law. -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β γ δ : Type}

abbrev RawTab (N : Net) (κ : Capsule Key) := Tab (Raw.Out (N := N) (κ := κ))
abbrev Val (N : Net) := EndIx N → Key
variable (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (ρ : Ix N → Key)
/-- The ideal KEM's answers. -/
def kemAns : (q : Kem.Ask κ (N.Pair Slots.n) (N.Link Slots.n)) → q.Reply
  | .link x => (ct z x, z.uniform ((Kem.owner N.host (ct z) (N.host x) (ct z x)).getD x))
  | .open k c => (Kem.owner N.host (ct z) k c).elim (κ.decaps (z.keys k).2 c) z.uniform
theorem ideal_eq (q : Kem.Ask κ (N.Pair Slots.n) (N.Link Slots.n)) : Kem.ideal N.host z q = pure (kemAns z q) := by
  cases q with
  | link x => rfl
  | «open» k c =>
    show (Kem.owner N.host (ct z) k c).elim _ _ = pure ((Kem.owner N.host (ct z) k c).elim _ _)
    cases Kem.owner N.host (ct z) k c <;> rfl
/-- The ideal KEM and the oracle. -/
def hostR : (x : Kem.Ask κ (N.Pair Slots.n) (N.Link Slots.n) ⊕ Raw N κ) → RawTab N κ → PMF (Two Kem.Ask.Reply Raw.Out x × RawTab N κ)
  | .inl q, T => .pure (kemAns z q, T)
  | .inr x, T => ro Raw.law x T
def Twin (c : Code N κ Slots.n α) (c' : SCode N κ β) (v : Val N) (Q : α → β → Val N → Prop) : Prop :=
  ∀ (T : RawTab N κ) (F : α × RawTab N κ → ℝ≥0∞) (F' : β × Val N × RawTab N κ → ℝ≥0∞),
    (∀ a b v' T', Q a b v' → F (a, T') = F' (b, v', T')) → mean (lawWith (hostR z) c T) F = mean (lawWith (host₁ ρ) c' (v, T)) F'
namespace Twin
variable {z ρ} {v : Val N}
theorem pure {a : α} {b : β} {Q : α → β → Val N → Prop} (h : Q a b v) : Twin z ρ (pure a) (pure b) v Q := fun T F F' e => by
  rw [mean_lawWith_pure, mean_lawWith_pure]; exact e a b v T h
theorem mono {c : Code N κ Slots.n α} {c' : SCode N κ β} {Q Q' : α → β → Val N → Prop} (h : Twin z ρ c c' v Q)
    (i : ∀ a b v', Q a b v' → Q' a b v') : Twin z ρ c c' v Q' := fun T F F' e => h T F F' fun a b v' T' q => e a b v' T' (i a b v' q)
theorem bind {c : Code N κ Slots.n α} {c' : SCode N κ β} {Q} {f : α → Code N κ Slots.n γ} {f' : β → SCode N κ δ} {Q'} (h : Twin z ρ c c' v Q)
    (hf : ∀ a b v', Q a b v' → Twin z ρ (f a) (f' b) v' Q') : Twin z ρ (c >>= f) (c' >>= f') v Q' := fun T F F' e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact h T _ _ fun a b v' T' q => hf a b v' q T' F F' e
theorem map {c : Code N κ Slots.n α} {c' : SCode N κ β} {Q} {f : α → γ} {f' : β → δ} {Q' : γ → δ → Val N → Prop} (h : Twin z ρ c c' v Q)
    (hf : ∀ a b v', Q a b v' → Q' (f a) (f' b) v') : Twin z ρ (f <$> c) (f' <$> c') v Q' :=
  h.bind fun a b v' q => pure (hf a b v' q)
theorem mapR {c : Code N κ Slots.n α} {c' : SCode N κ β} {Q} {f' : β → δ} {Q' : α → δ → Val N → Prop} (h : Twin z ρ c c' v Q)
    (hf : ∀ a b v', Q a b v' → Q' a (f' b) v') : Twin z ρ c (f' <$> c') v Q' := by
  have := h.map (f := id) (Q' := Q') hf; rwa [id_map] at this
theorem sample (l : PMF α) : Twin z ρ (sample l) (sample l) v fun a b v' => a = b ∧ v' = v := fun T F F' e => by
  rw [mean_lawWith_sample, mean_lawWith_sample]; exact mean_congr _ fun a _ => e a a v T ⟨rfl, rfl⟩
theorem kem {q : Kem.Ask κ (N.Pair Slots.n) (N.Link Slots.n)} {f : q.Reply → Code N κ Slots.n α} {c' : SCode N κ β} {Q}
    (h : Twin z ρ (f (kemAns z q)) c' v Q) : Twin z ρ (kem q >>= f) c' v Q := fun T F F' e => by
  rw [Net.kem, mean_lawWith_call_seq, hostR, mean_pure]; exact h T F F' e
theorem read (a : Read N κ) : Twin z ρ (oracle (a.raw ρ v)) (rd a) v fun y y' v' =>
    y' = a.ans (cast (a.raw_out ρ v) y) ∧ v' = a.set v (cast (a.raw_out ρ v) y) := fun T F F' e => by
  rw [oracle, rd, lawWith_call, lawWith_call, hostR, host₁, mean_map]
  exact mean_congr _ fun r _ => e _ _ _ _ ⟨rfl, rfl⟩
theorem pub (x : Raw N κ) (b : Bool) : Twin z ρ (oracle x) (rd (.pub x b)) v fun y y' v' => y = y' ∧ v' = v :=
  (read (.pub x b)).mono fun _ _ _ h => ⟨h.1.symm, h.2⟩
theorem link (K r a b n e e' c) : Twin z ρ (oracle (.link (Sym.eval ρ v K) r a b e e' c)) (rd (.link K r a b n e e' c)) v
    fun (y y' : Key) v' => y = y' ∧ v' = v := (read (.link K r a b n e e' c)).mono fun _ _ _ h => ⟨h.1.symm, h.2⟩
theorem use (K r a b y) : Twin z ρ (oracle (κ := κ) (.use (Sym.eval ρ v K) a b y)) (rd (.use K r a b y)) v
    fun (w w' : N.Out y) v' => w = w' ∧ v' = v := (read (.use K r a b y)).mono fun _ _ _ h => ⟨h.1.symm, h.2⟩
theorem tag (K r a b y) : Twin z ρ (oracle (κ := κ) (.tag (Sym.eval ρ v K) a b y)) (rd (.tag K r a b y)) v
    fun (w w' : Key) v' => w = w' ∧ v' = v := (read (.tag K r a b y)).mono fun _ _ _ h => ⟨h.1.symm, h.2⟩
theorem nonce (K a s n x) : Twin z ρ (oracle (κ := κ) (.nonce (Sym.eval ρ v K) a s x)) (rd (.nonce K a s n x)) v
    fun (w w' : Digest) v' => w = w' ∧ v' = v := (read (.nonce K a s n x)).mono fun _ _ _ h => ⟨h.1.symm, h.2⟩
theorem ite {p : Prop} [Decidable p] {c d : Code N κ Slots.n α} {c' d' : SCode N κ β} {Q} (h : p → Twin z ρ c c' v Q)
    (h' : ¬ p → Twin z ρ d d' v Q) : Twin z ρ (if p then c else d) (if p then c' else d') v Q := by
  split; exacts [h ‹_›, h' ‹_›]
theorem ite' {p p' : Prop} [Decidable p] [Decidable p'] {c d : Code N κ Slots.n α} {c' d' : SCode N κ β} {Q} (e : p ↔ p')
    (h : Twin z ρ c c' v Q) (h' : Twin z ρ d d' v Q) : Twin z ρ (if p then c else d) (if p' then c' else d') v Q := by
  by_cases hp : p
  · rwa [if_pos hp, if_pos (e.1 hp)]
  · rwa [if_neg hp, if_neg (mt e.2 hp)]
/-- A loop whose step `i` writes only keys in `W i`, which no other step's facts read. -/
theorem each {n : ℕ} {f : Fin n → Code N κ Slots.n α} {f' : Fin n → SCode N κ β} {W : Fin n → EndIx N → Prop} {P : Val N → Prop}
    {Q : Fin n → α → β → Val N → Prop}
    (h : ∀ i v, P v → Twin z ρ (f i) (f' i) v fun a b v' => Q i a b v' ∧ ∀ e, ¬ W i e → v' e = v e)
    (hP : ∀ i v v', P v → (∀ e, ¬ W i e → v' e = v e) → P v')
    (hQ : ∀ i j a b v v', i ≠ j → Q j a b v → (∀ e, ¬ W i e → v' e = v e) → Q j a b v') (hv : P v) :
    Twin z ρ (Common.each n f) (Common.each n f') v fun a b v' =>
      (∀ i, Q i (a i) (b i) v') ∧ P v' ∧ ∀ e, (∀ i, ¬ W i e) → v' e = v e := by
  induction n generalizing v P with
  | zero => exact pure ⟨fun i => i.elim0, hv, fun _ _ => rfl⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (h 0 v hv).bind fun a b v₁ q => ?_
    refine (ih (P := fun v => P v ∧ Q 0 a b v) (fun i v hp => h i.succ v hp.1)
      (fun i v v' hp e => ⟨hP _ v v' hp.1 e, hQ _ 0 a b v v' (Fin.succ_ne_zero i) hp.2 e⟩)
      (fun i j a b v v' ne => hQ _ _ a b v v' fun e => ne (Fin.succ_injective _ e)) ⟨hP 0 v v₁ hv q.2, q.1⟩).bind
        fun u u' v₂ q' => pure ⟨fun i => Fin.cases q'.2.1.2 q'.1 i, q'.2.1.1, fun e he => ?_⟩
    rw [q'.2.2 e fun i => he i.succ, q.2 e (he 0)]
theorem eachOf {ι : Type} [Fintype ι] {f : ι → Code N κ Slots.n α} {f' : ι → SCode N κ β} {W : ι → EndIx N → Prop} {P : Val N → Prop}
    {Q : ι → α → β → Val N → Prop}
    (h : ∀ i v, P v → Twin z ρ (f i) (f' i) v fun a b v' => Q i a b v' ∧ ∀ e, ¬ W i e → v' e = v e)
    (hP : ∀ i v v', P v → (∀ e, ¬ W i e → v' e = v e) → P v')
    (hQ : ∀ i j a b v v', i ≠ j → Q j a b v → (∀ e, ¬ W i e → v' e = v e) → Q j a b v') (hv : P v) :
    Twin z ρ (eachOf f) (eachOf f') v fun a b v' => (∀ i, Q i (a i) (b i) v') ∧ P v' ∧ ∀ e, (∀ i, ¬ W i e) → v' e = v e :=
  (each (W := fun k => W ((Fintype.equivFin ι).symm k)) (Q := fun k => Q ((Fintype.equivFin ι).symm k)) (fun _ => h _)
    (fun _ => hP _) (fun _ _ a b v v' ne => hQ _ _ a b v v' fun e => ne ((Fintype.equivFin ι).symm.injective e)) hv).map
    fun a b v' q => ⟨fun i => by simpa using q.1 (Fintype.equivFin ι i), q.2.1, fun e he => q.2.2 e fun _ => he _⟩
/-- A loop that writes no key. -/
theorem eachOf_still {ι : Type} [Fintype ι] {f : ι → Code N κ Slots.n α} {f' : ι → SCode N κ β} {Q : ι → α → β → Prop}
    (h : ∀ i, Twin z ρ (f i) (f' i) v fun a b v' => Q i a b ∧ v' = v) :
    Twin z ρ (Links.eachOf f) (Links.eachOf f') v fun a b v' => (∀ i, Q i (a i) (b i)) ∧ v' = v :=
  (eachOf (W := fun _ _ => False) (P := (· = v)) (Q := fun i a b _ => Q i a b)
    (fun i _ e => e ▸ (h i).mono fun _ _ _ q => ⟨q.1, fun _ _ => by rw [q.2]⟩)
    (fun _ _ _ e k => (funext fun x => k x id).trans e) (fun _ _ _ _ _ _ _ q _ => q) rfl).mono fun _ _ _ q => ⟨q.1, q.2.1⟩
theorem peers {a : N.P} {f : N.P → Code N κ Slots.n α} {f' : N.P → SCode N κ β} {W : N.P → EndIx N → Prop} {P : Val N → Prop}
    {Q : N.P → α → β → Val N → Prop}
    (h : ∀ i ∈ N.members.erase a, ∀ v, P v → Twin z ρ (f i) (f' i) v fun a b v' => Q i a b v' ∧ ∀ e, ¬ W i e → v' e = v e)
    (hP : ∀ i v v', P v → (∀ e, ¬ W i e → v' e = v e) → P v')
    (hQ : ∀ i j a b v v', i ≠ j → Q j a b v → (∀ e, ¬ W i e → v' e = v e) → Q j a b v') (hv : P v) :
    Twin z ρ (Net.peers a f) (Net.peers a f') v fun y y' v' =>
      (∀ i, (i ∈ N.members.erase a ∧ ∃ b b', y i = some b ∧ y' i = some b' ∧ Q i b b' v') ∨
        (i ∉ N.members.erase a ∧ y i = none ∧ y' i = none)) ∧ P v' ∧ ∀ e, (∀ i, ¬ W i e) → v' e = v e := by
  unfold Net.peers
  refine eachOf (Q := fun i y y' v' => (i ∈ N.members.erase a ∧ ∃ b b', y = some b ∧ y' = some b' ∧ Q i b b' v') ∨
    (i ∉ N.members.erase a ∧ y = none ∧ y' = none)) (fun i v hp => ?_) hP (fun i j b b' v v' ne q k => ?_) hv
  · exact ite (fun m => (h i m v hp).map fun b b' v' q => ⟨.inl ⟨m, b, b', rfl, rfl, q.1⟩, q.2⟩)
      fun m => pure ⟨.inr ⟨m, rfl, rfl⟩, fun _ _ => rfl⟩
  · exact q.imp_left fun ⟨m, c, c', e, e', q⟩ => ⟨m, c, c', e, e', hQ i j c c' v v' ne q k⟩
/-- A client under two hosts whose steps are twins. -/
theorem serve {Q σ τ : Type} {R : Q → Type} {g : (x : Q) → σ → Code N κ Slots.n (R x × σ)} {g' : (x : Q) → τ → SCode N κ (R x × τ)}
    {Rel : σ → τ → Val N → Prop}
    (step : ∀ x s t v, Rel s t v → Twin z ρ (g x s) (g' x t) v fun y y' v' => y.1 = y'.1 ∧ Rel y.2 y'.2 v')
    (c : Prog Q R α) {s t} (h : Rel s t v) : Twin z ρ (c.serve g s) (c.serve g' t) v fun y y' _ => y.1 = y'.1 := by
  induction c using Prog.induction_do generalizing s t v with
  | hp a => exact pure rfl
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact (sample l).bind fun a b v' q => by obtain ⟨rfl, rfl⟩ := q; exact ih a h
  | hc x k ih =>
    simp only [serve_seq, serve_call]
    exact (step x s t v h).bind fun y y' v' q => by rw [← q.1]; exact ih _ q.2
end Twin
end GyreHelped.Links.Hide
