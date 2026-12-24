import Common.Tools.OracleTable
import Common.Channels.Statement.Wire
/-! # Exact couplings along binds, and loops under a host -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common
open Common.Channels.Suite (lookup)
variable {Q α β γ δ σ τ : Type} {R : Q → Type}

/-- A coupling with no factor and no error. -/
abbrev Exact (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop := Coupled Rel 1 0 p q
namespace Exact
variable {Rel Rel' : α → β → Prop} {S : γ → δ → Prop} {p : PMF α} {q : PMF β} {f : α → PMF γ} {g : β → PMF δ}
theorem imp (c : Exact Rel p q) (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Rel' a b) : Exact Rel' p q := fun F F' h1 hF => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ q.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by
      split_ifs with x y
      exacts [hF a b (h a x b y r), le_top, zero_le, zero_le]
  rwa [mean_congr p fun a x => if_pos x, mean_congr q fun b y => if_pos y] at this
theorem of_support (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b) : Exact Rel p q :=
  imp (Rel := fun _ _ => True) (Coupled.of_forall p fun _ _ _ => trivial) fun a x b y _ => h a x b y
theorem pure {a : α} {b : β} (r : Rel a b) : Exact Rel (.pure a) (.pure b) := Coupled.pure r
theorem bind (c : Exact Rel p q) (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Exact S (f a) (g b)) :
    Exact S (p.bind f) (q.bind g) := by
  simpa using Coupled.bind (c.imp (Rel' := fun a b => Exact S (f a) (g b)) h) fun _ _ r => r
theorem map {f : α → γ} {g : β → δ} (c : Exact (fun a b => S (f a) (g b)) p q) : Exact S (p.map f) (q.map g) := Coupled.map c
/-- One draw on both sides. -/
theorem same {g : α → PMF δ} (h : ∀ a ∈ p.support, Exact S (f a) (g a)) : Exact S (p.bind f) (p.bind g) :=
  bind (Coupled.refl p) fun a x _ _ e => e ▸ h a x
theorem same_map {f : α → γ} {g : α → δ} (h : ∀ a ∈ p.support, S (f a) (g a)) : Exact S (p.map f) (p.map g) :=
  map (imp (Coupled.refl p) fun a x _ _ e => e ▸ h a x)
/-- The right side is a function of the left. -/
theorem of_fun {g : α → β} (h : ∀ a ∈ p.support, Rel a (g a)) : Exact Rel p (p.map g) := by
  simpa only [PMF.map_id] using same_map (S := Rel) (f := id) h
/-- A draw on one side alone. -/
theorem left {q : PMF δ} (h : ∀ a ∈ p.support, Exact S (f a) q) : Exact S (p.bind f) q := by
  simpa only [PMF.bind_const] using same (g := fun _ => q) h
theorem right {p : PMF γ} (h : ∀ b ∈ q.support, Exact S p (g b)) : Exact S p (q.bind g) := by
  simpa only [PMF.bind_const] using same (f := fun _ => p) h
/-- Two uniform draws that a bijection ties. -/
theorem equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (h : ∀ a, Exact S (f a) (g (e a))) :
    Exact S ((unif α).bind f) ((unif β).bind g) := by
  rw [← unif_map_equiv e, PMF.bind_map]; exact same fun a _ => h a
end Exact
theorem eq_pure {p : PMF α} {a : α} (h : ∀ b ∈ p.support, b = a) : p = .pure a :=
  ext_mean fun g => by rw [mean_congr p fun b x => congrArg g (h b x), mean_const, mean_pure]
theorem ro_other {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z y : Z} {t : Tab V} {r} (hr : r ∈ (ro ν z t).support) (n : y ≠ z) :
    r.2 y = t y := by rw [(mem_ro ν hr).1, update_of_ne n]

section
variable {h : (x : Q) → σ → PMF (R x × σ)}
/-- Two hosts are coupled along a whole run, until a bad state on the left that stays bad. -/
theorem Exact.run {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Exact (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Exact (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact .same fun b _ => ih b hs
  | ask x k ih =>
    refine (step x s t hs).bind fun r _ r' _ e => ?_
    rcases e with b | ⟨e, i⟩
    · exact .of_support fun a m _ _ => .inl (lawWith_inv stays _ b a m)
    · rw [← e]; exact ih _ i
theorem lawWith_look {X Y : Type} [Fintype Y] [Nonempty Y] (t : X → Option Y) (x : X) (s : σ) :
    lawWith h (lookup t x) s = (ro (fun _ => unif Y) x t).map (·, s) := by
  unfold lookup
  rcases e : t x with _ | y
  · rw [ro_none _ e, PMF.map_comp]; exact (lawWith_map ..).trans (by rw [lawWith_sample, PMF.map_comp]; rfl)
  · rw [ro_some _ e, PMF.pure_map]; rfl
/-- A loop in which each pass moves the state along Le, keeps what the other passes need, and gives a result that later states keep. -/
theorem each_post {Le : σ → σ → Prop} (refl : ∀ s, Le s s) (trans : ∀ {s t u}, Le s t → Le t u → Le s u) {n : ℕ}
    {f : Fin n → Prog Q R α} {Pre : Fin n → σ → Prop} {Post : Fin n → α → σ → Prop}
    (mono : ∀ j y s t, Le s t → Post j y s → Post j y t)
    (step : ∀ j s, Pre j s → ∀ r ∈ (lawWith h (f j) s).support, Le s r.2 ∧ Post j r.1 r.2 ∧ ∀ k, k ≠ j → Pre k s → Pre k r.2)
    {s : σ} (pre : ∀ j, Pre j s) : ∀ r ∈ (lawWith h (each n f) s).support, Le s r.2 ∧ ∀ j, Post j (r.1 j) r.2 := by
  induction n generalizing s with
  | zero => intro r m; rw [mem_lawWith_pure.1 m]; exact ⟨refl s, fun j => j.elim0⟩
  | succ n ih =>
    intro r m
    rw [each_succ] at m
    obtain ⟨x, mx, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨y, my, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨a, b, c⟩ := step 0 s (pre 0) x mx
    obtain ⟨d, e⟩ := ih (f := fun j => f j.succ) (Pre := fun j => Pre j.succ) (Post := fun j => Post j.succ) (fun j => mono j.succ)
      (fun j s p r m => let ⟨a, b, c⟩ := step j.succ s p r m; ⟨a, b, fun k n => c k.succ fun e => n (Fin.succ_injective _ e)⟩)
      (fun j => c _ (Fin.succ_ne_zero j) (pre _)) y my
    rw [mem_lawWith_pure.1 m]
    exact ⟨trans a d, Fin.cases (mono 0 _ _ _ d b) e⟩
end
end Graupel.Keygen.Links
