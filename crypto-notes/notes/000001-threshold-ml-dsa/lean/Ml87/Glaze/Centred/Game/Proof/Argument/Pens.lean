import Ml87.Glaze.Centred.Game.Proof.Argument.Plan
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Game.Proof.Argument.Pens` at the constants of ML-DSA-87.
/-! # Programs over the book, and loops under two hosts -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

/-! ## Couplings with no loss -/
/-- A coupling with no factor and no error. -/
abbrev Tied {α β : Type} (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 0 p p'
theorem Tied.bind {α' β' : Type} {Rel : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : PMF α} {p' : PMF β} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Tied Rel p p') (c₂ : ∀ a b, Rel a b → Tied Rel₂ (f a) (f' b)) : Tied Rel₂ (p.bind f) (p'.bind f') := by
  simpa using Coupled.bind c c₂
theorem Tied.mono {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Tied Rel p p') (h : ∀ a b, Rel a b → Rel' a b) :
    Tied Rel' p p' := Coupled.mono c h le_rfl le_rfl
theorem Tied.maps {γ : Type} {Rel : α → β → Prop} (l : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c, Rel (f c) (g c)) :
    Tied Rel (l.map f) (l.map g) := Coupled.map (Tied.mono (Coupled.refl l) fun a _ e => e ▸ h a)
theorem Tied.left {γ : Type} {Rel : γ → β → Prop} {p : PMF α} {p' : PMF β} {f : α → γ} (c : Tied (fun a b => Rel (f a) b) p p') :
    Tied Rel (p.map f) p' := by simpa [PMF.map_id] using Coupled.map (f := f) (g := id) (Rel := Rel) c
theorem Tied.right {γ : Type} {Rel : α → γ → Prop} {p : PMF α} {p' : PMF β} {g : β → γ} (c : Tied (fun a b => Rel a (g b)) p p') :
    Tied Rel p (p'.map g) := by simpa [PMF.map_id] using Coupled.map (f := id) (g := g) (Rel := Rel) c
theorem Tied.point {γ : Type} {Rel : α → β → Prop} {Rel' : γ → β → Prop} {a : α} {a' : γ} {p' : PMF β} (c : Tied Rel (.pure a) p')
    (h : ∀ b, Rel a b → Rel' a' b) : Tied Rel' (.pure a') p' := fun F F' one le => by
  simpa using c (fun x => if x = a then F a' else 0) F' (fun x => by split_ifs; exacts [one _, zero_le]) fun x b r => by
    split_ifs with e; exacts [le _ _ (h b (e ▸ r)), zero_le]
section Hosts
variable {Q Q' σ τ α' β' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)}
theorem Tied.seq {Rel : α × σ → β × τ → Prop} {Rel₂ : α' × σ → β' × τ → Prop} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → Prog Q R α'}
    {f' : β → Prog Q' R' β'} {s t} (c : Tied Rel (lawWith h p s) (lawWith h' p' t))
    (c₂ : ∀ a b, Rel a b → Tied Rel₂ (lawWith h (f a.1) a.2) (lawWith h' (f' b.1) b.2)) :
    Tied Rel₂ (lawWith h (p >>= f) s) (lawWith h' (p' >>= f') t) := by
  rw [lawWith_seq, lawWith_seq]; exact c.bind c₂
theorem Tied.draw {γ : Type} {Rel₂ : α' × σ → β' × τ → Prop} (l : PMF γ) {f : γ → Prog Q R α'} {f' : γ → Prog Q' R' β'} {s t}
    (c : ∀ a, Tied Rel₂ (lawWith h (f a) s) (lawWith h' (f' a) t)) :
    Tied Rel₂ (lawWith h (sample l >>= f) s) (lawWith h' (sample l >>= f') t) :=
  Tied.bind (Coupled.refl l) fun a _ e => e ▸ c a
theorem Tied.fmap {Rel₂ : α' × σ → β' × τ → Prop} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → α'} {f' : β → β'} {s t}
    (c : Tied (fun a b => Rel₂ (f a.1, a.2) (f' b.1, b.2)) (lawWith h p s) (lawWith h' p' t)) :
    Tied Rel₂ (lawWith h (f <$> p) s) (lawWith h' (f' <$> p') t) := by
  rw [lawWith_map, lawWith_map]; exact Coupled.map c
theorem Tied.ret {Rel₂ : α' × σ → β' × τ → Prop} {a : α'} {b : β'} {s t} (c : Rel₂ (a, s) (b, t)) :
    Tied Rel₂ (lawWith h (pure a) s) (lawWith h' (pure b) t) := Coupled.pure c
/-- One program under two hosts, whose answers are tied at each call that is not marked. -/
theorem Tied.run {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {o : Q → Bool}
    (hh : ∀ x s t, o x = false → Inv s t → Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t))
    {p : Prog Q R α} (hp : p.Calls o 0) {s t} (hs : Inv s t) :
    Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact Tied.draw l fun b => ih b (hp b) hs
  | ask x k ih =>
    have e : o x = false := by have := hp.1; cases _ : o x <;> simp_all
    refine Tied.bind (hh x s t e hs) fun r r' c => ?_
    have := ih r.1 (by simpa using hp.2 r.1) c.2
    rwa [c.1] at this ⊢
/-- The steps `u 0, u 1, …` applied in order. -/
def fold {G : Type} : (n : ℕ) → (Fin n → G → G) → G → G
  | 0, _, g => g
  | n + 1, u, g => fold n (fun j => u j.succ) (u 0 g)
/-- Two loops, pass by pass. A ghost value moves with the passes of the second loop. -/
theorem Tied.each {G : Type} {Inv : G → σ → τ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' β}
    {Rel : Fin n → α → β → Prop} {Pre : Fin n → G → Prop} {u : Fin n → β → G → G}
    (keep : ∀ i j b g, i ≠ j → Pre j g → Pre j (u i b g))
    (pass : ∀ j g s t, Pre j g → Inv g s t →
      Tied (fun r r' => Rel j r.1 r'.1 ∧ Inv (u j r'.1 g) r.2 r'.2) (lawWith h (f j) s) (lawWith h' (f' j) t))
    {g s t} (pre : ∀ j, Pre j g) (hs : Inv g s t) :
    Tied (fun r r' => (∀ j, Rel j (r.1 j) (r'.1 j)) ∧ Inv (fold n (fun j => u j (r'.1 j)) g) r.2 r'.2)
      (lawWith h (Common.each n f) s) (lawWith h' (Common.each n f') t) := by
  induction n generalizing g s t with
  | zero => exact Tied.ret ⟨fun j => j.elim0, hs⟩
  | succ n ih =>
    rw [each_succ, each_succ]
    refine (pass 0 g s t (pre 0) hs).seq fun a b c => ?_
    refine (ih (Rel := fun j => Rel j.succ) (Pre := fun j => Pre j.succ) (u := fun j => u j.succ)
      (fun i j b g ne => keep _ _ b g fun e => ne (Fin.succ_injective _ e)) (fun j => pass j.succ)
      (fun j => keep 0 _ _ _ (Fin.succ_ne_zero j).symm (pre _)) c.2).seq fun v v' d => Tied.ret ⟨fun j => ?_, d.2⟩
    refine Fin.cases c.1 (fun j => d.1 j) j
/-- Steps that set disjoint parts of a function. -/
theorem fold_apply {L X : Type} {n : ℕ} {u : Fin n → (L → X) → L → X} {D : Fin n → L → Prop} {v : Fin n → L → X}
    (yes : ∀ j g c, D j c → u j g c = v j c) (off : ∀ j g c, ¬ D j c → u j g c = g c) (apart : ∀ i j c, D i c → D j c → i = j)
    (g : L → X) (c : L) : (∀ j, D j c → fold n u g c = v j c) ∧ ((∀ j, ¬ D j c) → fold n u g c = g c) := by
  induction n generalizing g with
  | zero => exact ⟨fun j => j.elim0, fun _ => rfl⟩
  | succ n ih =>
    have := ih (D := fun j => D j.succ) (v := fun j => v j.succ) (fun j => yes j.succ) (fun j => off j.succ)
      (fun i j c a b => Fin.succ_injective _ (apart _ _ c a b)) (u 0 g)
    refine ⟨Fin.cases (fun d => ?_) fun j d => this.1 j d, fun d => (this.2 fun j => d _).trans (off 0 g c (d 0))⟩
    exact (this.2 fun j d' => Fin.succ_ne_zero j (apart _ _ c d' d)).trans (yes 0 g c d)
/-- The draws of a loop may be made before the loop. -/
theorem each_draws {n : ℕ} (l : PMF β) (f : Fin n → β → Prog Q R α) :
    (Common.each n fun j => sample l >>= f j).Same (sample (Common.each n fun _ => l) >>= fun v => Common.each n fun j => f j (v j)) := by
  induction n with
  | zero => exact fun σ h s => (PMF.pure_bind (Fin.elim0 : Fin 0 → β) fun v => lawWith h (Common.each 0 fun j => f j (v j)) s).symm
  | succ n ih =>
    intro σ h s
    have e : (Common.each (n + 1) fun _ => l) = l.bind fun a => (Common.each n fun _ => l).map (Fin.cons a) := rfl
    rw [lawWith_sample_seq, e, PMF.bind_bind, each_succ, bind_assoc, lawWith_sample_seq]
    refine congrArg l.bind (funext fun a => ?_)
    simp only [PMF.bind_map, comp_def, each_succ, Fin.cons_zero, Fin.cons_succ, lawWith_seq, ih (fun j => f j.succ) σ h,
      lawWith_sample, PMF.bind_bind]
    exact PMF.bind_comm ..
theorem each_unif (n : ℕ) (β : Type) [Fintype β] [Nonempty β] : (Common.each n fun _ => Common.unif β) = Common.unif (Fin n → β) := by
  induction n with
  | zero => exact ext_mean fun g => by rw [each_zero, mean_pure', mean_congr _ fun a _ => congrArg g (Subsingleton.elim a Fin.elim0), mean_const]
  | succ n ih =>
    rw [each_succ, ih, ← unif_map_equiv (Fin.consEquiv fun _ => β), unif_prod]
    simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem each_same {n : ℕ} {f f' : Fin n → Prog Q R α} (e : ∀ j, (f j).Same (f' j)) : (Common.each n f).Same (Common.each n f') := by
  induction n with
  | zero => rfl
  | succ n ih => exact .bind (e 0) fun _ => .left (ih fun j => e j.succ) _
theorem each_sample (n : ℕ) (β : Type) [Fintype β] [Nonempty β] :
    (Common.each n fun _ => sample (Common.unif β) : Prog Q R _).Same (sample (Common.unif (Fin n → β))) := by
  have := each_draws (Q := Q) (R := R) (n := n) (Common.unif β) fun _ => pure
  simpa only [bind_pure, each_pure, each_unif] using this
theorem calls_each {n : ℕ} {o : Q → Bool} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (hf : ∀ j, (f j).Calls o (a j)) :
    (Common.each n f).Calls o (∑ j, a j) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Fin.sum_univ_succ a ▸ (hf 0).bind fun _ => (ih fun j => hf j.succ).bind (b := 0) fun _ => trivial
end Hosts

/-! ## The book over the oracles that give challenges -/
abbrev oracle (Γ : Setting) := ro (Ora₃.law (Γ := Γ))
/-- The host of programs that read and write, on the book and the table of challenges. -/
def pen (Γ : Setting) := under (oracle Γ) (booking (Γ := Γ))
theorem lawWith_book (p : Pen Γ α) (k : Book Γ) (T : Table₃ Γ) :
    lawWith (oracle Γ) (book p k) T = (lawWith (pen Γ) p (k, T)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun φ => by rw [mean_map]; exact mean_lawWith_serve ..
theorem pen_challenge {z : Ora₃ Γ} (c : IsChallenge z) (k : Book Γ) (T : Table₃ Γ) :
    pen Γ (.inl z) (k, T) = (oracle Γ z T).map fun r => (r.1, k, r.2) := by
  simp only [pen, under, booking, if_pos c, lawWith_map, ora₃, lawWith_call, PMF.map_comp]; rfl
theorem pen_digest {z : Ora₃ Γ} (c : ¬ IsChallenge z) (k : Book Γ) (T : Table₃ Γ) :
    pen Γ (.inl z) (k, T) = (oracle Γ z k.table).map fun r => (r.1, { k with table := r.2 }, T) := by
  simp only [pen, under, booking, if_neg c]
  rcases e : k.table z with _ | v
  · rw [oracle, ro_none _ e]; simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [oracle, ro_some _ e]; simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
/-- The book after a write. -/
def Book.put (k : Book Γ) (y : Σ z : Ora₃ Γ, z.Ans) : Book Γ :=
  ⟨update k.table y.1 (some y.2), k.overLeaf ∨ (¬ k.overTop ∧ ¬ y.1 matches .tree .. ∧ k.table y.1 ≠ none),
    k.overTop ∨ (y.1 matches .tree .. ∧ k.table y.1 ≠ none)⟩
theorem pen_write (z : Ora₃ Γ) (v : z.Ans) (k : Book Γ) (T : Table₃ Γ) :
    lawWith (pen Γ) (writing z v) (k, T) = .pure ((), k.put ⟨z, v⟩, T) := by
  simp only [writing, lawWith_call, pen, under, booking, lawWith_pure, PMF.pure_map]; rfl
theorem lawWith_reading {σ : Type} (h : (y : Ora₃ Γ ⊕ Σ z : Ora₃ Γ, z.Ans) → σ → PMF (Two Ora₃.Ans (fun _ => Unit) y × σ)) (p : Code₃ Γ α) (s : σ) :
    lawWith h (reading p) s = lawWith (fun z => h (.inl z)) p s := by
  rw [reading, lawWith_via]; congr 1; funext z t; exact lawWith_call h (.inl z) t

/-! ## Counts -/
theorem calls_grow {Q δ : Type} {R : Q → Type} {o : Q → Bool} {node : δ → δ → Prog Q R δ} (hn : ∀ l r, (node l r).Calls o 0) (d : ℕ)
    (x : ℕ → δ) : (HashTree.grow node d x).Calls o 0 := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih => exact (ih _).bind (b := 0) fun _ => (ih _).bind (b := 0) fun _ => (hn _ _).bind (b := 0) fun _ => trivial
theorem calls_climb {Q δ : Type} {R : Q → Type} {o : Q → Bool} {node : δ → δ → Prog Q R δ} (hn : ∀ l r, (node l r).Calls o 0) (d p : ℕ)
    (x : δ) (s : List δ) : (HashTree.climb node d p x s).Calls o 0 := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s with
    | nil => trivial
    | cons y s => exact (ih _ _).bind (b := 0) fun z => by cases z; exacts [trivial, (Prog.Calls.ite (hn _ _) (hn _ _)).map]

end Glaze.Game.Argument
