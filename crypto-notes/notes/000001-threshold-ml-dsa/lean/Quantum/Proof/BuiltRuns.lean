import Quantum.Proof.BuiltOwn
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # One run of the adversary, with no oracles of the reduction's own

Runs is Built before the reduction's own oracles are drawn aside. It is closed under first and last steps and under a host
below, so a chain of hosts is read layer by layer. The mark c of counted calls may be wider than a, so that a lower
host can be charged for messages too. P y n says that the count n serves for the adversary y. -/
noncomputable section
namespace Quantum
open Classical Function Common
variable {I J Q G G' T T₀ T₂ α β γ σ τ : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {RG' : G' → Type}

def Runs (fits : T → Prop) (ans : T → (x : Q) → Prog G RG (R x)) (o : Q → Bool) (a : G → Bool) (k : ℕ) (c : G → Bool)
    (P : C → ℕ → Prop) (view : C → I → Prog Q R α) (F : C → Prog G RG β) : Prop :=
  ∃ (σ : Type) (first : Prog G RG (I × σ)) (host : (x : Q) → σ → Prog G RG (R x × σ)) (last : α → σ → Prog G RG β) (data : σ → T),
    (∀ s x, o x → host x s = (·, s) <$> ans (data s) x ∧ Law.Plain a (ans (data s) x) k) ∧
    ∀ y, Same (F y) (first.bind fun z => ((view y z.1).serve host z.2).bind fun r => last r.1 r.2) ∧
      ∀ n, P y n → Law.Spends c first n fun z m => Owns o c (fun s => fits (data s)) host (view y z.1) z.2 m
        fun r s l => fits (data s) ∧ Law.Calls c (last r s) l
variable {fits : T → Prop} {ans : T → (x : Q) → Prog G RG (R x)} {o : Q → Bool} {a c : G → Bool} {a' c' : G' → Bool} {k k₂ : ℕ}
  {P P' : C → ℕ → Prop} {view : C → I → Prog Q R α} {F F' : C → Prog G RG β} {fits₂ : T₂ → Prop}
namespace Runs
/-- One serve from a fixed input and state. -/
theorem serve (i : I) (host : (x : Q) → σ → Prog G RG (R x × σ)) (s₀ : σ) (data : σ → T)
    (ok : ∀ s x, o x → host x s = (·, s) <$> ans (data s) x ∧ Law.Plain a (ans (data s) x) k) :
    Runs fits ans o a k c (fun y n => Owns o c (fun s => fits (data s)) host (view y i) s₀ n fun _ s _ => fits (data s)) view
      fun y => (view y i).serve host s₀ :=
  ⟨σ, .ret (i, s₀), host, fun y s => .ret (y, s), data, ok, fun _ => ⟨.of_eq (bind_ret _).symm, fun _ h =>
    Owns.imp (d := 0) h fun _ _ _ u => ⟨u, trivial⟩⟩⟩
/-- The adversary itself, under the host that passes each call on. -/
theorem self (i : I) {c : Q → Bool} : Runs (fun _ : Unit => True) (fun _ x => call x) o o 1 c
    (fun y n => Law.Calls (fun x => c x && !o x) (view y i) n) view fun y => view y i :=
  ⟨Unit, .ret (i, ()), fun x _ => (·, ()) <$> call x, fun y _ => .ret y, id, fun _ _ hx => ⟨rfl, hx, one_pos, fun _ => trivial⟩,
    fun y => ⟨.of_eq (by
      change view y i = through call (view y i)
      induction view y i with
      | ret b => rfl
      | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
      | ask x f ih => exact congrArg (Prog.ask x) (funext ih)), fun n h =>
      owns_of_calls (j := 1) (d := 0) (m := fun x => c x && !o x) (fun _ => True) (fun _ _ => trivial)
        (fun x _ _ hx => ⟨show Law.Calls c ((·, ()) <$> call x) _ from And.intro (by simp [hx]) fun _ => trivial, yields_all _ fun _ => trivial⟩)
        (fun _ _ _ _ _ => ⟨trivial, trivial⟩) trivial h (by omega)⟩⟩
/-- The form of answers needs to hold on the states that runs reach alone. t₀ stands in at other states. -/
theorem of_inv (first : Prog G RG (I × σ)) (host : (x : Q) → σ → Prog G RG (R x × σ)) (last : α → σ → Prog G RG β)
    (data : σ → T) (Inv : σ → Prop) (t₀ : T) (h₀ : ∀ x, o x → Law.Plain a (ans t₀ x) k)
    (start : Yields first (Inv ·.2)) (keep : ∀ x s, Inv s → ¬ o x → Yields (host x s) (Inv ·.2))
    (ok : ∀ s, Inv s → ∀ x, o x → host x s = (·, s) <$> ans (data s) x ∧ Law.Plain a (ans (data s) x) k)
    (e : ∀ y, Same (F y) (first.bind fun z => ((view y z.1).serve host z.2).bind fun r => last r.1 r.2) ∧
      ∀ n, P y n → Law.Spends c first n fun z m => Owns o c (fun s => fits (data s)) host (view y z.1) z.2 m
        fun r s l => fits (data s) ∧ Law.Calls c (last r s) l) : Runs fits ans o a k c P view F := by
  have keep' : ∀ x s, Inv s → Yields (host x s) (Inv ·.2) := fun x s hs => by
    by_cases hx : o x
    · rw [(ok s hs x hx).1]; exact yields_map.2 (yields_all _ fun _ => hs)
    · exact keep x s hs hx
  refine ⟨σ, first, fun x s => if Inv s then host x s else (·, s) <$> ans t₀ x, last,
    fun s => if Inv s then data s else t₀, fun s x hx => ?_, fun y => ⟨(e y).1.trans (same_of_alike (Yields.alike_bind
      (start.imp fun z hz => Alike.bind_left (serve_agree keep' (fun x s hs => if_pos hs) _ hz) _))), fun n hn => ?_⟩⟩
  · by_cases hs : Inv s
    · simpa only [if_pos hs] using ok s hs x hx
    · simp only [if_neg hs]; exact ⟨trivial, h₀ x hx⟩
  · refine (spends_yields ((e y).2 n hn) start).imp fun z m h => Owns.move (d := 0) id Inv keep
      (fun x s hs _ => (if_pos hs).trans (id_map _).symm) (fun s hs u => ?_) (fun r s l hs u => ⟨?_, u.2⟩) h.1 h.2
    · simpa only [id, if_pos hs] using u
    · simpa only [id, if_pos hs] using u.1
theorem same (u : Runs fits ans o a k c P view F) (e : ∀ y, Same (F' y) (F y)) : Runs fits ans o a k c P view F' :=
  let ⟨σ, f, h, l, d, ok, v⟩ := u; ⟨σ, f, h, l, d, ok, fun y => ⟨(e y).trans (v y).1, (v y).2⟩⟩
/-- A count that serves may be raised. -/
theorem weaken (u : Runs fits ans o a k c P view F) (e : ∀ y n, P' y n → ∃ m ≤ n, P y m) : Runs fits ans o a k c P' view F :=
  let ⟨σ, f, h, l, d, ok, v⟩ := u
  ⟨σ, f, h, l, d, ok, fun y => ⟨(v y).1, fun n hn => let ⟨m, hm, p⟩ := e y n hn
    spends_more ((v y).2 m p) hm fun _ _ _ w e => e ▸ w.imp fun _ _ _ u => ⟨u.1, Law.calls_mono u.2 (Nat.le_add_right ..)⟩⟩⟩
/-- The adversary may be read through another view, or come from another class. -/
theorem review {C' : Type*} {view' : C' → I → Prog Q R α} (u : Runs fits ans o a k c P view F) (m : C' → C)
    (e : ∀ y i, Alike (view (m y) i) (view' y i)) : Runs fits ans o a k c (fun y => P (m y)) view' fun y => F (m y) :=
  let ⟨σ, f, h, l, d, ok, v⟩ := u
  ⟨σ, f, h, l, d, ok, fun y => ⟨(v _).1.trans (.bind (.refl _) fun _ => ((same_of_alike (e y _)).serve _ _).bind fun _ => .refl _),
    fun n hn => ((v _).2 n hn).imp fun _ _ w => (owns_alike (e y _)).1 w⟩⟩
theorem congr {ans₂ : T₂ → (x : Q) → Prog G RG (R x)} (u : Runs fits ans o a k c P view F) (φ : T → T₂)
    (e : ∀ t x, o x → ans₂ (φ t) x = ans t x) (i : ∀ t, fits t → fits₂ (φ t)) (hk : k ≤ k₂) :
    Runs fits₂ ans₂ o a k₂ c P view F :=
  let ⟨σ, f, h, l, d, ok, v⟩ := u
  ⟨σ, f, h, l, φ ∘ d, fun s x hx => by rw [comp_apply, e _ x hx]; exact ⟨(ok s x hx).1, (ok s x hx).2.mono hk⟩,
    fun y => ⟨(v y).1, fun n hn => ((v y).2 n hn).imp fun _ _ w => w.move (d := 0) id (fun _ => True)
      (fun _ _ _ _ => yields_all _ fun _ => trivial) (fun _ _ _ _ => (id_map _).symm) (fun _ _ => i _)
      (fun _ _ _ _ u => ⟨i _ u.1, u.2⟩) trivial⟩⟩
theorem first {F : C → J → Prog G RG β} {P : J → C → ℕ → Prop} (p : Prog G RG J)
    (u : ∀ j, Runs fits ans o a k c (P j) view (F · j)) :
    Runs fits ans o a k c (fun y n => Law.Spends c p n fun j m => P j y m) view fun y => p.bind (F y) := by
  choose σ f h l d ok v using u
  let H (x : Q) (s : (j : J) × σ j) : Prog G RG (R x × (j : J) × σ j) := (fun r => (r.1, ⟨s.1, r.2⟩)) <$> h s.1 x s.2
  refine ⟨(j : J) × σ j, p.bind fun j => (fun y => (y.1, ⟨j, y.2⟩)) <$> f j, H, fun y s => l s.1 y s.2, fun s => d s.1 s.2,
    fun s x hx => ⟨?_, (ok s.1 s.2 x hx).2⟩, fun y => ⟨?_, fun n hn => ?_⟩⟩
  · simp only [H, (ok s.1 s.2 x hx).1, Functor.map_map]
  · rw [Law.bind_assoc]
    refine .bind (.refl _) fun j => (v j y).1.trans ?_
    rw [Law.map_bind]
    refine .bind (.refl _) fun z => .trans ?_ ((serve_sim (h := h j) (h' := H) (fun s => ⟨j, s⟩) (fun x s => .refl _) _ z.2).bind
      fun _ => .refl _)
    exact .of_eq (Law.map_bind (fun r : α × σ j => (r.1, (⟨j, r.2⟩ : (j : J) × σ j))) _ fun r => l r.2.1 r.1 r.2.2).symm
  · exact Law.spends_bind.2 (hn.imp fun j m hj => Law.spends_map.2 (((v j y).2 m hj).imp fun z _ w =>
      w.move (d := 0) (host' := H) (fun s => ⟨j, s⟩) (fun _ => True) (fun _ _ _ _ => yields_all _ fun _ => trivial)
        (fun _ _ _ _ => rfl) (fun _ _ u => u) (fun _ _ _ _ u => u) trivial))
theorem draw {F : C → J → Prog G RG β} (p : PMF J) (u : ∀ j, Runs fits ans o a k c P view (F · j)) :
    Runs fits ans o a k c P view fun y => .draw p (F y) :=
  (first (P := fun _ => P) (sample p) u).weaken fun _ n h => ⟨n, le_rfl, fun _ _ => h⟩
theorem last (u : Runs fits ans o a k c P view F) (g : β → Prog G RG γ) {n₁ : ℕ} (hg : ∀ b, Law.Calls c (g b) n₁) :
    Runs fits ans o a k c (fun y N => ∃ n, P y n ∧ N = n + n₁) view fun y => (F y).bind g :=
  let ⟨σ, f, h, l, d, ok, v⟩ := u
  ⟨σ, f, h, fun y s => (l y s).bind g, d, ok, fun y => ⟨((v y).1.bind fun _ => .refl _).trans (.of_eq
    ((Law.bind_assoc ..).trans (congrArg _ (funext fun _ => Law.bind_assoc ..)))), fun _ ⟨n, hn, e⟩ =>
    e ▸ (((v y).2 n hn).add n₁).imp fun _ _ ⟨_, w, e⟩ => e ▸ w.imp fun _ _ _ u => ⟨u.1, calls_bind_add u.2 hg⟩⟩⟩
theorem map (u : Runs fits ans o a k c P view F) (g : β → γ) : Runs fits ans o a k c P view fun y => g <$> F y :=
  (u.last (n₁ := 0) (fun b => .ret (g b)) fun _ => trivial).weaken fun _ n h => ⟨n, le_rfl, n, h, rfl⟩
theorem run_serve (f : Prog G RG (I × σ)) (h : (x : Q) → σ → Prog G RG (R x × σ)) (l : α → σ → Prog G RG β)
    (p : I → Prog Q R α) (g : (x : G) → τ → Prog G' RG' (RG x × τ)) (t : τ) (fin : β × τ → Prog G' RG' γ) :
    ((f.bind fun y => ((p y.1).serve h y.2).bind fun r => l r.1 r.2).serve g t).bind fin =
      ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve g t).bind fun y : I × σ × τ =>
        ((p y.1).serve (Law.nest h g) y.2).bind fun r => ((l r.1 r.2.1).serve g r.2.2).bind fin := by
  rw [Law.serve_bind, Law.map_bind, Law.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [Law.serve_bind, Law.serve_serve, Law.map_bind, Law.bind_assoc]
variable {ans₂ : T₂ → (x : Q) → Prog G' RG' (R x)} {g : (x : G) → τ → Prog G' RG' (RG x × τ)} {j : ℕ} {Low : τ → ℕ → Prop}
theorem nest_marked {h : (x : Q) → σ → Prog G RG (R x × σ)} {x : Q} {s : σ × τ} {f : Prog G RG (R x)} {f' : Prog G' RG' (R x)}
    (e : h x s.1 = (·, s.1) <$> f) (e' : f.serve g s.2 = (·, s.2) <$> f') : Law.nest h g x s = (·, s) <$> f' := by
  rw [Law.nest, e, serve_map, e']; simp only [Functor.map_map]
theorem count_below {h : (x : Q) → σ → Prog G RG (R x × σ)} {f : Prog G RG (I × σ)} {l : α → σ → Prog G RG β} {d : σ → T}
    {p : I → Prog Q R α} {ψ : T → τ → T₂} {fin : β × τ → Prog G' RG' γ} (pay : Pays c c' j g Low)
    (i : ∀ y t m, fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low t m → Law.Calls c' (fin (b, t)) m) {n t m N}
    (v : Law.Spends c f n fun z m => Owns o c (fun s => fits (d s)) h (p z.1) z.2 m fun r s l' => fits (d s) ∧ Law.Calls c (l r s) l')
    (ht : Low t m) (hN : j * n + m ≤ N) :
    Law.Spends c' ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve g t) N fun (z : I × σ × τ) m =>
      Owns o c' (fun s => fits₂ (ψ (d s.1) s.2)) (Law.nest h g) (p z.1) z.2 m fun r s l' =>
        fits₂ (ψ (d s.1) s.2) ∧ Law.Calls c' (((l r s.1).serve g s.2).bind fin) l' :=
  Law.spends_map.2 ((pay.spends v ht hN).imp fun _ _ ⟨_, _, v, ht, hN⟩ =>
    (pay.owns (fun _ _ _ u w => i _ _ _ u w) v ht hN).imp (d := 0) fun _ _ _ ⟨_, _, u, ht, hN⟩ => ⟨i _ _ _ u.1 ht,
      Law.calls_bind.2 ((pay.spends (Law.calls_iff.1 u.2) ht hN).imp fun r _ ⟨_, _, _, ht, hN⟩ =>
        Law.calls_mono (hf r.1 r.2 _ ht) (by omega))⟩)
/-- A host below, and a last step. ψ gives the new data from the old data and the lower state. -/
theorem below (u : Runs fits ans o a k c P view F) (pay : Pays c c' j g Low) (t : τ) (fin : β × τ → Prog G' RG' γ) (ψ : T → τ → T₂)
    (e : ∀ y t x, o x → Law.Plain a (ans y x) k →
      (ans y x).serve g t = (·, t) <$> ans₂ (ψ y t) x ∧ Law.Plain a' (ans₂ (ψ y t) x) k₂)
    (i : ∀ y t m, fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low t m → Law.Calls c' (fin (b, t)) m) :
    Runs fits₂ ans₂ o a' k₂ c' (fun y N => ∃ n m, P y n ∧ Low t m ∧ j * n + m ≤ N) view fun y => ((F y).serve g t).bind fin := by
  obtain ⟨σ, f, h, l, d, ok, v⟩ := u
  exact ⟨σ × τ, _, Law.nest h g, fun y s => ((l y s.1).serve g s.2).bind fin, fun s => ψ (d s.1) s.2,
    fun s x hx => let w := e _ s.2 x hx (ok s.1 x hx).2; ⟨nest_marked (ok s.1 x hx).1 w.1, w.2⟩,
    fun y => ⟨(((v y).1.serve g t).bind fun _ => .refl _).trans (.of_eq (run_serve f h l (view y) g t fin)),
      fun _ ⟨n, _, hn, ht, hN⟩ => count_below pay i hf ((v y).2 n hn) ht hN⟩⟩
/-- The same, where the form of answers holds on the lower states that runs reach. -/
theorem below_inv (u : Runs fits ans o a k c P view F) (pay : Pays c c' j g Low) (t : τ) (fin : β × τ → Prog G' RG' γ)
    (ψ : T → τ → T₂) (Inv : τ → Prop) (ht : Inv t) (keep : ∀ x t, Inv t → Yields (g x t) (Inv ·.2))
    (t₀ : T₂) (h₀ : ∀ x, o x → Law.Plain a' (ans₂ t₀ x) k₂)
    (e : ∀ y t x, Inv t → o x → Law.Plain a (ans y x) k →
      (ans y x).serve g t = (·, t) <$> ans₂ (ψ y t) x ∧ Law.Plain a' (ans₂ (ψ y t) x) k₂)
    (i : ∀ y t m, fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low t m → Law.Calls c' (fin (b, t)) m) :
    Runs fits₂ ans₂ o a' k₂ c' (fun y N => ∃ n m, P y n ∧ Low t m ∧ j * n + m ≤ N) view fun y => ((F y).serve g t).bind fin := by
  obtain ⟨σ, f, h, l, d, ok, v⟩ := u
  exact of_inv ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve g t) (Law.nest h g) (fun y s => ((l y s.1).serve g s.2).bind fin)
    (fun s => ψ (d s.1) s.2) (fun s => Inv s.2) t₀ h₀ (yields_map.2 (yields_serve keep f ht))
    (fun x s hs _ => yields_map.2 (yields_serve keep _ hs))
    (fun s hs x hx => let w := e _ s.2 x hs hx (ok s.1 x hx).2; ⟨nest_marked (ok s.1 x hx).1 w.1, w.2⟩)
    fun y => ⟨(((v y).1.serve g t).bind fun _ => .refl _).trans (.of_eq (run_serve f h l (view y) g t fin)),
      fun _ ⟨n, _, hn, ht, hN⟩ => count_below pay i hf ((v y).2 n hn) ht hN⟩
/-- A reduction that is a run on all programs, applied to programs that run the adversary once. -/
theorem comp [Nonempty β] {F : C → J → Prog G RG β} {F₀ : (J → Prog G RG β) → Prog G' RG' γ} {fits₀ : T₀ → Prop}
    {ans₀ : T₀ → (x : G) → Prog G' RG' (RG x)} {k₀ n₀ : ℕ} (u : ∀ j, Runs fits ans o a k a P view (F · j))
    (w : Runs fits₀ ans₀ a a' k₀ c' (fun _ n => n = n₀) id F₀) (ψ : T → T₀ → T₂)
    (e : ∀ y t x, o x → ans₂ (ψ y t) x = through (ans₀ t) (ans y x)) (i : ∀ y t, fits y → fits₀ t → fits₂ (ψ y t))
    (hk : k * k₀ ≤ k₂) : Runs fits₂ ans₂ o a' k₂ c' (fun y N => ∃ n, P y n ∧ N = k₀ * n + n₀) view fun y => F₀ (F y) := by
  obtain ⟨τ, f, g, l, d, ok, v⟩ := w
  let Low (t : τ) (m : ℕ) : Prop := ∀ p : Prog G RG β,
    Owns a c' (fun s => fits₀ (d s)) g p t m fun r s l' => fits₀ (d s) ∧ Law.Calls c' (l r s) l'
  have b₀ : β := Classical.arbitrary β
  have pay : Pays a c' k₀ g Low := fun x t m ht => by
    cases hx : a x with
    | true =>
      rw [(ok t x hx).1, Law.spends_map]
      exact Law.spends_of_calls ((ok t x hx).2.calls_any c') (by simp) fun _ m' l => ⟨m, by simp at l; omega, ht⟩
    | false =>
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add]
      refine (Law.spends_forall (Prog.ret b₀) fun p' => ?_).imp fun r m' w => ⟨m', le_rfl, w⟩
      have := ht (.ask x fun _ => p'); rwa [Owns, if_neg (by simp [hx])] at this
  have start : Law.Spends c' f n₀ fun z m => Low z.2 m :=
    Law.spends_forall (Prog.ret b₀) fun p' => (v fun _ => p').2 n₀ rfl
  refine ((first f fun z => (u z.1).below pay z.2 (fun r => l r.1 r.2) (fun y t => ψ y (d t)) (fun y t x hx pl => ?_)
    (fun y t m hy ht => i _ _ hy (ht (.ret b₀)).1) fun b t m ht => (ht (.ret b)).2).same fun y => (v (F y)).1).weaken
    fun y N ⟨n, hn, hN⟩ => ⟨N, le_rfl, spends_more start (by omega) fun z m m' ht e => ⟨n, m, hn, ht, by omega⟩⟩
  rw [e y _ x hx]
  exact ⟨serve_through (fun y hy => (ok t y hy).1) pl, (plain_through (fun y hy => (ok t y hy).2) pl).mono hk⟩
end Runs
end Quantum
