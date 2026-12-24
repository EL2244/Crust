import Refine.Feed.Statement
import Common.Tools.Law
import Common.Tools.Prog
/-! # Programs with one distribution once an environment answers the oracles -/
noncomputable section
namespace Refine.Feed
open Common Classical Function
variable {O Q Q' Z α β σ : Type} {RO : O → Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A host whose answers stay as they were given: Knows s z v says that it answers v at z from the state s on. -/
structure Steady (h : (z : Z) → σ → PMF (V z × σ)) (Knows : σ → (z : Z) → V z → Prop) : Prop where
  now : ∀ z s, ∀ r ∈ (h z s).support, Knows r.2 z r.1
  keeps : ∀ z s, ∀ r ∈ (h z s).support, ∀ z' v, Knows s z' v → Knows r.2 z' v
  same : ∀ z s, ∀ r ∈ (h z s).support, ∀ v, Knows s z v → r.1 = v

theorem steady_random (ν : (z : O) → PMF (RO z)) : Steady (Env.random ν).answer fun T z v => T z = some v := by
  have key (z : O) (T : (z : O) → Option (RO z)) (r) (hr : r ∈ ((Env.random ν).answer z T).support) :
      T z = some r.1 ∧ r.2 = T ∨ T z = none ∧ r.2 = update T z (some r.1) := by
    simp only [Env.random] at hr
    split at hr
    · rename_i v e; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact .inl ⟨e, rfl⟩
    · rename_i e; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inr ⟨e, rfl⟩
  refine ⟨fun z T r hr => ?_, fun z T r hr z' v hv => ?_, fun z T r hr v hv => ?_⟩
  · rcases key z T r hr with ⟨e, e'⟩ | ⟨-, e'⟩
    · rw [e']; exact e
    · rw [e']; exact update_self ..
  · rcases key z T r hr with ⟨-, e'⟩ | ⟨e, e'⟩
    · rw [e']; exact hv
    · rw [e']
      exact (update_of_ne (β := fun z => Option (RO z)) (by rintro rfl; exact absurd (e.symm.trans hv) (by simp)) _ T).trans hv
  · rcases key z T r hr with ⟨e, -⟩ | ⟨e, -⟩
    · exact Option.some.inj (e.symm.trans hv)
    · rw [e] at hv; cases hv
theorem steady_fixed (g : (z : O) → RO z) : Steady (Env.fixed g).answer fun _ z v => g z = v := by
  refine ⟨fun z T r hr => ?_, fun _ _ _ _ _ _ hv => hv, fun z T r hr v hv => ?_⟩ <;>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  · rfl
  · exact hv
theorem Steady.comap {h : (z : O) → σ → PMF (RO z × σ)} {K} (H : Steady h K) (j : Z → O) :
    Steady (V := fun z => RO (j z)) (fun z => h (j z)) fun s z v => K s (j z) v :=
  ⟨fun z => H.now (j z), fun z s r hr z' => H.keeps (j z) s r hr (j z'), fun z => H.same (j z)⟩

variable {h : (z : Z) → σ → PMF (V z × σ)} {K : σ → (z : Z) → V z → Prop}
theorem lawWith_note (z : Z) (T) (k : V z × ((z : Z) → Option (V z)) → Prog Z V α) (s : σ) :
    lawWith h ((note z T).bind k) s = (h z s).bind fun r => lawWith h (k (r.1, update T z (some r.1))) r.2 := rfl
/-- Noting answers changes neither the result nor the host's state. -/
theorem note_fst (p : Prog Z V α) (T) (s : σ) :
    (lawWith h (p.serve note T) s).map (fun r => (r.1.1, r.2)) = lawWith h p s := by
  induction p generalizing T s with
  | ret a => exact PMF.pure_map _ _
  | draw d k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask z k ih => simp only [Prog.serve, lawWith_note, lawWith, PMF.map_bind, ih]
/-- Under a steady host, a run's result is one that p can give under any function that agrees with the notes. -/
theorem noted (H : Steady h K) (p : Prog Z V α) (T) (s : σ) (hT : ∀ z v, T z = some v → K s z v) :
    ∀ r ∈ (lawWith h (p.serve note T) s).support, (∀ z v, T z = some v → r.1.2 z = some v) ∧
      ∀ g : (z : Z) → V z, (∀ z v, r.1.2 z = some v → g z = v) → r.1.1 ∈ (Common.fixed g p).support := by
  induction p generalizing T s with
  | ret a =>
    intro r hr
    simp only [Prog.serve, lawWith, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨fun _ _ e => e, fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw d k ih =>
    intro r hr
    simp only [Prog.serve, lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ⟨(ih b T s hT r hr).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b T s hT r hr).2 g hg⟩⟩
  | ask z k ih =>
    intro r hr
    simp only [Prog.serve, lawWith_note, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    have := ih u.1 (update T z (some u.1)) u.2 (fun z' v e => by
      by_cases c : z' = z
      · subst c; rw [update_self] at e; exact Option.some.inj e ▸ H.now _ s u hu
      · rw [update_of_ne c] at e; exact H.keeps z s u hu z' v (hT z' v e)) r hr
    refine ⟨fun z' v e => this.1 z' v ?_, fun g hg => ?_⟩
    · by_cases c : z' = z
      · subst c; rw [update_self, H.same _ s u hu v (hT _ v e)]
      · rwa [update_of_ne c]
    · have e : g z = u.1 := hg z u.1 (this.1 z u.1 (update_self ..))
      show r.1.1 ∈ (Common.fixed g (k (g z))).support
      rw [e]; exact this.2 g hg
/-- **Feeding.** If p gives f g under each function g, then fed p f has the distribution of p. -/
theorem lawWith_fed (H : Steady h K) (g₀) {p : Prog Z V α} {f : ((z : Z) → V z) → α}
    (hf : ∀ g, Common.fixed g p = .pure (f g)) (s : σ) : lawWith h (fed g₀ p f) s = lawWith h p s := by
  rw [← note_fst p (fun _ => none) s, fed, asked, lawWith_map, lawWith_map, PMF.map_comp]
  refine bind_congr_support _ fun r hr => congrArg PMF.pure (Prod.ext ?_ rfl)
  have := (noted H p _ s (fun _ _ e => by cases e) r hr).2 (tableOf g₀ r.1.2) fun z v e => by simp [tableOf, e]
  rw [hf, PMF.mem_support_pure_iff] at this
  exact this.symm

/-- Two programs have one distribution when E answers the oracles, which they reach by ora, whatever answers their other calls. -/
def Alike (E : Env O RO) (ora : (z : O) → Prog Q R (RO z)) (p p' : Prog Q R α) : Prop :=
  ∀ (σ : Type) (k : (x : Q) → σ → Prog O RO (R x × σ)), (∀ z s, (ora z).serve k s = (·, s) <$> call z) →
    ∀ s t, lawWith E.answer (p.serve k s) t = lawWith E.answer (p'.serve k s) t
namespace Alike
variable {E : Env O RO} {ora : (z : O) → Prog Q R (RO z)} {p p' p'' : Prog Q R α}
@[refl] theorem refl (p : Prog Q R α) : Alike E ora p p := fun _ _ _ _ _ => rfl
theorem of_eq (e : p = p') : Alike E ora p p' := e ▸ refl p
theorem symm (e : Alike E ora p p') : Alike E ora p' p := fun σ k hk s t => (e σ k hk s t).symm
theorem trans (e : Alike E ora p p') (e' : Alike E ora p' p'') : Alike E ora p p'' :=
  fun σ k hk s t => (e σ k hk s t).trans (e' σ k hk s t)
theorem bind {f f' : α → Prog Q R β} (e : Alike E ora p p') (e' : ∀ a, Alike E ora (f a) (f' a)) :
    Alike E ora (p >>= f) (p' >>= f') := fun σ k hk s t => by
  rw [serve_seq, serve_seq, lawWith_seq, lawWith_seq, e σ k hk]
  exact congrArg _ (funext fun r => e' _ σ k hk _ _)
theorem right (p : Prog Q R α) {f f' : α → Prog Q R β} (e' : ∀ a, Alike E ora (f a) (f' a)) :
    Alike E ora (p >>= f) (p >>= f') := bind (refl p) e'
theorem map (e : Alike E ora p p') (f : α → β) : Alike E ora (f <$> p) (f <$> p') := bind e fun _ => refl _
theorem ite {c : Prop} [Decidable c] {q q' : Prog Q R α} (e : Alike E ora p p') (e' : Alike E ora q q') :
    Alike E ora (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
/-- Calls that are renamed, with the oracles kept. -/
theorem via (e : Alike E ora p p') (v : (x : Q) → Prog Q' R' (R x)) {ora' : (z : O) → Prog Q' R' (RO z)}
    (hv : ∀ z, (ora z).via v = ora' z) : Alike E ora' (p.via v) (p'.via v) := fun σ k hk s t => by
  rw [serve_via, serve_via]
  exact e σ _ (fun z s => by rw [← serve_via, hv, hk]) s t
/-- Programs on a part j of the oracles alone. -/
theorem of_law (j : Z → O) {q q' : Prog Z (fun z => RO (j z)) α}
    (e : ∀ t, lawWith (fun z => E.answer (j z)) q t = lawWith (fun z => E.answer (j z)) q' t) :
    Alike E ora (q.via fun z => ora (j z)) (q'.via fun z => ora (j z)) := fun σ k hk s t => by
  have key (q : Prog Z (fun z => RO (j z)) α) : lawWith E.answer ((q.via fun z => ora (j z)).serve k s) t =
      (lawWith (fun z => E.answer (j z)) q t).map fun r => ((r.1, s), r.2) := by
    rw [serve_via]; simp only [hk]
    rw [serve_still (fun z => call (R := RO) (j z)), lawWith_map, lawWith_via]; simp only [lawWith_call]
  rw [key, key, e]
/-- **Random oracles.** -/
theorem fed (ν : (z : O) → PMF (RO z)) (j : Z → O) (g₀) {q : Prog Z (fun z => RO (j z)) α} {f}
    (hf : ∀ g, Common.fixed g q = .pure (f g)) :
    Alike (.random ν) ora (q.via fun z => ora (j z)) ((Feed.fed g₀ q f).via fun z => ora (j z)) :=
  of_law j fun t => (lawWith_fed ((steady_random ν).comap j) g₀ hf t).symm
/-- **Fixed functions**, fed or read directly. -/
theorem fed_fixed (g : (z : O) → RO z) (j : Z → O) (g₀) {q : Prog Z (fun z => RO (j z)) α} {f}
    (hf : ∀ g, Common.fixed g q = .pure (f g)) :
    Alike (.fixed g) ora (q.via fun z => ora (j z)) ((Feed.fed g₀ q f).via fun z => ora (j z)) :=
  of_law j fun t => (lawWith_fed ((steady_fixed g).comap j) g₀ hf t).symm
theorem fixed (g : (z : O) → RO z) (j : Z → O) {q : Prog Z (fun z => RO (j z)) α} {a : α}
    (ha : Common.fixed (fun z => g (j z)) q = .pure a) : Alike (.fixed g) ora (q.via fun z => ora (j z)) (pure a) := by
  have key (q : Prog Z (fun z => RO (j z)) α) : lawWith (fun z (_ : Unit) => PMF.pure (g (j z), ())) q () =
      (Common.fixed (fun z => g (j z)) q).map (·, ()) := by
    induction q with
    | ret a => exact (PMF.pure_map (fun x : α => (x, ())) a).symm
    | draw d k ih => simp only [lawWith, Common.fixed, PMF.map_bind, ih]
    | ask z k ih => simp only [lawWith, Common.fixed, PMF.pure_bind]; exact ih _
  exact of_law j (q' := .ret a) fun _ => (key q).trans (by rw [ha]; exact PMF.pure_map _ _)
end Alike

/-! ## The same, up to a relation on the results -/
variable {α' β' : Type}
/-- Whatever follows the two distributions has one distribution, if it does on related values. -/
def Lifted (Rel : α → α' → Prop) (μ : PMF α) (μ' : PMF α') : Prop :=
  ∀ (γ : Type) (f : α → PMF γ) (f' : α' → PMF γ), (∀ a a', Rel a a' → f a = f' a') → μ.bind f = μ'.bind f'
namespace Lifted
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop} {μ : PMF α} {μ' : PMF α'}
theorem pure {a a'} (e : Rel a a') : Lifted Rel (.pure a) (.pure a') := fun _ f f' hf => by
  rw [PMF.pure_bind, PMF.pure_bind, hf a a' e]
theorem refl (μ : PMF α) : Lifted Eq μ μ := fun _ _ _ hf => congrArg _ (funext fun a => hf a a rfl)
theorem bind {k : α → PMF β} {k' : α' → PMF β'} (e : Lifted Rel μ μ') (e' : ∀ a a', Rel a a' → Lifted Rel' (k a) (k' a')) :
    Lifted Rel' (μ.bind k) (μ'.bind k') := fun γ f f' hf => by
  rw [PMF.bind_bind, PMF.bind_bind]; exact e γ _ _ fun a a' r => e' a a' r γ f f' hf
theorem mono {Rel₂ : α → α' → Prop} (e : Lifted Rel μ μ') (m : ∀ a a', Rel a a' → Rel₂ a a') : Lifted Rel₂ μ μ' :=
  fun γ f f' hf => e γ f f' fun a a' r => hf a a' (m a a' r)
end Lifted

/-- As Alike, with results that meet Rel in place of equal results. -/
def Near (E : Env O RO) (ora : (z : O) → Prog Q R (RO z)) (Rel : α → α' → Prop) (p : Prog Q R α) (p' : Prog Q R α') : Prop :=
  ∀ (σ : Type) (k : (x : Q) → σ → Prog O RO (R x × σ)), (∀ z s, (ora z).serve k s = (·, s) <$> call z) → ∀ s t,
    Lifted (fun r r' => Rel r.1.1 r'.1.1 ∧ r.1.2 = r'.1.2 ∧ r.2 = r'.2)
      (lawWith E.answer (p.serve k s) t) (lawWith E.answer (p'.serve k s) t)
namespace Near
variable {E : Env O RO} {ora : (z : O) → Prog Q R (RO z)} {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
  {p q : Prog Q R α} {p' q' : Prog Q R α'}
theorem pure {a a'} (e : Rel a a') : Near E ora Rel (pure a) (pure a') := fun _ _ _ _ _ => .pure ⟨e, rfl, rfl⟩
theorem of_alike (e : Alike E ora p q) : Near E ora Eq p q := fun σ k hk s t => by
  rw [e σ k hk]; exact (Lifted.refl _).mono fun _ _ r => r ▸ ⟨rfl, rfl, rfl⟩
theorem refl (p : Prog Q R α) : Near E ora Eq p p := of_alike (.refl p)
theorem mono {Rel₂ : α → α' → Prop} (e : Near E ora Rel p p') (m : ∀ a a', Rel a a' → Rel₂ a a') : Near E ora Rel₂ p p' :=
  fun σ k hk s t => (e σ k hk s t).mono fun _ _ r => ⟨m _ _ r.1, r.2⟩
theorem bind {f : α → Prog Q R β} {f' : α' → Prog Q R β'} (e : Near E ora Rel p p')
    (e' : ∀ a a', Rel a a' → Near E ora Rel' (f a) (f' a')) : Near E ora Rel' (p >>= f) (p' >>= f') := fun σ k hk s t => by
  rw [serve_seq, serve_seq, lawWith_seq, lawWith_seq]
  refine (e σ k hk s t).bind ?_
  rintro ⟨⟨a, s⟩, t⟩ ⟨⟨a', _⟩, _⟩ ⟨r, rfl, rfl⟩
  exact e' a a' r σ k hk s t
/-- The same first part, such as one call or draw, with related continuations. -/
theorem right (p : Prog Q R α) {f : α → Prog Q R β} {f' : α → Prog Q R β'} (e' : ∀ a, Near E ora Rel' (f a) (f' a)) :
    Near E ora Rel' (p >>= f) (p >>= f') := bind (refl p) fun a _ r => r ▸ e' a
theorem ask (x : Q) {f : R x → Prog Q R β} {f' : R x → Prog Q R β'} (e' : ∀ a, Near E ora Rel' (f a) (f' a)) :
    Near E ora Rel' (.ask x f) (.ask x f') := right (call x) e'
theorem draw (d : PMF α) {f : α → Prog Q R β} {f' : α → Prog Q R β'} (e' : ∀ a, Near E ora Rel' (f a) (f' a)) :
    Near E ora Rel' (.draw d f) (.draw d f') := right (sample d) e'
theorem maps (p : Prog Q R α) {u : α → β} {u' : α → β'} (e : ∀ a, Rel' (u a) (u' a)) : Near E ora Rel' (u <$> p) (u' <$> p) :=
  right p fun a => pure (e a)
theorem ite {c : Prop} [Decidable c] (e : c → Near E ora Rel p p') (e' : ¬ c → Near E ora Rel q q') :
    Near E ora Rel (if c then p else q) (if c then p' else q') := by
  split_ifs with hc
  exacts [e hc, e' hc]
theorem of_left (e : Alike E ora p q) (e' : Near E ora Rel q p') : Near E ora Rel p p' := fun σ k hk s t => by
  rw [e σ k hk]; exact e' σ k hk s t
theorem of_right (e' : Near E ora Rel p p') (e : Alike E ora p' q') : Near E ora Rel p q' := fun σ k hk s t => by
  rw [← e σ k hk]; exact e' σ k hk s t
theorem via (e : Near E ora Rel p p') (v : (x : Q) → Prog Q' R' (R x)) {ora' : (z : O) → Prog Q' R' (RO z)}
    (hv : ∀ z, (ora z).via v = ora' z) : Near E ora' Rel (p.via v) (p'.via v) := fun σ k hk s t => by
  rw [serve_via, serve_via]
  exact e σ _ (fun z s => by rw [← serve_via, hv, hk]) s t
variable (j : Z → O) {m : Prog Z (fun z => RO (j z)) α}
/-- The rule for fed, from the rule for equal results. -/
theorem serve {τ : Type} (e : Near E ora Rel p p') (h : (x : Q) → τ → Prog Q' R' (R x × τ)) {ora' : (z : O) → Prog Q' R' (RO z)}
    (hv : ∀ z t, (ora z).serve h t = (·, t) <$> ora' z) (t : τ) :
    Near E ora' (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (p.serve h t) (p'.serve h t) := fun σ k hk s u => by
  rw [serve_serve_pair, serve_serve_pair, lawWith_map, lawWith_map]
  refine (e (τ × σ) _ (fun z v => ?_) (t, s) u).bind fun a a' r => .pure ?_
  · have := serve_serve_pair h k (ora z) v.1 v.2
    rw [hv, serve_map, hk] at this
    have back := congrArg ((fun r : (RO z × τ) × σ => (r.1.1, r.1.2, r.2)) <$> ·) this
    simp only [Functor.map_map] at back
    exact (id_map _).symm.trans back.symm
  · exact ⟨⟨r.1, congrArg Prod.fst r.2.1⟩, congrArg Prod.snd r.2.1, r.2.2⟩
theorem fed_of (g₀) {f : ((z : Z) → RO (j z)) → α'} (hf : ∀ g, ∃ a, Common.fixed g m = .pure a ∧ Rel a (f g))
    (H : ∀ a, (∀ g, Common.fixed g m = .pure (a g)) →
      Alike E ora (m.via fun z => ora (j z)) ((Feed.fed g₀ m a).via fun z => ora (j z))) :
    Near E ora Rel (m.via fun z => ora (j z)) ((Feed.fed g₀ m f).via fun z => ora (j z)) := by
  choose a ha hr using hf
  refine of_left (H a ha) ?_
  simp only [Feed.fed, via_map]
  exact maps _ fun T => hr _
/-- **Random oracles.** Under each function g, the program m gives a value that meets Rel with f g. -/
theorem fed (ν : (z : O) → PMF (RO z)) (g₀) {f : ((z : Z) → RO (j z)) → α'}
    (hf : ∀ g, ∃ a, Common.fixed g m = .pure a ∧ Rel a (f g)) :
    Near (.random ν) ora Rel (m.via fun z => ora (j z)) ((Feed.fed g₀ m f).via fun z => ora (j z)) :=
  fed_of j g₀ hf fun _ => Alike.fed ν j g₀
/-- **Fixed functions**, fed or read directly. -/
theorem fed_fixed (g : (z : O) → RO z) (g₀) {f : ((z : Z) → RO (j z)) → α'}
    (hf : ∀ g, ∃ a, Common.fixed g m = .pure a ∧ Rel a (f g)) :
    Near (.fixed g) ora Rel (m.via fun z => ora (j z)) ((Feed.fed g₀ m f).via fun z => ora (j z)) :=
  fed_of j g₀ hf fun _ => Alike.fed_fixed g j g₀
theorem fixed (g : (z : O) → RO z) {a : α} {a' : α'} (ha : Common.fixed (fun z => g (j z)) m = .pure a) (r : Rel a a') :
    Near (.fixed g) ora Rel (m.via fun z => ora (j z)) (Pure.pure a') := of_left (Alike.fixed g j ha) (pure r)
end Near
end Refine.Feed
