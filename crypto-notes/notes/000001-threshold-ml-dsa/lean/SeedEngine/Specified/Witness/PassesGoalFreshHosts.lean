import SeedEngine.Setup.Witness.Passes
import SeedEngine.Setup.Proof.WholeFresh
import SeedEngine.Setup.Proof.FollowHosts
import SeedEngine.Setup.Proof.Promise
import SeedEngine.Proof.HonestTools
/-! # The simulator for a KEM on a fixed function in place of its table -/
noncomputable section
namespace SeedEngine.Specified.Witness.Marked
open Common Finset Function Classical
open Setup.Setting Setup.Proof Setup.Proof.Net
open Setup.Proof.Promise (next)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds)

section Tools
variable {Q α β σ ρ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → ρ → PMF (R x × ρ)} {π : σ → ρ} {ok : σ → Prop}

variable (h h' π ok) in
/-- An answer of the first host that ends in a good state starts in one, and the second host may give it too. -/
def Follows : Prop := ∀ c s, ∀ r ∈ (h c s).support, ok r.2 → ok s ∧ (r.1, π r.2) ∈ (h' c (π s)).support

theorem Follows.run (e : Follows h h' π ok) (p : Prog Q R α) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, ok r.2 → ok s ∧ (r.1, π r.2) ∈ (lawWith h' p (π s)).support := by
  induction p generalizing s with
  | ret a => intro r hr k; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨k, mem_lawWith_pure.2 rfl⟩
  | draw l f ih =>
    intro r hr k
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b s r hr k).1, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b s r hr k).2⟩⟩
  | ask c f ih =>
    intro r hr k
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨a, b⟩ := ih y.1 y.2 r hr k
    exact ⟨(e c s y hy a).1, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (e c s y hy a).2, b⟩⟩

/-- One action for each holder, with an invariant of the whole state. -/
theorem holders_inv {P : Setup.Setting} {τ : P.Terms} {f : P.H → Prog Q R (Option β)} (I : σ → Prop) (A : P.H → σ → Prop)
    (B : P.H → Option β → σ → Prop) (step : ∀ j ∈ P.holders τ, ∀ s, I s → A j s → Sure h (f j) s fun a s' => I s' ∧ B j a s' ∧
      ∀ l ∈ P.holders τ, l ≠ j → (A l s → A l s') ∧ ∀ a, B l a s → B l a s') {s : σ} (hI : I s) (hA : ∀ j ∈ P.holders τ, A j s) :
    Sure h (atHolders τ f) s fun v s' => I s' ∧ ∀ j ∈ P.holders τ, B j (v j) s' :=
  SeedEngine.Proof.Honest.inTurn_support (fun j => if j ∈ P.holders τ then f j else pure none) I (fun j s => j ∈ P.holders τ → A j s)
    (fun j a s => j ∈ P.holders τ → B j a s) (fun j s i a r hr => by
      split_ifs at hr with c
      · obtain ⟨x, y, w⟩ := step j c s i (a c) r hr
        exact ⟨x, fun _ => y, fun l ne => ⟨fun e hl => (w l hl ne).1 (e hl), fun b e hl => (w l hl ne).2 b (e hl)⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨i, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩) hI hA
end Tools

variable {P : Setup.Setting} (u : Stored.Draws P) (g : (y : P.Origin × P.Plain) → y.2.Ans)

/-- The answers under links, where `g` serves honest pairs. -/
def linked : Fn P (P.Link P.Origin) := fun y => if Quiet y.2.2.1 then g (y.1.1, y.2) else y.1.2 y.2.label

/-- The adversary's side of the ideal step. -/
def adv (a : P.Adv) (f : P.Func) : PMF (Unit × P.Func) := .pure ((), next (.inr a) f)

/-- The ideal step after the start of a run. -/
def begun : P.Step (P.Link P.Origin) → P.Func → P.Func
  | .start m i τ, f => next (.inl (.start m i τ)) f
  | _, f => f

/-- The simulator for ideal pair keys with its tables, beside the ideal step. -/
def lazy := under (fun c f => fixed u (step c f)) (Net.beside (G := P))

/-- The same on the function `g`. -/
def eager : (c : P.Call (P.Link P.Origin) ⊕ P.Pairing P.Mark) → P.State (P.Link P.Origin) × P.Func →
    PMF (Two Call.Ans (fun _ => P.K) c × P.State (P.Link P.Origin) × P.Func)
  | .inl (.inl c), s => (fixed (linked g) (steps c s.1)).bind fun r =>
      (lawWith adv (tells c r.1 r.2) (begun c s.2)).map fun x => (r.1, r.2, x.2)
  | .inl (.inr c), s => .pure (Stored.seen u s.2 c, s)
  | .inr _, s => (unif P.K).map (·, s)

theorem lazy_step (c : P.Step (P.Link P.Origin)) (s T t f) : lazy u (.inl (.inl c)) (((s, T), t), f) =
    (lawWith (ro fun y : P.Origin × P.Plain => unif y.2.Ans) ((steps c s).via plain) T).bind fun r =>
      (lawWith adv (tells c r.1.1 r.1.2) (begun c f)).map fun x => (r.1.1, ((r.1.2, r.2), t), x.2) := by
  have a : (fun (a : P.Adv) f => lawWith (fun c f => fixed u (step c f)) (.ask (.inr a) .ret : P.Uses Unit) f) = adv := by
    funext a f
    rw [Stored.lawWith_one]
    cases a <;> rfl
  have k (f) : lawWith (fun c f => fixed u (step c f)) (((P.simulator P.Origin).act c (s, T)).via fun a => (.ask (.inr a) .ret : P.Uses Unit)) f =
      (lawWith (ro fun y : P.Origin × P.Plain => unif y.2.Ans) ((steps c s).via plain) T).bind fun r =>
        (lawWith adv (tells c r.1.1 r.1.2) f).map fun x => ((r.1.1, r.1.2, r.2), x.2) := by
    rw [lawWith_via, a]
    simp only [simulator, lawWith_seq, onTable, Follow.lawWith_serve_fetch, PMF.bind_map, comp_def, lawWith_pure]
    rfl
  have e : lawWith (fun c f => fixed u (step c f)) (front Step.opens (P.simulator P.Origin) (.inl c) (s, T)) f =
      lawWith (fun c f => fixed u (step c f)) (((P.simulator P.Origin).act c (s, T)).via fun a => (.ask (.inr a) .ret : P.Uses Unit)) (begun c f) := by
    cases c
    case start => exact PMF.pure_bind ..
    all_goals rfl
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (e.trans (k _))))).trans ?_
  exact (PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))

theorem lazy_follows : Follows (lazy u) (eager u g) (fun s => (s.1.1.1, s.2)) fun s => Fits g s.1.1.2 := by
  rintro ((c | c) | y) ⟨⟨⟨s, T⟩, t⟩, f⟩ r hr k
  · rw [lazy_step] at hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun z v e => k z v (run_grows _ _ _ x hx z v e), (PMF.mem_support_bind_iff _ _ _).2 ⟨x.1, ?_,
      (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩⟩⟩
    rw [← Net.fixed_via (g := g) (k := plain) fun y => by unfold plain reach linked; split_ifs <;> rfl]
    exact ro_fixed _ _ hx k
  · have e : lazy u (.inl (.inr c)) (((s, T), t), f) = .pure (Stored.seen u f c, ((s, T), t), f) := by
      show PMF.map _ (PMF.bind (fixed u (step (.inl (.look c)) f)) _) = _
      rw [Stored.step_look, PMF.pure_bind]
      exact PMF.pure_map ..
    rw [e, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨k, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  · have e : lazy u (.inr y) (((s, T), t), f) = (ro (fun _ => unif P.K) y t).map fun x => (x.1, ((s, T), x.2), f) := by
      refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_fetch ..)))).trans ?_
      simp only [PMF.map_comp]
      rfl
    rw [e] at hr
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨k, (PMF.mem_support_map_iff _ _ _).2 ⟨x.1, PMF.mem_support_uniformOfFintype _, rfl⟩⟩

variable {W : P.Wiring} (D : Hedging W) (z : Seeds W.κ P.H P.Slot)

/-- The messages of the network, on the function `g` and the drawn keys and ciphertexts `z`. -/
def wire (c : Wire W) := under (eager u g) (layer (onMarks z)) (.inl c)

theorem low_follows : Follows (fun c s => Stored.low (freshOpens D) (freshSimulator D) u (.inl (.inl c)) s) (wire u g z)
    (fun s => (s.1.1.2.1, s.1.1.2.2.1.1, s.2)) fun s => s.1.1.1 = z ∧ Fits g s.1.1.2.2.1.2 := by
  rintro c ⟨⟨⟨z', t, s⟩, T⟩, f⟩ r hr k
  have e : Stored.low (freshOpens D) (freshSimulator D) u (.inl (.inl c)) (((z', t, s), T), f) =
      (lawWith (lazy u) (layer (onMarks z') (.inl c) t) (s, f)).map fun r => (r.1.1, ((z', r.1.2, r.2.1), T), r.2.2) := by
    have a : ((reorder D (.inl (.inl c))).serve (keeps (Derive.law D)) T).serve (front Wire.opens (wiredSimulator W)) (z', t, s) =
        (fun r => ((r.1, T), r.2)) <$> front Wire.opens (wiredSimulator W) (.inl c) (z', t, s) := rfl
    have b := (Freshly.front_fresh D (.inl (.inl c)) (z', t, s) T).trans (congrArg _ (a.trans (congrArg _ (front_wired (.inl c) z' t s))))
    refine (congrArg (fun q => PMF.map _ (fixed u (Prog.serve step q f))) (b.trans ((Functor.map_map ..).trans (Functor.map_map ..)))).trans ?_
    refine (congrArg (PMF.map _) ((Net.fixed_serve ..).trans ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_serve ..))))).trans ?_
    exact (PMF.map_comp ..).trans (PMF.map_comp ..)
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((congrArg (fun l => r ∈ PMF.support l) e).mp hr)
  obtain rfl : z' = z := k.1
  obtain ⟨a, b⟩ := (lazy_follows u g).run _ _ x hx k.2
  exact ⟨⟨rfl, a⟩, (PMF.mem_support_map_iff _ _ _).2 ⟨_, b, rfl⟩⟩

end SeedEngine.Specified.Witness.Marked
