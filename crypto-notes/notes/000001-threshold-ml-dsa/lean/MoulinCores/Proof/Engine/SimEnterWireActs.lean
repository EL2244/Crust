import MoulinCores.Proof.Engine.SimEnterPlan
import MoulinCores.Proof.Engine.Basic

/-! # Steps on cells of their own index, and the three acts of an entry -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
namespace EnterWire
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {α β γ : Type} {key : Key}

/-- The run of translator code beside the game on ideal batches. -/
abbrev run (N : Counts) (key : Key) (c : F.Relay C C' α) (w : Wire.State (R := F.rings)) (T : Tab (ZV F C C')) :=
  law (serveWire N key c w) T
theorem run_bind (c : F.Relay C C' α) (k : α → F.Relay C C' β) (w T) :
    run N key (c >>= k) w T = (run N key c w T).bind fun r => run N key (k r.1.1) r.1.2 r.2 := by
  rw [run, serveWire_bind, law_bind]
theorem run_pure (a : α) (w) (T : Tab (ZV F C C')) : run (C := C) N key (pure a) w T = .pure ((a, w), T) := rfl

/-- Steps in a row, each of which keeps what the others need and what they gave. -/
theorem each_steps {T : Tab (ZV F C C')} : ∀ {n : ℕ} (act : Fin n → F.Relay C C' β) (draw : Fin n → PMF γ) (rep : Fin n → γ → β)
    (G : Wire.State (R := F.rings) → Prop) (Pre : Fin n → Wire.State (R := F.rings) → Prop) (Post : Fin n → γ → Wire.State (R := F.rings) → Prop),
    (∀ a s, G s → Pre a s → Coupled (fun x z => z.1.1 = rep a x ∧ z.2 = T ∧ G z.1.2 ∧ Post a x z.1.2 ∧
      ∀ b, b ≠ a → (Pre b s → Pre b z.1.2) ∧ ∀ x', Post b x' s → Post b x' z.1.2) 1 0 (draw a) (run N key (act a) s T)) →
    ∀ s, G s → (∀ a, Pre a s) → Coupled (fun x z => z.1.1 = (fun a => rep a (x a)) ∧ z.2 = T ∧ G z.1.2 ∧ ∀ a, Post a (x a) z.1.2) 1 0
      (each n draw) (run N key (each n act) s T)
  | 0, _, _, _, _, _, _, _, s, g, _ => Coupled.pure ⟨funext fun a => a.elim0, rfl, g, fun a => a.elim0⟩
  | n + 1, act, draw, rep, G, Pre, Post, step, s, g, pre => by
    rw [each_succ, each_succ, run_bind]
    refine coupled_seq (step 0 s g (pre 0)) ?_
    rintro x ⟨⟨b, s'⟩, T'⟩ ⟨rfl, rfl, g', post, keep⟩
    have ih := each_steps (T := T') (fun i => act i.succ) (fun i => draw i.succ) (fun i => rep i.succ) (fun s => G s ∧ Post 0 x s)
      (fun i => Pre i.succ) (fun i => Post i.succ) (fun a s h pa => (step a.succ s h.1 pa).mono (fun x z e =>
        ⟨e.1, e.2.1, ⟨e.2.2.1, (e.2.2.2.2 0 (Fin.succ_ne_zero a).symm).2 _ h.2⟩, e.2.2.2.1,
          fun b hb => e.2.2.2.2 b.succ fun e => hb (Fin.succ_injective _ e)⟩) le_rfl le_rfl) s' ⟨g', post⟩
      fun a => (keep a.succ (Fin.succ_ne_zero a)).1 (pre a.succ)
    rw [run_bind]
    refine coupled_seq ih ?_
    rintro xs ⟨⟨bs, s''⟩, T''⟩ ⟨rfl, rfl, ⟨g'', p0⟩, ps⟩
    exact Coupled.pure ⟨funext fun a => by cases a using Fin.cases <;> rfl, rfl, g'', fun a => by
      cases a using Fin.cases with
      | zero => exact p0
      | succ a => exact ps a⟩
theorem forM_ofFn {Q ι : Type} {R : Q → Type} (f : ι → Prog Q R Unit) : ∀ (n : ℕ) (g : Fin n → ι),
    (List.ofFn g).forM f = (fun _ => ()) <$> each n fun i => f (g i)
  | 0, _ => rfl
  | n + 1, g => by
    rw [List.ofFn_succ, each_succ]
    simp only [_root_.map_bind, map_pure]
    refine congrArg (f (g 0) >>= ·) (funext fun _ => ?_)
    rw [forM_ofFn f n fun i => g i.succ, ← bind_pure_comp]
theorem forM_each {Q : Type} {R : Q → Type} (n : ℕ) (f : Fin n → Prog Q R Unit) : (List.finRange n).forM f = (fun _ => ()) <$> each n f := by
  rw [← List.ofFn_id]; exact forM_ofFn f n id

variable {W : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq} {T : Tab (ZV F C C')} {n : ℕ} {r : MoulinCores.Request p} {k : Public}
theorem step_act (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) (x : Act p) :
    Book.step C N (.act n x) W.book = W.book.act C N k.pk n r x := by simp only [Book.step, hk, hr]
theorem block_ok (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a b v}
    (h : (∀ l ∈ p.signers r.crew \ C, W.book.status l n ≠ .idle) ∧ r.New n (.block ((n, a), b)) ∧ .block ((n, a), b) ∉ W.book.made) :
    run (C' := C') N key (ideal' (.act n (.block a b v))) (W, V, y) T = (coreDraw v).map fun c => ((some (),
      { W with book := { W.book with made := insert (.block ((n, a), b)) W.book.made } }, { V with cores := update V.cores ((n, a), b) c }, y), T) := by
  rw [run, ideal_vault (x := .act n (.block a b v)) (W := W) (N := N) (z := .block ((n, a), b) v) (g := fun u => (some u, { W.book with made := insert (.block ((n, a), b)) W.book.made }))
    trivial (by rw [step_act hk hr, Book.act]; simp only [if_pos h, Functor.map_map]) rfl (fun _ => rfl), law_map, law_sample]
  simp only [Vault.answer, coreDraw, bind, pure, PMF.map_bind, PMF.pure_map]
  rfl
theorem block_no (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a b v}
    (h : ¬ (r.New n (.block ((n, a), b)) ∧ .block ((n, a), b) ∉ W.book.made)) :
    run (C := C) (C' := C') N key (ideal' (.act n (.block a b v))) (W, V, y) T = .pure ((none, W, V, y), T) := by
  rw [run, ideal_pure (x := .act n (.block a b v)) (W := W) (N := N) (r := none) (B := W.book) trivial
    (by rw [step_act hk hr, Book.act]; exact if_neg fun e => h e.2) rfl]
  rfl
theorem start_ok (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a}
    (h : (∀ l ∈ p.signers r.crew \ C, W.book.status l n ≠ .idle) ∧ r.program = .attempts ∧ a < r.size ∧ (n, a) ∉ W.book.started ∧
      W.book.tries < N.tries ∧ ∀ b, .block (r.blockAt n a b) ∈ W.book.made) :
    run (C' := C') N key (ideal' (.act n (.start a))) (W, V, y) T = (unif Dither).map fun U => ((some (),
      { W with book := { W.book with started := insert (n, a) W.book.started, tries := W.book.tries + 1 } },
      { V with tries := update V.tries (n, a) { plan := Enter.planOf C n r (W, V, y) a, dither := U } }, y), T) := by
  rw [run, ideal_vault (x := .act n (.start a)) (W := W) (N := N) (z := .start (n, a) (Enter.planOf C n r (W, V, y) a))
    (g := fun u => (some u, { W.book with started := insert (n, a) W.book.started, tries := W.book.tries + 1 }))
    trivial (by rw [step_act hk hr, Book.act]; simp only [if_pos h, Functor.map_map]; rfl) rfl (fun _ => rfl), law_map, law_sample]
  simp only [Vault.answer, bind, pure, PMF.map_bind, PMF.pure_map]
  rfl
theorem start_no (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a} (h : (n, a) ∈ W.book.started) :
    run (C := C) (C' := C') N key (ideal' (.act n (.start a))) (W, V, y) T = .pure ((none, W, V, y), T) := by
  rw [run, ideal_pure (x := .act n (.start a)) (W := W) (N := N) (r := none) (B := W.book) trivial
    (by rw [step_act hk hr, Book.act]; exact if_neg fun e => e.2.2.2.1 h) rfl]
  rfl
/-- The state after an entry with the noise `z` and the term `d`. -/
def entered (W : Desk F.rings) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (a : Name) (j : p.Party) (z : Pair) (d : Vec 6 Fq) :
    Wire.State (R := F.rings) :=
  let t := V.tries a
  ({ W with book := { W.book with entered := update W.book.entered a (insert j (W.book.entered a)) } },
    { V with tries := update V.tries a { t with entered := insert j t.entered, noise := t.noise + z, terms := t.terms + d } },
    update y a (update (y a) j (y a j + modq z.1)))
theorem enter_ok (hk : W.book.key = some k) (hr : W.book.requests[n]? = some r) {a j R}
    (h : W.book.status j n ≠ .idle ∧ (n, a) ∈ W.book.started ∧ j ∉ W.book.entered (n, a)) : let t := V.tries (n, a)
    run (C := C) (C' := C') N key (ideal' (.act n (.enter a j R 0))) (W, V, y) T =
      (Draws.law p (t.plan.split.share (V.nonces t.plan.nonce).x j)).bind fun z => (if insert j t.entered = t.plan.honest then
        PMF.pure (image key.1.2 (t.noise + z) + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms)
      else unif (Vec 6 Fq)).map fun d => ((some d, entered W V y (n, a) j z d), T) := by
  intro t
  rw [run, ideal_enter (W := W) (N := N)
    (g := fun u => (some u, { W.book with entered := update W.book.entered (n, a) (insert j (W.book.entered (n, a))) }))
    (by rw [step_act hk hr, Book.act]; simp only [if_pos h, Functor.map_map]), law_map, law_sample]
  simp only [Vault.sampled, bind, pure, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  have e (d : Vec 6 Fq) : noted y (n, a) j V (entered W V y (n, a) j z d).2.1 = (entered W V y (n, a) j z d).2.2 := by
    simp [noted, entered]
  split_ifs
  · simp only [PMF.pure_bind, PMF.pure_map]
    exact congrArg (fun u => PMF.pure ((_, _, _, u), T)) (e _)
  · simp only [PMF.map_bind, PMF.pure_map]
    exact congrArg _ (funext fun d => congrArg (fun u => PMF.pure ((_, _, _, u), T)) (e d))
end EnterWire

end MoulinCores.Run
