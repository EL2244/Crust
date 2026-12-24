import NunatakCores.Wire.All.Statement
import NunatakCores.Wire.Proof.Check
import NunatakCores.Entries.Proof.Top
/-! # The steps of a batch, run through acts of the game on messages -/
noncomputable section
namespace NunatakCores.Wire.All
open Classical Finset Function Common Common.KeyOnly Entries
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {e : Extra Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key}
variable {k : Γ.Party → R.Keys} {α β γ : Type} {n : ℕ} {B : Book p Γ} {s : Seen p} {V : Vault p} {L : Links p R}

variable (C' Q g key k) in
/-- The game of `Wire.Statement` under a fixed function for the hash. -/
abbrev wire := shown (p := p) (·.1.1) (moveOn Links.send Links.kept C' Q g key k)
theorem base_run (ok : Γ.Ok) (i : Inv Q g key B s V) (x : Call p Γ) :
    base Q g key x (B, s, V) = (run Q g key (Book.step Q x B) s V).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [base, whole, fixed_fmap, (i.step ok x).same.1]; rfl
/-- An act that sends nothing. -/
theorem wire_quiet (ok : Γ.Ok) (i : Inv Q g key B s V) {x : Call p Γ} (h : ¬ Wire.Finishes x) (q : ∀ B o, sends B x o = none) :
    lawWith (wire C' Q g key k) (ask x) ((B, s, V), L) =
      (run Q g key (Book.step Q x B) s V).map fun r => (((r.1.1, none), r.1.2), (r.1.2, r.2), L) := by
  rw [ask, lawWith_call]
  simp only [wire, shown, moveOn_other h, otherOn, q, Option.elim, PMF.pure_map, base_run ok i, PMF.bind_map, PMF.map_bind, comp_def]
  rfl

variable (C' Q g key k n B s V L) in
/-- The code runs through acts as it runs beside the functionality, and the book of the game ends as `bk` of the result. -/
def Sim (c : Adversary p α) (bk : α → Book p Γ) : Prop := lawWith (wire C' Q g key k) (c.via (toAct n)) ((B, s, V), L) =
  (run Q g key c s V).map fun r => (r.1, (bk r.1, r.2), L)
theorem Sim.pure {a : α} {bk : α → Book p Γ} (h : bk a = B) : Sim C' Q g key k n B s V L (pure a) bk := by
  rw [Sim, run_pure, PMF.pure_map, h]; rfl
theorem Sim.draw {l : PMF β} {c : β → Adversary p α} {bk : α → Book p Γ} (h : ∀ b, Sim C' Q g key k n B s V L (c b) bk) :
    Sim C' Q g key k n B s V L (sample l >>= c) bk := by
  rw [Sim, run_seq, run_sample, PMF.bind_map, PMF.map_bind]
  exact congrArg l.bind (funext h)
theorem Sim.map {c : Adversary p α} {f : α → β} {bk : β → Book p Γ} (h : Sim C' Q g key k n B s V L c (bk ∘ f)) :
    Sim C' Q g key k n B s V L (f <$> c) bk := by
  rw [Sim, via_map, lawWith_map, h, run_map, PMF.map_comp, PMF.map_comp]; rfl
theorem Sim.sample {l : PMF α} {bk : α → Book p Γ} (h : ∀ a, bk a = B) : Sim C' Q g key k n B s V L (sample l) bk :=
  Sim.draw (c := Pure.pure) fun a => .pure (h a)
theorem Sim.ite {P : Prop} {_ : Decidable P} {a b : Adversary p α} {bk : α → Book p Γ} (x : Sim C' Q g key k n B s V L a bk)
    (y : Sim C' Q g key k n B s V L b bk) : Sim C' Q g key k n B s V L (if P then a else b) bk := by split <;> assumption
/-- An act whose test guards one call of the functionality. -/
theorem Sim.ofAct (ok : Γ.Ok) (i : Inv Q g key B s V) {x : Act p Γ} (h : ¬ Wire.Finishes (.act n x)) (q : ∀ B o, sends B (.act n x) o = none)
    (y : Request p Γ → Ask p) (into : ∀ r, (y r).Shows → x.Shows) (back : ∀ r, Option x.Shows → (y r).Reply) (B' : Request p Γ → x.Shows → Book p Γ)
    (b1 : ∀ r o, back r (some (into r o)) = some o) (b0 : ∀ r, back r none = none)
    (t : ∀ r, toAct n (.inr (y r)) = (fun o => back r o.1.1) <$> ask (R := R) (.act n x)) {G : Request p Γ → Prop} {_ : ∀ r, Decidable (G r)}
    (form : ∀ pk r, B.act Q pk n r x = if G r then (·.elim (none, B) fun o => (some (into r o), B' r (into r o))) <$> vault (y r)
      else Pure.pure (none, B)) : Sim C' Q g key k n B s V L (act Q n x B) (·.2) := by
  obtain z | ⟨r, z⟩ : act Q n x B = Pure.pure (none, B) ∨
      ∃ r, act Q n x B = (·.elim (none, B) fun o => (some (into r o), B' r (into r o))) <$> vault (y r) := by
    simp only [act, Book.step]
    split
    next r _ _ => rw [form]; split_ifs; exacts [.inr ⟨r, rfl⟩, .inl rfl]
    next => exact .inl rfl
  · rw [z]; exact .pure rfl
  · have := wire_quiet (C' := C') (k := k) (L := L) ok i h q
    rw [show Book.step Q (.act n x) B = act Q n x B from rfl, z, run_map] at this
    rw [Sim, z, via_map, vault, via_call, t, lawWith_map, lawWith_map, this, run_map]
    simp only [PMF.map_comp, comp_def]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    obtain ⟨_ | o, r⟩ := r <;> simp only [Option.elim, b1, b0]

theorem sim_mimic (ok : Γ.Ok) (i : Inv Q g key B s V) (r A M W) (x : Step p Γ) (no : ∀ j ρ v, x ≠ .round j ρ v) :
    Sim C' Q g key k n B s V L (mimic e Q n r A M x (B, W)) (·.2.1) := by
  have nonce (j v rest) : Sim C' Q g key k n B s V L (act Q n (.nonce j v rest) B) (·.2) := .ofAct ok i id (fun _ o => by cases o <;> rfl)
    (fun _ => .nonce (n, j) v rest) (fun _ => id) (fun _ => id) (fun _ _ => { B with made := insert (.nonce (n, j)) B.made })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have enter (j T) : Sim C' Q g key k n B s V L (act Q n (.enter j T) B) (·.2) := .ofAct ok i id (fun _ o => by cases o <;> rfl)
    (fun r => .enter (n, j) (r.plan n j) T) (fun _ => id) (fun _ => id)
    (fun _ o => { B with entered := update B.entered (n, j) (some o.isNone), tries := B.tries + 1 })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have showN (m) : Sim C' Q g key k n B s V L (act Q n (.showNonce m) B) (·.2) := .ofAct ok i id (fun _ o => by cases o <;> rfl)
    (fun _ => .showNonce m) (fun _ => id) (fun _ => id) (fun _ _ => { B with shown := insert (.nonce m) B.shown })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have showB (m) : Sim C' Q g key k n B s V L (act Q n (.showBlock m) B) (·.2) := .ofAct ok i id (fun _ o => by cases o <;> rfl)
    (fun _ => .showBlock m) (fun _ => id) (fun _ => id) (fun _ _ => { B with shown := insert (.block m) B.shown })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have showA (j) : Sim C' Q g key k n B s V L (act Q n (.showAttempt j) B) (·.2) := .ofAct ok i id (fun _ o => by cases o <;> rfl)
    (fun _ => .spoil (n, j)) (fun _ => id) (fun _ => id) (fun r _ => { B with shown := B.shown ∪ {y | r.Names n j y} })
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have fetch {y alone} (h : Sim C' Q g key k n B s V L alone (·.1)) : Sim C' Q g key k n B s V L (fetch Q n r y alone (B, W)) (·.1) := by
    unfold Entries.fetch; split_ifs
    exacts [.pure rfl, .map (showA _), h]
  cases x with
  | round => exact absurd rfl (no _ _ _)
  | nonce => exact .draw fun _ => .map (nonce ..)
  | start => exact .map (.sample fun _ => rfl)
  | enter j l T g' =>
    refine .ite (.draw fun D => Sim.map (c := hidden Q n r A j _ (B, W)) (.ite (.map (.sample fun _ => rfl)) (enter ..)))
      (.draw fun _ => .draw fun _ => .pure rfl)
  | showNonce => exact .map (fetch (.map (showN _)))
  | showBlock => exact .map (fetch (.map (showB _)))
  | showDither => exact .map (.ite (.pure rfl) (.ite (.map (showA _)) (.map (.sample fun _ => rfl))))

variable (e Q) in
def outer : (x : Bytes ⊕ Move p R) → Entries.Notes p Γ × Book p Γ × Side p Γ →
    Wire.Player p R (Two (fun _ => Out) Move.Reply x × Entries.Notes p Γ × Book p Γ × Side p Γ)
  | .inl x, s => (·, s) <$> call (R := Two (fun _ => Out) Wire.Move.Shows) (.inl x)
  | .inr x, s => relay e Q x s
/-- A step of the reduction is the step of `Entries.relay`, and the book of the game follows. -/
theorem relay_step (ok : Γ.Ok) (i : Inv Q g key B s V) (x : Step p Γ) (N : Named R) (M W) :
    lawWith (wire C' Q g key k) (relay e Q (.step n x, N) (M, B, W)) ((B, s, V), L) =
      (run Q g key (Entries.relay e Q (.step n x) (M, B, W)) s V).map fun r => (((r.1.1, none), r.1.2), (r.1.2.2.1, r.2), L) := by
  by_cases no : ∀ j ρ v, x ≠ .round j ρ v
  · have : Sim C' Q g key k n B s V L (Entries.relay e Q (.step n x) (M, B, W)) (·.2.2.1) := by
      simp only [Entries.relay]; split
      exacts [.ite (.map (sim_mimic ok i _ _ _ _ x no)) (.pure rfl), .pure rfl]
    rw [relay, lawWith_seq, this, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    cases x <;> first | rfl | exact absurd rfl (no _ _ _)
  · push Not at no
    obtain ⟨j, ρ, v, rfl⟩ := no
    have form : ∃ o B', act Q n (.round j (M.turned (n, j) ρ) v) B = Pure.pure (o, B') ∧ (o = none → B' = B) := by
      simp only [act, Book.step]; split
      · simp only [Book.act]; split_ifs; exacts [⟨_, _, rfl, nofun⟩, ⟨_, _, rfl, fun _ => rfl⟩]
      · exact ⟨_, _, rfl, fun _ => rfl⟩
    obtain ⟨o, B', z, h⟩ := form
    have w := wire_quiet (C' := C') (k := k) (L := L) ok i (x := .act n (.round j (M.turned (n, j) ρ) v)) id fun _ o => by cases o <;> rfl
    rw [show Book.step Q (.act n _) B = act Q n _ B from rfl, z, run_pure, PMF.pure_map] at w
    simp only [relay, Entries.relay]
    split
    · split_ifs
      · simp only [mimic, z, map_pure, via_pure, pure_bind, run_pure, PMF.pure_map]
        cases o with
        | none => rw [h rfl]; rfl
        | some o => simp only [lawWith_map, w, PMF.pure_map]
      · simp only [via_pure, pure_bind, run_pure, PMF.pure_map]; rfl
    · simp only [via_pure, pure_bind, run_pure, PMF.pure_map]; rfl
end NunatakCores.Wire.All
