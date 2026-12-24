import Refine.Gyre.Proof.RawBlock
import Gyre.Party.Many.Proof.SeedTop
import Gyre.Party.Bridge.Proof.Top
import Gyre.Party.Bridge.Proof.Seeded
/-! # The game on bytes is the game on a table -/
noncomputable section
namespace Refine.Gyre.Raw
open Common Classical Function
open _root_.Gyre _root_.Gyre.Party.Many
open Party (Label Input Table)
open Party.Seeds (closed_bind closed_serve)
open Keyed.Typed (fixedly lazily asideLazily)
open Circuit (nth)
open scoped ENNReal
variable {p : Engine.Setup} {α σ : Type}

/-- The values of a table inside all blocks. -/
def fill (g : Table) (t : Oracle) : Oracle := fun x => if h : ∃ l, tag l = x.1 then fit (mend h.choose (g (h.choose, x.2)) (t x).1) (t x) else t x
theorem fill_tag (g t l x) : (fill g t (tag l, x)).1 = mend l (g (l, x)) (t (tag l, x)).1 := by
  have h : ∃ l', tag l' = (tag l, x).1 := ⟨l, rfl⟩
  have e : h.choose = l := tag_inj h.choose_spec
  rw [fill, dif_pos h]
  generalize h.choose = l' at e; subst e
  rw [fit, dif_pos (full_mend _ _ _ (t (tag l', x)).2)]
theorem read_fill (g t) : read (fill g t) = g := funext fun ⟨l, x⟩ => by
  rw [read]; dsimp only; rw [fill_tag]; exact out_mend _ _ _ (t (tag l, x)).2
theorem fill_fill (g t) : fill (read t) (fill g t) = t := funext fun ⟨s, x⟩ => by
  by_cases h : ∃ l, tag l = s
  · obtain ⟨l, rfl⟩ := h
    exact Subtype.ext (by rw [fill_tag, fill_tag]; exact mend_mend ..)
  · rw [fill, dif_neg h, fill, dif_neg h]
/-- A uniform oracle with its table is a uniform table inside a uniform oracle. -/
theorem swap (F : Table → Oracle → ℝ≥0∞) :
    mean (unif Oracle) (fun r => F (read r) r) = mean (unif Table) fun g => mean (unif Oracle) fun t => F g (fill g t) := by
  let φ : Table × Oracle → Table × Oracle := fun x => (read x.2, fill x.1 x.2)
  have inv : Involutive φ := fun x => Prod.ext (read_fill ..) (fill_fill ..)
  have pair (G : Table × Oracle → ℝ≥0∞) : mean (unif (Table × Oracle)) G = mean (unif Table) fun g => mean (unif Oracle) fun t => G (g, t) := by
    rw [unif_prod, mean_bind]; simp only [mean_map]
  have := Party.Bridge.mean_equiv' inv.toPerm fun x => F (read x.2) x.2
  rw [pair, pair] at this
  rw [← mean_const (unif Table) (mean (unif Oracle) fun r => F (read r) r), ← this]
  simp only [Involutive.coe_toPerm, φ, read_fill]
/-- Under a host that answers the hash from `g`, the relay gives the filled oracle. -/
theorem relays {g t} {h : (x : Move p) → σ → PMF (x.Reply × σ)} (hash : ∀ x s, h (.hash x) s = .pure (g x, s))
    (c : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α) (s : σ) :
    lawWith (fixedly (fill g t) h) c s = lawWith (fixedly t h) (c.via relay) s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, lawWith, ih]
  | ask x k ih =>
    rw [Prog.via, Common.lawWith_bind, lawWith]
    simp only [ih]
    congr 1
    rcases x with x | x
    · simp [relay, call, lawWith]; rfl
    · simp only [relay, fixedly, fill]
      show _ = lawWith _ (Prog.bind _ _) s
      rw [Common.lawWith_bind]
      simp only [call, lawWith, fixedly, PMF.pure_bind]
      split
      · rw [Common.lawWith_map]; simp only [lawWith, fixedly, hash, PMF.pure_bind, PMF.pure_map]
      · rfl
theorem runs {g} {h : (x : Move p) → σ → PMF (x.Reply × σ)} (hash : ∀ x s, h (.hash x) s = .pure (g x, s))
    (c : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    (mean (unif Oracle) fun t => mean (lawWith (fixedly (fill g t) h) c s) φ) =
      mean (lawWith h (aside (fun x => unif (Reply x)) (c.via relay)) s) φ := by
  have : Party.Bridge.Width := ⟨false⟩
  simp only [relays hash]
  rw [asideLazily, mean_map]
  exact Party.Bridge.whole_lazily (V := Reply) h _ s (fun _ => none) φ
theorem reads : Reads := by
  intro p κ K machine wide X b NG N 𝒜
  let W (g : Table) (ids : Fin p.N → Party.Seed) (y : (Bytes × Bytes × Bytes) × State p (machine g).σ (machine g).Held) : ℝ≥0∞ :=
    ind (∃ h ∈ y.2.disk.find? fun x => ((machine g).sharing x.held).name = y.1.1, let k := (machine g).sharing h.held
      Fips204.verifyInternal Fips204.ml65 X b (Fips204.pkOf false ((k.rho, Fips204.matrixOf X.G b k.rho), k.t)).1 y.1.2.1 y.1.2.2 = some true ∧
        y.2.Open κ ids (Party.oracles κ g) (machine g).sharing (machine g).log NG N h y.1.2.1)
  let A (g : Table) ids links := fun x u => Env.closed.law (answer (p := p) κ K ids g (machine g) links wide x u)
  have left : game p κ K machine wide X b NG N 𝒜 = (mean (unif Oracle) fun r => mean (unif (Fin p.N → Party.Seed)) fun ids =>
      mean (unif (Fin K → Party.Seed)) fun links => mean (lawWith (fixedly r (A (read r) ids links)) (𝒜 (keys κ ids)) ⟨[], [], [], [], [], []⟩) (W (read r) ids)).toReal := by
    unfold game Env.Pr; rw [← mean_ind_true]
    simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
    refine congrArg _ (mean_congr _ fun r _ => mean_congr _ fun ids _ => mean_congr _ fun links _ => ?_)
    rw [show (fun x u => Env.closed.law (host r (answer κ K ids (read r) (machine (read r)) links wide) x u)) = fixedly r (A (read r) ids links) from
      funext₂ fun x u => by cases x <;> first | rfl | exact Env.law_pure ..]
    refine mean_congr _ fun ⟨⟨called, m, sig⟩, s⟩ _ => ?_
    simp only [W]
    cases s.disk.find? fun x => ((machine (read r)).sharing x.held).name = called <;> simp [Env.law_pure]
  have right : onBytes p κ K machine wide X b NG N (plain 𝒜) = (mean (unif Table) fun g => mean (unif (Fin p.N → Party.Seed)) fun ids =>
      mean (unif (Fin K → Party.Seed)) fun links => mean (lawWith (A g ids links) (plain 𝒜 (keys κ ids)) ⟨[], [], [], [], [], []⟩) (W g ids)).toReal := by
    unfold onBytes Env.Pr; rw [← mean_ind_true]
    simp only [Env.law_sample_seq, closed_bind, closed_serve, mean_bind]
    refine congrArg _ (mean_congr _ fun g _ => mean_congr _ fun ids _ => mean_congr _ fun links _ => mean_congr _ fun ⟨⟨called, m, sig⟩, s⟩ _ => ?_)
    simp only [W]
    cases s.disk.find? fun x => ((machine g).sharing x.held).name = called <;> simp [Env.law_pure]
  rw [left, right, swap fun g r => mean (unif (Fin p.N → Party.Seed)) fun ids => mean (unif (Fin K → Party.Seed)) fun links =>
    mean (lawWith (fixedly r (A g ids links)) (𝒜 (keys κ ids)) ⟨[], [], [], [], [], []⟩) (W g ids)]
  refine congrArg _ (mean_congr _ fun g _ => ?_)
  rw [mean_comm]; refine mean_congr _ fun ids _ => ?_
  rw [mean_comm]; refine mean_congr _ fun links _ => ?_
  exact runs (fun _ _ => Env.law_pure ..) _ _ _
/-- The adversary on a table from a state of its private oracle, with a map on the result. -/
def go {β : Type} (f : α → β) (c : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α) (T : (x : Point) → Option (Reply x)) : Prog (Move p) Move.Reply β :=
  f <$> (Prod.fst <$> (c.via relay).serve (keeps fun x => unif (Reply x)) T)
theorem go_raw {β : Type} {f : α → β} {Φ Ψ : Prog (Move p) Move.Reply β → Prop} (draw : ∀ (γ : Type) (l : PMF γ) k, (∀ b, Ψ (k b)) → Ψ (.draw l k))
    (hash : ∀ y k, (∀ r, Φ (k r)) → Ψ (.ask (.hash y) k)) (less : ∀ c, Φ c → Ψ c) {x k T} (h : ∀ r T, Φ (go f (k r) T)) : Ψ (go f (.ask (.inr x) k) T) := by
  have rest (t : Reply x) (T') : Ψ (f <$> (Prod.fst <$> (Prog.bind (if h : ∃ l, tag l = x.1 then (fun (v : h.choose.Out) => fit (mend h.choose v t.1) t) <$>
      call (R := Two Move.Reply Reply) (Sum.inl (Move.hash (h.choose, x.2))) else pure t) fun r => (k r).via relay).serve (keeps fun x => unif (Reply x)) T')) := by
    split
    · exact hash _ _ fun r => h _ _
    · exact less _ (h _ _)
  show Ψ (f <$> (Prod.fst <$> Prog.bind (keeps (V := Move.Reply) (fun x => unif (Reply x)) (.inr x) T) _))
  simp only [keeps]
  split
  · exact rest _ _
  · exact draw _ _ _ fun _ => rest _ _
theorem go_calls {β : Type} {f : α → β} {o : Move p ⊕ Point → Bool} {o' : Move p → Bool} (same : ∀ x, o' x = o (.inl x)) (raw : ∀ x y, o' (.hash y) = o (.inr x))
    {c : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α} : ∀ {T n}, c.Calls o n → (go f c T).Calls o' n := by
  induction c with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h b => ih b (h b)
  | ask x k ih =>
    intro T n h
    rcases x with x | x
    · exact ⟨same x ▸ h.1, fun r => same x ▸ ih r (h.2 r)⟩
    · exact go_raw (Φ := (·.Calls o' (n - (o (.inr x)).toNat))) (Ψ := (·.Calls o' n)) (fun _ _ _ => id) (fun y _ g => ⟨raw x y ▸ h.1, fun r => raw x y ▸ g r⟩)
        (fun _ g => g.mono (Nat.sub_le ..)) fun r _ => ih r (h.2 r)
theorem go_frames {β : Type} {f : α → β} {w} {c : Prog (Move p ⊕ Point) (Two Move.Reply Reply) α} : ∀ {T n}, Frames w c n → Party.Many.Frames w (go f c T) n := by
  induction c with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h b => ih b (h b)
  | ask x k ih =>
    intro T n h
    rcases x with x | x
    · cases x <;> first | exact fun r => ih r (h r) | exact ⟨h.1, fun r => ih r (h.2 r)⟩
    · exact go_raw (Φ := (Party.Many.Frames w · n)) (Ψ := (Party.Many.Frames w · n)) (fun _ _ _ => id) (fun _ _ => id) (fun _ => id) fun r _ => ih r (h r)
theorem counts : Counts := fun _ _ _ _ _ _ h k =>
  ⟨go_calls (fun x => by cases x <;> rfl) (fun _ _ => rfl) (h k).1, go_calls (fun x => by cases x <;> rfl) (fun _ _ => rfl) (h k).2.1,
    go_frames (h k).2.2.1, go_frames (h k).2.2.2⟩
end Refine.Gyre.Raw
