import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Kernel

/-! # A party takes a result: salts over a list of attempts, and the naming of points -/
noncomputable section
namespace RobustTables.Batch.Over.Collect
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {ε : ℝ}

/-! ## Salts -/
section Salts
variable {Z γ β : Type} {V : Z → Type} (S : Finset Name)
/-- The salt at a name. -/
def saltAt (σ : S → Salt) (a : Name) : Salt := if h : a ∈ S then σ ⟨a, h⟩ else 0
theorem mean_update {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (a : ι) (φ : (ι → β) → ℝ≥0∞) :
    mean (unif (ι → β)) φ = mean (unif β) fun b => mean (unif (ι → β)) fun m => φ (update m a b) := by
  let e : (ι → β) × β ≃ (ι → β) × β := ⟨fun x => (update x.1 a x.2, x.1 a), fun x => (update x.1 a x.2, x.1 a), fun x => by simp, fun x => by simp⟩
  have := mean_unif_equiv e fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  rw [mean_comm]
  simpa only [mean_const, e, Equiv.coe_fn_mk] using this.symm
/-- One salt for each name of a list without repeats is one uniform table of salts. -/
theorem fixed_salts (o : (z : Z) → V z) (f : Name → Prog Z V γ) (c : Name → Salt → γ) : ∀ l : List Name, l.Nodup → (∀ a ∈ l, a ∈ S) →
    (∀ a ∈ l, fixed o (f a) = (unif Salt).map (c a)) → fixed o (l.mapM f) = (unif (S → Salt)).map fun σ => l.map fun a => c a (saltAt S σ a)
  | [], _, _, _ => (PMF.map_const ..).symm
  | a :: l, nd, sub, hf => by
    have ha := sub a List.mem_cons_self
    have ih := fixed_salts o f c l nd.of_cons (fun b m => sub b (List.mem_cons_of_mem _ m)) fun b m => hf b (List.mem_cons_of_mem _ m)
    rw [List.mapM_cons, fixed_bind, hf a List.mem_cons_self]
    simp only [fixed_bind, ih, fixed_pure]
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map, mean_pure]
    rw [mean_update (⟨a, ha⟩ : S)]
    refine mean_congr _ fun s _ => mean_congr _ fun σ _ => congrArg φ ?_
    rw [List.map_cons, saltAt, dif_pos ha, update_self]
    refine congrArg _ (List.map_congr_left fun b m => congrArg _ ?_)
    unfold saltAt
    split_ifs
    · exact (update_of_ne (fun e => (List.nodup_cons.1 nd).1 (by cases e; exact m)) _ _).symm
    · rfl
theorem foldl_rows (c : Name → γ) (k : γ → Name) (v : γ → β) (e : ∀ a, k (c a) = a) (b : Name) : ∀ (l : List Name) (g : Name → β),
    (l.map c).foldl (fun g x => update g (k x) (v x)) g b = if b ∈ l then v (c b) else g b
  | [], g => by simp
  | a :: l, g => by
    rw [List.map_cons, List.foldl_cons, foldl_rows c k v e b l, e]
    by_cases h : b = a
    · subst h; simp
    · simp [h, update_of_ne h]
end Salts

variable {key : Key} {N : ℕ} (o : Ora Y) (j : p.Party) (S : Finset Name)
theorem fixed_forming (m : Mine F) (l : List Name) (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ S) : fixed o (forming key m j l) = (unif (S → Salt)).map fun σ =>
    l.map fun a => (a, saltAt S σ a, remade o j key.1.2 a (claimed {j} (m (some (.attempt a))) a 0 0 (o.keys a) j)) :=
  fixed_salts S o _ (fun a s => (a, s, remade o j key.1.2 a (claimed {j} (m (some (.attempt a))) a 0 0 (o.keys a) j))) l nd sub fun a _ => by
    simp only [claims, fixed_bind, fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_bind, fixed_remake, fixed_sample, fixed_pure]; rfl
/-- The Commit that a member forms at its lock. -/
def trueCommit (C' : Sets p.Party p.f) (key : Key) (G : Y.firm.Front) (V : Vault p) (a : Name) : Sent :=
  remade o j key.1.2 a (claimed C'.1 (G.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (o.keys a) j)
theorem fixed_lock (G : Y.firm.Front) (W V b) (h : G.MayLock C j b) (nd : (Y.firm.leaves b j).Nodup) (sub : ∀ a ∈ Y.firm.leaves b j, a ∈ S) :
    (fixed o (Firm.move C C'.1 N key (.lock j b) (G, W, V))).map (·.2) = (unif (S → Salt)).map fun σ =>
      ({ G.move j b .locked with
        formed := update G.formed j fun a => if a ∈ Y.firm.leaves b j then (saltAt S σ a, trueCommit o j C' key G V a) else G.formed j a }, W, V) := by
  rw [Firm.move, if_pos h, fixed_bind, fixed_salts S o _ (fun a s => ((a, s, trueCommit o j C' key G V a), o.early (.leaf a j s (trueCommit o j C' key G V a))))
    _ nd sub fun a _ => by
      rw [fixed_bind, truth, fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_bind, fixed_bind, fixed_remake, PMF.pure_bind, fixed_bind, fixed_sample]
      refine congrArg (PMF.bind _) (funext fun s => ?_)
      rw [fixed_bind, fixed_early, PMF.pure_bind, fixed_pure]; rfl, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  rw [comp, fixed_bind, fixed_early, PMF.pure_bind, fixed_pure, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext ?_ rfl)
  dsimp only
  congr 2
  funext a
  exact foldl_rows _ (fun x : (Name × Salt × Sent) × Dig => x.1.1) (·.1.2) (fun _ => rfl) a _ _

/-! ## Names -/
variable (rid : F.Dg) (T : Finset p.Party) (nm : F.Index → Item → Named F.R) (pts : Name → p.Party → Y.firm.Keys)
/-- The record has gained names of items under one batch, and nothing else. -/
structure Gained (G G' : Y.firm.Front) : Prop where
  same : G' = { G with names := G'.names, points := G'.points }
  key : G'.names none = G.names none
  old : ∀ y n, G.names (some y) = some n → G'.names (some y) = some n ∧ ∀ a, y = .attempt a → G'.points a = G.points a
  new : ∀ y n, G'.names (some y) = some n → G.names (some y) = some n ∨ ∃ a, Y.At rid T a y ∧ n = nm a y ∧ ∀ a', y = .attempt a' → G'.points a' = pts a'
variable {rid T nm pts}
theorem Gained.refl (G : Y.firm.Front) : Gained rid T nm pts G G := ⟨rfl, rfl, fun _ _ e => ⟨e, fun _ _ => rfl⟩, fun _ _ => .inl⟩
theorem Gained.trans {G G₁ G₂ : Y.firm.Front} (a : Gained rid T nm pts G G₁) (b : Gained rid T nm pts G₁ G₂) : Gained rid T nm pts G G₂ where
  same := by rw [b.same, a.same]
  key := b.key.trans a.key
  old y n e := ⟨(b.old y n (a.old y n e).1).1, fun x q => ((b.old y n (a.old y n e).1).2 x q).trans ((a.old y n e).2 x q)⟩
  new y n e := (b.new y n e).elim (fun e₁ => (a.new y n e₁).imp_right fun ⟨i, u, v, w⟩ => ⟨i, u, v, fun x q => ((b.old y n e₁).2 x q).trans (w x q)⟩) .inr
theorem gained_note (G : Y.firm.Front) {made : Set Item} {a y π} (u : Y.At rid T a y) (hy : y ∈ made) (hπ : ∀ a', y = .attempt a' → π = pts a') :
    Gained rid T nm pts G (G.note made (.name (some y) (nm a y) π)) ∧ (G.note made (.name (some y) (nm a y) π)).names (some y) ≠ none := by
  rw [Front.note]
  split_ifs with h
  · refine ⟨⟨rfl, update_of_ne (Option.some_ne_none y).symm (some (nm a y)) G.names, fun z n e => ?_, fun z n e => ?_⟩, by simp⟩
    · have ne : z ≠ y := fun q => by rw [q, h.1] at e; cases e
      exact ⟨(update_of_ne (by simpa using ne) _ _).trans e, fun x q => if_neg fun w => ne (q.trans (Option.some.inj w).symm)⟩
    · by_cases q : z = y
      · subst q
        exact .inr ⟨a, u, Option.some.inj (e.symm.trans (update_self ..)), fun x q => (if_pos (congrArg some q)).trans (hπ x q)⟩
      · exact .inl ((update_of_ne (by simpa using q) _ _).symm.trans e)
  · exact ⟨.refl G, fun e => h ⟨e, fun z q => Option.some.inj q ▸ hy⟩⟩
theorem Gained.keeps {G G' : Y.firm.Front} (a : Gained rid T nm pts G G') {y} (h : G.names (some y) ≠ none) : G'.names (some y) ≠ none := by
  obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [(a.old y n e).1]; nofun
theorem run_name (g : Fns Y E) (y m π) (G : Y.firm.Front) (W : Y.firm.Held) (V : Vault p) {β : Type} (k : Unit → Relay Y E β) :
    runR N g key (relay (.name y m π) >>= k) (G, W, V) = runR N g key (k ()) (G.note W.desk.book.made (.name y m π), W, V) := by
  rw [runR_bind, runR_relay, Firm.move, fixed_pure, PMF.pure_bind]
theorem run_names (g : Fns Y E) (s : Copy Y E) (q : Request F) (W : Y.firm.Held) (V : Vault p) (G : Y.firm.Front)
    (made : ∀ a y, Y.At rid q.crew a y → y ∈ W.desk.book.made) (rep : ∀ a, s.replies (Y.name rid q.crew a) = (V.nonces (Y.name rid q.crew a)).reply) :
    ∃ G', runR N g key (s.names X rid q) (G, W, V) = .pure ((), G', W, V) ∧ Gained rid q.crew (namedFor (s.known rid (q.program (X.layout q)))
      ((((s.func.records rid).bind (·.first)).map (·.2)).getD 0) (s.home.fixed.getD 0).1 V) (s.home.fixed.getD 0).2 G G' ∧
      ∀ a y, Y.At rid q.crew a y → G'.names (some y) ≠ none := by
  set nm := namedFor (s.known rid (q.program (X.layout q))) ((((s.func.records rid).bind (·.first)).map (·.2)).getD 0) (s.home.fixed.getD 0).1 V
  set pts := (s.home.fixed.getD 0).2
  let one (a : F.Index) : Relay Y E Unit := do
    relay (.name (some (.attempt (Y.name rid q.crew a))) (nm a (.attempt (Y.name rid q.crew a))) (pts (Y.name rid q.crew a)))
    relay (.name (some (.kit (Y.name rid q.crew a))) (nm a (.kit (Y.name rid q.crew a))) 0)
    relay (.name (some (.coin (Y.name rid q.crew a))) (nm a (.coin (Y.name rid q.crew a))) 0)
  have e : s.names X rid q = (List.finRange F.most).forM one := by
    refine congrArg (List.forM _) (funext fun a => ?_)
    dsimp only
    rw [rep]; rfl
  have all (l : List F.Index) : ∀ G, ∃ G', runR N g key (l.forM one) (G, W, V) = .pure ((), G', W, V) ∧ Gained rid q.crew nm pts G G' ∧
      ∀ a ∈ l, ∀ y, Y.At rid q.crew a y → G'.names (some y) ≠ none := by
    induction l with
    | nil => exact fun G => ⟨G, rfl, .refl G, nofun⟩
    | cons a l ih =>
      intro G
      obtain ⟨a₁, b₁⟩ := gained_note (nm := nm) (pts := pts) G (a := a) (π := pts (Y.name rid q.crew a)) (.inl rfl) (made a _ (.inl rfl))
        fun _ h => by cases h; rfl
      obtain ⟨a₂, b₂⟩ := gained_note (nm := nm) (pts := pts) _ (a := a) (π := 0) (.inr (.inl rfl)) (made a _ (.inr (.inl rfl))) nofun
      obtain ⟨a₃, b₃⟩ := gained_note (nm := nm) (pts := pts) _ (a := a) (π := 0) (.inr (.inr rfl)) (made a _ (.inr (.inr rfl))) nofun
      obtain ⟨G', r, a₄, b₄⟩ := ih _
      refine ⟨G', ?_, a₁.trans (a₂.trans (a₃.trans a₄)), fun i hi y u => ?_⟩
      · rw [List.forM, ← r]
        simp only [one, bind_assoc]
        rw [run_name, run_name, run_name]
      · rcases List.mem_cons.1 hi with rfl | hi
        · rcases u with rfl | rfl | rfl
          exacts [a₄.keeps (a₃.keeps (a₂.keeps b₁)), a₄.keeps (a₃.keeps b₂), a₄.keeps b₃]
        · exact b₄ i hi y u
  obtain ⟨G', r, a, b⟩ := all (List.finRange F.most) G
  exact ⟨G', e ▸ r, a, fun i => b i (List.mem_finRange i)⟩

end RobustTables.Batch.Over.Collect
