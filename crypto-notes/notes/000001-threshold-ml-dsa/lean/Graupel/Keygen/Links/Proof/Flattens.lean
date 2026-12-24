import Graupel.Keygen.Links.Proof.LaysBase
/-! # The layer over the ideal parts is the last store

A map sends each state of the last store to a state of the layer and of the six parts, and it commutes with each call. -/
noncomputable section
namespace Graupel.Keygen.Links.Laying
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided (Bits shareBits)
open MoulinUnaided.EngineWire (value value_some_r value_none_r)
open Common.Channels (win Cp)
open scoped ENNReal
open Common.Channels (peek peek_some peek_none lawWith_lookup)
variable {Λ : Tools} (N : ℕ) (C : Finset Party) (v : Early)

abbrev Ideals (Λ : Tools) := Six Λ (Named.Ideal Party (Λ.KeyName × Λ.Hist) Padded) (Prints.Ideal Digest Party Digest Digest Bits)
  (Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)) × (Class → Prop))
abbrev ideals : Hosting (Piece.Ans Λ) (Ideals Λ) := parts false false (Named.ideal (honest N C)) Prints.ideal (Plant.planted v)
def lay (m : Mid Λ) : Lay Λ := ⟨m.t.names, m.t.keys, fun i => (m.vowed i).map (·.2.2.1)⟩
def padsOf (m : Mid Λ) : Named.Ideal Party (Λ.KeyName × Λ.Hist) Padded :=
  ⟨fun ι j => (m.t.said ι j).map fun y k => (y.1 k, y.2), m.fixed, m.more, m.shown⟩
def vowsOf (m : Mid Λ) : Vows.State Digest Party Digest Digest Bits :=
  (m.t.com, fun i => (m.vowed i).map fun y => (y.1, y.2.1, none, y.2.2.2))
def six (o : Answers) (m : Mid Λ) : Ideals Λ := (o, m.t.tags, padsOf m, vowsOf m, ⟨m.t.prints, m.t.pads, m.lost⟩, m.read, m.used)
theorem peek_eq {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) : peek T x = value (unif Y) T x := by
  cases h : T x with
  | none => rw [value_none_r _ h, peek_none h]
  | some y => rw [value_some_r _ h, peek_some h]
theorem map_update {A B D : Type} [DecidableEq A] (f : B → D) (g : A → Option B) (a : A) (b : B) :
    (fun i => (update g a (some b) i).map f) = update (fun i => (g i).map f) a (some (f b)) :=
  comp_update (Option.map f) g a (some b)
variable (o : Answers) (m : Mid Λ)
theorem law_fix (i ι h x) : lawWith (ideals N C v) (padding (.fix ι i (fun j => (m.t.names i j, h)) x)) (six o m) =
    (m.fix N C i ι h x).map fun m' => (0, six o m') := by
  have e : (padsOf m).Split (honest N C) ι i (fun j => (m.t.names i j, h)) ↔ m.t.Split N C i ι h := by
    simp [Named.Ideal.Split, Tables.Split, padsOf]
  rw [six, law_padding, Named.ideal, Mid.fix, e]
  by_cases c : i ∈ honest N C ∧ m.fixed ι i = none
  · rw [if_pos c, if_pos (show _ ∧ (padsOf m).fixed ι i = none from c), PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun u => ?_)
    simp only [comp_apply, six, padsOf, vowsOf, Prod.mk.injEq, true_and, and_true, Named.Ideal.mk.injEq]
    funext ι' j
    by_cases c1 : ι' = ι
    · subst c1; by_cases c2 : j = i
      · subst c2; simp
      · simp [update_of_ne c2]
    · simp [update_of_ne c1]
  · rw [if_neg c, if_neg (show ¬ (_ ∧ (padsOf m).fixed ι i = none) from c), PMF.pure_map, PMF.pure_map]; rfl
theorem fix_keeps {i ι h x} : ∀ m' ∈ (m.fix N C i ι h x).support, m'.t.names = m.t.names ∧ m'.t.keys = m.t.keys ∧ m'.vowed = m.vowed := by
  intro m' hm
  unfold Mid.fix at hm
  by_cases c : i ∈ honest N C ∧ m.fixed ι i = none
  · rw [if_pos c] at hm; obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg c] at hm; cases (PMF.mem_support_pure_iff ..).1 hm; exact ⟨rfl, rfl, rfl⟩
theorem law_reveal (i ι) : lawWith (ideals N C v) (padding (.reveal ι i)) (six o m) =
    (m.reveal N C i ι).map fun r => (r.1, six o r.2) := by
  rw [six, law_padding, Named.ideal, Mid.reveal]
  by_cases c : m.fixed ι i = none
  · rw [if_pos c, if_pos (show (padsOf m).fixed ι i = none from c), PMF.pure_map, PMF.pure_map]; rfl
  · rw [if_neg c, if_neg (show ¬ (padsOf m).fixed ι i = none from c), show (padsOf m).shown ι i = m.shown ι i from rfl]
    cases m.shown ι i with
    | some y => rw [PMF.pure_map, PMF.pure_map]; rfl
    | none => rw [PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map _) (ite_congr rfl (fun _ => rfl) fun _ => rfl)
theorem reveal_keeps {i ι} : ∀ r ∈ (m.reveal N C i ι).support, r.2.t = m.t ∧ r.2.vowed = m.vowed := by
  intro r hr
  unfold Mid.reveal at hr
  split_ifs at hr <;> try split at hr
  all_goals first
    | (cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, rfl⟩)
    | (obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, rfl⟩)
theorem law_draw {β : Type} (c : Read Λ) (f : Tools.Secret.Ans Λ c.x → β) :
    lawWith (ideals N C v) ((f ·, lay m) <$> readingAt c) (six o m) =
      ((m.draw v c).map fun r => (f r.1, r.2)).map fun r => ((r.1, lay r.2), six o r.2) := by
  rw [lawWith_map, six, law_reading, Mid.draw, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem law_stream {β : Type} (i j x c) (f : Lines → β) :
    lawWith (ideals N C v) ((f ·, lay m) <$> (lay m).stream C i j x c) (six o m) =
      ((m.stream C v i j x c).map fun r => (f r.1, r.2)).map fun r => ((r.1, lay r.2), six o r.2) := by
  unfold Lay.stream Mid.stream
  split_ifs
  · rw [lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
  · exact law_draw N C v o m ⟨.inl _, c⟩ f
/-- Each call commutes with the map of states. -/
theorem law_answer (x : Prim Λ) : lawWith (ideals N C v) (Lay.answer N C true (.inr x) (lay m)) (six o m) =
    (Mid.answer N C v x m).map fun r => ((r.1, lay r.2), six o r.2) := by
  cases x with
  | link i names keys =>
    simp only [Lay.answer, Mid.answer, Mid.tables, Tables.answer, lawWith_pure, PMF.pure_map]; rfl
  | pad i ι h x =>
    rw [Lay.answer, Mid.answer, lawWith_seq, show (lay m).names = m.t.names from rfl, law_fix, PMF.bind_map, PMF.map_bind]
    refine bind_congr_support _ fun m' hm => ?_
    obtain ⟨h1, h2, h3⟩ := fix_keeps N C m m' hm
    rw [comp_apply, lawWith_map, law_reveal, PMF.map_comp, PMF.map_comp, PMF.map, PMF.map]
    refine bind_congr_support _ fun r hr => ?_
    obtain ⟨h4, h5⟩ := reveal_keeps N C m' r hr
    simp only [comp_apply, lay, h1, h2, h3, h4, h5]; rfl
  | tag i j e h =>
    simp only [Lay.answer, Mid.answer, Mid.tables, Tables.answer]
    split_ifs
    · simp only [lawWith_map, lawWith_pure, PMF.pure_map]; rfl
    · refine (map_tagging _ _ _ _ _ _ _ _ _ _ _ (.make _) (·, lay m)).trans ?_
      simp only [lawWith_map, lawWith_lookup, peek_eq, PMF.map_comp]; rfl
  | test i j e h t =>
    simp only [Lay.answer, Mid.answer, Mid.tables, Tables.answer]
    split_ifs
    · cases e
      case vow c =>
        refine (congrArg (lawWith _ · _) (Functor.map_map ..)).trans ((map_printing _ _ _ _ _ _ _ _ _ _ _ (.peek _) _).trans ?_)
        simp only [lawWith_map, lawWith_lookup, peek_eq, Prints.ideal, PMF.map_comp]; rfl
      all_goals simp only [lawWith_map, lawWith_pure, PMF.pure_map]; rfl
    · refine (map_tagging _ _ _ _ _ _ _ _ _ _ _ (.test _ _) (·, lay m)).trans ?_
      simp only [lawWith_pure, PMF.pure_map, MoulinUnaided.EngineWire.Tags.host, Bool.false_eq_true, if_false]; rfl
  | point i j sends h =>
    cases sends
    exacts [law_stream N C v o m i j _ _ (·.2.1), law_stream N C v o m i j _ _ (·.2.1)]
  | encrypt i j h x => exact law_stream N C v o m i j _ _ (x + ·.2.1)
  | decrypt i j h c => exact law_stream N C v o m i j _ _ (c - ·.2.1)
  | stored i j s => exact law_stream N C v o m i j _ _ (·.2.2)
  | masks i s => exact law_draw N C v o m ⟨.inr (.masks s i), _⟩ (·.1)
  | errors i h => exact law_draw N C v o m ⟨.inr (.errors h.1 i h), _⟩ (·.2.1)
  | coinKey i h x => exact law_draw N C v o m ⟨.inr (.coinKey i h x), _⟩ (·.2.2.2)
  | vow i h x =>
    rw [Lay.answer, Mid.answer, show (lay m).vowed i = (m.vowed i).map (·.2.2.1) from rfl]
    cases e : m.vowed i with
    | some y =>
      have : (vowsOf m).2 i = some (y.1, y.2.1, none, y.2.2.2) := by simp [vowsOf, e]
      rw [if_pos (by simp)]
      refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.vow ..) (·, lay m)).trans ?_
      simp only [Vows.host, this, PMF.pure_map]; rfl
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false, if_true, pure_bind]
      rw [lawWith_seq, show (lay m).names = m.t.names from rfl, law_fix, PMF.bind_map, PMF.map_bind]
      refine bind_congr_support _ fun m' hm => ?_
      obtain ⟨h1, h2, h3⟩ := fix_keeps N C m m' hm
      have : (vowsOf m').2 i = none := by simp [vowsOf, h3, e]
      refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.vow ..) _).trans ?_
      simp only [Vows.host, this, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun c => ?_)
      simp only [comp_apply, six, lay, vowsOf, padsOf, map_update, h1, h2, h3]; congr!
  | reveal i =>
    rw [Lay.answer, Mid.answer, show (lay m).vowed i = (m.vowed i).map (·.2.2.1) from rfl]
    rcases e : m.vowed i with _ | ⟨s, c, z, r⟩
    · simp only [Option.map_none, lawWith_pure, PMF.pure_map]
    simp only [Option.map_some]
    rw [lawWith_seq, law_reveal, PMF.bind_map, PMF.map_bind]
    refine bind_congr_support _ fun y hy => ?_
    obtain ⟨h1, h2⟩ := reveal_keeps N C m y hy
    have : (vowsOf y.2).2 i = some (s, c, none, r) := by simp [vowsOf, h2, e]
    refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.reveal ..) (·, lay m)).trans ?_
    cases r <;> simp only [Vows.host, this, PMF.map_comp, PMF.pure_map]
    · refine congrArg (PMF.map · _) (funext fun r => ?_)
      have : update (fun i => (m.vowed i).map (·.2.2.1)) i (some z) = fun i => (m.vowed i).map (·.2.2.1) := by
        rw [update_eq_self_iff, e]; rfl
      simp only [comp_apply, six, lay, vowsOf, padsOf, map_update, h1, h2, this]; congr!
    · simp only [six, lay, h1, h2]
  | G x =>
    simp only [Lay.answer, Mid.answer, Mid.tables, Tables.answer]
    split_ifs with c
    · refine (map_printing _ _ _ _ _ _ _ _ _ _ _ (.G _) (·, lay m)).trans ?_
      simp only [lawWith_seq, lawWith_pure, lawWith_lookup, peek_eq, Prints.ideal, PMF.map_bind,
        PMF.bind_map, PMF.map_comp, c, true_and, comp_def, PMF.pure_map]
      rfl
    · refine (map_vowing _ _ _ _ _ _ _ _ _ _ _ (.G _) (·, lay m)).trans ?_
      simp only [lawWith_map, lawWith_lookup, peek_eq, Vows.host, PMF.map_comp, c, false_and, or_false]
      rfl
theorem _root_.Graupel.Keygen.Links.flattens : Flattens := fun Λ N C v Z => by
  have := lawWith_abs (h := both (ro dist) (Mid.answer N C v)) (h' := under (ideals N C v) (Lay.answer N C true))
    (fun s : Answers × Mid Λ => (lay s.2, six s.1 s.2)) (fun x s => ?_) Z (fun _ => none, .init v)
  · rw [idealParts, worth_laid _ _ _ _ _ _ _ _ N C true (·.lost) fun _ => rfl, lastStore]
    exact (congrArg (mean · _) this.symm).le.trans (mean_map ..).le
  rcases x with z | x
  · rw [under, six, law_oracle, both, PMF.map_comp, PMF.map_comp]; rfl
  · rw [under, law_answer, both, PMF.map_comp, PMF.map_comp]; rfl
end Graupel.Keygen.Links.Laying
