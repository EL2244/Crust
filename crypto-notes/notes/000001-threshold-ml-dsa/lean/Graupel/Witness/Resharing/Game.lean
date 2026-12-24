import Graupel.Proof.Top.LiveTop
import Graupel.Witness.Resharing.Alg
import Graupel.Witness.Resharing.MoveSpec
import Graupel.Witness.Resharing.Step
open Common.Hop
/-! # Graupel across resharing: the set-up, single moves and rounds of the game, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
  {g : (z : Oracles) → z.Ans} {α β : Type}
attribute [local irreducible] rings
instance : ∀ z : Oracles, Countable z.Ans := by rintro (_ | _) <;> infer_instance

/-! ## The set-up -/
/-- Each machine opens the capsules to its key, and both ends of a pair of committee 0 hold one key. -/
def Matched (k : Rings L kem) : Prop := (∀ s c, kem.decaps (k.2 s).dk (kem.encaps (k.1 s) c).1 = (kem.encaps (k.1 s) c).2) ∧
  ∀ i j, (k.2 (0, i)).held j = (k.2 (0, j)).held i
attribute [local irreducible] each in
theorem sure_rings (h : Opened kem) : Sure g ((rings L kem).via (·.elim)) Matched := by
  refine Sure.via (g := fun e => e.elim) (fun e => e.elim) ?_
  have one : Sure (V := Nothing) (fun e => e.elim) (sample kem.keygen) (· ∈ kem.keygen.support) := fun _ m => m
  have all := sure_each fun _ : L.Place => sure_each fun _ : Party => one
  unfold rings
  exact all.bind fun k m _ _ K _ => ⟨fun s => h _ (m s.1 s.2), fun i j => by simp only [if_true, min_comm i j, max_comm i j]⟩
theorem sure_dealer : Sure g dealer fun κ => ∃ s, Opens κ.table.pk s :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
variable (F C moment) in
/-- The game after the keys of the machines and of the dealer were drawn. -/
def rest (win : Goal (scheme F) α) (A : Threshold.Adversary (scheme F) α) (k : Rings L kem) (κ : Keys) :
    Prog Oracles Oracles.Ans Prop := sample (unif _) >>= fun a =>
  (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (model F).answer
    (start F C k κ a) >>= fun y => win y.1 y.2
theorem game_eq (win : Goal (scheme F) α) (A) : (model F).game C win A =
    (rings L kem).via (·.elim) >>= fun k => dealer >>= rest F C win A k := by
  have e : (dealt L).via (fun z => call (Sum.inl z)) =
      dealer >>= fun κ => sample (unif _) >>= fun a => (pure (κ.table, shares κ a) : Prog Oracles Oracles.Ans _) :=
    Hop.via_bind ..
  have e' : (scheme F).setup = (rings L kem).via (·.elim) >>= fun k => (dealt L).via (fun z => call (Sum.inl z)) >>= fun d =>
      pure ((d.1, k.1), fun s => (cores F k.1 d.1 d.2 s, k.2 s, k.1), ()) := rfl
  simp only [Model.game, Model.play, e', e, LawfulMonad.bind_assoc, pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun k => (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ =>
    (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => rfl))))
variable (g moment) in
def Plays (p : Player F α) (w : Conf F) (P : α × Conf F → Prop) : Prop := Sure g (p.serve (model F).answer w) P
theorem sure_rest {win : Goal (scheme F) α} {A k κ} {P : Prop → Prop}
    (h : ∀ a y, Plays g (A ((κ.table, k.1), y)) (start F C k κ a) fun r => Sure g (win r.1 r.2) P) :
    Sure g (rest F C win A k κ) P := fun a _ => by exact (sure_bind (p := (A _).serve _ _)).2 (h a _)
theorem sure_game {win : Goal (scheme F) α} {A} {P : Prop → Prop} (opened : Opened kem) (h : ∀ k (κ : Keys) a y, Matched k →
      (∃ s, Opens κ.table.pk s) → Plays g (A ((κ.table, k.1), y)) (start F C k κ a) fun r => Sure g (win r.1 r.2) P) :
    Sure g ((model F).game C win A) P :=
  game_eq win A ▸ (sure_rings opened).bind fun k m => sure_dealer.bind fun κ o => sure_rest fun a y => h k κ a y m o
/-- The phases of the encryptions of zero are short. -/
def Short (κ : Keys) : Prop :=
  ∀ z k, Near 42200 (coefficients ((zeroRow κ.table z).1 + (zeroRow κ.table z).2 * ringElement κ.ok) k)
theorem long_le (E : Evaluator) : (Env.random Oracles.dist).Pr ((rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ =>
    pure (¬ Short κ)) ≤ 2 ^ (-1248 : ℝ) := by
  have skip {γ : Type} (p : Closed γ) (q : Prog Oracles Oracles.Ans Prop) (t) :
      lazy Oracles.dist (p.via (·.elim) >>= fun _ => q) t = lazy Oracles.dist q t := by
    induction p with
    | ret => rfl
    | draw d _ ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_const ..)
    | ask e => exact e.elim
  have e : lazy Oracles.dist dealer (fun _ => none) = keyGenDist := Moment.tables.1 _ _ _ _ _ Oracle.dist Oracles.dist
    Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
  have b := Proof.Two.Actual.sizes _ _ _ E.host 0 0 ∅ (Graupel.rosters E 0 0 ∅) rfl
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply] at b
  rw [Env.Pr, Out.law_random, skip, bind_pure_comp, lazy_map, e, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg zero_le_two _) ((MeasureTheory.measure_mono fun κ bad short => ?_).trans b)
  exact of_eq_true bad fun z => near_within (short.1 z)
theorem game_ge {win : Goal (scheme F) α} {A} (opened : Opened kem) (h : ∀ g k (κ : Keys) a y, Matched k → Short κ →
      Plays g (A ((κ.table, k.1), y)) (start F C k κ a) fun r => Sure g (win r.1 r.2) id) :
    1 - 2 ^ (-1248 : ℝ) ≤ (model F).adv (.random Oracles.dist) C win A := by
  have one := chance_one Oracles.dist (p := (rings L kem).via (·.elim) >>= fun _ => pure True) fun _ => sure_skip fun _ => trivial
  have two := Live.random_le Oracles.dist fun g => Live.fixed_le (f := fun _ => pure True)
    (f' := fun k => dealer >>= rest F C win A k) (f'' := fun _ => dealer >>= fun κ => pure (¬ Short κ))
    ((sure_rings (g := g) opened).mono fun k m => by
      refine (PMF.coe_le_one ..).trans ((Live.fixed_one (p := dealer >>= fun _ => pure True) (sure_skip fun _ => trivial)).ge.trans
        (Live.fixed_le (sure_all _ fun κ => (PMF.coe_le_one ..).trans ?_)))
      by_cases s : Short κ
      · rw [Live.fixed_one (sure_rest fun a y => h g k κ a y m s)]; exact le_self_add
      · rw [Live.fixed_one (p := pure (¬ Short κ)) s]; exact le_add_self)
  have three := long_le (L := L) (kem := kem) E
  rw [Model.adv, game_eq]
  linarith

/-! ## Moves -/
theorem Plays.bind {p : Player F α} {f : α → Player F β} {w P P'} (h : Plays g p w P)
    (h' : ∀ r, P r → Plays g (f r.1) r.2 P') : Plays g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Plays.map {p : Player F α} {f : α → β} {w} {P : β × Conf F → Prop} (h : Plays g p w fun r => P (f r.1, r.2)) :
    Plays g (f <$> p) w P := h.bind fun _ u => u
/-- The step of the machine in the state m ends in a reply and a state that meet Q. -/
def Does (g : (z : Oracles) → z.Ans) (m : (scheme F).State) (x : Given' L kem)
    (Q : (Output ⊕ Reply kem.CT) × (scheme F).State → Prop) : Prop :=
  Acts F g m.2.2 m.1.seat.2 (m.1.step 0 x) m.2.1 fun y => Q (y.1.1, y.1.2, y.2, m.2.2)
theorem answer_step {w : Conf F} {i x Q}
    (ok : ¬ w.log.Corrupt i ∧ (model F).allows w.log i 0 x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i 0 t))
    (h : Does g (w.state i) x Q) :
    Sure g ((model F).answer (.step i 0 x) w) fun r => ∃ o, Q (o, r.2.state i) ∧ r.1.map (·.1) = some o ∧
      r.2.log = w.log.add (.step i 0 x o (notes (Core.table (w.state i).1).pk o)) ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes (Core.table (w.state i).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
    (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono h fun y u => ⟨_, _, u, rfl⟩)))) ?_
  rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
  exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne⟩
theorem answer_log (w : Conf F) (i run x) : Sure g ((model F).answer (.step i run x) w) fun r =>
    r.2.log = w.log ∨ ∃ o n, r.2.log = w.log.add (.step i run x o n) := by
  rw [Model.answer]
  split_ifs
  exacts [sure_skip fun _ => sure_skip fun _ => .inr ⟨_, _, rfl⟩, .inl rfl]
/-- The steps of honest parties in the log. -/
def stepped : Event (scheme F) → Bool | .step .. => true | _ => false
def taken (w : Log (scheme F)) : List (Event (scheme F)) := w.events.filter stepped
theorem taken_add (w : Log (scheme F)) (i run x o n) : (taken (w.add (.step i run x o n))).length = (taken w).length + 1 := rfl
theorem allows_short {w : Log (scheme F)} (h : (taken w).length < 2 ^ 30) (i run x) (no : ∀ r, x ≠ .inl (.sign r)) :
    (model F).allows w i run x := by
  have sum (f : Event (scheme F) → ℕ) (k) (a : ∀ e, f e ≤ k) (b : ∀ i, f (.corrupt i) = 0) (l : List (Event (scheme F))) :
      (l.map f).sum ≤ (l.filter stepped).length * k := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons e l ih =>
      have := a e
      cases e <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, stepped, b, if_true, List.length_cons, Nat.add_mul,
        Bool.false_eq_true, if_false] at this ⊢ <;> omega
  have few (w : Log (scheme F)) : blocks w ≤ (taken w).length * 8 ∧ (attempts w).ncard ≤ (taken w).length * 56 ∧
      requests w ≤ (taken w).length * 1 := by
    refine ⟨sum _ _ (fun e => by split <;> omega) (fun _ => rfl) _, ?_, sum _ _ (fun e => by split <;> omega) (fun _ => rfl) _⟩
    let f : Event (scheme F) × Attempt → Digest × Attempt := fun y => (match y.1 with
      | .step _ _ (.inl (.sign ⟨_, _, _, .inl (.inr b)⟩)) .. => b.1 | _ => 0, y.2)
    refine (Set.ncard_le_ncard (t := ↑(((taken w).toFinset ×ˢ univ).image f)) ?_).trans ?_
    · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
      exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 (List.mem_filter.2 ⟨e, rfl⟩), mem_univ _⟩, rfl⟩)
    · rw [Set.ncard_coe_finset]
      exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x (Sum.inr Reply.refused) []))
  have e := taken_add w i run x (Sum.inr Reply.refused) []
  exact ⟨this.1.trans (by omega), this.2.1.trans (by omega), this.2.2.trans (by omega)⟩

/-! ## Rounds -/
/-- The log has the public values pub and n steps at most, the corrupt machines are those of C, and each run was started
as cmd allows. -/
structure Shape (pub : Table × (Seat L → kem.EK)) (C : Finset (Seat L)) (n : ℕ) (cmd : Command (types L kem.EK) → Prop)
    (w : Log (scheme F)) : Prop where
  (pub : w.pub = pub) (short : (taken w).length ≤ n) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C)
  (started : ∀ i run c, w.Started i run c → cmd c)
variable {pub : Table × (Seat L → kem.EK)} {n : ℕ} {cmd : Command (types L kem.EK) → Prop} {q : Request L}
  {x : Number → Given' L kem}
theorem Shape.more {w : Log (scheme F)} {n' cmd'} (h : Shape pub C n cmd w) (l : n ≤ n') (u : ∀ c, cmd c → cmd' c) :
    Shape pub C n' cmd' w := ⟨h.pub, h.short.trans (by omega), h.corrupt, fun _ _ _ s => u _ (h.started _ _ _ s)⟩
theorem started_add {w : Log (scheme F)} {i j run run' y c o m} (h : (w.add (.step j run y o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ y = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem corrupt_add {w : Log (scheme F)} {i j run y o m} : (w.add (.step j run y o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem shape_start (k κ a) : Shape (κ.table, k.1) C 0 (fun _ => False) (start F C k κ a).log :=
  ⟨rfl, (congrArg List.length (List.filter_eq_nil_iff.2 fun _ m => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact nofun)).le, fun i => by simp [Log.Corrupt, start], fun _ _ _ ⟨_, _, e⟩ => by simp [start] at e⟩
theorem round_shape (l : List Number) {w : Conf F} (h : Shape pub C n cmd w.log) (u : ∀ k c, x k = .inl c → cmd c) :
    Plays g (round F q x l) w fun r => Shape pub C (n + l.length) cmd r.2.log := by
  induction l generalizing w n with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_log w _ 0 _) fun r e => Plays.map (Sure.mono (ih (n := n + 1) ?_)
      fun _ s => s.more (by simp; omega) fun _ => id)
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    exacts [h.more (by omega) fun _ => id, ⟨h.pub, Nat.succ_le_succ h.short, fun i => corrupt_add.trans (h.corrupt i),
      fun _ _ c s => (started_add s).elim (h.started _ _ _) fun e => u _ c e.2⟩]
theorem round_steps (inj : Injective q.seat) (l : List Number) (nd : l.Nodup) {w : Conf F} (clean : ∀ k ∈ l, ¬ w.log.Corrupt (q.seat k))
    (fresh : ∀ k ∈ l, (x k).isLeft → ∀ c, ¬ w.log.Started (q.seat k) 0 c) (no : ∀ k r, x k ≠ .inl (.sign r))
    (small : (taken w.log).length + l.length ≤ 2 ^ 30) {Q : Number → _ → Prop} (h : ∀ k ∈ l, Does g (w.state (q.seat k)) (x k) (Q k)) :
    Plays g (round F q x l) w fun r =>
      (∀ k ∈ l, ∃ o, r.1 k = some o ∧ Q k (o, r.2.state (q.seat k)) ∧
        .step (q.seat k) 0 (x k) o (notes (Core.table (w.state (q.seat k)).1).pk o) ∈ r.2.log.events) ∧
      (∀ k ∉ l, r.1 k = none ∧ r.2.state (q.seat k) = w.state (q.seat k)) ∧ w.log.events ⊆ r.2.log.events := by
  induction l generalizing w with
  | nil => exact ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : q.seat i ≠ q.seat j := fun e => out (inj e ▸ m)
    refine Sure.bind (answer_step ⟨clean j (.head _), allows_short (by simp at small; omega) _ _ _ (no j), fresh j (.head _)⟩
      (h j (.head _))) ?_
    rintro ⟨y, w'⟩ ⟨o, v, said, log, same⟩
    dsimp only at v said log same
    refine Plays.map (Sure.mono (ih (w := w') nd (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (fun i m u c s => (started_add (log ▸ s)).elim (fresh i (.tail _ m) u c) fun e => other m e.1)
      (by have := (congrArg (taken · |>.length) log).trans (taken_add ..); simp at small; omega) fun i m => same _ (other m) ▸ h i (.tail _ m)) ?_)
    rintro r ⟨a, b, c⟩
    rw [log] at c
    refine ⟨fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, (update_self ..).trans said, (b i out).2 ▸ v, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (fun e => other m (congrArg _ e)) ..).trans e, same _ (other m) ▸ u⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := b i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same _ (inj.ne ne))⟩
end Graupel.Reshare.Control
