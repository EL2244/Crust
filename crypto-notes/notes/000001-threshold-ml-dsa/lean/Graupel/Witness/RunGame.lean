import Common.Tools.Rounding
import Graupel.Proof.StockKey
import Graupel.Witness.RunBase
import Graupel.Witness.RunSpec
open Common
/-! # Graupel: the dealer, single moves and rounds of the game, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type} {g : (z : Oracle) → z.Ans}

/-! ## The dealer -/
theorem key_short {s : Pair} (h : s ∈ testedKey.support) : size s.1 ≤ 900 ∧ size s.2 ≤ 900 := by
  have m : s ∈ keyDistribution.support := by
    simp only [testedKey, testedKey, given] at h
    split at h
    exacts [((PMF.mem_support_filter_iff _).1 h).2, h]
  have r := Proof.Sign.mem_stockKey.1 m
  exact ⟨size_le_iff.2 fun i => by have := abs_le.1 (r.1 i); omega, size_le_iff.2 fun i => by have := abs_le.1 (r.2 i); omega⟩
theorem size_modq {n B : ℕ} {v : Vec n ℤ} (h : size v ≤ B) : size (centred (modq v)) ≤ B :=
  size_le_iff.2 fun i => size_le_of_int rfl (size_le_iff.1 h i)
theorem opens_key (ρ A) {s : Pair} (h : s ∈ testedKey.support) : Opens ⟨ρ, A, high (_root_.Common.image A s)⟩ (modq s.1) := by
  refine ⟨(size_modq (key_short h).1).trans (by decide), ?_⟩
  have e : (A.app (modq s.1) - fun i => ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) =
      (fun i => _root_.Common.image A s i - ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) + -modq s.2 := by
    funext i; simp only [_root_.Common.image, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  have low : size (centred fun i => _root_.Common.image A s i - ((high (_root_.Common.image A s) i).val * 2 ^ 13 : Fq)) ≤ 4096 :=
    size_le_iff.2 (low_short _)
  have := size_modq (key_short h).2
  exact e ▸ (size_add ..).trans (by rw [size_neg]; omega)
/-- What the dealer's output fixes. -/
structure Dealt where (table : Table) (handle : Digest) (share : Party → RQ) (K : Party × Party → Key)
variable (E T N) in
def Dealt.state (D : Dealt) (i : Party) : State E :=
  ⟨⟨i, T, N, D.table, D.handle, D.share i, fun j => D.K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
theorem sure_deal : Sure g (deal F T N) fun d => ∃ D : Dealt, d = (D.table, D.state E T N) ∧ ∃ s, Opens D.table.pk s :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨⟨_, _, _, _⟩, rfl, _, opens_key _ _ hs⟩

/-! ## Moves -/
variable (F T N) in
abbrev Conf := Config (scheme F T N)
def Plays (g : (z : Oracle) → z.Ans) (p : Player F T N α) (w : Conf F T N) (P : α × Conf F T N → Prop) : Prop :=
  Sure g (p.serve (model F T N).answer w) P
variable (F C) in
def Dealt.start (D : Dealt) : Conf F T N := ⟨⟨D.table, C.toList.map .corrupt⟩, D.state E T N, ()⟩
theorem sure_game {win : Goal (scheme F T N) α} {A : Threshold.Adversary (scheme F T N) α} {P : Prop → Prop}
    (h : ∀ (D : Dealt) y, (∃ s, Opens D.table.pk s) → Plays g (A (D.table, y)) (D.start F C) fun r => Sure g (win r.1 r.2) P) :
    Sure g ((model F T N).game C win A) P :=
  sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact h D _ o))))
/-- The table g with one answer for all streams. -/
def streaming (g : (z : Oracle) → z.Ans) (s : Streams) : (z : Oracle) → z.Ans | .streams _ => s | z => g z
/-- One path of the game, on which all streams are those that f gives for the dealer's table. -/
theorem may_game {win : Goal (scheme F T N) α} {A : Threshold.Adversary (scheme F T N) α} (f : Table → Streams)
    (h : ∀ g (D : Dealt) y, (∀ id, g (.streams id) = f D.table) →
      Plays g (A (D.table, y)) (D.start F C) fun r => Sure g (win r.1 r.2) id) : ∃ g, May g ((model F T N).game C win A) id := by
  let g (z : Oracle) : z.Ans := z.dist.support_nonempty.some
  obtain ⟨_, ⟨D, rfl, -⟩, m⟩ := (sure_deal (F := F) (T := T) (N := N) (g := g)).may.exists
  have m' : May (streaming g (f D.table)) (deal F T N) (· = (D.table, D.state E T N)) := m
  refine ⟨streaming g (f D.table), ?_⟩
  obtain ⟨r, u, m''⟩ := (Sure.may (h (streaming g (f D.table)) D _ fun _ => rfl)).exists
  exact May.next (May.next (m'.next rfl) m'') u.may
theorem law_full (g : (z : Oracle) → z.Ans) (z : Oracle) : g z ∈ z.dist.support := by
  cases z <;> exact PMF.mem_support_uniformOfFintype _
theorem Plays.bind {p : Player F T N α} {f : α → Player F T N β} {w P P'} (h : Plays g p w P)
    (h' : ∀ r, P r → Plays g (f r.1) r.2 P') : Plays g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Plays.map {p : Player F T N α} {f : α → β} {w} {P : β × Conf F T N → Prop} (h : Plays g p w fun r => P (f r.1, r.2)) :
    Plays g (f <$> p) w P := h.bind fun _ u => u
theorem plays_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure g p P) (w : Conf F T N) :
    Plays g (asks F T N p) w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
variable (F) in
/-- The answers to the calls of a party's code. -/
def answers (g : (z : Oracle) → z.Ans) (keys : Party → Key) : (x : Call E) → x.Ans
  | .oracle z => g z
  | .hash x => F.hash x
  | .prf j x => F.prf (keys j) x
theorem sure_code {p : Code E α} {keys P} (h : Sure (answers F g keys) p P) : Sure g (p.via (primitives F keys)) P :=
  h.via (by rintro (_ | _ | _) <;> exact rfl)
theorem answer_step {w : Conf F T N} {i run x x'} {Q : Output × State E → Prop}
    (ok : ¬ w.log.Corrupt i ∧ (model F T N).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t))
    (hx : input (w.state i).secrets x = some x')
    (h : Sure (answers F g (w.state i).secrets.keys) (step (w.state i) run x') Q) :
    Sure g ((model F T N).answer (.step i run x) w) fun r => ∃ o, Q (o, r.2.state i) ∧ r.1 = some (o, notes o) ∧
      r.2.log = w.log.add (.step i run x o (notes o)) ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes o), s)) (by rintro (_ | e); exacts [rfl, e.elim]) (Sure.via (g := g) (fun _ => sure_call.2 rfl) ?_)) ?_
  · rw [hx]; exact sure_map.2 ((sure_code h).mono fun y u => ⟨y.1, y.2, u, rfl⟩)
  · rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
    exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne⟩
theorem answer_log (w : Conf F T N) (i run x) : Sure g ((model F T N).answer (.step i run x) w) fun r =>
    r.2.log = w.log ∨ ∃ o n, r.2.log = w.log.add (.step i run x o n) := by
  rw [Model.answer]
  split_ifs
  exacts [sure_skip fun _ => sure_skip fun _ => .inr ⟨_, _, rfl⟩, .inl rfl]

/-! ## The caps -/
theorem allows_short {w : Log (scheme F T N)} (h : w.events.length < 2 ^ 40) (i run x) : (model F T N).allows w i run x := by
  have few (w : Log (scheme F T N)) : blocks F T N w ≤ w.events.length * 8 ∧ (attempts F T N w).ncard ≤ w.events.length * 56 := by
    constructor
    · refine (List.sum_le_card_nsmul _ 8 fun n m => ?_).trans (by simp)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 m
      split
      · exact Fin.is_lt _
      · omega
    · let f : Event (scheme F T N) × Attempt → Digest × Attempt := fun y => (match y.1 with
        | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
      refine (Set.ncard_le_ncard (t := ↑((w.events.toFinset ×ˢ univ).image f)) ?_).trans ?_
      · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
        exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
      · rw [Set.ncard_coe_finset]
        exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x Output.refused []))
  simp only [Log.add, List.length_cons] at this
  exact ⟨this.1.trans (by omega), this.2.trans (by omega)⟩

/-! ## Rounds -/
/-- The log has at most n events, the corrupt parties are those of C, and each run was started as cmd allows. -/
structure Shape (pub : Table) (C : Finset Party) (n : ℕ) (cmd : Party → ℕ → Command types → Prop) (w : Log (scheme F T N)) : Prop where
  (pub : w.pub = pub) (short : w.events.length ≤ n) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C)
  (started : ∀ i run c, w.Started i run c → cmd i run c)
variable {pub : Table} {n run : ℕ} {cmd : Party → ℕ → Command types → Prop} {x : Command types ⊕ Input}
theorem Shape.more {w : Log (scheme F T N)} {n' cmd'} (h : Shape pub C n cmd w) (l : n ≤ n') (u : ∀ i r c, cmd i r c → cmd' i r c) :
    Shape pub C n' cmd' w := ⟨h.pub, h.short.trans l, h.corrupt, fun _ _ _ s => u _ _ _ (h.started _ _ _ s)⟩
theorem started_add {w : Log (scheme F T N)} {i j run' c o m} (h : (w.add (.step j run x o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ run' = run ∧ x = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem corrupt_add {w : Log (scheme F T N)} {i j o m} : (w.add (.step j run x o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem Shape.add {w : Log (scheme F T N)} (h : Shape pub C n cmd w) {j o m} (u : ∀ c, x = .inl c → cmd j run c) :
    Shape pub C (n + 1) cmd (w.add (.step j run x o m)) :=
  ⟨h.pub, Nat.succ_le_succ h.short, fun i => corrupt_add.trans (h.corrupt i), fun _ _ c s =>
    (started_add s).elim (h.started _ _ _) fun e => e.1 ▸ e.2.1 ▸ u c e.2.2⟩
theorem shape_start (D : Dealt) : Shape D.table C 128 (fun _ _ _ => False) (D.start F C : Conf F T N).log :=
  ⟨rfl, by simpa [Dealt.start] using card_le_univ C, fun i => by simp [Log.Corrupt, Dealt.start],
    fun _ _ _ ⟨_, _, e⟩ => by simp [Dealt.start] at e⟩
theorem round_shape (l : List Party) {w : Conf F T N} (h : Shape pub C n cmd w.log) (u : ∀ j ∈ l, ∀ c, x = .inl c → cmd j run c) :
    Plays g (round F T N run x l) w fun r => Shape pub C (n + l.length) cmd r.2.log := by
  induction l generalizing w n with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_log w j run x) fun r e => Plays.map (Sure.mono (ih (n := n + 1) ?_ fun i m => u i (.tail _ m))
      fun _ s => s.more (by simp; omega) fun _ _ _ => id)
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    exacts [h.more (by omega) fun _ _ _ => id, h.add (u j (.head _))]
theorem round_steps (l : List Party) (nd : l.Nodup) {w : Conf F T N} (clean : ∀ j ∈ l, ¬ w.log.Corrupt j)
    (fresh : x.isLeft → ∀ j ∈ l, ∀ c, ¬ w.log.Started j run c) (small : w.log.events.length + l.length ≤ 2 ^ 40)
    {Q : Party → Output × State E → Prop} (h : ∀ j ∈ l, ∃ x', input (w.state j).secrets x = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Plays g (round F T N run x l) w fun r =>
      (∀ j ∈ l, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ l, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events := by
  induction l generalizing w with
  | nil => exact ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨x', hx, hs⟩ := h j (.head _)
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    refine Sure.bind (answer_step ⟨clean j (.head _), allows_short (by simp at small; omega) .., fun u => fresh u j (.head _)⟩ hx hs) ?_
    rintro ⟨y, w'⟩ ⟨o, q, rfl, log, same⟩
    dsimp only at q log same
    refine Plays.map (Sure.mono (ih (w := w') nd (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (fun u i m c s => (started_add (log ▸ s)).elim (fresh u i (.tail _ m) c) fun e => other m e.1)
      (by simp [log, Log.add] at small ⊢; omega) fun i m => same i (other m) ▸ h i (.tail _ m)) ?_)
    rintro r ⟨a, b, c⟩
    rw [log] at c
    refine ⟨fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., (b i out).2 ▸ q, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, u⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := b i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same i ne)⟩
end Graupel.Control
