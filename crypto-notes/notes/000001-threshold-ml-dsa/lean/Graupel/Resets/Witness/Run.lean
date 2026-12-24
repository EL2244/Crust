import Common.Hops.Proof.LawVal
import Common.Tools.Law
import Graupel.Resets.Witness.RunSpec
import Graupel.Witness.RunWon
/-! # Graupel under copies: the controls on the game, proved -/
noncomputable section
namespace Graupel.Resets.Control
open Classical Finset Function Common Graupel.Control
open Common (Game)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {g : (z : Oracle) → z.Ans} {w : World E}

theorem begins : Begins := fun _ s j t e => by
  simp only [step, begin, e]
  exact ⟨fun ok => by simp only [if_pos ok], fun no => by simp only [if_neg no, implies_true, and_self]⟩

/-! ## Runs at fixed answers -/
variable (F C) in
abbrev host := hosting (E := E) C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
/-- A verdict that is b on each path. -/
theorem chance_sure {A : Given E → Player α} {last : α → World E × Unit → Prog Oracle Oracle.Ans Bool} {b : Bool}
    (h : ∀ g (D : Dealt) y, (∃ s, Opens D.table.pk s) →
      Sure g ((A (D.table, y)).serve (host F C) (⟨D.table, D.state E T N, []⟩, ())) fun r => Sure g (last r.1 r.2) (· = b)) :
    (Game.on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call) (host F C) last).chance A = if b then 1 else 0 := by
  have u := law_sure Oracle.dist (p := Hop.play ((fun y => (y.1, y.2, ())) <$> opening F T N C call) (host F C) last A)
    (P := (· = b)) fun g => sure_bind.2 (sure_map.2 (sure_map.2 ((sure_deal.via sure_ask).mono
      (by rintro _ ⟨D, rfl, o⟩; exact sure_bind.2 (h g D _ o)))))
  rw [Hop.chance_on, ← Env.law_random]
  cases b
  · rw [(PMF.apply_eq_zero_iff _ true).2 fun m => Bool.noConfusion (u _ m)]; rfl
  · rw [(PMF.apply_eq_one_iff _ _).2 ((Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1 u)]; rfl
theorem plays_breaker (pk msg) (s : World E × Unit) :
    Sure g ((breaker pk msg).serve (host F C) s) (· = ((msg, (forged T N g pk msg).sig), s)) := rfl
theorem unsigned (h : ∀ p ∈ w.procs, ∀ e ∈ p.past, ∀ S rid I m, e.input ≠ .sign S rid I m) {k msg} : ¬ w.Signed F C k msg := by
  rintro ⟨q, y, -, ⟨j, m⟩, all⟩
  obtain ⟨p, n, -, r, a⟩ := all j m
  obtain ⟨e, u, -, v, -⟩ : p.Opened q y r := by
    cases k
    exacts [a, a.1, a.1.1]
  exact h p n e u _ _ _ _ v
/-- On a message that does not count as signed, the forger wins exactly within the budget and the caps. -/
theorem sure_verdict (o : ∃ s, Opens w.table.pk s) {k msg} (h : ¬ w.Signed F C k msg) {b : Bool} (e : w.Within C ↔ b) :
    Sure g (verdict F C call k (msg, (forged T N g w.table.pk msg).sig) w) (· = b) :=
  sure_map.2 ((forged_accepted (T := T) (N := N) o).mono fun a (v : a) => by simp [e, h, v])
theorem won : Won := fun _ F T N C msg =>
  ⟨fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
    fun _ => chance_sure (b := true) fun _ D _ o => (plays_breaker (T := T) (N := N) ..).mono (by
      rintro _ rfl
      refine sure_verdict (w := ⟨D.table, D.state _ T N, []⟩) o (unsigned fun _ m => (List.not_mem_nil m).elim)
        (iff_of_true ⟨fun t L j => ?_, by simp [World.blocks], ?_⟩ rfl)
      · obtain ⟨k, m⟩ := j.1
        obtain ⟨_, _, n, -⟩ := j.2 k m
        cases n
      · simp [World.attempts])⟩

/-! ## Four processes that kept a list -/
/-- The process has the start x, and its one step kept L. -/
def Took (p : Process E) (x : Start) (L : ByParty Digest) : Prop :=
  p.start = x ∧ ∃ R o, p.past = [⟨0, R, .coinCommitments L, .coinOpener o⟩]
theorem Took.keeps {p : Process E} {x L L'} (h : Took p x L) : p.Keeps L' ↔ L' = L := by
  obtain ⟨-, _, _, e⟩ := h
  simp [Process.Keeps, e, eq_comm]
theorem Took.history {p : Process E} {x L} (h : Took p x L) : p.history = [(0, .coinCommitments L)] := by
  obtain ⟨-, _, _, e⟩ := h
  simp [Process.history, e]
/-- Two processes of x kept L and L₁, and two processes of x' kept L and L₂. -/
def Four (w : World E) (x x' : Start) (L L₁ L₂ : ByParty Digest) : Prop :=
  ∃ a b c d, w.procs = [a, b, c, d] ∧ Took a x L ∧ Took b x' L ∧ Took c x L₁ ∧ Took d x' L₂
namespace Four
variable {x x' : Start} {L L₁ L₂ : ByParty Digest} (h : Four w x x' L L₁ L₂)
include h
theorem keeps {y K} : w.Keeps y K ↔ y = x ∧ (K = L ∨ K = L₁) ∨ y = x' ∧ (K = L ∨ K = L₂) := by
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd⟩ := h
  simp only [World.Keeps, e, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, ha.keeps, hb.keeps,
    hc.keeps, hd.keeps, ha.1, hb.1, hc.1, hd.1, eq_comm (b := y)]
  tauto
theorem chain (n : x ≠ x') : (w.Chain x ↔ L = L₁) ∧ (w.Chain x' ↔ L = L₂) := by
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd⟩ := h
  have one {y y' : ℕ × Input} : [y] <:+ [y'] ↔ y = y' := ⟨fun s => List.singleton_injective (s.eq_of_length rfl), fun e => e ▸ List.suffix_rfl⟩
  simp only [World.Chain, e, List.forall_mem_cons, ha.history, hb.history, hc.history, hd.history, ha.1, hb.1, hc.1, hd.1, one]
  simp [n, n.symm, eq_comm]
theorem unsigned : ∀ p ∈ w.procs, ∀ e ∈ p.past, ∀ S rid I m, e.input ≠ .sign S rid I m := by
  obtain ⟨a, b, c, d, e, ⟨-, _, _, ha⟩, ⟨-, _, _, hb⟩, ⟨-, _, _, hc⟩, -, _, _, hd⟩ := h
  simp [e, ha, hb, hc, hd]
theorem caps : w.blocks ≤ 2 ^ 64 ∧ w.attempts.ncard ≤ 2 ^ 60 := by
  have none : w.attempts = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨p, m, e, u, _, _, _, v, _⟩ => h.unsigned p m e u _ _ _ _ v
  refine ⟨(sum_le_card_nsmul _ _ 24 fun y _ => ?_).trans ?_, by simp [none]⟩
  · have : {K | w.Keeps y K}.ncard ≤ 3 := (Set.ncard_le_ncard (t := {L, L₁, L₂}) (fun K u => by
      have := h.keeps.1 u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) (Set.toFinite _)).trans
        ((Set.ncard_insert_le ..).trans (Nat.succ_le_succ ((Set.ncard_insert_le ..).trans (by simp))))
    exact (Nat.mul_le_mul y.task.extra.2 (max_le (by decide : 1 ≤ 3) this) : _ ≤ 8 * 3)
  · obtain ⟨a, b, c, d, e, -⟩ := h
    have := List.toFinset_card_le (w.procs.map (·.start))
    simp only [e, List.length_map, List.length_cons, List.length_nil, smul_eq_mul] at this ⊢
    omega
end Four
section
variable {t : Task} {i j z z' L L₁ L₂} (h : Four w ⟨i, z, t⟩ ⟨j, z', t⟩ L L₁ L₂) (n : i ≠ j) (two : t.signers \ C = {i, j})
include h two
theorem Four.joined : w.Joined C t L := by
  refine ⟨two ▸ insert_nonempty .., fun k m => ?_⟩
  rcases mem_insert.1 (two ▸ m) with rfl | m
  · exact ⟨z, h.keeps.2 (.inl ⟨rfl, .inl rfl⟩)⟩
  · exact ⟨z', h.keeps.2 (.inr ⟨by rw [mem_singleton.1 m], .inl rfl⟩)⟩
include n
theorem Four.budget (ne : L ≠ L₁) : w.Budget C ↔ L = L₂ := by
  have n' : (⟨i, z, t⟩ : Start) ≠ ⟨j, z', t⟩ := fun e => n (congrArg (·.party) e)
  refine ⟨fun b => ?_, fun e t' K a => ?_⟩
  · obtain ⟨k, -, y, u, c⟩ := b t L (h.joined two)
    rcases h.keeps.1 u with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at c
    exacts [(ne ((h.chain n').1.1 c)).elim, (h.chain n').2.1 c]
  · obtain ⟨k, m⟩ := a.1
    obtain ⟨y, u⟩ := a.2 k m
    obtain rfl : t' = t := by rcases h.keeps.1 u with ⟨e, -⟩ | ⟨e, -⟩ <;> exact congrArg (·.task) e
    have m' : j ∈ t'.signers \ C := two ▸ mem_insert_of_mem (mem_singleton_self j)
    obtain ⟨y, u⟩ := a.2 j m'
    rcases h.keeps.1 u with ⟨e', -⟩ | ⟨e', -⟩
    · exact (n (congrArg (·.party) e').symm).elim
    · exact ⟨j, m', y, u, e' ▸ (h.chain n').2.2 e⟩
omit two in
theorem Four.hit : (Hit w ⟨i, z, t⟩ ↔ L ≠ L₁) ∧ (Hit w ⟨j, z', t⟩ ↔ L ≠ L₂) := by
  simp only [Hit, h.keeps, Start.mk.injEq, n, n.symm, false_and, true_and, or_false, false_or]
  refine ⟨⟨?_, fun e => ⟨_, _, e, .inl rfl, .inr rfl⟩⟩, ?_, fun e => ⟨_, _, e, .inl rfl, .inr rfl⟩⟩ <;>
    rintro ⟨_, _, e, rfl | rfl, rfl | rfl⟩ <;> first | exact (e rfl).elim | exact e | exact e.symm
end

/-! ## The run with two copies -/
theorem altered_ne {L : ByParty Digest} {i j} (n : j ≠ i) (s : (L j).isSome) : L ≠ altered L i := fun e => by
  obtain ⟨d, u⟩ := Option.isSome_iff_exists.1 s
  have := congrFun e j
  simp only [altered, if_neg n, u, Option.map_some, Option.some.injEq, left_eq_add] at this
  exact absurd (congrFun this 0) (by decide)
theorem altered_on {L : ByParty Digest} {p i} (h : On p L) : On p (altered L i) := fun k => by
  unfold altered; split_ifs
  exacts [h k, Option.isSome_map.symm ▸ h k]
theorem host_start {x : Start} (c : x.party ∉ C) {s} (e : w.dealt x.party = s)
    (ok : s.secrets.id ∈ x.task.signers ∧ s.secrets.T ≤ #x.task.signers ∧ ∀ k ∈ x.task.signers, k.val < s.secrets.N) :
    Sure g (host F C (.start x) (w, ())) fun r => ∃ tid o c, r = (.coinCommitment c,
      { w with procs := w.procs ++ [⟨x, s.put 0 (.coinCommitted x.task x.string tid o c), []⟩] }, ()) := by
  simp only [hosting, if_neg c, begin, e, if_pos ok]
  exact ⟨_, _, _, congrArg (_, ·, ()) (if_neg nofun)⟩
theorem host_copy {p q} (e : w.procs[p]? = some q) :
    Sure g (host F C (.copy p) (w, ())) (· = (.done, { w with procs := w.procs ++ [q] }, ())) := by
  simp only [hosting, e]; rfl
theorem host_feed {p q t z tid o c L} (e : w.procs[p]? = some q) (run : q.state.run 0 = .coinCommitted t z tid o c)
    (ok : On (· ∈ t.signers) L ∧ L q.state.secrets.id = some c) (new : q.past = []) :
    Sure g (host F C (.feed p 0 (.coinCommitments L)) (w, ())) fun r => ∃ q', Took q' q.start L ∧
      r.2 = ({ w with procs := w.procs.set p q' }, ()) := by
  simp only [hosting, e, Takes, if_true, step, run, if_pos ok]
  exact ⟨_, by simp [Took, Process.after, new], rfl⟩
theorem plays_twins {t : Task} {i j z z' both} (D : Dealt) (n : i ≠ j) (two : t.signers \ C = {i, j}) (room : T ≤ #t.signers)
    (most : ∀ k ∈ t.signers, k.val < N) : Sure g ((twins ⟨i, z, t⟩ ⟨j, z', t⟩ both).serve (host F C) (⟨D.table, D.state E T N, []⟩, ()))
      fun r => r.2.1.table = D.table ∧ ∃ L, (L i).isSome ∧ (L j).isSome ∧
        Four r.2.1 ⟨i, z, t⟩ ⟨j, z', t⟩ L (altered L i) (if both then altered L j else L) := by
  have put (s : State E) (x) : (s.put 0 x).run 0 = x := by simp [State.put]
  have hi := mem_sdiff.1 (two ▸ mem_insert_self i {j})
  have hj := mem_sdiff.1 (two ▸ mem_insert_of_mem (mem_singleton_self j) : j ∈ t.signers \ C)
  refine Sure.bind (host_start hi.2 rfl ⟨hi.1, room, most⟩) ?_
  rintro _ ⟨tid, o, c, rfl⟩
  refine Sure.bind (host_start hj.2 rfl ⟨hj.1, room, most⟩) ?_
  rintro _ ⟨tid', o', c', rfl⟩
  let L (k : Party) := if k = i then some c else if k = j then some c' else if k ∈ t.signers then some (0 : Digest) else none
  have a : L i = some c := if_pos rfl
  have b : L j = some c' := (if_neg n.symm).trans (if_pos rfl)
  have full : On (· ∈ t.signers) L := fun k => by
    simp only [L]; split_ifs <;> simp_all
  refine Sure.next (host_copy rfl) (Sure.next (host_copy rfl) ?_)
  refine Sure.bind (host_feed (p := 0) (L := L) rfl (put ..) ⟨full, a⟩ rfl) ?_
  rintro ⟨_, _⟩ ⟨q₀, t₀, rfl⟩
  refine Sure.bind (host_feed (p := 1) (L := L) rfl (put ..) ⟨full, b⟩ rfl) ?_
  rintro ⟨_, _⟩ ⟨q₁, t₁, rfl⟩
  refine Sure.bind (host_feed (p := 2) (L := altered L i) rfl (put ..) ⟨altered_on full, (if_pos rfl).trans a⟩ rfl) ?_
  rintro ⟨_, _⟩ ⟨q₂, t₂, rfl⟩
  refine Sure.bind (host_feed (p := 3) (L := if both then altered L j else L) rfl (put ..)
    (by split_ifs; exacts [⟨altered_on full, (if_pos rfl).trans b⟩, ⟨full, b⟩]) rfl) ?_
  rintro ⟨_, _⟩ ⟨q₃, t₃, rfl⟩
  exact ⟨rfl, L, by rw [a]; rfl, by rw [b]; rfl, _, _, _, _, rfl, t₀, t₁, t₂, t₃⟩
theorem copies : Copies := fun E F T N C t i j z z' both msg n two room most => by
  have other {L : ByParty Digest} (a : (L i).isSome) : L = (if both then altered L j else L) ↔ ¬ both := by
    cases both <;> simp [altered_ne n a]
  refine ⟨chance_sure (b := true) fun _ D _ _ => (plays_twins D n two room most).mono ?_, fun _ => ⟨?_, ?_⟩,
    fun k => (chance_sure (b := !both) fun _ D _ o => sure_serve_bind.2 ((plays_twins D n two room most).mono ?_)).trans
      (by cases both <;> rfl)⟩
  · rintro _ ⟨-, L, a, b, h⟩
    refine sure_pure.2 (@decide_eq_true _ (propDecidable _) ?_)
    exact ⟨⟨L, h.joined two⟩, (h.hit n).1.2 (altered_ne n.symm b), (h.hit n).2.trans (by simp [other a]),
      (h.budget n two (altered_ne n.symm b)).trans (other a)⟩
  · iterate 12 refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
    trivial
  · iterate 12 refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
    trivial
  · rintro r ⟨e, L, a, b, h⟩
    refine (plays_breaker (T := T) (N := N) ..).mono ?_
    rintro _ rfl
    rw [← e] at o ⊢
    exact sure_verdict o (unsigned h.unsigned) (((and_iff_left h.caps).trans ((h.budget n two (altered_ne n.symm b)).trans (other a))).trans (by simp))
end Graupel.Resets.Control
