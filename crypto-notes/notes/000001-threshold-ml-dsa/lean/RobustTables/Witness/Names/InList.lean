import RobustTables.Witness.Names.Second
import RobustTables.Witness.Names.SaysList
import RobustTables.Witness.Names.OpensTrue
import RobustTables.Witness.Names.OpensFalse
import RobustTables.Witness.Names.Rounds
import RobustTables.Witness.Names.Point

/-! # A cheater among the signers

The cheaters follow the steps of a batch, which ends with no event. The first `T` holders then serve a list. The hash is constant, with an admitted challenge. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows Signs
open MoulinCores (Chal bits Valid)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {C C' : Finset p.Party} {j : p.Party} {Q k : ℕ} {msg : Books p → Bytes} {key : Key} {o : Out} {t : Twist X}

/-- Beside true terms no dispute ends a list. -/
theorem listTrue : ListTrue := listTrue_of opensTrue staysZero staysHeld saysList saysStep
/-- Beside a false term toward the seeds a dispute ends the list. -/
theorem listFalse : ListFalse := listFalse_of (opensFalse_of staysHeld saysDispute saysJudged trueSeeds) staysZero staysHeld saysList saysStep
/-- Under a constant hash with an admitted challenge each position has a pick. -/
theorem always_picked {g : X.Fixed} (e : (fun _ => o) = g.hash) (adm : Admitted (sampleInBall o)) (l : Listing p) (x y) : firstRank (chalAt g.hash key l x y) ≠ none := by
  rw [← e, Honest.firstRank_zero (show Admitted (chalAt (fun _ => o) key l x y 0) from adm)]; nofun

/-- The books hold one event. It ended the list `l`, the only one, with the result `made`. It named the signer `j` alone, and nobody is late. -/
def NamedInList (j : p.Party) (B : Books p) (l : Listing p) (e : Name → Vec 5 Fq) (made : Option (ℕ × Sig)) : Prop :=
  B.events = 1 ∧ B.named = {j} ∧ B.late = ∅ ∧ j ∈ l.signers ∧ ∃ x, B.lists = [(l, e, .event x made)] ∧ x.all = {j}
/-- The books after a batch with no event and a list that ends with an event on `j`. -/
theorem namedInList {b x l ev made} {B : Books p} (e : B = (({} : Books p).afterBatch X b (.ok x)).afterList l (.event ev made)) (ho : ev.On {j} l.signers)
    (late : Disjoint B.late {j}) : NamedInList j B l (({} : Books p).afterBatch X b (.ok x)).sum made := by
  have all : ev.all = {j} := (subset_singleton_iff.1 (ho.2.trans inter_subset_right)).resolve_left ho.1.ne_empty
  have both : B.named ∪ B.late = {j} := by rw [e]; simpa [Books.afterList, Books.afterBatch, Books.suffer, Event.all] using all
  have none : B.late = ∅ := late.eq_bot_of_le (subset_union_right.trans both.subset)
  exact ⟨by rw [e]; rfl, by simpa [none] using both, none, (mem_inter.1 (ho.2 (all ▸ mem_singleton_self j))).1, ev, by rw [e]; rfl, all⟩

/-- A false term toward the seeds ends the list in a dispute. -/
theorem named_in_dispute (h : Met p d X) (hf : p.f ≤ 8) (fine : X.Fine {j} C' (bits 256)) (hj : j.val < p.T) (hk : KeyTest key.2) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (adm : Admitted (sampleInBall o)) (ν) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed ≠ 0) :
    mean (ends {j} (cheat {j} key.pub t) C' Q (fun _ => o) ν key (rule X k msg) 2)
      (fun r => ind (¬ ∃ l e, NamedInList j r.1.1 l e none ∧ EndsFalse t j l ({}, {}, {}) r.2.1)) ≤ .ofReal (bits 61) := by
  refine (mean_ind_mono _ (E' := fun r => ¬ (Disjoint r.1.1.late {j} → ∃ l e, NamedInList j r.1.1 l e none ∧ EndsFalse t j l ({}, {}, {}) r.2.1))
    fun r hr n m => n (m (never_late C' Q _ _ key _ 2 r hr))).trans (cheat_rare h hf fine t (by norm_num) ν _ fun g B u y e run sound _ late => ?_)
  obtain ⟨x, K, w, r, v, -, -, -, -, who, -, L, shut, h1, -, -, -, rfl, rfl⟩ := second_list (n := 0) h fine hk hQ k1 k5 tk tc (always_picked e adm) run
  obtain ⟨⟨ev, rfl⟩, a, b, c⟩ := listFalse p X _ C' Q _ key g t fine ts j _ _ _ w r u rfl ((who j).2 hj) L h1
  have ho := sound.lists _ List.mem_cons_self
  exact ⟨_, _, namedInList rfl ⟨ho.1, ho.2.1⟩ late, a, fun z => (b z).trans shut, c⟩
/-- **A false term toward the seeds is named after a dispute in which no pair opens.** Take a setting that meets `Met` with `f ≤ 8`, a cap of 36 or more attempts, lists of 3 to 15
positions, any key that passes its test, any sampler and a constant hash with an admitted challenge. Let one cheater among the first `T` holders follow the steps, but add a value other
than zero to its terms toward the seeds. After two steps of the rule, but for a chance of `2^-61`, the list has ended with an event that names it alone, all other signers have
answered a dispute, and no pair has opened. -/
theorem false_term_named (h : Met p d X) (hf : p.f ≤ 8) (fine : X.Fine {j} C' (bits 256)) (hj : j.val < p.T) (hk : KeyTest key.2) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (adm : Admitted (sampleInBall o)) (ν) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed ≠ 0) (tt : t.sketch = 0) :
    (ends {j} (cheat {j} key.pub t) C' Q (fun _ => o) ν key (rule X k msg) 2).toOuterMeasure {r | ¬ ∃ l e, NamedInList j r.1.1 l e none ∧
      (∀ i ∈ l.signers.erase j, r.2.1.2.1.answered i l.coin ≠ none) ∧ r.2.1.2.1.opened = ∅} ≤ .ofReal (bits 61) := by
  rw [← mean_ind]
  exact (mean_ind_mono _ fun r _ n ⟨l, e, a, b, c, _⟩ => n ⟨l, e, a, b, c tt⟩).trans (named_in_dispute h hf fine hj hk hQ k1 k5 adm ν tk tc ts)
/-- **A false sketch is named after (D3).** In the same setting, let the cheater also add a value other than zero to its sketches. But for a chance of `2^-61`, the list has ended
with an event that names it alone, all other signers have answered a dispute, and a pair of the cheater with another signer has opened. -/
theorem false_sketch_named (h : Met p d X) (hf : p.f ≤ 8) (fine : X.Fine {j} C' (bits 256)) (hj : j.val < p.T) (hk : KeyTest key.2) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (adm : Admitted (sampleInBall o)) (ν) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed ≠ 0) (tt : t.sketch ≠ 0) :
    (ends {j} (cheat {j} key.pub t) C' Q (fun _ => o) ν key (rule X k msg) 2).toOuterMeasure {r | ¬ ∃ l e, NamedInList j r.1.1 l e none ∧
      (∀ i ∈ l.signers.erase j, r.2.1.2.1.answered i l.coin ≠ none) ∧ ∃ i ∈ l.signers.erase j, s(j, i) ∈ r.2.1.2.1.opened} ≤ .ofReal (bits 61) := by
  rw [← mean_ind]
  exact (mean_ind_mono _ fun r _ n ⟨l, e, a, b, _, c⟩ => n ⟨l, e, a, b, c tt⟩).trans (named_in_dispute h hf fine hj hk hQ k1 k5 adm ν tk tc ts)

/-! ## True terms -/
/-- No event has occurred, and all positions of the only list were refused. -/
def AllRefused (B : Books p) : Prop := B.events = 0 ∧ ∃ l e, B.lists = [(l, e, .refused)]
variable (C key t) in
/-- How the list `l` has ended, where the signature of the true values is valid at each position. -/
def Tested (H : Bytes → Out) (V : Vault p) (l : Listing p) (e : Name → Vec 5 Fq) : Ending p → Prop
  | .signed _ _ σ => Valid H key.pub.pk l.msg σ ∧ ∃ x y r, σ = shifted C key t H V l e x y r ∧ Valid H key.pub.pk l.msg (sigAt H key V l x y r (e x.attempt, 0))
  | .event ev (some (i, σ)) => ev.On C l.signers ∧ First H key V l e i σ ∧ Valid H key.pub.pk l.msg σ ∧
      ∃ x y r, ¬ Valid H key.pub.pk l.msg (shifted C key t H V l e x y r) ∧ Valid H key.pub.pk l.msg (sigAt H key V l x y r (e x.attempt, 0))
  | _ => False
/-- Beside true terms the list ends in one of these two ways, or all positions are refused. -/
theorem tested (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine C C' (bits 256)) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5) (hA : key.1.2 = 0) (hs : key.2 = 0)
    (adm : Admitted (sampleInBall o)) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed = 0) (P : Books p → Vault p → Prop)
    (hP : ∀ b x l r V, let B := ({} : Books p).afterBatch X b (.ok x); (∀ j, j ∈ l.signers ↔ j.val < p.T) → Disjoint (B.afterList l r).late C →
      Tested C key t (fun _ => o) V l B.sum r → P (B.afterList l r) V) :
    let law := ends C (cheat C key.pub t) C' Q (fun _ => o) (fun _ => pure 0) key (rule X k msg) 2
    law.toOuterMeasure {r | ¬ (P r.1.1 r.2.1.2.2 ∨ AllRefused r.1.1)} ≤ .ofReal (bits 61) ∧
      .ofReal 0.53 ≤ law.toOuterMeasure {r | P r.1.1 r.2.1.2.2} := by
  intro law
  have hT : p.T₂ ≤ 25 := by
    have a := card_le_univ (p.narrow 0 0); have b := h.ok.holders.1
    rw [(h.ok.profile.panels 0).2, Fintype.card_fin] at a; omega
  set b := fresh X ({} : Books p)
  have rare : mean law (fun r => ind (¬ (P r.1.1 r.2.1.2.2 ∨ AllRefused r.1.1 ∧ ((∃ a ∈ ({36 * b} : Finset ℕ), Audited b a r.1.1) ∨
      b ∈ r.1.1.batches.map (·.1) ∧ ∃ w, ¬ r.2.1.2.2.Passes key ⟨36 * b, w, 128 * b⟩ (sampleInBall o))))) ≤ .ofReal (bits 61) := by
    refine (mean_ind_mono _ (E' := fun r => ¬ (Disjoint r.1.1.late C → (∀ y ∈ r.1.1.given, Calm X C' key r.2.1.2.2 y.attempt (r.2.2 y.attempt)) → _))
      fun r hr n m => n (m (never_late C' Q _ _ key _ 2 r hr) (ends_calm h.ok _ C' _ Q _ _ 2 r hr))).trans
      (cheat_rare h hf fine t (by norm_num) _ _ fun g B u y e run sound hon late calm => ?_)
    obtain ⟨x, K, w, r, v, -, -, -, xs, who, head, L, -, h1, roots, zero, -, rfl, rfl⟩ := second_list (n := 0) h fine (zero_key hs) hQ k1 k5 tk tc (always_picked e adm) run
    have how := listTrue p X C C' Q _ key g t fine ts _ _ _ w r u L h1
    rw [← e] at how
    generalize e₁ : ({} : Books p).afterBatch X (fresh X {}) (.ok x) = B₁ at *
    generalize oldest X B₁ k (msg B₁) = l at *
    have ⟨s₁, b₁, v₁⟩ : B₁.lists = [] ∧ B₁.batches = [(b, .inr x)] ∧ B₁.events = 0 := by subst e₁; exact ⟨rfl, rfl, rfl⟩
    have ⟨lsts, batches⟩ : (B₁.afterList l r).lists = [(l, B₁.sum, r)] ∧ (B₁.afterList l r).batches = B₁.batches := by cases r <;> exact ⟨congrArg _ s₁, rfl⟩
    have given : (B₁.afterList l r).given = x := by simp [Books.given, batches, b₁]
    have small {i : ℕ} {z : Position} (hz : l.positions[i]? = some z) : Small key u.2.2.2 z (B₁.sum z.attempt) := by
      have mem := sound.listed _ (by rw [lsts]; exact List.mem_cons_self) z (List.mem_of_getElem? hz)
      refine small_of_calm cleanForms h.ok fine.card hr hT hA (calm _ mem) (sound.clean _ mem ?_)
      rw [hon _ mem]
      exact roots.clean fine zero (List.mem_filter.1 (xs ▸ List.mem_map_of_mem (given ▸ mem))).1
    have ends := sound.lists _ (by rw [lsts]; exact List.mem_cons_self)
    have done := hP (fresh X {}) x l r u.2.2.2
    rw [e₁] at done
    rcases r with ⟨i, n, σ⟩ | ⟨i, n⟩ | _ | ⟨n, i⟩ | _ | ⟨ev, _ | ⟨i, σ⟩⟩
    · obtain ⟨z, y, r, pick, rfl⟩ := how
      exact .inl (done who late ⟨ends.1, z, y, r, rfl, (small pick.1).valid hA hs y r⟩)
    · obtain ⟨_, ⟨-, z, y, r, pick, -, rfl⟩, bad⟩ := ends
      exact (bad ((small pick.1).valid hA hs y r)).elim
    · refine .inr ⟨⟨v₁, _, _, lsts⟩, ?_⟩
      have began : (b, .inr x) ∈ (B₁.afterList l .refused).batches := by rw [batches, b₁]; exact List.mem_cons_self
      by_cases audited : 36 * b ∈ K
      · exact .inl ⟨_, mem_singleton_self _, x, began, fun m => by rw [xs] at m; simp [audited] at m⟩
      obtain ⟨z, y, r, pick, no⟩ := ends 0 (List.getElem?_eq_some_iff.1 (head audited)).1
      obtain rfl := Option.some.inj ((head audited).symm.trans pick.1)
      exact .inr ⟨List.mem_map_of_mem began, _, no⟩
    · obtain ⟨-, -, z, -, y, -, none⟩ := ends
      exact (always_picked e adm l z y (e ▸ none)).elim
    · exact ends.elim
    · exact how.elim
    · obtain ⟨z, y, r, pick, bad⟩ := how
      have first := ends.2.2 _ rfl
      obtain ⟨-, z', y', r', pick', -, e'⟩ := id first
      exact .inl (done who late ⟨⟨ends.1, ends.2.1⟩, first, by rw [show σ = _ from e']; exact (small pick'.1).valid hA hs y' r', z, y, r, bad, (small pick.1).valid hA hs y r⟩)
  have pos := (Honest.bits_pos 61).le
  have tiny : bits 61 ≤ 1 / 2 ^ 20 := Honest.bits_le (by norm_num)
  refine ⟨by rw [← mean_ind]; exact (mean_ind_mono _ fun r _ n m => n (m.imp_right And.left)).trans rare, chance_of_fails (mean_or (fun r _ n => ?_) rare
    (mean_or (fun _ _ => id) (audits_le (U := {36 * b}) (b := b) h _ (by simp [h.laid.attempts]) _ 2) (refuses_le h hs (fit_sampleInBall _ adm) t b _ 2)
      (by positivity) (by norm_num)) pos (by positivity)) (by positivity) (by norm_num) (by norm_num at tiny ⊢; linarith)⟩
  exact or_iff_not_imp_left.2 fun m => ((not_not.1 m).resolve_left n).2
/-- The list has ended with an event on `j` alone, and with the signature of the true values at the first position that passes, which the stock verifier accepts. -/
def Rescued (j : p.Party) (H : Bytes → Out) (key : Key) (B : Books p) (V : Vault p) : Prop :=
  ∃ l e i σ, NamedInList j B l e (some (i, σ)) ∧ First H key V l e i σ ∧ Valid H key.pub.pk l.msg σ
/-- No event has occurred, and the first `T` holders have signed the only list with a signature that the stock verifier accepts. -/
def SignedCalm (H : Bytes → Out) (key : Key) (B : Books p) : Prop := B.events = 0 ∧ B.named = ∅ ∧ B.late = ∅ ∧
  ∃ l e i n σ, B.lists = [(l, e, .signed i n σ)] ∧ (∀ j, j ∈ l.signers ↔ j.val < p.T) ∧ Valid H key.pub.pk l.msg σ
/-- **A false point of the response is named in (Z1), and the coordinator forms the true signature by (Z2).** Take a setting that meets `Met` with `f ≤ 8` and 11 or more digits, a
cap of 36 or more attempts, lists of 3 to 15 positions, the zero key and matrix, zero noise and a constant hash with an admitted challenge. Let one cheater among the first `T`
holders follow the steps, but add `far` to its points of responses. After two steps of the rule, with a chance of at least 0.53, the list has ended with an event that names it alone
and with the signature of the true values at the first position that passes, which the stock verifier accepts. Only (Z1) and (Z2)
give an end of this form. But for `2^-61` the only other end is a refusal at all positions. -/
theorem false_point_named (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine {j} C' (bits 256)) (hj : j.val < p.T) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted (sampleInBall o)) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed = 0) (tp : t.point = far X) :
    let law := ends {j} (cheat {j} key.pub t) C' Q (fun _ => o) (fun _ => pure 0) key (rule X k msg) 2
    law.toOuterMeasure {r | ¬ (Rescued j (fun _ => o) key r.1.1 r.2.1.2.2 ∨ AllRefused r.1.1)} ≤ .ofReal (bits 61) ∧
      .ofReal 0.53 ≤ law.toOuterMeasure {r | Rescued j (fun _ => o) key r.1.1 r.2.1.2.2} := by
  refine tested h hf hr fine hQ k1 k5 hA hs adm tk tc ts (Rescued j (fun _ => o) key) fun b x l r V who late how => ?_
  rcases r with ⟨i, n, σ⟩ | _ | _ | _ | _ | ⟨ev, _ | ⟨i, σ⟩⟩
  rotate_left
  iterate 5 exact False.elim how
  rotate_left
  · obtain ⟨good, z, y, r, rfl, true⟩ := how
    exact (shifted_far h.ok ((who j).2 hj) tp true good).elim
  · exact ⟨l, _, i, σ, namedInList rfl how.1 late, how.2.1, how.2.2.1⟩
/-- **Cheaters that follow the steps sign with the others.** In the same setting, let any set of at most `f` cheaters send true keys, Commits, terms and points. After two steps of the
rule, with a chance of at least 0.53, no event has occurred and the first `T` holders, whether corrupt or not, have signed a list with a signature that the stock verifier accepts. But
for `2^-61` the only other end is a refusal at all positions, also with no event. -/
theorem followers_sign (h : Met p d X) (hf : p.f ≤ 8) (hr : 11 ≤ X.digits) (fine : X.Fine C C' (bits 256)) (hQ : 36 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hA : key.1.2 = 0) (hs : key.2 = 0) (adm : Admitted (sampleInBall o)) (tk : t.keys = 0) (tc : t.commit = 0) (ts : t.seed = 0) (tp : t.point = 0) :
    let law := ends C (cheat C key.pub t) C' Q (fun _ => o) (fun _ => pure 0) key (rule X k msg) 2
    law.toOuterMeasure {r | ¬ (SignedCalm (fun _ => o) key r.1.1 ∨ AllRefused r.1.1)} ≤ .ofReal (bits 61) ∧
      .ofReal 0.53 ≤ law.toOuterMeasure {r | SignedCalm (fun _ => o) key r.1.1} := by
  refine tested h hf hr fine hQ k1 k5 hA hs adm tk tc ts (fun B _ => SignedCalm (fun _ => o) key B) fun b x l r V who late how => ?_
  rcases r with ⟨i, n, σ⟩ | _ | _ | _ | _ | ⟨ev, _ | ⟨i, σ⟩⟩
  rotate_left
  iterate 5 exact False.elim how
  rotate_left
  · exact ⟨rfl, rfl, rfl, l, _, i, n, σ, rfl, who, how.1⟩
  · obtain ⟨-, -, -, z, y, r, bad, true⟩ := how
    exact (bad (shifted_zero tp ▸ true)).elim

end RobustTables.Witness.Names
