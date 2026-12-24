import Refine.MoulinMajorityFull.Proof.PartyParts
import Refine.MoulinMajorityFull.Proof.PartyRefMaps
import Rust.MoulinMajorityFull.Types.Error
open Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP ControlFlow alloc.collections.btree.map
namespace RefRuns

abbrev QM := PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ
abbrev QS := SignerQ batch.Ready Signing
def MIs (X : Rust.Ext) (p : Participant) (q : QM) : Prop :=
  Rel.PartyIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) p q
def SIs (X : Rust.Ext) (p : Signer) (q : QS) : Prop :=
  Rel.SignerIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) p q
def DutyFun (X : Rust.Ext) : Prop :=
  ∀ dq d d', Parts.DutyIs X dq d → Parts.DutyIs X dq d' → @host.ChainDone.runOn X d = @host.ChainDone.runOn X d'

def ResIs {α β : Type} (R : α → β → Prop) : core.result.Result α End → Except EndQ β → Prop
  | .Ok a, .ok b => R a b
  | .Err e, .error e' => Parts.endQ e = e'
  | _, _ => False
def StepIs : participant.Step → StepQ → Prop
  | .Send v, .send m | .Report v, .report m | .Last v, .last m | .Complaint v, .complaint m | .Reshared v, .reshared m =>
    bytes v.val = m
  | .Ready, .ready | .Rejected, .rejected | .Listen, .listen => True
  | _, _ => False
def ChainLike (X : Rust.Ext) (c : host.Chain participant.runs.Done) (qc : Chain (DutyQ batch.Ready Signing)) :
    Prop :=
  ∃ d, Parts.DutyIs X qc.duty d ∧ c.c.duty = @host.ChainDone.runOn X d ∧ c.c.tape = qc.tape
def nextShown : core.result.Result Next error.Error → Shown
  | .Ok (.Send m) | .Ok (.Last m) | .Ok (.Complaint m) | .Ok (.Reshared m) => .sent (msgOf (bytes m.val))
  | .Ok (.Report r) => .report (bytes r.val)
  | _ => .sent none
def showShown : core.result.Result (alloc.vec.Vec U8) error.Error → Shown
  | .Ok m => .sent (msgOf (bytes m.val))
  | .Err _ => .sent none
def handle (h : signer.party.Run) : ℕ × ℕ := (UScalar.val h.1, Rel.num h.2)

theorem refruns_iter_loop {K V σ β : Type} (body : Iter K V × σ → Result (ControlFlow (Iter K V × σ) β))
    (I : List (K × V) → σ → Prop) (post : β → Prop) (items : List (K × V)) (s : σ) (h0 : I items s)
    (hs : ∀ x rest s, I (x :: rest) s → body (⟨x :: rest⟩, s) ⦃ r => ∃ s', r = cont (⟨rest⟩, s') ∧ I rest s' ⦄)
    (hd : ∀ s, I [] s → body (⟨[]⟩, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨items⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => x.1.items.length) (fun x => I x.1.items x.2) post body (⟨items⟩, s) ?_ h0
  rintro ⟨⟨it⟩, s⟩ h
  cases it with
  | nil => exact spec_mono (hd s h) fun _ ⟨y, e, hy⟩ => e ▸ hy
  | cons x rest =>
    refine spec_mono (hs x rest s h) ?_
    rintro _ ⟨s', rfl, h'⟩
    exact ⟨h', by simp⟩

abbrev Span := core.ops.range.Range Usize
theorem refruns_span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') → I b.val s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_
    ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

abbrev WEntry := participant.Run × participant.Run × Usize × host.Chain participant.runs.Done
def owned (run : participant.Run) (items : List WEntry) : List participant.Run :=
  (items.filter fun e => decide (e.1 = run ∨ e.2.1 = run)).map Prod.fst

theorem refruns_drop_loop (run : participant.Run) (items : List WEntry) (gone : alloc.vec.Vec participant.Run)
    (hn : gone.val.length + items.length ≤ Usize.max) :
    Participant.drop_steps_loop ⟨items⟩ run gone ⦃ g => g.val = gone.val ++ owned run items ⦄ := by
  unfold Participant.drop_steps_loop
  refine refruns_iter_loop _ (fun rest g => g.val ++ owned run rest = gone.val ++ owned run items ∧
    g.val.length + rest.length ≤ Usize.max) _ items gone ⟨by simp, hn⟩ ?_ ?_
  · rintro ⟨k, o, f, c⟩ rest g ⟨e, hl⟩
    simp only [List.length_cons] at hl
    simp only [Participant.drop_steps_loop.body, Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_tc_ok, participant.Run.Insts.CoreCmpPartialEqRun.eq, Std.uncurry_apply_pair, decide_eq_true_eq]
    have hk : owned run ((k, o, f, c) :: rest) = if k = run ∨ o = run then k :: owned run rest else owned run rest := by
      by_cases h : k = run ∨ o = run <;> simp [owned, h]
    split_ifs with h1 h2
    · refine spec_bind (alloc.vec.Vec.push_spec g k (by omega)) fun g' hg' => (spec_ok _).2 ⟨g', rfl, ?_, ?_⟩
      · rw [hg', List.append_assoc, ← e, hk, if_pos (.inl h1)]; rfl
      · rw [hg']; simp only [List.length_append, List.length_singleton]; omega
    · refine spec_bind (alloc.vec.Vec.push_spec g k (by omega)) fun g' hg' => (spec_ok _).2 ⟨g', rfl, ?_, ?_⟩
      · rw [hg', List.append_assoc, ← e, hk, if_pos (.inr h2)]; rfl
      · rw [hg']; simp only [List.length_append, List.length_singleton]; omega
    · refine (spec_ok _).2 ⟨g, rfl, ?_, by omega⟩
      rw [← e, hk, if_neg (by tauto)]
  · rintro g ⟨e, -⟩
    simp only [Participant.drop_steps_loop.body, Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      bind_tc_ok]
    exact ⟨g, rfl, by simpa [owned] using e⟩

theorem refruns_forget {V' : Type} {R : participant.Run × Usize × host.Chain participant.runs.Done → V' → Prop}
    (p : Participant) {f : ℕ → Option V'} (h : Rel.MapIs Rel.runOrder Rel.num R p.waiting f) (runs : Slice participant.Run) :
    Participant.forget p runs ⦃ p' => p' = { p with waiting := p'.waiting } ∧
      Rel.MapIs Rel.runOrder Rel.num R p'.waiting (fun c => if c ∈ runs.val.map Rel.num then none else f c) ⦄ := by
  unfold Participant.forget Participant.forget_loop
  refine refruns_span_loop _ (fun i s => s = { p with waiting := s.waiting } ∧
    Rel.MapIs Rel.runOrder Rel.num R s.waiting (fun c => if c ∈ (runs.val.take i).map Rel.num then none else f c)) _
    0#usize (Slice.len runs) p (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · intro i it it' s _ hi e ⟨hs, hw⟩
    simp only [Participant.forget_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have hi' : i.val < runs.length := by simpa using hi
    refine spec_bind (Slice.index_usize_spec runs i hi') fun r hr => ?_
    refine spec_bind (@Rel.MapIs.remove _ _ _ _ _ _ _ _ _ _ _ Rel.num_inj Rel.run_cmp hw r) fun y hy' => ?_
    obtain ⟨-, hy⟩ := hy'
    obtain ⟨o', m'⟩ := y
    refine (spec_ok _).2 ⟨_, rfl, by rw [hs], ?_⟩
    convert hy using 1
    funext c
    have ht : (runs.val.take (i.val + 1)).map Rel.num = (runs.val.take i.val).map Rel.num ++ [Rel.num r] := by
      rw [hr, List.take_add_one, List.getElem?_eq_getElem hi', List.map_append]; rfl
    by_cases hc : c = Rel.num r
    · subst hc; simp [ht]
    · simp only [ht, List.mem_append, List.mem_singleton, hc, or_false, Function.update_of_ne hc]
  · intro it it' s e ⟨hs, hw⟩
    simp only [Participant.forget_loop.body, e, bind_tc_ok,
      Std.uncurry_apply_pair, spec_ok]
    refine ⟨s, rfl, hs, ?_⟩
    simpa using hw

theorem refruns_look_mem {K V : Type} [LinearOrder K] {l : List (K × V)} {k : K} {v : V} (h : Map.look l k = some v) :
    (k, v) ∈ l := by
  unfold Map.look at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some he
  have hk : e.1 = k := by simpa using List.find?_some he
  rwa [← hk]
theorem refruns_mem_look {K V : Type} [LinearOrder K] {l : List (K × V)} (hl : Map.Rises l) {k : K} {v : V}
    (h : (k, v) ∈ l) : Map.look l k = some v := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    have hx : ∀ y ∈ l, x.1 < y.1 := (List.pairwise_cons.1 hl).1
    rcases List.mem_cons.1 h with e | e
    · subst e; simp [Map.look]
    · have hne : x.1 ≠ k := fun c => lt_irrefl _ (c ▸ hx _ e)
      have := ih (List.pairwise_cons.1 hl).2 e
      simp only [Map.look] at this ⊢
      simp [hne, this]

theorem refruns_owned_iff {V' : Type} {R : participant.Run × Usize × host.Chain participant.runs.Done → ℕ × V' → Prop}
    (hR : ∀ v x, R v x → Rel.num v.1 = x.1) {m : BTreeMap participant.Run (participant.Run × Usize × host.Chain participant.runs.Done) Global}
    {f : ℕ → Option (ℕ × V')} (hw : Rel.MapIs Rel.runOrder Rel.num R m f) (r : participant.Run) {c : ℕ} {x : ℕ × V'}
    (hx : f c = some x) : c ∈ (owned r m.items).map Rel.num ↔ (c = Rel.num r ∨ x.1 = Rel.num r) := by
  obtain ⟨k, rfl⟩ : ∃ k, Rel.num k = c := by
    by_contra hc; simp only [not_exists] at hc; rw [hw.onto c hc] at hx; cases hx
  have hh := hw.holds k
  rw [hx] at hh
  obtain ⟨v, hv, hr⟩ : ∃ v, @Map.look _ _ Rel.runOrder m.items k = some v ∧ R v x := by
    revert hh; generalize @Map.look _ _ Rel.runOrder m.items k = a; intro hh
    cases hh with | some h => exact ⟨_, rfl, h⟩
  have hmem := @refruns_look_mem _ _ Rel.runOrder _ _ _ hv
  have e1 := hR v x hr
  constructor
  · intro hc
    obtain ⟨k', hk', e⟩ := List.mem_map.1 hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hk'
    have hk := Rel.num_inj e
    obtain ⟨he'm, hcond⟩ := List.mem_filter.1 he'
    have hlook := @refruns_mem_look _ _ Rel.runOrder _ hw.rises e'.1 e'.2 he'm
    rw [hk, hv] at hlook
    simp only [decide_eq_true_eq] at hcond
    rcases hcond with h1 | h1
    · exact .inl (by rw [← hk, h1])
    · refine .inr ?_
      rw [← e1]; cases hlook; rw [h1]
  · intro hc
    refine List.mem_map.2 ⟨k, List.mem_map.2 ⟨(k, v), List.mem_filter.2 ⟨hmem, ?_⟩, rfl⟩, rfl⟩
    simp only [decide_eq_true_eq]
    rcases hc with h1 | h1
    · exact .inl (Rel.num_inj h1)
    · exact .inr (Rel.num_inj (e1.trans h1))
end RefRuns
end Refine.MoulinMajorityFull
