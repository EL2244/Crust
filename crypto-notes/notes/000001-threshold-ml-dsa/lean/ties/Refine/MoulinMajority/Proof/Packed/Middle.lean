import Refine.MoulinMajority.Proof.Engine.Summed
import Refine.MoulinMajority.Proof.Packed.Party
open Common Moulin MoulinMajority MoulinMajority.Packed
/-! # Rounds 5 to 11 of a packed batch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (RelationsIs Writing Pending PsAre)
open Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} {X : Tables} {role : Role} {n : ℕ} {H H' : Here G} {e : prepare.Early} {d : wire.Landed} {x : Cut G} {common : Bytes}
  {γ : ℕ → Broadcast G} {o : PartyState G} {p : packed.Packed}

theorem _root_.Refine.Moulin.PartIs.of_fields {b : MoulinMajority.Message G} {fs fs' m} (h : Moulin.PartIs X role H b fs m) (e : fs = fs') :
    Moulin.PartIs X role H b fs' m := e ▸ h
theorem unsent {r v seen} (h : RelationsIs r v seen [] true) : RelationsIs r v seen [] false :=
  ⟨h.x, h.y, h.products, h.rest, h.waiting, h.masks, h.sum, h.count, h.short, h.room⟩
/-- Relations with no claim send nothing. -/
theorem idle_waiting {r : relations.Relations} (h : ∀ v, RelationsIs r v [] [] false) : relations.Relations.impl.waiting r ⦃ z =>
    (show alloc.vec.Vec U64 from z.1).val = [] ∧ ∀ v, RelationsIs z.2 v [] [] false ⦄ :=
  spec_mono (spec_all (A := fun _ => True) (a₀ := 0) trivial fun v _ => Eng.waiting_spec (h v)) fun _ hz =>
    ⟨List.eq_nil_of_length_eq_zero (hz 0 trivial).1.length, fun v => unsent (hz v trivial).2⟩

/-- The state after the round, from the state q in which the relations are written. -/
theorem state_next {t : MoulinMajority.Task G} {i : Party G} (h3 : 3 ≤ n) (h9 : n ≤ 9) (S : State t i γ o role n p) {q : packed.Packed} {r sec : relations.Relations}
    {im : alloc.vec.Vec U32} (hp : role ≠ .follower → Wrote t i γ (vals t i o) n p q ∧
      RelationsIs r (vals t i o) (seenTo t γ (n + 1)) (waitAt t (γ 3) (n + 2)) true)
    (hf : role = .follower → q = p ∧ ∀ v, RelationsIs r v [] [] false)
    (h7 : n = 5 → role ≠ .follower → i ∈ t.signers → RelationsIs sec (vals t i o) [] (waitKept t (γ 3)) true)
    (h7' : n = 5 → role = .follower ∨ i ∉ t.signers → ∀ v, RelationsIs sec v [] [] false) (hs : n ≠ 5 → sec = q.second)
    (h8 : n = 6 → HoldsQ im.val (1536 * t.attempts) (γ 7).word) (hi : n ≠ 6 → im = q.images) :
    State t i γ o role (n + 1) { q with work := { q.work with relations := r }, second := sec, images := im } := by
  have same : q.l = p.l ∧ q.kept = p.kept ∧ q.kept_q = p.kept_q ∧ q.covers = p.covers ∧ q.tied = p.tied ∧ q.images = p.images ∧
      q.outputs = p.outputs ∧ q.parts = p.parts ∧ q.folded = p.folded := by
    by_cases c : role = .follower
    · rw [(hf c).1]; simp
    · exact (hp c).1.same
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := same
  have A := S.all
  have unkept (U : Unkept p) (c : role = .follower ∨ i ∉ t.signers) : Unkept { q with work := { q.work with relations := r }, second := sec, images := im } := by
    have : q.nonces = p.nonces ∧ q.second = p.second ∧ q.correlations = p.correlations := by
      by_cases f : role = .follower
      · rw [(hf f).1]; simp
      · exact (hp f).1.other (c.resolve_left f)
    refine ⟨e2 ▸ U.kept, e3 ▸ U.keptQ, this.1 ▸ U.nonces, e5 ▸ U.tied, this.2.2 ▸ U.correlations, ?_⟩
    by_cases c5 : n = 5
    · exact h7' c5 c
    · show ∀ v, RelationsIs sec v [] [] false
      rw [hs c5, this.2.1]; exact U.second
  refine ⟨⟨e1 ▸ A.layout, fun c => ?_, fun _ => e7 ▸ A.fresh (by omega), by omega, by omega, fun _ => e8 ▸ A.parts (by omega),
    fun _ => e9 ▸ A.folded (by omega)⟩, fun c => ⟨unkept (S.idle c).toUnkept (.inl c), (hf c).2, e9 ▸ (S.idle c).folded⟩, fun c => ?_, fun c m => ?_,
    fun m => unkept (S.helper m) (.inr m)⟩
  · by_cases c6 : n = 6
    · exact h8 c6
    · show HoldsQ im.val _ _
      rw [hi c6, e6]; exact A.images (by omega)
  · obtain ⟨W, hw⟩ := hp c
    have P := S.plain c
    exact ⟨by omega, fun _ _ => e4 ▸ P.covers (by omega) (by omega), fun _ _ => W.plain, fun _ => W.given, fun _ a => W.next (by omega),
      fun _ _ => hw, by omega, fun a => W.sums (by omega), fun a => W.unmixed (by omega), fun a _ => W.mixed (by omega), fun a => W.bits (by omega),
      fun a b => (show n - 4 = n + 1 - 5 by omega) ▸ W.coins (by omega) (by omega), by omega, by omega, by omega⟩
  · have K := (hp c).1.kept m; have J := S.held c m
    refine ⟨by omega, fun _ => e2 ▸ J.kept (by omega), fun _ => e3 ▸ J.keptQ (by omega), fun a _ => K.given (by omega),
      fun a => ⟨(K.before (by omega)).1, ?_⟩, fun a _ => K.nonces (by omega), fun a => h7 (by omega) c m, fun a _ => ?_,
      fun a _ => K.correlations (by omega), fun _ => e5 ▸ J.untied (by omega), by omega, by omega, by omega, by omega, by omega, by omega⟩
    · show RelationsIs sec _ _ _ _
      rw [hs (by omega)]; exact (K.before (by omega)).2
    · show RelationsIs sec _ _ _ _
      rw [hs (by omega)]; exact K.seen (by omega)

theorem sent_shown (t : MoulinMajority.Task G) (i : Party G) {m : ℕ} (h5 : 5 ≤ m) (h11 : m ≤ 11) :
    ((sentAt t γ i m).body o).covered = covered t i (γ 3) m (showsAt t (γ 3) m) o := by
  rw [sentAt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases c : m < 11
  · rw [if_pos c]
  · rw [if_neg c, if_pos (by omega), show m = 11 by omega]
theorem sent_sum (t : MoulinMajority.Task G) (i : Party G) : ((sentAt t γ i 7).body o).sum =
    o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) := by
  rw [sentAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [if_true]
theorem kept_values (t : MoulinMajority.Task G) (v : Bool → ℕ → Fp) : ((waitKept t (γ 3)).map fun c => onPoints (· v) (c.pairs, c.v) - c.mask v) =
    (List.range (256 * t.attempts)).map fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (· v)) :=
  List.ext_getElem (by simp [waitKept, crossRelations]) fun j a _ => by
    have lt : j < (crossRelations t (γ 3)).length := by simpa [waitKept] using a
    have e : (crossRelations t (γ 3))[j].2 = -keptValue t (2816 + j) := by simp only [crossRelations, List.getElem_map, List.getElem_range]
    simp only [waitKept, List.getElem_map, List.getElem_zipIdx, List.getElem_range, List.getElem?_eq_getElem lt, Option.elim_some, onPoints, e, zero_add,
      (evals_at v).neg, (evals_at v).zero, add_zero, sub_eq_add_neg]

theorem program_round (h3 : 3 ≤ n) (h9 : n ≤ 9) (R : Round X role n H H' e d x common γ o) (S : State H'.l.task H'.l.party γ o role n p) :
    packed.Packed.program (X := X.ext) p e d ⦃ Sends X role (n + 2) H' γ o ⦄ := by
  have h := S.all.layout; have ok := h.ok
  have Sh := shaped ok γ (R.goes 3 h3)
  obtain ⟨t0, t16, c0, c1, b1, k32, k63, mx⟩ := sizes h
  have hN := R.round; have hg := R.early.ch.group; have ta := R.early.task.attempts; have nv := Key.n_val'
  have eqN (k : Usize) : e.ch.round = k ↔ n + 2 = k.val := ⟨fun c => c ▸ hN.symm, fun c => UScalar.eq_of_val_eq (hN.trans c)⟩
  have pf : programFields H'.l = H'.l.task.rounds.getD (n + 1) [] := by rw [programFields, if_neg (by rw [R.count']; omega), R.fields']
  rw [rounds_eq ok.packed] at pf
  obtain ⟨s, es⟩ : ∃ s, s = sentAt H'.l.task γ H'.l.party (n + 2) := ⟨_, rfl⟩
  have sh : (s.body o).covered = covered H'.l.task H'.l.party (γ 3) (n + 2) (showsAt H'.l.task (γ 3) (n + 2)) o :=
    es ▸ sent_shown _ _ (by omega) (by omega)
  have pk : (H'.sent' s).l.picks = [] := by
    have := (sent_plain (t := H'.l.task) (γ := γ) (i := H'.l.party) (n := n + 2) (by omega) (by omega)).1
    rw [← es] at this
    simp only [Here.sent', Here.sending, Here.staged, this]
  unfold packed.Packed.program Sends
  rw [← es]
  refine spec_bind R.early.ch.is_party fun b hb => ?_
  refine spec_bind (Pₘ := fun q => (role ≠ .follower → Wrote H'.l.task H'.l.party γ (vals H'.l.task H'.l.party o) n p q) ∧ (role = .follower → q = p))
    ?_ fun q ⟨hq, hq'⟩ => ?_
  · by_cases c : role = .follower
    · rw [hb, if_neg (by simpa using c)]; exact (spec_ok _).2 ⟨fun a => absurd c a, fun _ => rfl⟩
    · rw [hb, if_pos (by simpa using c)]; exact spec_mono (relations_spec h3 h9 R S c _ hN) fun q W => ⟨fun _ => W, fun a => absurd a c⟩
  have lq : LayoutIs q.l H'.l.task := by
    by_cases c : role = .follower
    · exact hq' c ▸ h
    · exact (hq c).same.1 ▸ h
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 × relations.Relations => (role ≠ .follower → Fps z.1.val (showsAt H'.l.task (γ 3) (n + 2)).length
      (fun j => (showsAt H'.l.task (γ 3) (n + 2))[j]?.elim 0 fun y => onPoints (· (vals H'.l.task H'.l.party o)) (y.pairs, y.l)) ∧
      RelationsIs z.2 (vals H'.l.task H'.l.party o) (seenTo H'.l.task γ (n + 1)) (waitAt H'.l.task (γ 3) (n + 2)) true) ∧
      (role = .follower → z.1.val = [] ∧ ∀ v, RelationsIs z.2 v [] [] false)) ?_ ?_
  · by_cases c : role = .follower
    · exact spec_mono (idle_waiting (hq' c ▸ (S.idle c).relations)) fun z hz => ⟨fun a => absurd c a, fun _ => hz⟩
    · exact spec_mono (Eng.waiting_spec (hq c).waits) fun z hz => ⟨fun _ => ⟨waiting_fps (by omega) (by omega) hz.1, hz.2⟩, fun a => absurd a c⟩
  rintro ⟨w, r⟩ ⟨hw, hw'⟩
  dsimp only at hw hw' ⊢
  refine spec_bind (show_spec (role := role) (p := written q r) (i := H'.l.party) (o := o) lq hg e.ch.round (by omega) (by omega) (r := γ 3)
    (fun _ => R.lives ok (by omega)) w (z := showsAt H'.l.task (γ 3) (n + 2)) (L := (H'.sent' s).l) ?_ rfl) ?_
  · split
    · rename_i c; exact (hw' c).1
    · rename_i c
      exact ⟨hN ▸ Sh.lengths.1 _ (mem_Icc.2 ⟨by omega, by omega⟩), (hw c).1, (hq c).same.2.2.2.1 ▸ (S.plain c).covers (by omega) (by omega)⟩
  rintro ⟨fields, entries⟩ ⟨c, u, ec, eu, hc, hu⟩
  dsimp only at ec eu ⊢
  rw [hN] at hc hu
  have he : role ≠ .follower → H'.l.party ∈ (Field.packed (n + 2) : MoulinMajority.Field G).senders H'.l.task →
      bytes u.val = (H'.sent' s).entryAt X (s.body o) (.packed (n + 2)) := fun a _ => by rw [entry_shown _ _ (by omega), sh]; exact hu a
  have one : Moulin.PartIs X role (H'.sent' s) (s.body o) [.packed (n + 2)] (fields, entries) := ⟨ec ▸ .cons hc .nil, eu ▸ .cons he .nil⟩
  have next := @state_next G role n γ o p _ _ h3 h9 S q r
  have hp := fun a => And.intro (hq a) (hw a).2
  have hf := fun a => And.intro (hq' a) (hw' a).2
  have word (f : MoulinMajority.Field G) (hf : f matches .image _ | .clear _) (v : pack.Vector) (hv : ShapesAre [v] (entryShape H'.l.task 0 H'.l.party f)) :
      wire.Field.plain e.ch.group .Word (Std.Array.empty Usize).to_slice (Array.make 1#usize [v]).to_slice ⦃ y => FieldIs (H'.sent' s).l y f ⦄ := by
    cases f with
    | image m => exact plain_spec (l := (H'.sent' s).l) (f := .image m) hg rfl rfl (by simp [Field.senders, placesOf, nats]; rfl) fun j _ => by rw [one_slice]; exact hv
    | clear m => exact plain_spec (l := (H'.sent' s).l) (f := .clear m) hg rfl rfl (by simp [Field.senders, placesOf, nats]; rfl) fun j _ => by rw [one_slice]; exact hv
    | _ => cases hf
  simp only [uncurry_apply_pair, eqN, Std.lift, bind_tc_ok, empty_eq]
  by_cases c7 : n = 5
  · subst c7
    rw [if_pos (show 5 + 2 = (7#usize : Usize).val from rfl)]
    let y (j : ℕ) : Fp := (crossRelations H'.l.task (γ 3))[j]?.elim 0 (onPoints (eval H'.l.task H'.l.party o))
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec U64 × relations.Relations => (role ≠ .follower → H'.l.party ∈ H'.l.task.signers →
        Fps z.1.val (256 * H'.l.task.attempts) y ∧ RelationsIs z.2 (vals H'.l.task H'.l.party o) [] (waitKept H'.l.task (γ 3)) true) ∧
        (role = .follower ∨ H'.l.party ∉ H'.l.task.signers → z.1.val = [] ∧ ∀ v, RelationsIs z.2 v [] [] false)) ?_ ?_
    · by_cases k : role = .follower ∨ H'.l.party ∉ H'.l.task.signers
      · refine spec_mono (idle_waiting ?_) fun z hz => ⟨fun a b => (k.elim a (· b)).elim, fun _ => hz⟩
        by_cases a : role = .follower
        · exact hq' a ▸ (S.idle a).second
        · exact ((hq a).other (k.resolve_left a)).2.1 ▸ (S.helper (k.resolve_left a)).second
      · rw [not_or, not_not] at k
        exact spec_mono (Eng.waiting_spec (((hq k.1).kept k.2).waits rfl)) fun z hz => ⟨fun _ _ => ⟨fps_of (Eq.subst (motive := PsAre _) (kept_values _ _) hz.1), hz.2⟩,
          fun a => (a.elim k.1 (· k.2)).elim⟩
    rintro ⟨w2, sec⟩ ⟨k1, k2⟩
    dsimp only at k1 k2 ⊢
    step as ⟨i, ei⟩
    rw [nv, ta] at ei
    have two : (∀ z ∈ w2.val, FpOk z) ∧ w2.val.length ≤ 2 ^ 24 := by
      by_cases k : role = .follower ∨ H'.l.party ∉ H'.l.task.signers
      · simp [(k2 k).1]
      · rw [not_or, not_not] at k
        exact ⟨(psAre_of (k1 k.1 k.2).1).1, by rw [(k1 k.1 k.2).1.1]; omega⟩
    refine spec_bind (engine_summed_any R.early.ch (fun _ => R.early.named (by rw [R.count']; omega))
      (fun S key ρ a => ok.packed (by rw [a]; rfl)) (by omega) w2 i (by omega) (x := y)
      (fun a => ei ▸ (k1 a.1 (ok.facts.dealers (List.mem_toFinset.2 a.2))).1) two.1 two.2) ?_
    rintro ⟨first, sums⟩ hm
    have ln := (hm H' { sum := H'.own.padded H'.l.task H'.l.party e.ch.round.val i.val y } rfl rfl fun _ _ => rfl).lengths
    dsimp only at ln ⊢
    step as ⟨f, ef⟩
    rw [field_clone, bind_tc_ok]
    refine spec_bind (push_eq _ _ (by simp [ln.1])) fun f1 g1 => spec_bind Key.len_k fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (values_q_spec i2) fun v hv => spec_bind (word (.image (1536 * H'.l.task.attempts)) rfl v (.cons (by rw [e2, e1, ta] at hv; exact hv) .nil))
      fun f2 g2 => spec_bind (push_eq _ _ (by simp [g1, ln.1])) fun f3 g3 => ?_
    step as ⟨u', _, eu', _⟩
    rw [Eng.take_secret, bind_tc_ok]
    refine spec_bind (push_eq _ _ (by simp [ln.2])) fun s1 j1 => spec_bind (push_eq _ _ (by simp [j1, ln.2])) fun s2 j2 =>
      (spec_ok _).2 ⟨fun _ eo => ?_, next hp hf (fun _ a b => (k1 a b).2) (fun _ a => (k2 a).2) (fun a => absurd rfl a) (by omega) fun _ => rfl⟩
    rw [pf]
    refine (((hm (H'.sent' s) (s.body o) rfl rfl fun j _ => ?_).push (m' := (f1, s1)) (c := f) (y := u') (by simpa [ef, ec] using hc)
      ((show u = u' by simp [eu', eu]) ▸ he) g1 j1).push (m' := (f3, s2)) g2 (fun _ _ => rfl) g3 j2).of_fields (by rw [ei]; rfl)
    rw [es, hN, ei, ← eo, sent_sum]
  rw [if_neg (by simpa using c7)]
  by_cases c8 : n = 6
  · subst c8
    rw [if_pos (show 6 + 2 = (8#usize : Usize).val from rfl)]
    refine spec_bind (R.landed.values_word (b := true) side_q (n := 2#usize) (m := 1536 * H'.l.task.attempts) (by rw [R.fields, rounds_eq ok.packed]; rfl)
      (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun v hv => (spec_ok _).2 ⟨fun _ _ => pf ▸ one,
      next hp hf (by omega) (by omega) (fun _ => rfl) (fun _ => by rw [R.reply]; exact holdsIn_q.1 hv) fun a => absurd rfl a⟩
  rw [if_neg (by simpa using c8)]
  by_cases c11 : n = 9
  · subst c11
    rw [if_pos (show 9 + 2 = (11#usize : Usize).val from rfl)]
    refine spec_bind (lq.shown_spec 11#usize (by simp) (by simp)) fun i ei => ?_
    have : openedIn H'.l.task 11 ≤ 2 ^ 20 := by simp [openedIn, Packed.ahead, zeroed]; omega
    have : q.l.k.val * i.val ≤ 63 * 2 ^ 20 := Nat.mul_le_mul (by rw [lq.k]; exact k63) (ei ▸ this)
    step as ⟨i1, e1⟩; step as ⟨v, hv⟩
    refine spec_bind (word (.clear (H'.l.task.slots * openedIn H'.l.task 11)) rfl v (.cons (by rw [e1, ei, lq.k] at hv; exact hv) .nil)) fun f g =>
      spec_bind (push_eq _ _ (by simp [ec])) fun f1 g1 => spec_bind (echo_spec (l := (H'.sent' s).l) hg (w := "held") (F := [])
        (by rw [pk]; decide +kernel) .nil) fun f2 g2 => spec_bind (push_eq _ _ (by simp [g1, ec])) fun f3 g3 =>
      spec_bind (push_eq _ _ (by simp [eu])) fun s1 j1 => spec_bind (push_eq _ _ (by simp [j1, eu])) fun s2 j2 =>
      (spec_ok _).2 ⟨fun _ _ => ?_, next hp hf (by omega) (by omega) (fun _ => rfl) (by omega) fun _ => rfl⟩
    rw [pf]
    exact (one.push (m' := (f1, s1)) g (fun _ _ => rfl) g1 j1).push (m' := (f3, s2)) g2 (fun _ _ => by simp [Here.entryAt, Field.entry, MoulinMajority.pack]) g3 j2
  rw [if_neg (by simpa using c11)]
  refine (spec_ok _).2 ⟨fun _ _ => ?_, next hp hf (fun a => absurd a c7) (fun a => absurd a c7) (fun _ => rfl) (fun a => absurd a c8) fun _ => rfl⟩
  rw [pf]; interval_cases n <;> first | exact one | omega
end Refine.Moulin.Packed
