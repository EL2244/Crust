import MoulinTables.Witness.Wire.Run.Late

/-! # Lists are served alike on messages: the verdict and the later requests -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide Ext beside parties)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {V₀ : Vault p}
  {e : Name → Vec 5 Fq}

section Acts
variable {B : Book p} {F : Finset p.Party} {k : Public} {j : p.Party} {n : Name} {o : Open p} {toss : Toss} {reply : List Fp} {more : ℕ}
theorem ask_no (h : ∀ r, B.records n = some r → ¬ (r.asked < r.ready ∧ r.passed = none)) : B.act C F Q k (.ask n) = pure (none, B) := by
  rw [Book.act]
  cases hr : B.records n with
  | none => rfl
  | some r => simp only [Option.elim_some]; split; exacts [if_neg (h r hr), rfl]
theorem ask_yes {r x y} (hr : B.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hy : r.masks[r.asked]? = some y)
    (c : r.asked < r.ready ∧ r.passed = none) : B.act C F Q k (.ask n) = (fun z => (some z,
      B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked })) <$> vault (.verdict x.attempt x.kit y.1 y.2) := by
  simp only [Book.act, hr, hx, hy, Option.elim_some]; exact if_pos c
def Steps (o : Open p) (reply : List Fp) (more : ℕ) : Prop :=
  reply.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ o.view.list.positions.length ∧ 0 < reply.length + more
theorem step_no (h : ∀ o, B.lists j n = some o → ¬ Steps o reply more) : B.act C F Q k (.step j n toss reply more) = pure (none, B) := by
  rw [Book.act]
  cases ho : B.lists j n with
  | none => rfl
  | some o => exact if_neg (h o ho)
/-- The record after a complete step. -/
def filed (B : Book p) (n : Name) (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ) (r : Record p) (M : List (Chal × Fp)) : Book p :=
  let ok := r.true ∧ (next o toss reply more).toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)
  B.note n { r with masks := r.masks ++ M, true := ok, ready := if ok then o.chals.length else r.ready }
/-- A later request, after its picks. -/
def afterPicks (C : Finset p.Party) (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ) (picks : List (Option Chal)) :
    Code p (Option (Option (List Fp)) × Book p) :=
  if none ∈ picks then pure (none, B.leave j n fun _ => False) else
    let B' := B.stepped j n o toss reply more (picks.filterMap id)
    (B.records n).elim (pure (some none, B')) fun r => if B'.Agreed C (next o toss reply more) then do
        let D : List Fp ← ((new o more).zip (picks.filterMap id)).mapM fun x => vault (.mask x.1.attempt x.1.kit x.2)
        pure (some (some D), filed B' n o toss reply more r ((picks.filterMap id).zip D))
      else pure (some none, B')
theorem step_yes (ho : B.lists j n = some o) (c : Steps o reply more) : B.act C F Q k (.step j n toss reply more) =
    (List.range' o.chals.length more).mapM (pick k o.view.list (next o toss reply more).toss) >>= afterPicks C B j n o toss reply more := by
  rw [Book.act, ho]; exact if_pos c
theorem law_masks {h : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)} {V : Vault p} {d : Name → Name → Chal → Fp}
    (hd : ∀ a κ c, h (.inr (.mask a κ c)) V = .pure (d a κ c, V)) (xs : List (Position × Chal)) :
    lawWith h (List.mapM (β := Fp) (fun x => vault (.mask x.1.attempt x.1.kit x.2)) xs) V = .pure (xs.map fun x => d x.1.attempt x.1.kit x.2, V) :=
  Honest.law_mapM (fun x => by rw [vault, lawWith_call]; exact hd x.1.attempt x.1.kit x.2) xs
theorem zip_new {v : View p} (hv : v.list = o.view.list) (h : o.chals.length + more ≤ o.view.list.positions.length) {β : Type} (c : ℕ → Chal)
    (f : Position × Chal → β) : ((new o more).zip ((List.range' o.chals.length more).map c)).map f =
      (List.range' o.chals.length more).map fun i => f (position v i, c i) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : o.chals.length + i < o.view.list.positions.length := by simp at h2; omega
  simp [position, hv, List.getD, List.getElem?_eq_getElem this]
end Acts
theorem opens_pure (T : Tally R) (i v s) : ∃ o, lawWith (wire H g key C C' Q) (T.opens C i v) s = .pure (o, s) := ⟨_, by
  rw [Tally.opens, lawWith_seq, Honest.law_each (a := fun j => bodyAt g v i j _) fun j => wire_hash .., PMF.pure_bind, lawWith_seq,
    Honest.law_each (a := fun j => lockAt g v i j _) fun j => wire_hash .., PMF.pure_bind, lawWith_pure]⟩

variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hp hR hC hf
theorem alike_ask (short : size key.2.1 ≤ 4) (tame : ∀ a, size (centred (e a + (V₀.nonces a).mask)) < 2 ^ 20 - 196) (n) :
    AlikeIf H g key C C' Q V₀ e (Wide C C' g) (.ask n) := alike_if fun T ρ nm cm sh t wide => by
  have k : T.book.key = _ := t.keyed
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
  have tG := t.told G hG
  rw [clerk]
  by_cases c : ∃ r, T.book.records n = some r ∧ r.asked < r.ready ∧ r.passed = none
  · obtain ⟨r, hr, c⟩ := c
    obtain ⟨u, y⟩ := tG.records n r hr
    obtain ⟨v, hv, w⟩ := y.good _ c.1
    obtain ⟨rn, va, -, -, -, -, -, pk⟩ := tG.sound.records n r hr
    obtain ⟨j, hj, -, hj'⟩ := exists_common hp hf.le va va
    have hj : j ∈ v.list.signers \ C := mem_sdiff.2 ⟨w.list ▸ hj, fun x => hj' (hC x)⟩
    have hd := tG.heard w.agreed hj
    have lt : r.asked < v.total := w.released.2.trans_le (Sums.done_le v)
    have lp : r.asked < v.list.positions.length := lt.trans_le hd.total
    have i16 : (Fin.ofNat 16 r.asked).val = r.asked := Nat.mod_eq_of_lt (lp.trans_le hd.valid.2.2.2.1)
    obtain ⟨seeds, hs, op⟩ := law_opens hp hR hC hf hd (Locks.steps_of_total lt.pos) Q w.keyed (i := .ofNat 16 r.asked) (i16.symm ▸ w.released)
      (fun m hm l hl => by rw [w.list, rn, y.seeds m (i16 ▸ hm) l (w.list ▸ hl), c.2, if_neg nofun])
      (⟨{ T.book with records := ρ }, nm, cm⟩, { V₀ with shifts := sh })
    have hx : r.list.positions[r.asked]? = some (position v r.asked) := by rw [← w.list]; simp [position, List.getD, lp]
    have rep := w.true.2 _ w.released.2
    simp only [i16, passes_iff, rep] at hs op
    rw [hr, Option.bind_some, hv, Option.map_some]
    dsimp only
    rw [lawWith_seq, op, PMF.pure_bind, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), ask_yes hr hx w.mask c]
    simp only [lawWith_map, vault, lawWith_call, heard, told, beside, Vault.answer, pure, PMF.pure_map, maskOf]
    set z := (V₀.nonces (position v r.asked).attempt).mask + scale (chalOf H key G v r.asked) (modq key.2.1) with hz
    have fit := fit_chalOf ((tG.shape j v (w.agreed j hj)).2.1 _ lt)
    have sz : size (centred (z + e (position v r.asked).attempt)) < 2 ^ 20 := by
      have a := size_add (e (position v r.asked).attempt + (V₀.nonces (position v r.asked).attempt).mask) (scale (chalOf H key G v r.asked) (modq key.2.1))
      have b := size_centred_scale (w := 49) fit.2.2 (modq key.2.1)
      have d := size_centred_modq key.2.1
      have := tame (position v r.asked).attempt
      rw [show z + e (position v r.asked).attempt = _ by rw [hz, add_comm, ← add_assoc]]
      omega
    have tw (z : Option (Vec 5 Fq)) := t.twin.change (B' := T.book.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) (ρ' := ρ) rfl rfl
      fun m => by rw [note_records]; split_ifs with a; exacts [by simp [a, t.twin.records n |>.not.2 (by simp [hr])], t.twin.records m]
    by_cases b : (V₀.kits (position v r.asked).kit).Passes .three (index p.seeds (numberOf H key G V₀ v r.asked))
    · simp only [if_pos b] at hs ⊢
      have d : decode (R := R) C v.list.signers (fun j => lockAt g v (.ofNat 16 r.asked) j (Named.accept C' {} (kitKeys g v.list r.asked) j) -
          lockAt g v (.ofNat 16 r.asked) j (seeds j)) = 0 := by
        rw [decode_congr (Z' := fun _ => 0) fun j hj => by rw [hs j (mem_sdiff.1 hj).1, sub_self]]
        funext i; simp [decode]
      rw [d, add_zero, if_pos (show IsShort _ from sz), modq_scale]
      exact Joint.pure ⟨rfl, rfl, rfl, tw _, rfl, k, fun G' h' => (t.told G' h').ask hr c.1 c.2 (some z) (seeds := seeds) (by simpa [← w.list] using hs) rfl⟩
    · simp only [if_neg b] at hs ⊢
      have d : 2 ^ 21 ≤ size (centred (decode (R := R) C v.list.signers fun j => lockAt g v (.ofNat 16 r.asked) j
          (Named.accept C' {} (kitKeys g v.list r.asked) j) - lockAt g v (.ofNat 16 r.asked) j (Named.seeds C' {} (kitKeys g v.list r.asked) j).1)) := by
        have := wide j v (w.agreed j hj) (.ofNat 16 r.asked) (i16.symm ▸ w.released) hd.valid.2.1
        rw [i16] at this
        unfold lockAt kitKeys; unfold position at this; exact this
      rw [decode_congr (Z' := fun j => lockAt g v (.ofNat 16 r.asked) j (Named.accept C' {} (kitKeys g v.list r.asked) j) -
        lockAt g v (.ofNat 16 r.asked) j (Named.seeds C' {} (kitKeys g v.list r.asked) j).1) fun j hj => by rw [hs j (mem_sdiff.1 hj).1], if_neg]
      · exact Joint.pure ⟨rfl, rfl, rfl, tw none, rfl, k, fun G' h' => (t.told G' h').ask hr c.1 c.2 (none : Option Unit) (seeds := seeds)
          (by simpa [← w.list] using hs) rfl⟩
      · intro s
        generalize decode (R := R) C v.list.signers _ = J at s d
        have := size_sub (z + J + e (position v r.asked).attempt) (z + e (position v r.asked).attempt)
        rw [show z + J + e (position v r.asked).attempt - (z + e (position v r.asked).attempt) = J by abel] at this
        unfold IsShort at s
        omega
  · have no := ask_no (C := C) (F := C') (Q := Q) (k := key.pub) fun r hr x => c ⟨r, hr, x⟩
    split
    next r v hv =>
      obtain ⟨r', hr, hv⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨_, -, x⟩ := Option.map_eq_some_iff.1 hv
      obtain rfl : r' = r := congrArg Prod.fst x
      obtain ⟨o, op⟩ := opens_pure (H := H) (g := g) (key := key) (C := C) (C' := C') (Q := Q) T (.ofNat 16 r'.asked) v
        (⟨{ T.book with records := ρ }, nm, cm⟩, { V₀ with shifts := sh })
      rw [lawWith_seq, op, PMF.pure_bind, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), no, lawWith_pure, lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, rfl, rfl, t.twin, rfl, k, fun G' h' => (t.told G' h').seed hr _⟩
    next =>
      rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), no, lawWith_pure, lawWith_pure, PMF.pure_map]
      exact Joint.pure ⟨rfl, t⟩

theorem alike_step (j n toss reply more) : Alike H g key C C' Q V₀ e (.step j n toss reply more) := alike_of fun T ρ nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  rw [clerk, lawWith_seq, wire_call H g key C C' Q (.step j n toss reply more) _ _ trivial, PMF.bind_map, step_act (by exact k)]
  by_cases c : ∃ o, T.book.lists j n = some o ∧ Steps o reply more
  swap
  · have no {B : Book p} (h : B.lists = T.book.lists) : B.act C C' Q key.pub (.step j n toss reply more) = pure (none, B) :=
      step_no fun o ho x => c ⟨o, h ▸ ho, x⟩
    rw [no rfl, no (by rfl)]
    simp only [lawWith_pure, PMF.pure_bind, comp_apply, Desk.note, Option.map_none, Option.bind_none]
    rw [lawWith_seq, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), no (by rfl), lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith_pure]
    exact Joint.pure ⟨rfl, t⟩
  obtain ⟨o, ho, c⟩ := c
  have yes {B : Book p} (h : B.lists = T.book.lists) := step_yes (C := C) (Q := Q) (F := C') (k := key.pub) (toss := toss) (B := B) (h ▸ ho) c
  rw [yes rfl, yes (by rfl), lawWith_seq, lawWith_seq, law_picks plain_beside, law_picks plain_faint, PMF.bind_bind]
  refine (Joint.diag (Rel := fun a b => a = b ∧ a ∈ PMF.support _) fun _ ha => ⟨rfl, ha⟩).bind ?_
  rintro ⟨picks, V⟩ _ ⟨rfl, ha⟩
  obtain ⟨gr, pk, again⟩ := picked_facts _ _ _ _ _ ha
  have sec : V = { V₀ with shifts := V.shifts } := gr.1
  generalize V.shifts = sh' at sec
  subst sec
  have copy (T' : Tally R) (hT : T'.book = T.book) (v r) (W : Desk R) (hW : W.book.key = T.book.key) :
      lawWith (wire H g key C C' Q) (mirror C C' Q T' v none (.step j n toss reply more) r) (W, { V₀ with shifts := sh' }) =
      (lawWith (heard H key (told C T' v none (.step j n toss reply more) r)) (afterPicks C T.book j n o toss reply more picks) { V₀ with shifts := sh' }).map
        fun o => ((o.1.1, { T' with book := o.1.2 }), W, o.2) := by
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ _ (hW.trans (by rw [hT])), hT, step_act k, yes rfl, lawWith_seq, law_picks (plain_heard _), again _ (.refl _),
      PMF.pure_bind]
  have old (G) (hG : Ext G ({ V₀ with shifts := sh' } : Vault p)) := t.told G (gr.ext hG)
  dsimp only
  by_cases bad : none ∈ picks
  · simp only [afterPicks, if_pos bad, lawWith_pure, PMF.pure_bind, comp_apply, Desk.note, Option.map_none, Option.bind_none]
    rw [lawWith_seq, copy (T.add j none) rfl _ _ _ rfl]
    simp only [afterPicks, if_pos bad, lawWith_pure, PMF.pure_bind, PMF.pure_map]
    exact Joint.pure ⟨rfl, rfl, rfl, t.twin.change rfl rfl t.twin.records, rfl, k, fun G h => let f := Fades.close (old G h).sound.toLocal j n
      (old G h).same ((old G h).sound.fades f) rfl rfl (fun j n o x => (f.lists j n o x).1) rfl⟩
  have ch (G) (hG : Ext G ({ V₀ with shifts := sh' } : Vault p)) : picks.filterMap id = newChals H key G o toss reply more ∧
      ∀ i ∈ List.range' o.chals.length more, pickOf H key G o.view.list (next o toss reply more).toss i ≠ none := by
    have := pk G hG
    dsimp only at this
    rw [this] at bad ⊢
    exact ⟨filterMap_pickOf (v := next o toss reply more) bad, fun i hi x => bad (List.mem_map.2 ⟨i, hi, x⟩)⟩
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh' } : Vault p)
  have je (G') (h : Ext G' ({ V₀ with shifts := sh' } : Vault p)) : jobOf R H key G V₀ (next o toss reply more) = jobOf R H key G' V₀ (next o toss reply more) :=
    job_congr (by rw [← (old G hG).chals ho, ← (old G' h).chals ho, ← (ch G hG).1, ← (ch G' h).1])
  set m : Message R := ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V₀ (next o toss reply more)) j (.step (next o toss reply more))⟩ with hm
  have note {ρ'} {B : Book p} (tw : Twin key C B (⟨{ B with records := ρ' }, nm, cm⟩ : Desk R)) (kB : B.key = some key.pub) (r)
      (hB : B.lists = (T.book.stepped j n o toss reply more (picks.filterMap id)).lists) :
      let x := Desk.note (⟨{ T.book with records := ρ }, nm, cm⟩ : Desk R) (fun _ => {}) { B with records := ρ' } (.step j n toss reply more) (some r)
      x.1 = ⟨{ B with records := ρ' }, nm, cm⟩ ∧ x.2.map (mailed g key C C' x.1 { V₀ with shifts := sh' }) = some m := by
    refine ⟨rfl, ?_⟩
    simp only [Desk.note, hB, stepped, send_lists, and_self, if_true, Option.map_some, (ch G hG).1, (old G hG).chals ho]
    exact congrArg some (mailed_eq tw kB ..)
  by_cases a : (∃ r, T.book.records n = some r) ∧ (T.book.stepped j n o toss reply more (picks.filterMap id)).Agreed C (next o toss reply more)
  · obtain ⟨⟨r, hr⟩, a⟩ := a
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ((t.twin.records n).not.2 (by simp [hr]))
    replace hr' : ρ n = some r' := hr'
    have hd := (old G hG).heardNow ho c.1 c.2.1 (ch G hG).2 ((ch G hG).1 ▸ a)
    have D (G') (h : Ext G' ({ V₀ with shifts := sh' } : Vault p)) : (picks.filterMap id).zip (((new o more).zip (picks.filterMap id)).map fun x =>
        statistic key.2 (V₀.nonces x.1.attempt) x.2 + (V₀.kits x.1.kit).mask) =
        (List.range' o.chals.length more).map (maskOf H key G' V₀ (next o toss reply more)) := by
      rw [(ch G' h).1, zip_new (v := next o toss reply more) rfl c.2.1, List.zip_map']; rfl
    have D' (r₀) : (((new o more).zip (picks.filterMap id)).map fun x =>
        told C (T.add j (some m)) (some (next o toss reply more)) none (.step j n toss reply more) r₀
          (.mask x.1.attempt x.1.kit x.2)) = ((new o more).zip (picks.filterMap id)).map fun x =>
        statistic key.2 (V₀.nonces x.1.attempt) x.2 + (V₀.kits x.1.kit).mask := by
      rw [(ch G hG).1, zip_new (v := next o toss reply more) rfl c.2.1]
      refine (zip_new (v := next o toss reply more) rfl c.2.1 _ _).trans (List.map_congr_left fun i hi => ?_)
      have ol := ((old G hG).sound.opened j n o ho).2.2.1
      have mk : Masked (next o toss reply more) i := by
        have := total_next o toss reply more
        rw [Masked, done_next]; simp only [View.total, List.mem_range'_1] at *; omega
      have lp := mk.2.trans_le hd.total
      let i' : Fin 16 := ⟨i, lp.trans_le hd.valid.2.2.2.1⟩
      simp only [told, Option.elim_some]
      rw [sum_eq_single_of_mem i' (mem_filter.2 ⟨mem_univ _, mk, rfl⟩) fun b hb ne => (ne (Fin.ext
        (Locks.kit_inj hd.valid.2.2.2.2 ((mem_filter.1 hb).2.1.2.trans_le hd.total) lp (mem_filter.1 hb).2.2))).elim]
      exact sum_mask hp hR hC hf hd (by simp) (i := i') mk
    simp only [afterPicks, if_neg bad, hr, hr', Option.elim_some, if_pos a]
    erw [if_pos a]
    rw [lawWith_seq, lawWith_seq, law_masks (d := fun a κ c => statistic key.2 (V₀.nonces a) c + (V₀.kits κ).mask) fun _ _ _ => rfl,
      law_masks (d := fun _ _ _ => 0) fun _ _ _ => rfl]
    simp only [PMF.pure_bind, lawWith_pure, comp_apply]
    have tw := t.twin.change (B' := filed (T.book.stepped j n o toss reply more (picks.filterMap id)) n o toss reply more r ((picks.filterMap id).zip
        (((new o more).zip (picks.filterMap id)).map fun x => statistic key.2 (V₀.nonces x.1.attempt) x.2 + (V₀.kits x.1.kit).mask)))
      (ρ' := (filed (Book.stepped { T.book with records := ρ } j n o toss reply more (picks.filterMap id)) n o toss reply more r' ((picks.filterMap id).zip
        (((new o more).zip (picks.filterMap id)).map fun _ => 0))).records) rfl rfl fun x => by
          simp only [filed, note_records]; split_ifs
          exacts [by simp, t.twin.records x]
    obtain ⟨n1, n2⟩ := note tw k (some (((new o more).zip (picks.filterMap id)).map fun _ => 0)) rfl
    erw [n2, n1]
    rw [lawWith_seq, copy (T.add j (some m)) rfl _ _ _ rfl]
    simp only [afterPicks, if_neg bad, hr, Option.elim_some, if_pos a, Option.bind_some]
    erw [lawWith_seq, law_masks (d := fun a κ c => told C (T.add j (some m)) (some (next o toss reply more)) none _ _ (.mask a κ c)) fun _ _ _ => rfl, D']
    simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
    refine Joint.pure ⟨rfl, rfl, rfl, tw, rfl, k, fun G' h' => ?_⟩
    rw [D G' h', (ch G' h').1]
    exact (old G' h').agreed ho c.1 c.2.1 (ch G' h').2 ((ch G' h').1 ▸ a) hr hp hR hC hf (by rw [← je G' h']; rfl)
  · have w {B : Book p} (x : B.records n = none ↔ T.book.records n = none) (y : (B.stepped j n o toss reply more (picks.filterMap id)).called =
        (T.book.stepped j n o toss reply more (picks.filterMap id)).called) :
        afterPicks C B j n o toss reply more picks = pure (some none, B.stepped j n o toss reply more (picks.filterMap id)) := by
      rw [afterPicks, if_neg bad]
      cases hr : B.records n with
      | none => rfl
      | some r => exact if_neg fun z => a ⟨Option.ne_none_iff_exists'.1 (x.not.1 (by simp [hr])), by simpa only [Agreed, y] using z⟩
    rw [w .rfl rfl, w (t.twin.records n) rfl]
    simp only [PMF.pure_bind, lawWith_pure, comp_apply]
    have tw := t.twin.change (B' := T.book.stepped j n o toss reply more (picks.filterMap id)) (ρ' := ρ) rfl rfl t.twin.records
    obtain ⟨n1, n2⟩ := note tw k none rfl
    erw [n2, n1]
    rw [lawWith_seq, copy (T.add j (some m)) rfl _ _ _ rfl, w .rfl rfl]
    simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, hm, Option.bind_some]
    refine Joint.pure ⟨rfl, rfl, rfl, tw, rfl, k, fun G' h' => ?_⟩
    have := (old G' h').step (T' := { T.add j (some m) with book := T.book.stepped j n o toss reply more (picks.filterMap id) }) ho c.1 c.2.1 (ch G' h').2
      ((ch G' h').1 ▸ (not_and_or.1 a).symm.imp_right fun x => Option.eq_none_iff_forall_ne_some.2 fun r hr => x ⟨r, hr⟩) (by rw [← je G' h'])
    rwa [← (ch G' h').1] at this

end MoulinTables.Wire.Witness
