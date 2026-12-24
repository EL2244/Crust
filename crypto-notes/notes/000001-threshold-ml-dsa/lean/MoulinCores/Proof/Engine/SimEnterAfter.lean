import MoulinCores.Proof.Engine.SimEnterTerms
import Common.Tools.Ring

/-! # Entries that send terms: both sides show the same, and the relation holds again -/
noncomputable section
namespace MoulinCores.Run.Enter
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f : (F.setting C C').Func} {j : p.Party} {m n : ℕ} {rid : F.Dg} {B B' B₁ : (F.setting C C').Record} {o : F.Order}
  {T : Tab (ZV F C C')} {s : F.Home C C'} {c : F.Copy C C'} {W W' : Desk F.rings} {V V' : Vault p} {y y' : Name → p.Party → Vec 5 Fq}
  {r : MoulinCores.Request p} {a : F.Sources × F.Values} {x : F.Index → Draw p} {R : F.Index → Vec 6 Fq}

/-- What the draws give on the stream `t`: the dithers and the new blocks, and the old stream if terms were sent before. -/
structure Drawn (C : Finset p.Party) (f : (F.setting C C').Func) (w : Wire.State (R := F.rings)) (n : ℕ) (rid : F.Dg) (B : (F.setting C C').Record)
    (o : F.Order) (r : MoulinCores.Request p) (t : F.Streams) (x : F.Index → Draw p) : Prop where
  new : Unsent B o → ∀ i, o.Has .attempts i → (x i).1.2 = hiddenDither C' o t i ∧ ∀ b, o.New i b →
    ∃ ω, BlockIs ((x i).1.1 b) ω ∧ ∀ g, F.home g = b → ω g = firstWords C' o t i g
  old : ¬ Unsent B o → t = f.streams B.req.prog rid

namespace Scene
variable (H : Scene N X key s f c W V y T j m n rid B o r) {t : F.Streams} (D : Drawn C f (W, V, y) n rid B o r t x)
include H D
theorem prior {i : F.Index} (hi : o.Has .attempts i) : let q := before C n r (Unsent B o) (W, V, y) i (x i); let E := W.book.entered (n, i)
    q.plan = planOf C n r (W, V, y) i ∧ q.dither = hiddenDither C' o t i ∧ q.entered = E ∧
    image key.1.2 q.noise = ∑ l ∈ E, (B.priv l).elim 0 (· i) ∧ q.terms = ∑ l ∈ E, (B.terms (.terms i) l).elim 0 (·.2) ∧
    ∀ l ∈ E, (B.terms (.terms i) l).elim 0 (·.1) = ownOf o t ((B.priv l).elim 0 id) l i := by
  by_cases u : Unsent B o
  · have e : W.book.entered (n, i) = ∅ := ((H.ready.new u).2.1 i).2
    simp only [before, if_pos u, e, sum_empty, notMem_empty, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨(D.new u i hi).1, image_zero _⟩
  · obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := H.rel.secrets.tries n o rid B r i H.at' (H.born.2 u) hi H.request
    simp only [before, if_neg u, D.old u]
    refine ⟨by rw [planOf, H.shape.2.1]; exact u₁, u₂, u₃, u₄, u₅, fun l hl => (u₆ l hl).trans ?_⟩
    cases B.priv l <;> rfl
theorem block {i : F.Index} {b} (hb : o.New i b) : ∃ ω, BlockIs (coreAt n r (Unsent B o) (W, V, y) i (x i) ((n, i), b)) ω ∧
    ∀ g, F.home g = b → ω g = firstWords C' o t i g := by
  by_cases u : Unsent B o
  · rw [coreAt, if_pos ⟨u, rfl, (H.new hb.1 b).1 hb⟩]; exact (D.new u i hb.1).2 b hb
  · rw [coreAt, if_neg fun e => u e.1, D.old u]; exact H.rel.secrets.cores n o rid B i b H.at' (H.born.2 u) hb
theorem core (vt : ValuesTerms) (ev : EnterValues) {i : F.Index} (hi : o.Has .attempts i) (l : Place) : Wired.coreValue o t B.car i l =
    (coreAt n r (Unsent B o) (W, V, y) i (x i) ((planOf C n r (W, V, y) i).block l)).residue l := by
  have hb : (planOf C n r (W, V, y) i).block l = r.blockAt n i (p.slot l) := rfl
  obtain ⟨-, -, -, le, -, -, -, hq⟩ := H.shape
  rw [hb]
  by_cases nw : o.New i (p.slot l)
  · obtain ⟨_, -, -, -, -, -, fair, -⟩ := H.rel.sound.request rid B H.step.record
    have := (vt p F C C' X o key.2.1 (B.hand t) (fun _ => 0) B.named H.given le (hq ▸ fair t)).2.1 i l 0
    rw [Wired.wire_coreWire, if_pos nw] at this
    obtain ⟨ω, u, v⟩ := H.block D nw
    rw [MoulinCores.Request.blockAt, (H.new hi _).1 nw, Option.getD_none, u.1]
    exact this.trans (residues_first H.given.frame (v _ (H.given.frame.engine.2.2 l).symm) rfl).symm
  · have := (ev p F C C' X N key _ _ n o rid B r i H.given H.rel H.at' H.request hi).2.1 l nw
    rw [coreAt, if_neg fun e => nw ((H.new hi _).2 e.2.2), Wired.coreValue, if_neg nw]; exact this
/-- The functionality shows the term that the vault shows. -/
theorem term (vt : ValuesTerms) (ev : EnterValues) {t' : F.Streams} (L : Link C' o t key.2.1 t') {w : F.Index → Vec 6 Fq} {e offset u : F.Values}
    {i : F.Index} (hi : o.Has .attempts i) (hw : w i = image key.1.2 (x i).2.1) (hu : u (.terms i) = (x i).2.2) (pv) :
    shownOf { B with priv := pv } t w j o.sends e offset u i = termOf C key n j r (Unsent B o) (W, V, y)
      (offset (.terms i) + fun l => (o.others (C' := C') t' (· ∉ C) i l : Fq) * 16⁻¹) i (x i) := by
  obtain ⟨-, cr, -, -, -, jc, ng, hq⟩ := H.shape
  obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := H.prior D hi
  have lt := H.has.1 hi
  have tm (l) : (B.terms (.terms i) l).isSome ↔ l ∈ W.book.entered (n, i) := by
    rw [H.entered lt, (H.rel.sound.given _ _ _ H.step.record H.step.x l).2, and_iff_right hi]
  have sub : W.book.entered (n, i) ⊆ (p.signers o.crew \ C).erase j := fun l hl => by
    obtain ⟨a, b⟩ := (H.entered lt).1 hl
    obtain ⟨_, -, -, -, -, -, -, -, z⟩ := H.rel.sound.request rid B H.step.record
    exact mem_erase.2 ⟨fun e => ng (e ▸ b), mem_sdiff.2 ⟨a, (z l ((H.rel.sound.given _ _ _ H.step.record H.step.x l).1 _ b).2.1).1⟩⟩
  have mj : j ∈ p.signers o.crew \ C := mem_sdiff.2 ⟨H.signer, jc⟩
  rw [shownOf_eq (B := { B with priv := pv }) hq t w j e offset u ⟨hi, rfl, H.signer⟩, termOf]
  simp only [u₁, u₂, u₃, u₅, image_add, u₄]
  have hp : (planOf C n r (W, V, y) i).honest = p.signers o.crew \ C := by rw [planOf, cr]
  have iff : (∀ l ∈ (p.signers o.crew \ C).erase j, (B.terms (.terms i) l).isSome) ↔ W.book.entered (n, i) = (p.signers o.crew \ C).erase j :=
    ⟨fun a => sub.antisymm fun l hl => (tm l).1 (a l hl), fun a l hl => (tm l).2 (a ▸ hl)⟩
  have iff' : insert j (W.book.entered (n, i)) = p.signers o.crew \ C ↔ W.book.entered (n, i) = (p.signers o.crew \ C).erase j :=
    ⟨fun a => by rw [← a, erase_insert fun z => notMem_erase j _ (sub z)], fun a => by rw [a, insert_erase mj]⟩
  rw [hp]
  refine (if_congr (iff.trans iff'.symm) rfl hu).trans (ite_congr rfl (fun a => ?_) fun _ => rfl)
  have hE := iff'.1 a
  have sp : ∑ l ∈ (p.signers o.crew \ C).erase j, ((B.terms (.terms i) l).map fun y => y.1 - y.2).getD 0 =
      ∑ l ∈ W.book.entered (n, i), ownOf o t ((B.priv l).elim 0 id) l i - ∑ l ∈ W.book.entered (n, i), (B.terms (.terms i) l).elim 0 (·.2) := by
    rw [← hE, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [← u₆ l hl]
    cases B.terms (.terms i) l
    · exact (sub_zero _).symm
    · rfl
  have ot (l) : o.others (C' := C') t' (· ∉ C) i l = o.others (C' := C') t (· ∉ C) i l :=
    sum_congr rfl fun h hh => congrArg number (L.dither i h l hi (by simp only [mem_filter] at hh; exact hh.2.1)).symm
  have pr (l) : (B.priv l).elim 0 id i = (B.priv l).elim 0 (· i) := by cases B.priv l <;> rfl
  refine (congrArg (_ + ·) sp).trans (funext fun l => ?_)
  have di := (ev p F C C' X N key _ _ n o rid B r i H.given H.rel H.at' H.request hi).2.2 t l
  rw [← add_sum_erase _ _ mj, ← hE] at di
  have co := H.core D vt ev hi l
  simp only [ownOf, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, sum_add_distrib, ← sum_mul, hw, pr, ot, ← co]
  linear_combination di * 16⁻¹
/-- The relation after the entry. -/
theorem after {B₁' a'} (ht : t = (stepTo f rid a B₁ j m o.sends).streams B.req.prog rid)
    (A : After C key n j r (Unsent B o) (W, V, y) R x (W', V', y'))
    (h' : Step c.func j m rid o.sends B' o) (M : Moved o j o.sends B B₁) (M' : Moved o j o.sends B' B₁') (Q : RecRel B₁ B₁')
    (L : Link C' o t key.2.1 ((stepTo c.func rid a' B₁' j m o.sends).streams B.req.prog rid)) {w : F.Index → Vec 6 Fq} {ys : F.Index → Pair}
    (hw : ∀ i, o.Has .attempts i → w i = image key.1.2 (x i).2.1 ∧ ys i = (x i).2.1) (hp : B₁.priv = update B.priv j (some w))
    (hd : ∀ i, o.Has .attempts i → B₁.terms (.terms i) =
      update (B.terms (.terms i)) j (some (ownOf o t w j i, termOf C key n j r (Unsent B o) (W, V, y) (R i) i (x i)))) :
    Rel N X key (({ s with
        noise := fun a => if h : a.1 = n ∧ a.2 < F.most then update (s.noise a) j (modq (ys ⟨a.2, h.2⟩).1) else s.noise a },
      stepTo f rid a B₁ j m o.sends), T) (({ c with func := stepTo c.func rid a' B₁' j m o.sends }, W', V', y'), T) := by
  have h := H.step; have R := H.rel; have Dk := R.desks; have Z := R.secrets
  obtain ⟨pr, cr, sz, le, jn, jc, ng, hq⟩ := H.shape
  generalize hs' : (fun a : Name => if h : a.1 = n ∧ a.2 < F.most then update (s.noise a) j (modq (ys ⟨a.2, h.2⟩).1) else s.noise a) = ns
  have back := fun {n o' rid' B₀} => h.at_back (a := a) M (s := s) (s' := { s with noise := ns }) rfl (name := c.name) (n := n) (o' := o')
    (rid' := rid') (B₀ := B₀)
  have forth := fun {n o' rid' B₀} => h.at_forth (a := a) M (s := s) (s' := { s with noise := ns }) rfl (name := c.name) (n := n) (o' := o')
    (rid' := rid') (B₀ := B₀)
  have gj : (B₁.given j o.sends).isSome := (M.given_iff j o.sends).2 (.inl ⟨rfl, rfl⟩)
  have bo : Born B₁ o := ⟨M.joined.2 jn, fun _ u => by rw [u j H.signer] at gj; cases gj⟩
  have here : At { s with noise := ns } (stepTo f rid a B₁ j m o.sends) c.name n o rid B₁ := by
    rcases forth H.at' with ⟨-, -, -, e⟩ | ⟨e, -⟩
    exacts [e, (e rfl).elim]
  have num {n'} (e : At s f c.name n' o rid B) : n' = n := At.number R.names e H.at'
  have bk : W.book = graft s.desk.book W.book := Dk.book
  have bk' : W'.book = graft s.desk.book W'.book := A.book.1.trans (by rw [bk]; rfl)
  have rd : W'.book.rounded = W.book.rounded := by rw [bk', bk]; rfl
  have en {b : Name} (ne : b.1 ≠ n) : W'.book.entered b = W.book.entered b := Finset.ext fun l => (A.entered b l).trans (or_iff_left fun e => ne e.1)
  refine { R with
    sound := h.sound R.sound M, copy := h'.sound R.copy M', names := h.names R.sound M R.names ns
    twin := R.twin.step Q fun o' x b => ?_
    desks := {
      book := bk', marks := A.desk.2.1.trans Dk.marks, tested := A.desk.2.2.2.trans Dk.tested, tries := A.tries Dk.tries
      key := fun z e => Dk.key z (A.desk.1 ▸ e)
      made := fun z => (A.made z).trans ⟨?_, ?_⟩, started := fun z => (A.started z).trans ⟨?_, ?_⟩
      entered := fun z l => (A.entered z l).trans ⟨?_, ?_⟩, passed := fun n' => ?_, lead := fun n' o' rid' B₀ b e u => ?_ }
    secrets := {
      nonces := fun n' o' rid' B₀ b e u v => ?_, kits := fun n' o' rid' B₀ b e u v => ?_, cores := fun n' o' rid' B₀ b k e u v => ?_
      carried := fun rid' B₀ o' b k z v x u₁ u₂ u₃ =>
        carried_step R h M rfl v x u₁ u₂ u₃
      tries := fun n' o' rid' B₀ r' b e u v q => ?_, noise := fun b l => ?_, rounded := fun n' o' rid' B₀ b x i e u => ?_ } }
  · obtain rfl := Sum.inl.inj (x.symm.trans (M.x.trans h.x))
    rw [M.req]; exact ht ▸ L
  · rintro (e | ⟨e, u⟩)
    · obtain ⟨o', rid', B₀, r', e, b, u⟩ := (Dk.made z).1 e
      rcases forth e with ⟨-, -, rfl, e⟩ | ⟨-, e⟩
      exacts [⟨_, _, _, r', e, bo, u⟩, ⟨_, _, _, r', e, b, u⟩]
    · exact ⟨o, rid, B₁, r, e ▸ here, bo, e ▸ H.request, e ▸ u⟩
  · rintro ⟨o', rid', B₀, r', e, b, u, v⟩
    rcases back e with ⟨-, -, -, e⟩ | ⟨-, e⟩
    · have := num e
      rw [this] at u v
      obtain rfl := Option.some.inj (u.symm.trans H.request)
      exact .inr ⟨this, v⟩
    · exact .inl ((Dk.made z).2 ⟨_, _, _, r', e, b, u, v⟩)
  · rintro (e | ⟨e, u⟩)
    · obtain ⟨o', rid', B₀, e, b, u⟩ := (Dk.started z).1 e
      rcases forth e with ⟨-, -, rfl, e⟩ | ⟨-, e⟩
      exacts [⟨_, _, _, e, bo, u⟩, ⟨_, _, _, e, b, u⟩]
    · exact ⟨o, rid, B₁, e ▸ here, bo, H.program, sz ▸ u⟩
  · rintro ⟨o', rid', B₀, e, b, u⟩
    rcases back e with ⟨-, -, rfl, e⟩ | ⟨-, e⟩
    exacts [.inr ⟨num e, sz ▸ u.2⟩, .inl ((Dk.started z).2 ⟨_, _, _, e, b, u⟩)]
  · rintro (e | ⟨e, u, rfl⟩)
    · obtain ⟨o', rid', B₀, e, u₁, u₂, u₃, u₄⟩ := (Dk.entered z l).1 e
      rcases forth e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
      exacts [⟨_, _, _, e, u₁, u₂, u₃, (M.given_iff l _).2 (.inr u₄)⟩, ⟨_, _, _, e, u₁, u₂, u₃, u₄⟩]
    · exact ⟨o, rid, B₁, e ▸ here, H.program, sz ▸ u, H.signer, gj⟩
  · rintro ⟨o', rid', B₀, e, u₁, u₂, u₃, u₄⟩
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    · rcases (M.given_iff l _).1 u₄ with u | u
      exacts [.inr ⟨num e, sz ▸ u₂, u.1⟩, .inl ((Dk.entered z l).2 ⟨_, _, _, e, u₁, u₂, u₃, u⟩)]
    · exact .inl ((Dk.entered z l).2 ⟨_, _, _, e, u₁, u₂, u₃, u₄⟩)
  · rw [show W'.named = W.named from A.desk.1, show W'.book.splits = W.book.splits from A.book.2]
    refine ⟨(Dk.passed n').1, fun o' rid' B₀ g z l e u => ?_⟩
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [(Dk.passed n').2 _ _ _ g z l e (M.first ▸ u), (Dk.passed n').2 _ _ _ g z l e u]
  · rw [show W'.lead = W.lead from A.desk.2.2.1]; rw [rd] at u
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨-, e⟩
    exacts [(unrounded R h e u).elim, Dk.lead _ _ _ _ b e u]
  · rcases back e with ⟨-, -, rfl, -⟩ | ⟨ne, e⟩
    · have := v.1.symm.trans H.program; cases this
    · rw [show V'.nonces = V.nonces from A.vault.1, stepTo_streams ne]; exact Z.nonces _ _ _ _ b e u v
  · rcases back e with ⟨-, -, rfl, -⟩ | ⟨ne, e⟩
    · have := v.1.symm.trans H.program; cases this
    · rw [show V'.kits = V.kits from A.vault.2, stepTo_streams ne]; exact Z.kits _ _ _ _ b e u v
  · rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨ne, e⟩
    · obtain rfl := num e
      rw [show V'.cores _ = _ from A.cores.2 b k (H.has.1 v.1), M.req, ← ht]; exact H.block D v
    · rw [show V'.cores _ = _ from A.cores.1 ((n', b), k) (H.other e ne), stepTo_streams ne]; exact Z.cores _ _ _ _ b k e u v
  · rw [show W'.book.splits = W.book.splits from A.book.2]
    rcases back e with ⟨rfl, rfl, rfl, e⟩ | ⟨ne, e⟩
    · obtain rfl := num e
      obtain rfl := Option.some.inj (q.symm.trans H.request)
      obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆⟩ := H.prior D v
      have lt := H.has.1 v
      have nj : j ∉ W.book.entered (n', b) := fun e => ng ((H.entered lt).1 e).2
      have E' : W'.book.entered (n', b) = insert j (W.book.entered (n', b)) :=
        Finset.ext fun l => (A.entered _ l).trans (by simp [lt, or_comm])
      have off {β γ : Type} [AddCommMonoid γ] (k : p.Party → β) (z : β) (g : β → γ) :
          ∑ l ∈ insert j (W.book.entered (n', b)), g (update k j z l) = ∑ l ∈ W.book.entered (n', b), g (k l) + g z := by
        rw [sum_insert nj, update_self, add_comm]
        exact congrArg (· + _) (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_of_not_mem hl nj)])
      rw [show V'.tries _ = _ from A.mine b lt, M.req, ← ht]
      dsimp only
      rw [E', hp, hd b v, off B.priv _ (·.elim 0 (· b)), off (B.terms (.terms b)) _ (·.elim 0 (·.2)), Common.image_add, u₄, u₅, u₃]
      refine ⟨by rw [u₁, planOf, cr], u₂, rfl, by rw [← (hw b v).1]; rfl, rfl, fun l hl => ?_⟩
      rcases mem_insert.1 hl with rfl | hl
      · rw [update_self, update_self]; rfl
      · rw [update_of_ne (ne_of_mem_of_not_mem hl nj), update_of_ne (ne_of_mem_of_not_mem hl nj), u₆ l hl]
        cases B.priv l <;> rfl
    · have ne' := H.other e ne
      rw [show V'.tries _ = _ from A.others (n', b) ne', en ne', stepTo_streams ne]; exact Z.tries _ _ _ _ r' b e u v q
  · show y' b l = if l ∈ W'.book.entered b then ns b l else 0
    rw [show y' b l = _ from A.noise b l, ← hs']
    have old : y b l = if l ∈ W.book.entered b then s.noise b l else 0 := Z.noise b l
    have iff := A.entered b l
    dsimp only at iff ⊢
    split_ifs with c₁ c₂ c₃ c₄ c₅
    · obtain ⟨-, u, -, rfl⟩ := c₁
      rw [update_self, (hw _ (H.has.2 u)).2]
    · exact (c₃ ⟨c₁.1, c₁.2.2.1⟩).elim
    · exact (c₂ (iff.2 (.inr ⟨c₁.1, c₁.2.1, c₁.2.2.2⟩))).elim
    all_goals have nw : ¬ (b.1 = n ∧ b.2 < r.size ∧ l = j) := fun e => c₁ ⟨e.1, e.2.1, by omega, e.2.2⟩
    · have e := (iff.1 c₄).resolve_right nw
      rw [old, if_pos e, update_of_ne]
      rintro rfl
      obtain ⟨o', rid', B₀, e, -, -, -, z⟩ := (Dk.entered b l).1 e
      rw [c₅.1] at e
      obtain ⟨rfl, -, rfl⟩ := H.same e; exact ng z
    · rw [old, if_pos ((iff.1 c₄).resolve_right nw)]
    · rw [old, if_neg fun e => c₄ (iff.2 (.inl e))]
  · rw [rd] at u
    rcases back e with ⟨-, rfl, rfl, e⟩ | ⟨ne, e⟩
    · exact (unrounded R h e u).elim
    · rw [show V'.tries _ = _ from A.others (n', b) (H.other e ne), show W'.lead = W.lead from A.desk.2.2.1, stepTo_streams ne]
      exact Z.rounded _ _ _ _ b x i e u
end Scene

end MoulinCores.Run.Enter
