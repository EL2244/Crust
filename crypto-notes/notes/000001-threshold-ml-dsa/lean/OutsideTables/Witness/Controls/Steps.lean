import OutsideTables.Witness.Controls.Script

/-! # The steps of a script, for lists with one honest signer -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Fp KeyTest)
open MoulinTables.Witness (Steady)
variable {p : Profile}

/-- The rest of a script, from the memory `m` and the book `B` on. -/
def after (r : Option Rule) (Cs : Finset p.Holder) (Q : ℕ) (l : Steps p) (m : Memory p) (B : Book p) : Code p (Memory p × Book p) :=
  (script l m).serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => stepBy r ∅ Cs Q x B) B
variable {r : Option Rule} {Cs : Finset p.Holder} {Q : ℕ} {H : Bytes → Out} {key : Key} {P : Memory p × Book p → Vault p → Prop} {V : Vault p}
  {l : Steps p} {m : Memory p} {B : Book p} {j : p.Holder} {n i : ℕ} {o : Open p}
@[simps -fullyApplied] def Memory.saw (m : Memory p) (e : Seeds p) : Memory p := { m with seeds := e }
@[simps -fullyApplied] def Memory.num (m : Memory p) (d : Fp) : Memory p := { m with nums := m.nums ++ [d] }
@[simps -fullyApplied] def Memory.out (m : Memory p) (z : Option (Vec 5 Fq)) : Memory p := { m with outs := m.outs ++ [z] }
@[simps -fullyApplied] def Memory.ok (m : Memory p) (a : Prop) : Memory p := { m with oks := m.oks ++ [a] }
theorem played_eq : played r Cs Q H key l = (lawWith (beside H key) (after r Cs Q l {} {}) {}).support := by rw [played, fixed_serve]; rfl
theorem after_nil : after r Cs Q [] m B = pure (m, B) := rfl
theorem after_cons (x : Memory p → Call p) : after r Cs Q (x :: l) m B =
    stepBy r ∅ Cs Q (x m) B >>= fun a => after r Cs Q l (m.note (x m) a.1) a.2 := by simp [after, script]
theorem step_act (h : B.key = some key.pub) (x : Call p) : stepBy r ∅ Cs Q x B = actBy r ∅ Cs Q B (letsBy r B x) key.pub x := by simp only [stepBy, h]

theorem agreed {L : Listing p} {v} (h : L.signers \ Cs = {j}) (hv : v ∈ B.called j) : B.Agreed Cs L v := fun i hi => by
  obtain rfl : i = j := by simpa [h] using hi
  exact hv
theorem key_gives (hk : KeyTest key.2) : Gives H key (stepBy r ∅ Cs Q .key ({} : Book p)) V (some key.pub, { key := some key.pub, keyed := True }) := by
  simp only [stepBy, Book.step, if_neg id, map_eq_pure_bind]
  exact Gives.bind (a := some key.pub) ((law_vault ..).trans (by simp only [Vault.answer, if_pos hk])) (gives_pure _)
theorem on_key (hk : KeyTest key.2) (nx : Ends H key P (after r Cs Q l m { key := some key.pub, keyed := True }) V) :
    Ends H key P (after r Cs Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact ends_bind ((key_gives hk).ends nx)
theorem at_key (hk : KeyTest key.2) (nx : Reaches H key P (after r Cs Q l m { key := some key.pub, keyed := True }) V) :
    Reaches H key P (after r Cs Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact reaches_bind ((key_gives hk).ends nx).reaches
theorem on_nonce {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made)
    (nx : ∀ V', Ends H key P (after r Cs Q l m { B with made := insert (.attempt a) B.made }) V') :
    Ends H key P (after r Cs Q ((fun _ => .nonce a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_nonce {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made)
    (nx : ∀ V', Reaches H key P (after r Cs Q l m { B with made := insert (.attempt a) B.made }) V') :
    Reaches H key P (after r Cs Q ((fun _ => .nonce a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_neg h.2]
  exact reaches_bind (reaches_map (Ends.reaches fun r _ => nx _))
theorem on_kit {κ known} (h : B.key = some key.pub ∧ .kit κ ∉ B.made)
    (nx : ∀ V', Ends H key P (after r Cs Q l m { B with made := insert (.kit κ) B.made }) V') :
    Ends H key P (after r Cs Q ((fun _ => .kit κ known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
/-- A new kit may be one that passes at each number. -/
theorem at_kit {κ known} (h : B.key = some key.pub ∧ .kit κ ∉ B.made)
    (nx : ∀ V' K, V'.items.kits = update V.items.kits κ K → K.coin.2 = 123 → Reaches H key P (after r Cs Q l m { B with made := insert (.kit κ) B.made }) V') :
    Reaches H key P (after r Cs Q ((fun _ => .kit κ known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_neg h.2]
  obtain ⟨y, hy, -, K, e, t⟩ := MoulinTables.Witness.sure_kit (p := p.helpers) key κ known V.items
  exact reaches_bind (reaches_map ⟨(y.1, { V with items := y.2 }), by
    rw [law_vault]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩, nx _ K e t⟩)
theorem on_commit {a split} (h : B.key = some key.pub ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums ∅ a)
    (nx : ∀ V', V'.items = V.items → Ends H key P (after r Cs Q l m { B with committed := insert a B.committed, tries := B.tries + 1 }) V') :
    Ends H key P (after r Cs Q ((fun _ => .commit a split) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_pos h.2]
  refine ends_bind (ends_map fun r hr => nx _ ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
/-- The books after the calls that follow, each with its fields written out. -/
@[simps -fullyApplied] def filed (B : Book p) (b : Name) (x : Order p) : Book p := { B with orders := update B.orders b (some x) }
@[simps -fullyApplied] def drawn (B : Book p) (j : p.Holder) : Book p :=
  { B with salts := update B.salts j (B.salts j + 1), newest := update B.newest j (some (B.salts j + 1)) }
@[simps -fullyApplied] def joined (B : Book p) (j : p.Holder) (b : Name) : Book p :=
  { B with newest := update B.newest j none, live := update B.live j (insert b (B.live j)) }
@[simps -fullyApplied] def restarted (r : Option Rule) (B : Book p) (j : p.Holder) : Book p := { B with
  mark := update B.mark j fun _ => .spent, newest := update B.newest j none, live := update B.live j ∅, lists := update B.lists j fun _ => none
  salts := if On r .salts then B.salts else update B.salts j 0 }
@[simps -fullyApplied] def stored (B : Book p) (j : p.Holder) (n : Name) (o : Open p) : Book p := { B with lists := update B.lists j (update (B.lists j) n (some o)) }
@[simps -fullyApplied] def noted (B : Book p) (n : Name) (t : Record p) : Book p := { B with records := update B.records n (some t) }
@[simps -fullyApplied] def left (B : Book p) (j : p.Holder) (n : Name) (keep : Item → Prop) : Book p := { B with
  mark := update B.mark j fun y => if B.In j n y then (if keep y then .free else .spent) else B.mark j y
  lists := update B.lists j (update (B.lists j) n none) }
@[simps -fullyApplied] def marked (B : Book p) (j : p.Holder) (y : Item) (x : Mark) : Book p := { B with mark := update B.mark j (update (B.mark j) y x) }
theorem on_order {b x} (h : B.key = some key.pub ∧ B.orders b = none) (nx : Ends H key P (after r Cs Q l m (filed B b x)) V) :
    Ends H key P (after r Cs Q ((fun _ => .order b x) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_draw (h : B.key = some key.pub ∧ j ∉ Cs) (nx : Ends H key P (after r Cs Q l m (drawn B j)) V) :
    Ends H key P (after r Cs Q ((fun _ => .draw j) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, if_neg h.2]
  exact ends_bind (ends_pure nx)
theorem on_join {b} (h : B.key = some key.pub ∧ ∃ x ∈ B.orders b, (On r .size → x.Fits) ∧ j ∈ x.signers ∧ B.newest j = some (x.salt j))
    (nx : Ends H key P (after r Cs Q l m (joined B j b)) V) :
    Ends H key P (after r Cs Q ((fun _ => .join j b) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, if_pos h.2]
  exact ends_bind (ends_pure nx)
/-- The book after a Take of zeros. -/
@[simps -fullyApplied] def taken (B : Book p) (j : p.Holder) (b : Name) : Book p := { B with
  live := update B.live j (B.live j \ {b}), mark := update B.mark j fun y => if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y
  took := update B.took j fun a => if a.unpair.1 = b then 0 else B.took j a, kept := update B.kept j (update (B.kept j) b 0) }
theorem on_take {b} (h : B.key = some key.pub ∧ (On r .live → b ∈ B.live j) ∧ B.Lets (.take j b 0 0))
    (nx : Ends H key P (after r Cs Q l m (taken B j b)) V) : Ends H key P (after r Cs Q ((fun _ => .take j b 0 0) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, letsBy, if_pos h.2.1, if_pos h.2.2]
  exact ends_bind (ends_pure nx)
theorem on_restart (h : B.key = some key.pub) (nx : Ends H key P (after r Cs Q l m (restarted r B j)) V) :
    Ends H key P (after r Cs Q ((fun _ => .restart j) :: l) m B) V := by
  rw [after_cons, step_act h]; simp only [actBy]
  exact ends_bind (ends_pure nx)
theorem on_close (h : B.key = some key.pub) (nx : Ends H key P (after r Cs Q l m (left B j n fun _ => ¬ On r .closing)) V) :
    Ends H key P (after r Cs Q ((fun _ => .close j n) :: l) m B) V := by
  rw [after_cons, step_act h]; simp only [actBy]
  exact ends_bind (ends_pure nx)

/-- The book after the List of the one honest signer of `L`. -/
@[simps -fullyApplied] def listed (B : Book p) (j : p.Holder) (L : Listing p) (e : Seeds p) (named : Prop) : Book p := { B with
  mark := update B.mark j fun y => if y = .coin L.coin then .spent else if y ∈ L.items then .listed L.coin else B.mark j y
  lists := update B.lists j (update (B.lists j) L.coin (some { list := L })), called := update B.called j (insert (.list L) (B.called j))
  records := update B.records L.coin (some { list := L, seeds := e, named }), signed := L.msg :: B.signed }
theorem on_list {msg pairs named} (L : Listing p) (hL : B.listing j n msg pairs = L) (h : B.key = some key.pub ∧ L.signers \ Cs = {j} ∧ pairs ≠ [] ∧
      pairs.length ≤ 16 ∧ L.items.Nodup ∧ B.mark j (.coin n) = .free ∧ ∀ y ∈ L.items, B.mark j y = .free ∧ (On r .oneSet → B.setOf y = B.setOf (.coin n)))
    (nx : ∀ e, Ends H key P (after r Cs Q l (m.saw e) (listed B j L e named.isSome)) V) :
    Ends H key P (after r Cs Q ((fun _ => .list j n msg pairs named) :: l) m B) V := by
  subst hL
  rw [after_cons, step_act h.1]; simp only [actBy]
  rw [if_pos h.2.2, if_pos (agreed h.2.1 (by simp [Book.calls]))]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact nx _
theorem on_seeds {f : Memory p → Seeds p} (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ o.seeds = none ∧ letsBy r B (.seeds j n (f m)))
    (nx : Ends H key P (after r Cs Q l m (stored B j n { o with seeds := some (f m) })) V) :
    Ends H key P (after r Cs Q ((fun m => .seeds j n (f m)) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, Book.onList, ho, Option.elim_some, if_pos h.2]
  exact ends_bind (ends_pure nx)
/-- The book after a Mask of the one honest signer. -/
@[simps -fullyApplied] def masking (r : Option Rule) (B : Book p) (j : p.Holder) (n i : ℕ) (o : Open p) (t : Record p) (π : Pick) (d : Fp) : Book p := { B with
  mark := update B.mark j (update (B.mark j) (.kit (o.list.at i).kit) (if On r .masked then .masked n else .listed n))
  lists := update B.lists j (update (B.lists j) n (some { o with picks := o.picks ++ [π] }))
  called := update B.called j (insert (.mask o.list i π) (B.called j)), records := update B.records n (some { t with masks := update t.masks i (some (π, d)) }) }
theorem on_mask {msg} {c : Chal} {t : Record p} (hc : Steady H key msg c) (ho : B.lists j n = some o) (ht : B.records n = some t) (hm : o.list.msg = msg)
    (h : B.key = some key.pub ∧ o.list.signers \ Cs = {j} ∧ (On r .seedsFirst → o.seeds ≠ none) ∧ i = o.picks.length ∧ i < o.list.positions.length)
    (nx : ∀ V' a b d, Same V V' → d = number key V c (o.list.at i) → Ends H key P (after r Cs Q l (m.num d) (masking r B j n i o t ⟨a, b, c⟩ d)) V') :
    Ends H key P (after r Cs Q ((fun _ => .mask j n i) :: l) m B) V := by
  subst hm
  obtain ⟨e, he⟩ : ∃ e, (if On r .seedsFirst then o.seeds else some (o.seeds.getD 0)) = some e := by
    split_ifs with k
    exacts [Option.ne_none_iff_exists'.1 (h.2.2.1 k), ⟨_, rfl⟩]
  rw [after_cons, step_act h.1]; simp only [actBy, ho, Option.elim_some, he, if_pos h.2.2.2]
  refine ends_bind (ends_bind ((ends_pick hc e i).mono fun π V' ⟨⟨a, b, eπ⟩, s⟩ => ?_))
  subst eπ
  dsimp only
  rw [show Book.records (Book.calls (Book.put (Book.setMarks B _ _) _ _ _) _ _) n = some t from ht, Option.elim_some,
    if_pos (agreed h.2.1 (by simp [Book.calls]))]
  refine ends_map fun y hy => ?_
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  exact nx V' a b _ s (s.number ..)
theorem on_open {f : Memory p → Fp} (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ i < o.picks.length ∧ o.told i = none)
    (nx : Ends H key P (after r Cs Q l m (stored B j n { o with told := update o.told i (some (f m)) })) V) :
    Ends H key P (after r Cs Q ((fun m => .open j n i (f m)) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, Book.onList, ho, Option.elim_some, if_pos h.2]
  exact ends_bind (ends_pure nx)
/-- The book after an Answer. -/
@[simps -fullyApplied] def answering (B : Book p) (j : p.Holder) (n i : ℕ) (o : Open p) (π : Pick) (v : Fp) : Book p := { B with
  mark := update B.mark j fun y => if y = .attempt (o.list.at i).attempt ∨ y = .kit (o.list.at i).kit then .spent else B.mark j y
  lists := update B.lists j (update (B.lists j) n (some { o with answered := insert i o.answered }))
  called := update B.called j (insert (.answer o.list i π v) (B.called j)) }
theorem on_answer {π v} (ho : B.lists j n = some o) (hπ : o.picks[i]? = some π) (hv : o.told i = some v)
    (h : B.key = some key.pub ∧ i ∉ o.answered ∧ (On r .order → i = 0 ∨ i - 1 ∈ o.refused))
    (nx : Ends H key P (after r Cs Q l m (answering B j n i o π v)) V) : Ends H key P (after r Cs Q ((fun _ => .answer j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.onList, ho, Option.elim_some, hπ, hv, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_respond (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ if On r .respond then i ∈ o.answered else o.told i ≠ none)
    (nx : Ends H key P (after r Cs Q l (m.ok True) B) V) : Ends H key P (after r Cs Q ((fun _ => .respond j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.onList, ho, Option.elim_some, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_ask {t : Record p} {y : Pick × Fp} (ht : B.records n = some t) (hy : t.masks i = some y) (h : B.key = some key.pub ∧ t.verdicts i = none ∧
      t.list.signers \ Cs = {j} ∧ .answer t.list i y.1 y.2 ∈ B.called j)
    (nx : ∀ z, z = shown key V y.1.chal (t.list.at i) y.2 → Ends H key P (after r Cs Q l (m.out z) (noted B n { t with verdicts := update t.verdicts i (some z.isSome) })) V) :
    Ends H key P (after r Cs Q ((fun _ => .ask n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.act, ht, hy, Option.elim_some]
  rw [if_pos ⟨h.2.1, agreed h.2.2.1 h.2.2.2⟩]
  refine ends_bind (ends_map fun a ha => ?_)
  rw [law_vault] at ha
  rw [(PMF.mem_support_pure_iff _ _).1 ha]; exact nx _ rfl
/-- The book after a showing of 1. -/
def freed (r : Option Rule) (B : Book p) (j : p.Holder) (n i : ℕ) (o : Open p) : Book p :=
  let B' := left B j n fun y => B.mark j y = .listed n ∧ ∃ x ∈ o.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
  if On r .final then B' else marked B' j (.attempt (o.list.at i).attempt) .free
theorem on_show {b} (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ i ∈ o.answered ∧ i ∉ o.refused ∧ letsBy r B (.show j n i b))
    (nx : Ends H key P (after r Cs Q l m (if b then freed r B j n i o else stored B j n { o with refused := insert i o.refused })) V) :
    Ends H key P (after r Cs Q ((fun _ => .show j n i b) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [actBy, Book.onList, ho, Option.elim_some, if_pos h.2]
  exact ends_bind (ends_pure nx)
/-- A script only adds to the replies of its asks. -/
theorem outs_grow (l : Steps p) (a : Memory p) (B : Book p) (V : Vault p) : Ends H key (fun o _ => a.outs <+: o.1.outs) (after r Cs Q l a B) V := by
  induction l generalizing a B V with
  | nil => exact ends_pure List.prefix_rfl
  | cons x l ih =>
    rw [after_cons]
    refine ends_bind fun r _ => (ih _ _ _).mono fun o _ h => List.IsPrefix.trans ?_ h
    unfold Memory.note
    split
    exacts [List.prefix_rfl, List.prefix_rfl, List.prefix_append _ _, List.prefix_rfl, List.prefix_rfl]

end OutsideTables.Controls
