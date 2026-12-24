import OutsideTables.Proof.Use.Once
import Common.KeyOnly.Proof.Whole
import Common.Tools.Law

/-! # Runs beside the true vault: the order of answers, and live positions -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Fp statistic index firstRank)
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q : ℕ} {B B' : Book p} {α β : Type}

/-- Each result that can occur under the functions `g` meets `Φ`. -/
def Sure {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (Φ : α → Prop) : Prog Z V α → Prop
  | .ret a => Φ a
  | .draw μ k => ∀ b ∈ μ.support, Sure g Φ (k b)
  | .ask x k => Sure g Φ (k (g x))
namespace Sure
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {Φ : α → Prop}
theorem bind {Ψ : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β} (h : Sure g (fun a => Sure g Ψ (f a)) c) : Sure g Ψ (c >>= f) := by
  induction c with
  | ret a => exact h
  | draw μ k ih => exact fun b e => ih b (h b e)
  | ask x k ih => exact ih _ h
theorem mono {Ψ : α → Prop} (e : ∀ a, Φ a → Ψ a) {c : Prog Z V α} (h : Sure g Φ c) : Sure g Ψ c := by
  induction c with
  | ret a => exact e _ h
  | draw μ k ih => exact fun b z => ih b (h b z)
  | ask x k ih => exact ih _ h
theorem fixed {c : Prog Z V α} (h : Sure g Φ c) : ∀ a ∈ (Common.fixed g c).support, Φ a := by
  induction c with
  | ret a => intro b e; rwa [(PMF.mem_support_pure_iff ..).1 e]
  | draw μ k ih => intro a e; obtain ⟨b, x, y⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih b (h b x) a y
  | ask x k ih => exact ih _ h
theorem pr {c : P Prop} (h : ∀ H, Sure H Not c) : Pr c = 0 := by
  have := Whole.lift (fun _ => unif Out) c c c c 0 0 fun H => by rw [(PMF.apply_eq_zero_iff ..).2 fun e => (h H).fixed _ e trivial]; exact zero_le
  rw [Pr, law_eq_lazy, nonpos_iff_eq_zero.1 (this.trans_eq (by simp))]; rfl
end Sure

attribute [local irreducible] pick
variable {H : Bytes → Out} {key : Key} {V : Vault p} {G : Call p → Prop}
/-- The true vault, beside the hash `H`. -/
def truly (H : Bytes → Out) (key : Key) : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) (Vault p)
  | .inl x, V, Φ => Φ (H x) V
  | .inr x, V, Φ => ∀ r ∈ (Vault.answer key x V).support, Φ r.1 r.2
theorem truly_mono : (truly (p := p) H key).Mono := by
  rintro (x | x) s Φ Φ' h a
  exacts [h _ _ a, fun r e => h _ _ (a r e)]
theorem Runs.sure {Φ} {c : Code p α} {V} (h : Runs (truly H key) Φ c V) : Sure H (fun e => Φ e.1 e.2) (c.serve (keeper key) V) := by
  induction c generalizing V with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact ih _ h
    | inr x => exact fun r e => ih r.1 (h r e)
theorem mem_map {γ δ : Type} {μ : PMF γ} {f : γ → δ} {r} (h : r ∈ (f <$> μ).support) : ∃ a ∈ μ.support, f a = r := (PMF.mem_support_map_iff ..).1 h
theorem truly_plus {e l i} {Φ : MoulinTables.Plus → Vault p → Prop}
    (h : ∀ y T, T (e, l, i) = some y → (∀ z y, V.shifts z = some y → T z = some y) → Φ y { V with shifts := T }) : truly H key (.inr (.plus e l i)) V Φ := by
  intro r z
  obtain ⟨u, hu, rfl⟩ := mem_map z
  unfold MoulinTables.lookUp at hu
  rcases a : V.shifts (e, l, i) with _ | y <;> rw [a] at hu
  · obtain ⟨y, -, rfl⟩ := mem_map hu
    refine h _ _ (by simp) fun z y b => ?_
    have : z ≠ (e, l, i) := by rintro rfl; rw [a] at b; cases b
    simp [this, b]
  · rw [(PMF.mem_support_pure_iff ..).1 hu]; exact h _ _ a fun _ _ => id
/-- What Pick gives under `H` on the shift `y`. -/
def pickOn (H : Bytes → Out) (k : Public) (l : Listing p) (i : ℕ) (y : MoulinTables.Plus) : Option Pick :=
  let o (t) := H (take 64 (H (take 64 (H k.pk.encode) ++ l.msg)) ++ w1Encode (p.helpers.candidate k.1.2 (l.at i).commit y t))
  (firstRank fun t => sampleInBall (H (take 48 (o t)))).map fun t =>
    ⟨take 48 (o t), p.helpers.chosen k.1.2 (l.at i).commit y t, sampleInBall (H (take 48 (o t)))⟩
theorem pick_fixed {σ : Type} {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ} (m : w.Mono)
    (hash : ∀ x s (Φ : Out → σ → Prop), Φ (H x) s → w (.inl x) s Φ) {k l e i s} {Φ : Option Pick → σ → Prop}
    (h : w (.inr (.plus e l i)) s fun y s => Φ (pickOn H k l i y) s) : Runs w Φ (pick k l e i) s := by
  refine pick_runs m (fun x r => r = H x) (fun x s Φ a => hash x s Φ (a _ rfl)) (m _ _ _ _ (fun y s z a b o o' ha hb ho => ?_) h)
  subst ha hb
  obtain rfl := funext fun t => (ho t).1
  obtain rfl := funext fun t => (ho t).2
  exact z
theorem pick_truly {k l e i} {Φ : Option Pick → Vault p → Prop} (h : ∀ c y T, T (e, l, i) = some y → (∀ z y, V.shifts z = some y → T z = some y) →
    pickOn H k l i y = c → Φ c { V with shifts := T }) : Runs (truly H key) Φ (pick k l e i) V :=
  pick_fixed truly_mono (fun _ _ _ => id) (truly_plus fun y T a b => h _ y T a b rfl)
/-- The records hold the true numbers and verdicts, and picks are those of the seeds of the record. -/
structure Right (H : Bytes → Out) (key : Key) (B : Book p) (V : Vault p) : Prop where
  key' : ∀ k, B.key = some k → k = key.pub
  values : ∀ n r i y, B.records n = some r → r.masks i = some y →
    y.2 = statistic key.2 (V.items.nonces (r.list.at i).attempt) y.1.chal + (V.items.kits (r.list.at i).kit).mask ∧
    (r.verdicts i = some false → ¬ (V.items.kits (r.list.at i).kit).Passes .three (index p.seeds y.2))
  picks : ∀ j l i π, .mask l i π ∈ B.called j → ∃ r y, B.records l.coin = some r ∧ V.shifts (r.seeds, l, i) = some y ∧ pickOn H key.pub l i y = some π
theorem Book.Sound.made (hs : B.Sound Cs) {n r i y} (hr : B.records n = some r) (e : r.masks i = some y) :
    .attempt (r.list.at i).attempt ∈ B.made ∧ .kit (r.list.at i).kit ∈ B.made :=
  let ⟨j, a⟩ := (hs.records n r hr).one; let lt := hs.within hr e
  ⟨hs.committed _ (hs.stocked j _ a _ (Listing.at_attempt lt).mem), hs.stocked j _ a _ (Listing.at_kit lt).mem⟩
theorem Quiet.masks (q : Quiet Cs G B B') {j l i π} (e : .mask l i π ∈ B'.called j) : .mask l i π ∈ B.called j := by
  cases q with
  | list => simpa [listed_called] using e
  | answer => simpa [answered_called] using e
  | _ => exact e
namespace Right
variable (hs : B.Sound Cs) (h : Right H key B V)
include hs h
/-- Picks stay under a move that adds no view of Mask but the one on `π`. -/
theorem moved (q : Next Cs Q G B B') {j l i π} (e : .mask l i π ∈ B.called j) :
    ∃ r y, B'.records l.coin = some r ∧ V.shifts (r.seeds, l, i) = some y ∧ pickOn H key.pub l i y = some π :=
  let ⟨r, y, a, b, c⟩ := h.picks j l i π e; let ⟨r', u, v⟩ := (hs.grows q).records _ r a; ⟨r', y, u, v.2.2.1 ▸ b, c⟩
omit hs in
theorem shifts {T} (e : ∀ z y, V.shifts z = some y → T z = some y) : Right H key B { V with shifts := T } :=
  ⟨h.key', h.values, fun j l i π a => let ⟨r, y, b, c, d⟩ := h.picks j l i π a; ⟨r, y, b, e _ _ c, d⟩⟩
omit hs in
theorem quiet (q : Quiet Cs G B B') : Right H key B' V :=
  ⟨q.rest.2.2.2.2.1 ▸ h.key', q.rest.1 ▸ h.values, fun j l i π e => q.rest.1 ▸ h.picks j l i π (Quiet.masks q e)⟩
theorem nonce {a known} (m : .attempt a ∉ B.made) :
    truly H key (.inr (.nonce a known)) V fun _ V => Right H key { B with made := insert (.attempt a) B.made } V := fun r e => by
  obtain ⟨u, hu, rfl⟩ := mem_map e
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  rw [(PMF.mem_support_pure_iff ..).1 hu]
  refine ⟨h.key', fun n s i y hr hy => ?_, h.picks⟩
  have ne : (s.list.at i).attempt ≠ a := fun z => m (z ▸ (hs.made hr hy).1)
  dsimp only; rw [update_of_ne ne]; exact h.values n s i y hr hy
theorem kit {κ known} (m : .kit κ ∉ B.made) :
    truly H key (.inr (.kit κ known)) V fun _ V => Right H key { B with made := insert (.kit κ) B.made } V := fun r e => by
  obtain ⟨u, hu, rfl⟩ := mem_map e
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  rw [(PMF.mem_support_pure_iff ..).1 hu]
  refine ⟨h.key', fun n s i y hr hy => ?_, h.picks⟩
  have ne : (s.list.at i).kit ≠ κ := fun z => m (z ▸ (hs.made hr hy).2)
  dsimp only; rw [update_of_ne ne]; exact h.values n s i y hr hy
theorem complete {j l e nm} (t : B.Lists j l) (ag : (B.listed j l).Agreed Cs l (.list l)) : Right H key (B.completed j l e nm) V := by
  refine ⟨completed_rest.2.2.2 ▸ h.key', fun n s i y hr hy => ?_, fun k l' i π z =>
    h.moved hs (Q := 0) (G := fun _ => True) (.complete t ag) (j := k) (by simpa using listed_called.1 z)⟩
  rw [completed_records] at hr
  split_ifs at hr
  · cases hr; cases hy
  · exact h.values n s i y hr hy
variable {j n o e π y} (ho : B.lists j n = some o) (he : o.seeds = some e) (lt : o.picks.length < o.list.positions.length)
  (hy : V.shifts (e, o.list, o.picks.length) = some y) (hπ : pickOn H key.pub o.list o.picks.length y = some π)
include ho he hy hπ in
theorem masked : Right H key (B.masked j n o π) V := by
  refine ⟨h.key', h.values, fun k l i π' z => ?_⟩
  rcases masked_called.1 z with ⟨-, ⟨⟩⟩ | z
  · obtain ⟨r, a, -, -, rfl⟩ := hs.seeds _ _ _ _ ho he
    exact ⟨r, y, (hs.opened _ _ _ ho).coin ▸ a, hy, hπ⟩
  · exact h.picks k l i π' z
include ho he lt hy hπ in
theorem masks {r} (hr : B.records n = some r) : truly H key (.inr (.mask (o.list.at o.picks.length).attempt (o.list.at o.picks.length).kit π.chal)) V
    fun d V => Right H key ((B.masked j n o π).note n { r with masks := update r.masks o.picks.length (some (π, d)) }) V := fun d hd => by
  rw [(PMF.mem_support_pure_iff ..).1 hd]
  have al := (hs.aligned ho (by simp [he]) hr).1
  refine ⟨h.key', fun m s i y hm hy => ?_, fun k l i π' z => ?_⟩
  · rw [note_records] at hm
    split_ifs at hm with z
    swap; · exact h.values m s i y hm hy
    cases hm
    simp only [update_apply] at hy
    split_ifs at hy with x
    swap; · exact h.values n r i y hr hy
    cases hy; subst x
    refine ⟨by simp only [al], fun v => ?_⟩
    obtain ⟨y, w, -⟩ := (hs.records n r hr).verdicts o.picks.length (by rw [show r.verdicts o.picks.length = some false from v]; nofun)
    rw [hs.unmasked ho lt hr (by rw [al]; exact Listing.at_kit lt)] at w; cases w
  · obtain ⟨s, y, a, b, c⟩ := (h.masked hs ho he hy hπ).picks k l i π' z
    rw [note_records]; split_ifs with x
    · cases hr.symm.trans (x ▸ a); exact ⟨_, y, rfl, b, c⟩
    · exact ⟨s, y, a, b, c⟩
theorem ask {n i r y} (hr : B.records n = some r) (hy : r.masks i = some y) (hv : r.verdicts i = none) (ag : B.Agreed Cs r.list (.answer r.list i y.1 y.2)) :
    truly H key (.inr (.verdict (r.list.at i).attempt (r.list.at i).kit y.1.chal y.2)) V
      fun z V => Right H key (B.note n { r with verdicts := update r.verdicts i (some z.isSome) }) V := fun z hz => by
  rw [(PMF.mem_support_pure_iff ..).1 hz]
  refine ⟨h.key', fun m s k y' hm hy' => ?_, fun k l i π z => h.moved hs (Q := 0) (G := fun _ => True) (.ask hr hy hv ag) z⟩
  rw [note_records] at hm
  by_cases x : m = n
  · rw [if_pos x] at hm; cases hm
    refine ⟨(h.values n r k y' hr hy').1, fun v => ?_⟩
    by_cases u : k = i
    · subst u; cases hy.symm.trans hy'
      intro w; simp [w] at v
    · exact (h.values n r k y' hr hy').2 (by simpa [u] using v)
  · rw [if_neg x] at hm; exact h.values m s k y' hm hy'
end Right

theorem asks_truly (hs : B.Sound Cs) (h : Right H key B V) : Asks C Cs Q G (truly H key) (Right H key) B V where
  quiet _ q := h.quiet q
  key _ _ r e := by
    rw [(PMF.mem_support_pure_iff ..).1 e]
    exact ⟨fun k z => by dsimp only at z; split_ifs at z; exact (Option.some.inj z).symm, h.values, h.picks⟩
  nonce _ _ _ m := h.nonce hs m
  kit _ _ _ m := h.kit hs m
  commit a split _ _ _ _ _ r e := by
    obtain ⟨_, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e
    rw [(PMF.mem_support_pure_iff ..).1 e]; exact ⟨h.key', h.values, h.picks⟩
  plus _ _ _ := truly_plus fun _ _ _ => h.shifts
  complete j l named _ t ag r e := by obtain ⟨u, -, rfl⟩ := mem_map e; exact h.complete hs t ag
  mask k j n o e hk ho he lt := by
    obtain rfl := h.key' k hk
    refine pick_truly ?_
    rintro (_ | π) y T a b z
    exacts [(h.shifts b).quiet (G := G) (Cs := Cs) .close, ⟨fun _ => (h.shifts b).masked hs ho he a z, fun r hr _ => (h.shifts b).masks hs ho he lt a z hr⟩]
  ask _ _ _ _ hr hy hv ag := h.ask hs hr hy hv ag

theorem sure_end (H : Bytes → Out) (key : Key) (A : Adversary p α) :
    Sure H (fun e => e.1.2.Sound Cs ∧ Right H key e.1.2 e.2) ((around C Cs Q A).serve (keeper key) {}) :=
  Runs.sure (around_runs truly_mono (Right H key) (fun _ _ _ h => h) (fun _ _ _ _ => asks_truly) A ⟨by simp, by simp, by simp⟩)
theorem not_early (hs : B.Sound Cs) (h : Right H key B V) : ¬ Early Cs B.called := by
  rintro ⟨j, l, i, π, a, ⟨k, s, b⟩ | ⟨k, π', b, ne⟩⟩
  · obtain ⟨r, hr, rfl, -⟩ := hs.filed _ _ _ _ a
    exact b ((hs.records _ r hr).agreed k s)
  · obtain ⟨r, y, c, d, e⟩ := h.picks _ _ _ _ a
    obtain ⟨r', y', c', d', e'⟩ := h.picks _ _ _ _ b
    cases c.symm.trans c'; cases d.symm.trans d'
    exact ne (Option.some.inj (e'.symm.trans e))
theorem not_late (hs : B.Sound Cs) (h : Right H key B V) : ¬ Late key V.items B.called := by
  rintro ⟨j, l, i, π, v, i', π', v', a, b, lt, c⟩
  obtain ⟨r, hr, hv⟩ := hs.ordered _ _ _ _ _ a i' lt
  have m := (hs.answered _ _ _ _ _ a).1
  obtain ⟨r', hr', rfl, -⟩ := hs.filed _ _ _ _ m
  cases hr.symm.trans hr'
  obtain ⟨y, hy, ag⟩ := (hs.records _ r hr).verdicts i' (by simp [hv])
  have := hs.oneAnswer j _ _ _ _ _ _ _ _ b (ag j (hs.listed j _ (hs.masked _ _ _ _ m).1).signs.1) rfl
  obtain ⟨-, -, rfl, rfl⟩ := View.answer.inj this
  exact c.elim (· (h.values _ r i' y hr hy).1) ((h.values _ r i' y hr hy).2 hv)

theorem neverLate : NeverLate := fun _ _ _ _ _ A H key _ e he => let ⟨a, b⟩ := (sure_end H key A).fixed e he; not_late a b
theorem neverEarly : NeverEarly := fun _ _ _ _ _ A H key _ e he => let ⟨a, b⟩ := (sure_end H key A).fixed e he; not_early a b
theorem inOrder : InOrder := fun _ _ _ _ _ A H key _ e he => by
  obtain ⟨h, -⟩ := (sure_end H key A).fixed e he
  refine ⟨fun j l i π v a => ⟨?_, fun l' i' π' v' b c => h.oneAnswer j _ _ _ _ _ _ _ _ b a c⟩, fun j n o ho i hi => ?_, fun m hm => ?_,
    fun n r hr i i' a b => ?_⟩
  · obtain ⟨r, hr, b, c⟩ := h.filed _ _ _ _ (h.answered _ _ _ _ _ a).1
    refine ⟨r, hr, b, c, fun k lt => ?_⟩
    obtain ⟨r', hr', d⟩ := h.ordered _ _ _ _ _ a k lt
    cases hr.symm.trans hr'; exact d
  · have a := h.opened j n o ho
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a.answered i hi).1
    have := List.getElem?_eq_getElem (a.told i (by simp [hv]))
    exact ⟨_, this, v, hv, (a.answers _ _ _).2 ⟨hi, this, hv⟩⟩
  · obtain ⟨l, j, a, b, c⟩ := h.signed m hm
    exact ⟨l, a, (h.listed j l b).signs.2, ⟨j, (h.listed j l b).signs.1⟩, c⟩
  · have one {i i'} (a : r.verdicts i = some true) (b : r.verdicts i' = some true) : ¬ i < i' := fun lt => by
      obtain ⟨y, -, ag⟩ := (h.records n r hr).verdicts i' (by simp [b])
      obtain ⟨j, s⟩ := (h.valid hr).2.2
      obtain ⟨r', hr', d⟩ := h.ordered _ _ _ _ _ (ag j s) i lt
      rw [(h.records n r hr).coin, hr] at hr'; cases hr'; rw [a] at d; cases d
    have := one a b; have := one b a; omega

end OutsideTables
