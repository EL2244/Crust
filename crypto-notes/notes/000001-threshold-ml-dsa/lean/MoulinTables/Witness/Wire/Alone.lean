import MoulinTables.Witness.Wire.Played
import MoulinTables.Proof.Honest.Guided

/-! # One signer serves a list on messages -/
noncomputable section
namespace MoulinTables.Wire.Witness.Controls
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Witness (beside Same Steady ends_picks)
open MoulinTables.Honest (only_bind only_map only_call only_mapM only_each)
variable {p : Profile} {R : Rings p} {β : Type}

def coinOf : Option (Message R) → R.K × R.K | some ⟨.list _, m, _⟩ => m | _ => 0
def sentOf : Option (Message R) → Sent R | some ⟨.step _, m⟩ => m | _ => 0
/-- A call with zeros as named points. -/
def plain (x : Call p) : Player R (x.Reply × Option (Message R)) := act (.call x fun _ => {})
def releaseOn (j : p.Party) (l : Listing p) (toss : Toss) (D : List Fp) : Player R (View p × Sent R) := do
  pure (release l toss l.positions.length D 0, sentOf (← plain (.step j l.coin toss D 0)).2)
/-- Mask on all positions and Release, with the values that the messages show. It gives the last view and message. -/
def testOn (j : p.Party) (l : Listing p) (toss : Toss) : Player R (View p × Sent R) := do
  let n := l.positions.length
  let m := sentOf (← plain (.step j l.coin toss [] n)).2
  releaseOn j l toss ((List.range n).map fun i => m.1.2.1 (.ofNat 16 i))
/-- List, and then these two requests under the coin that shows. -/
def serveOn (j : p.Party) (l : Listing p) : Player R (View p × Sent R) := do testOn j l (invFun R.enc (coinOf (← plain (.list j l)).2))
/-- The job of a list under the challenge `c`. -/
def jobOn (key : Key) (W : Desk R) (V : Vault p) (l : Listing p) (c : Chal) : Job R :=
  ⟨W.setting (List.replicate l.positions.length c), values key V, V.coins l.coin, 0⟩

variable {cut : Chain R → Chain R} {Q : ℕ} {g : (z : Table R) → z.Val} {H : Bytes → Out} {key : Key} {P : β → Desk R × Vault p → Prop} {W : Desk R}
  {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal} {ε : ℝ}
theorem clear_one {v : View p} (h : v.list.signers = {j}) (σ : Setting R) (m : p.Party → Sent R) : clear ∅ ∅ v σ m = (m j).1 := by
  simp [clear, known, h]
theorem values_same {V' : Vault p} (h : Same V V') : values (R := R) key V' = values key V := by simp only [values, h.1, h.2.1, h.2.2]
theorem picks_early (hc : Steady H key l.msg c) (toss : Toss) {a n : ℕ} (h : a + n ≤ l.positions.length) :
    ∀ r ∈ (lawWith (early H key) ((List.range' a n).mapM (pick key.pub l toss)) V).support, r.1 = List.replicate n (some c) ∧ Same V r.2 := by
  rw [early_eq _ (only_mapM (fun i => ?_) _)]
  · intro r hr
    simpa using ends_picks hc toss _ (fun i hi => by rw [List.mem_range'_1] at hi; omega) r hr
  · unfold pick
    split
    · trivial
    · exact only_bind (only_call rfl) fun _ => only_bind (only_bind (only_call trivial) fun _ => only_map _ (only_call trivial)) fun _ =>
        only_map _ (only_each fun _ => only_map _ (only_bind (only_map _ (only_call trivial)) fun _ => only_bind (only_map _ (only_call trivial)) fun _ => trivial))
theorem keeps_mapM {α γ : Type} {f : α → Code p γ} (h : ∀ x, ∀ r ∈ (lawWith (early H key) (f x) V).support, r.2 = V) (xs : List α) :
    ∀ r ∈ (lawWith (early H key) (xs.mapM f) V).support, r.2 = V := by
  induction xs with
  | nil => exact fun r hr => by rw [mem_lawWith_pure.1 hr]
  | cons x xs ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]; exact ih z (h x y hy ▸ hz)
/-- A later request at the one signer: the ends of the book. -/
theorem step_early {B : Book p} {o : Open p} (hk : B.key = some key.pub) (ho : B.lists j l.coin = some o) (hl : o.view.list = l) (hc : Steady H key l.msg c)
    {toss D more} (h : D.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ l.positions.length ∧ 0 < D.length + more) :
    ∀ y ∈ (lawWith (early H key) (Book.step ∅ ∅ Q (.step j l.coin toss D more) B) V).support, Same V y.2 ∧ y.1.1 ≠ none ∧ y.1.2.key = B.key ∧
      y.1.2.took = B.took ∧ y.1.2.lists j = update (B.lists j) l.coin (some ⟨⟨l, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [(D, more)]⟩,
        o.chals ++ List.replicate more c, o.chals.length⟩) ∧
      y.1.2.mark j = fun y => if ∃ x ∈ (l.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked l.coin) else B.mark j y := by
  intro y hy
  simp only [Book.step, hk, Book.act, ho, Option.elim_some, hl, if_pos h] at hy
  generalize (if o.view.steps = [] then toss else o.view.toss) = t at hy ⊢
  obtain ⟨r, hr, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨e, same⟩ := picks_early hc _ h.2.1 r hr
  rw [e, if_neg (by simp)] at hy
  simp only [List.filterMap_replicate, id] at hy
  generalize Book.records _ l.coin = rec at hy
  cases rec with
  | none => rw [mem_lawWith_pure.1 hy]; simp [same, Book.send, Book.setMarks, hk]
  | some rec =>
    rw [Option.elim_some] at hy
    split at hy
    · obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      rw [mem_lawWith_pure.1 hy, keeps_mapM (fun x r hr => by rw [vault, lawWith_call] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]) _ z hz]
      simp [same, Book.note, Book.send, Book.setMarks, hk]
    · rw [mem_lawWith_pure.1 hy]; simp [same, Book.send, Book.setMarks, hk]

/-- What the three calls leave. -/
structure Served (cut : Chain R → Chain R) (g : (z : Table R) → z.Val) (key : Key) (j : p.Party) (l : Listing p) (c : Chal) (W : Desk R) (V : Vault p)
    (r : View p × Sent R) (s : Desk R × Vault p) : Prop where
  same : Same V s.2
  desk : s.1.named = W.named ∧ s.1.book.key = W.book.key ∧ s.1.book.took = W.book.took
  view : ∃ D, r.1 = release l (V.coins l.coin) l.positions.length D 0
  true : ∀ i < l.positions.length, reported r.1 i = (jobOn key W V l c).number r.1 i
  message : r.2 = sentBy cut g ∅ ∅ (jobOn key W V l c) r.1 j
  list : ∃ chals, s.1.book.lists j = update (W.book.lists j) l.coin (some ⟨r.1, chals, l.positions.length⟩)
  marks : s.1.book.mark j = fun y => if ∃ x ∈ l.positions, y = .kit x.kit then some (.masked l.coin) else if y = .coin l.coin then some .spent
    else if y ∈ l.items then some (.listed l.coin) else W.book.mark j y
theorem fits_on (ok : p.Ok) (hR : R.Ok ε) (hf : p.f = 0) (hT : #l.signers = p.T) (nd : l.items.Nodup) {v : View p} (hv : v.list = l)
    (len : (v.steps.map (·.2)).sum ≤ l.positions.length) : Fits ∅ ∅ (jobOn key W V l c) v ε :=
  by subst hv; exact ⟨ok, hR, Subset.rfl, hf.symm, ⟨hT, ⟨rfl, fun _ _ => by simp only [jobOn, values]; split_ifs <;> simp⟩, nd, len⟩⟩

theorem on_serve (ok : p.Ok) (hR : R.Ok ε) (hf : p.f = 0) (hc : Steady H key l.msg c) (hk : W.book.key = some key.pub) (hS : l.signers = {j})
    (h : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      W.book.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, W.book.mark j y = some .free) ∧ ∀ x ∈ l.positions, W.book.took j x.attempt = x.commit) :
    Ends cut ∅ ∅ Q g H key (Served cut g key j l c W V) (serveOn j l) (W, V) := by
  have pos : 0 < l.positions.length := List.length_pos_iff.2 h.2.2.2.1
  refine ends_sends trivial fun y hy => ?_
  obtain ⟨r, B, e, b₁, b₂, b₃, b₄⟩ : ∃ r B, y = ((some r, B), V) ∧ B.key = W.book.key ∧ B.took = W.book.took ∧
      B.lists j = update (W.book.lists j) l.coin (some { view := { list := l } }) ∧
      B.mark j = fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else W.book.mark j y := by
    simp only [Book.step, hk, Book.act, if_pos h] at hy
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      rw [vault, lawWith_call] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨_, _, rfl, by simp [Book.note, Book.send, Book.setMarks, hk]⟩
    · exact ⟨_, _, mem_lawWith_pure.1 hy, by simp [Book.send, Book.setMarks, hk]⟩
  subst e
  refine ⟨j, .list l, [], rfl, fun u hu => ?_⟩
  have : invFun R.enc (coinOf (some ⟨.list l, u⟩)) = V.coins l.coin := by
    rw [(PMF.mem_support_pure_iff _ _).1 hu]
    refine (congrArg _ ?_).trans (leftInverse_invFun hR.enc _)
    simp [coinOf, Label.gather, term, streams, hS, Points.weight, Points.fill, Points.phi, values]
  suffices ∀ toss, toss = V.coins l.coin → Ends cut ∅ ∅ Q g H key (Served cut g key j l c W V) (testOn j l toss) ({ W with book := B }, V) from this _ ‹_›
  rintro _ rfl
  refine ends_sends trivial fun y hy => ?_
  obtain ⟨s₁, ne, k₁, t₁, l₁, m₁⟩ := step_early (o := { view := { list := l } }) (b₁.trans hk) (by simp [b₃]) rfl hc (by simpa using pos) y hy
  obtain ⟨⟨r₁, B₁⟩, V₁⟩ := y
  obtain ⟨r₁, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₁ k₁ t₁ l₁ m₁
  simp only [if_true, List.nil_append, List.length_nil, b₃, update_idem, List.drop_zero, List.take_length] at l₁ m₁
  refine ⟨j, .step ⟨l, V.coins l.coin, [([], l.positions.length)]⟩, List.replicate l.positions.length c, by simp [Desk.note, l₁], fun u hu => ?_⟩
  have set (B' : Book p) (e : B'.key = W.book.key) (ch) : Desk.setting { W with book := B' } ch = W.setting ch := by simp [Desk.setting, Desk.at', e]
  rw [set _ (k₁.trans b₁), values_same s₁, sendCut, fixed_sendBy] at hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
  suffices ∀ D : List Fp, D.length = l.positions.length → (∀ i < l.positions.length, ∀ v : View p, v.list = l → D.getD i 0 = (jobOn key W V l c).number v i) →
      Ends cut ∅ ∅ Q g H key (Served cut g key j l c W V) (releaseOn j l (V.coins l.coin) D) ({ W with book := B₁ }, V₁) by
    refine this _ (by simp) fun i hi v hv => ?_
    have f := fits_on (key := key) (W := W) (V := V) (c := c) ok hR hf h.2.1 h.2.2.2.2.2.1 (v := ⟨l, V.coins l.coin, [([], l.positions.length)]⟩) rfl (by simp)
    have e := congrArg (fun m : Terms R => m.2.1 (.ofNat 16 i)) ((clear_one hS _ _).symm.trans (clear_eq (cut := cut) (g := g) f))
    have v16 : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt (by have := h.2.2.2.2.1; omega)
    have mk : Masked (⟨l, V.coins l.coin, [([], l.positions.length)]⟩ : View p) i := by simp [Masked, done, hi]
    simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Job.total, Notes.total, v16, if_pos mk,
      Pi.zero_apply, add_zero] at e
    rw [Sums.notes_mask _ {} f.ready.2.2.1 hi] at e
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    exact e.trans (by simp only [Job.number, position, hv])
  intro D hD num
  refine ends_sends trivial fun y hy => ?_
  obtain ⟨s₂, ne, k₂, t₂, l₂, m₂⟩ := step_early (o := ⟨⟨l, V.coins l.coin, [([], l.positions.length)]⟩, List.replicate l.positions.length c, 0⟩)
    (k₁.trans (b₁.trans hk)) (by simp [l₁]) rfl hc (by simpa [hD] using pos) y hy
  obtain ⟨⟨r₂, B₂⟩, V₂⟩ := y
  obtain ⟨r₂, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  dsimp only at s₂ k₂ t₂ l₂ m₂
  simp only [l₁, update_idem, List.take_zero, List.not_mem_nil, false_and, exists_false, if_false, List.cons_ne_nil, List.replicate_zero, List.append_nil,
    List.length_replicate, List.cons_append, List.nil_append] at l₂ m₂
  refine ⟨j, .step (release l (V.coins l.coin) l.positions.length D 0), List.replicate l.positions.length c, by simp [Desk.note, l₂, release], fun u hu => ?_⟩
  rw [set _ (k₂.trans (k₁.trans b₁)), values_same (s₁.trans s₂), sendCut, fixed_sendBy] at hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
  exact ends_pure ⟨s₁.trans s₂, ⟨rfl, k₂.trans (k₁.trans b₁), t₂.trans (t₁.trans b₂)⟩, ⟨D, rfl⟩, fun i hi => (show _ = D.getD i 0 by simp [reported, release]).trans (num i hi _ rfl),
    rfl, ⟨_, l₂⟩, by rw [m₂, m₁, b₄]⟩

end MoulinTables.Wire.Witness.Controls
