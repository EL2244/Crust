import Gyre.Records.Witness.Paths
import Gyre.Reshare.Witness.Armed
/-! # Slots, links, the check of a record, and honest dealings that pass the test -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Members View Ext header)
open Gyre.Reshare (Committee)
open Gyre.Keyed (Key Digest spread)
variable {p : Setup} {π : Primitives} {w : Scene p π} {b b' : Book p.N π} {σ σ' : Drawn p π}

/-! ## Slots and links -/
variable (w) in
/-- Each drawn key is the key of its slot, is shown, and is signed by the honest party that drew it. -/
def Seeded (σ : Drawn p π) (b : Book p.N π) : Prop := ∀ (a : ℕ) x, σ[a]? = some x →
  ∃ h : a < π.slots, x.2.2 = (w.z.kem ⟨a, h⟩).1 ∧ ⟨a, h⟩ ∈ b.shown ∧ x.1 ∉ p.C ∧ Signed w b x.1 (.link x.2.1 x.2.2)
theorem Seeded.mono (h : Seeded w σ b) (l : Le b b') : Seeded w σ b' := fun a x e =>
  let ⟨k, h1, h2, h3, h4⟩ := h a x e; ⟨k, h1, l.shown h2, h3, h4.mono l⟩
theorem slot_some {P a} (e : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by simpa using List.find?_some e
theorem Seeded.slot_none (h : Seeded w σ b) {P} (e : σ.slot P = none) {x} (hx : x ∈ σ) : ¬ P x := fun hP => by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hx
  obtain ⟨k, -⟩ := h a x ha
  simpa [ha, hP] using List.find?_eq_none.1 e ⟨a, k⟩ (List.mem_finRange _)
theorem Seeded.slot_key (h : Seeded w σ b) {P a a' ek} (e : σ.slot P = some a) (hP : ∀ x, P x → x.2.2 = ek) (ha : (w.z.kem a').1 = ek) :
    a = a' := by
  obtain ⟨x, hx, hp⟩ := slot_some e
  obtain ⟨k, h1, -⟩ := h _ x hx
  exact w.apart (h1.symm.trans ((hP x hp).trans ha.symm))
theorem Seeded.slot_eq (h : Seeded w σ b) {x a} (hx : x ∈ σ) (ha : (w.z.kem a).1 = x.2.2) : σ.slot (· = x) = some a := by
  cases e : σ.slot (· = x) with
  | none => exact absurd rfl (h.slot_none e hx)
  | some a' => rw [h.slot_key e (fun y hy => by rw [hy]) ha]
/-- The encapsulation that `linkTo` gives. -/
def Scene.toward (w : Scene p π) (σ : Drawn p π) (i : Party p) (u : Purpose p π) (ek : π.kem.EK) : π.kem.CT × Key :=
  match σ.slot fun x => x.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2 = ek ∧ x.2.1.1.map Label.purpose = some u with
  | some b, _ => w.linkAt u.2.2 i false b
  | none, some b => w.linkAt u.2.2 i true b
  | none, none => π.wrap ek 0
theorem gives_linkTo {i} {u : Purpose p π} (ok : u.2.2.Ok) (hi : i ∈ u.2.2.members) (a) {ek} (h : ∀ c, (w.z.kem c).1 = ek → c ∈ b.shown) :
    Gives w b (linkTo σ a i u ek) (some (w.toward σ i u ek)) := by
  unfold linkTo Scene.toward
  split <;> rename_i e <;> simp only [*]
  exacts [gives_linkAt ok hi _ _, gives_linkAt ok hi _ _, gives_wrap a h]
theorem Seeded.opens (h : Seeded w σ b) {l u u' ek a} (i) (hx : (l, u', ek) ∈ σ) (hu : u' = u ∨ u'.1.map Label.purpose = some u)
    (ha : (w.z.kem a).1 = ek) : w.opens a (w.toward σ i u ek).1 = (w.toward σ i u ek).2 := by
  unfold Scene.toward
  split
  · rename_i e; rw [← h.slot_key e (fun _ x => x.1) ha]; exact opens_linkAt ..
  · rename_i e; rw [← h.slot_key e (fun _ x => x.1) ha]; exact opens_linkAt ..
  · rename_i e e'
    exact (hu.elim (fun x => h.slot_none e hx ⟨rfl, x⟩) fun x => h.slot_none e' hx ⟨rfl, x⟩).elim
theorem Seeded.wraps (h : Seeded w σ b) {ek} (i u) (ha : ∀ a, (w.z.kem a).1 ≠ ek) : w.toward σ i u ek = π.wrap ek 0 := by
  have no {P a} (e : σ.slot P = some a) (hP : ∀ x, P x → x.2.2 = ek) : False := by
    obtain ⟨x, hx, hp⟩ := slot_some e
    obtain ⟨k, h1, -⟩ := h _ x hx
    exact ha _ (h1.symm.trans (hP x hp))
  unfold Scene.toward
  split
  · rename_i e; exact (no e fun _ x => x.1).elim
  · rename_i e; exact (no e fun _ x => x.1).elim
  · rfl
variable (w) in
/-- A record that passes its check, and whose honest members have drawn their keys for the purpose. -/
structure Listed (σ : Drawn p π) (b : Book p.N π) (u : Purpose p π) (R : Record p π) : Prop where
  ok : R.com.Ok
  one : 1 ≤ R.com.f
  inj : Set.InjOn R.keys R.com.members
  signed : ∀ l ∈ R.com.members, Signed w b l (.link u (R.keys l))
  drawn : ∀ l ∈ R.com.members, l ∉ p.C → (l, u, R.keys l) ∈ σ
  shown : ∀ l ∈ R.com.members, ∀ a, (w.z.kem a).1 = R.keys l → a ∈ b.shown
theorem Listed.mono {u R} (h : Listed w σ b u R) (s : σ <+: σ') (l : Le b b') : Listed w σ' b' u R :=
  ⟨h.ok, h.one, h.inj, fun i hi => (h.signed i hi).mono l, fun i hi c => s.subset (h.drawn i hi c),
    fun i hi a e => l.shown (h.shown i hi a e)⟩
/-- The signatures of the members on their keys. -/
def Scene.links (w : Scene p π) (u : Purpose p π) (R : Record p π) : Sigs p π := fun l =>
  if l ∈ R.com.members then some (w.on l (.link u (R.keys l))) else none
theorem Listed.checks {u R} (h : Listed w σ b u R) : Gives w b (checkRecord w.enc u R (w.links u R)) True :=
  (Gives.each (v := fun l => l ∈ R.com.members) fun l => by
    unfold Scene.links
    split <;> rename_i c
    · simpa only [c] using gives_signed (h.signed l c)
    · exact Gives.pure (eq_false c).symm).map (eq_true ⟨h.ok, h.one, h.inj, fun _ => id⟩)

/-! ## The polynomial through the streams -/
theorem seeded_spec (c : Committee p) (M : Members p) (i : Party p) : (∀ l ∈ seeded c M i, (M l).isSome) ∧
    #(seeded c M i).toFinset = min (c.f + 1) #{l | (M l).isSome} := by
  have P := List.mergeSort_perm ((List.finRange p.N).filter fun l => (M l).isSome) fun a b => (c.point a).val ≤ (c.point b).val
  have nd := (List.nodup_finRange p.N).filter fun l => (M l).isSome
  refine ⟨fun l hl => by simpa using P.subset (List.mem_rotate.1 (List.mem_of_mem_take hl)), ?_⟩
  rw [List.toFinset_card_of_nodup (l := seeded c M i) ((List.nodup_rotate.2 (P.nodup_iff.2 nd)).sublist (List.take_sublist ..)),
    seeded, List.length_take, List.length_rotate, P.length_eq, ← List.toFinset_card_of_nodup nd]
  congr 2; ext l; simp
theorem degree_sum {K ι : Type} [CommRing K] (S : Finset ι) (a x : ι → K) (d : ι → ι → K) :
    (∑ l ∈ S, C (a l) * ∏ m ∈ S.erase l, C (d l m) * (X - C (x m)) : K[X]).natDegree ≤ #S - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun l hl => (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => 1) fun m _ => (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)).trans ?_
  simp [card_erase_of_mem hl]
theorem through_cut (c : Committee p) (M : Members p) (i : Party p) (s : Party p → Fq) : c.cut (through c M i s) = through c M i s := by
  funext k
  unfold Committee.cut
  split; · rfl
  have := (seeded_spec c M i).2
  have d := degree_sum (seeded c M i).toFinset s c.point fun l m => (c.point l - c.point m)⁻¹
  have e := coeff_eq_zero_of_natDegree_lt (n := k.val) (d.trans_lt (by omega))
  unfold through
  convert e.symm
theorem through_at {c : Committee p} (ok : c.Ok) {M : Members p} (hM : ∀ l, (M l).isSome → l ∈ c.members)
    (hf : c.f + 1 ≤ #{l | (M l).isSome}) (i : Party p) {P : Poly p} (hP : c.cut P = P) {s} (hs : ∀ l, s l = c.at P l) :
    through c M i s = P := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  obtain rfl := funext hs
  obtain ⟨h1, h2⟩ := seeded_spec c M i
  let S := (seeded c M i).toFinset
  have inj : Set.InjOn c.point S := ok.inj fun l hl => hM l (h1 l (List.mem_toFinset.1 hl))
  have e : (∑ l ∈ S, C (c.at P l) * ∏ m ∈ S.erase l, C (c.point l - c.point m)⁻¹ * (X - C (c.point m)) : Fq[X]) =
      Lagrange.interpolate S c.point (fun l => c.at P l) := by
    rw [Lagrange.interpolate_apply]; simp [Lagrange.basis, Lagrange.basisDivisor]
  have d : P.poly.degree < #S := by
    rw [h2, min_eq_left hf]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (c.natDegree_of_cut hP))
  funext k
  show (∑ l ∈ S, C (c.at P l) * ∏ m ∈ S.erase l, C (c.point l - c.point m)⁻¹ * (X - C (c.point m)) : Fq[X]).coeff k = P k
  rw [e, ← Lagrange.eq_interpolate_of_eval_eq _ inj d fun l _ => c.eval_poly P l, Keyed.Witness.coeff_poly]

/-! ## A batch whose dealers draw the keys 0 -/
/-- The job, the list, the dealers, the drawn link keys, the slots of the dealers and the sharing of the key. -/
structure Bat (p : Setup) (π : Primitives) where
  (job : Job p π) (M : Members p) (D : Finset (Party p)) (σ : Drawn p π) (slot : Party p → Slot π) (key : Vec 5 Fq[X])
abbrev Bat.sid (B : Bat p π) : Batch p π := (B.job, B.M)
def Scene.poly (w : Scene p π) (sid : Batch p π) (i : Party p) : Rows p (Poly p) :=
  fun t => through sid.1.com sid.2 i fun l => spread sid.rows (w.g (.stream 0 sid i l)) t
def Scene.wire (w : Scene p π) (sid : Batch p π) (e : π.kem.CT × Key) (i l : Party p) : Wire p π :=
  ⟨false, e.1, 0 + w.g (.mask false e.2 e.1 sid i l (w.g (.kappa 0 sid i l))), w.g (.kappa 0 sid i l),
    fun t => sid.1.com.at (w.poly sid i t) l - spread sid.rows (w.g (.stream 0 sid i l)) t⟩
theorem poly_trim (sid : Batch p π) (i : Party p) : trim sid.rows (w.poly sid i) = w.poly sid i := by
  funext t
  unfold trim
  split <;> rename_i d; swap; · rfl
  have e : (fun l => spread sid.rows (w.g (.stream 0 sid i l)) t) = fun _ => 0 := funext fun l => by
    unfold spread; rw [if_neg (by omega), if_neg (by omega)]
  unfold Scene.poly; rw [e]; funext k'; simp [through]
variable (w) (B : Bat p π)
def Bat.wires (i : Party p) : Wires p π := fun l =>
  ((B.M l).filter fun _ => l ≠ i).map fun _ => w.wire B.sid (w.toward B.σ i B.job.purpose (B.job.record.keys l)) i l
def Bat.head (i : Party p) : Head p π :=
  ⟨B.wires w i, (header B.sid.rows (w.poly B.sid i) (w.g (.deal B.sid i (B.wires w i)))).sigma, w.g (.deal B.sid i (B.wires w i))⟩
def Bat.heads : Party p → Option (Head p π) := fun i => if i ∈ B.D then some (B.head w i) else none
/-- The process of a member at its start, after its dealing, and after the events `U` with the claims `sd`. -/
def Bat.fresh (j : Party p) : Proc p π := ⟨j, B.job, B.slot j, w.spare, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩
def Bat.dealt (j : Party p) : Proc p π := { B.fresh w j with
  members := some (B.M, fun _ => w.spare.1), own := some (B.head w j), mine := fun t => B.job.com.at (w.poly B.sid j t) j }
def Bat.proc (U : View p) (sd : Party p → List (Claim p π)) (j : Party p) : Proc p π := { B.dealt w j with
  keys := fun i => if i ∈ B.D ∧ i ≠ j then some 0 else none
  points := fun i => if i ∈ B.D then fun t => B.job.com.at (w.poly B.sid i t) j else 0
  script := some ⟨B.D, B.heads w, U⟩, said := sd j }
def Bat.hellos : Sigs p π := fun i => (B.M i).map fun m => w.on i (.hello m B.job w.spare.1)
structure Bat.Ok (b : Book p.N π) : Prop where
  seeded : Seeded w B.σ b
  listed : Listed w B.σ b B.job.purpose B.job.record
  slot : ∀ j ∈ B.D, (w.z.kem (B.slot j)).1 = B.job.record.keys j
  honest : ∀ j ∈ B.D, j ∉ p.C
  dealers : ∀ j ∈ B.D, (B.M j).isSome
  members : ∀ j, (B.M j).isSome → j ∈ B.job.com.members
  quorum : B.job.com.T ≤ #B.D
  cap : #{i | (B.M i).isSome} ≤ B.job.com.T + B.job.com.f
variable {w B}
theorem Bat.Ok.mono (h : B.Ok w b) (l : Le b b') : B.Ok w b' :=
  { h with seeded := h.seeded.mono l, listed := h.listed.mono (List.prefix_refl _) l }
theorem Bat.Ok.card (h : B.Ok w b) : #B.D ≤ #{i | (B.M i).isSome} := card_le_card fun j hj => by simpa using h.dealers j hj
/-- A member deals on the list, and signs its header. -/
theorem deals (h : B.Ok w b) {j n} (hj : j ∈ B.D) (hn : B.M j = some n) (hello : ∀ i m, B.M i = some m → Signed w b i (.hello m B.job w.spare.1)) :
    Ends w b (fun r b' => r.2 = B.dealt w j ∧ Signed w b' j (.head B.sid (B.head w j)))
      (deal w.enc B.σ n (B.fresh w j) B.M (fun _ => w.spare.1) (B.hellos w) fun _ => none) := by
  let e (l : Party p) := w.toward B.σ j B.job.purpose (B.job.record.keys l)
  have adm : Gives w b (checkList w.enc B.σ n (B.fresh w j) B.M (fun _ => w.spare.1) (B.hellos w) (fun _ => none) 0)
      (some fun l => ((B.M l).filter fun _ => l ≠ j).map fun _ => (false, e l)) := by
    refine (Gives.each (v := fun _ => True) fun i => ?_).bind ((Gives.each (v := fun _ => False) fun _ => Gives.pure rfl).bind
      ((Gives.each (v := fun l => if (B.M l).isSome then some (e l) else none) fun l => ?_).bind (Gives.pure ?_)))
    · unfold Bat.hellos
      cases c : B.M i with
      | none => exact Gives.pure rfl
      | some m => exact gives_signed (hello i m c)
    · rw [if_neg id]
      split <;> rename_i c
      · exact gives_linkTo (B.job.purpose_com ▸ h.listed.ok) (B.job.purpose_com ▸ h.members j (h.dealers j hj)) _
          (h.listed.shown l (h.members l c))
      · exact Gives.pure rfl
    · rw [if_pos ⟨rfl, hn, h.members, h.quorum.trans h.card, h.cap, fun _ => trivial, fun l hl => by simp [hl]⟩]
      congr 1; funext l
      cases c : B.M l with
      | none => rfl
      | some m => by_cases d : l = j <;> simp [Option.filter, Bat.fresh, d, c]
  refine (Gives.sample (a := (0, 0)) (PMF.mem_support_uniformOfFintype _)).bind (adm.bind ?_)
  refine (Gives.each fun l => gives_ask (.kappa 0 B.sid j l)).bind ((Gives.each fun l => (gives_ask (.stream 0 B.sid j l)).map rfl).bind ?_)
  refine (Gives.each (v := B.wires w j) fun l => ?_).bind ((gives_ask _).bind ((ends_sign (h.honest j hj) _).bind fun _ _ _ s =>
    Ends.pure fun _ l => ⟨rfl, s.2.mono l⟩))
  unfold Bat.wires
  beta_reduce
  cases (B.M l).filter fun _ => l ≠ j with
  | none => exact Gives.pure rfl
  | some m => exact ((gives_ask _).map rfl).map rfl
theorem header_cut (c : Committee p) (r : ℕ) {d : Rows p (Poly p)} (hd : ∀ t, c.cut (d t) = d t) (γ : Ext Fq) :
    c.cut (header r d γ).sigma = (header r d γ).sigma := by
  funext k
  unfold Committee.cut
  split <;> rename_i hk; · rfl
  have : (fun t => trim r d t k) = 0 := funext fun t => by
    unfold trim; split; · rfl
    rw [← hd t]; exact if_neg hk
  have z (x : ℕ) : nth (0 : Rows p Fq) x = 0 := by unfold nth; split <;> rfl
  funext y
  simp [header, this, total, Ext.read, z]
theorem unmask_link {x : Proc p π} {sid i y} (ho : x.objected = ∅) (hs : y.spare = false) : unmask x sid i y none = (do
    let K ← use (.decaps x.slot y.ct)
    let k : Key := y.c - (← ask (.mask false K y.ct sid i x.party y.kappa))
    pure (if (← ask (.kappa k sid i x.party)) = y.kappa then some k else none)) := by
  have e : i ∉ x.objected := by simp [ho]
  have d : decide (y.spare = true ∨ i ∈ x.objected ∧ (none : Option (π.kem.CT × Key)).isSome = true) = false := by simp [hs]
  unfold unmask
  rw [if_neg e, d]; rfl
/-- A member accepts the headers of all dealers. -/
theorem passes (h : B.Ok w b) {j} (hj : j ∈ B.D) (heads : ∀ i ∈ B.D, Signed w b i (.head B.sid (B.head w i))) :
    Gives w b (test w.enc (B.dealt w j) B.sid B.D (B.heads w) (fun i => some (w.on i (.head B.sid (B.head w i)))) fun _ => none)
      ({}, B.proc w [] (fun _ => []) j) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (h.dealers _ hj)
  let e (i : Party p) := w.toward B.σ i B.job.purpose (B.job.record.keys j)
  have wire (i) : (B.heads w i).bind (·.wires j) = if i ∈ B.D ∧ i ≠ j then some (w.wire B.sid (e i) i j) else none := by
    by_cases c : i ∈ B.D <;> by_cases d : i = j <;> simp [Bat.heads, Bat.head, Bat.wires, c, hm, hj, Option.filter, d, e, Ne.symm]
  refine (Gives.each (v := fun _ => True) fun i => ?_).bind ?_
  · unfold Bat.heads; split
    · exact gives_signed (heads i ‹_›)
    · exact Gives.pure rfl
  rw [if_neg (by simp)]
  refine (Gives.each (v := fun _ => True) fun i => ?_).bind ?_
  · unfold Bat.heads; split
    · exact (gives_ask _).map (eq_true rfl)
    · exact Gives.pure rfl
  rw [if_neg (by simp), if_neg]
  swap
  · refine not_not.2 ⟨hj, h.quorum, if_pos hj, fun i => ?_⟩
    show if _ then _ ∧ _ ∧ (Option.isSome ((B.heads w i).bind (·.wires j)) ∨ i = j) ∧ _ else _
    rw [wire]
    by_cases c : i ∈ B.D
    · simp only [Bat.heads, if_pos c, Option.isSome_some, if_true]
      refine ⟨c, h.dealers i c, by by_cases d : i = j <;> simp [c, d], fun k hk => ?_⟩
      cases hk; exact header_cut _ _ (fun t => through_cut ..) _
    · simp [Bat.heads, c]
  refine (Gives.each (v := (B.proc w [] (fun _ => []) j).keys) fun i => ?_).bind ?_
  · show Gives w b (((B.heads w i).bind (·.wires j)).elim _ _) (if _ then _ else _)
    rw [wire]; split; swap; · exact Gives.pure rfl
    have o : w.opens (B.slot j) (e i).1 = (e i).2 :=
      h.seeded.opens i (h.listed.drawn j (h.members j (h.dealers j hj)) (h.honest j hj)) (.inl rfl) (h.slot j hj)
    rw [Option.elim_some, unmask_link rfl rfl]
    have o' : Gives w b (use (.decaps (B.slot j) (e i).1)) (e i).2 := o ▸ gives_decaps _ _
    refine o'.bind ((gives_ask _).bind ((gives_ask _).bind (Gives.pure ?_)))
    have z (m : Key) : 0 + m - m = 0 := add_sub_cancel_right ..
    exact (if_pos (congrArg (fun k => w.g (.kappa k B.sid i j)) (z _))).trans (congrArg some (z _))
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨a, y, hy, -⟩ := (mem_filter.1 hi).2
    change y ∈ (B.heads w i).bind (·.wires j) at hy
    rw [wire] at hy; simp only [Bat.proc] at a; split at a <;> simp_all)]
  refine (Gives.each (v := (B.proc w [] (fun _ => []) j).points) fun i => ?_).bind (Gives.pure ?_)
  · show Gives w b (match (if _ then _ else _ : Option Key), (B.heads w i).bind (·.wires j) with
      | some k, some y => _ | _, _ => _) (if _ then _ else _)
    rw [wire]
    by_cases c : i ∈ B.D ∧ i ≠ j
    · simp only [if_pos c, if_pos c.1]
      exact (gives_ask _).map (by funext t; simp [Scene.wire, Bat.dealt, Bat.fresh])
    · simp only [if_neg c]
      refine Gives.pure ?_
      by_cases d : i = j
      · subst d; rw [if_pos hj]; exact if_pos rfl
      · rw [if_neg fun x => c ⟨x, d⟩]; exact if_neg d
  rw [if_pos]
  · rfl
  refine fun i hi => ⟨by by_cases d : i = j <;> simp [Bat.proc, Bat.dealt, Bat.fresh, hi, d], fun y hy => ?_⟩
  simp only [Bat.heads, if_pos hi, Option.mem_def, Option.some.injEq] at hy
  subst hy
  simp only [Bat.proc, if_pos hi, Bat.head, header, poly_trim]
  exact Reshare.Witness.total_at ..
end Gyre.Records.Witness
