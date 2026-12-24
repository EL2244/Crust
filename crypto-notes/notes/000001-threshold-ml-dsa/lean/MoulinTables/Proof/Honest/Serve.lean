import MoulinTables.Proof.Honest.Guided

/-! # One list, from List to the last request -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} (H : Bytes → Out) (key : Key) (G : Guide p) (V : Vault p) (l : Listing p)

/-- The shift, the pick, the challenge and the true number of a position, and its verdict. -/
def plusAt (i : ℕ) : Plus := G (V.coins l.coin, l, i)
def pickAt (i : ℕ) : Option Chal := l.positions[i]?.bind fun x => firstAdmitted (chalAt H key l x (plusAt G V l i))
def cAt (i : ℕ) : Chal := (pickAt H key G V l i).getD 0
def dAt (i : ℕ) : Fp := l.positions[i]?.elim 0 fun x => statistic key.2 (V.nonces x.attempt) (cAt H key G V l i) + (V.kits x.kit).mask
def PassAt (i : ℕ) : Prop := ∃ x ∈ l.positions[i]?, V.Passes key x (cAt H key G V l i)
def Drawn (W : Vault p) (i : ℕ) : Prop := W.shifts (V.coins l.coin, l, i) ≠ none
/-- A position with a drawn shift has no pick. -/
def Bad (W : Vault p) : Prop := ∃ i < l.positions.length, Drawn V l W i ∧ pickAt H key G V l i = none
/-- The marks of a signer with `done` masked positions. -/
def marks (done : ℕ) (m : Item → Option Mark) (y : Item) : Option Mark :=
  if ∃ x ∈ l.positions.take done, y = .kit x.kit then some (.masked l.coin) else
    if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else m y
def viewAt (steps : List (List Fp × ℕ)) : View p := ⟨l, if steps = [] then 0 else V.coins l.coin, steps⟩
/-- The memory of signer `j` on the list. -/
structure Local (B₀ B : Book p) (steps : List (List Fp × ℕ)) (sent done : ℕ) (j : p.Party) : Prop where
  list : B.lists j l.coin = some ⟨viewAt V l steps, (List.range done).map (cAt H key G V l), sent⟩
  mark : B.mark j = marks l done (B₀.mark j)
  sent : viewAt V l steps ∈ B.called j
  short : ∀ v ∈ B.called j, v.list.coin = l.coin → v.steps.length ≤ steps.length
/-- The record of the list. -/
def Noted (B : Book p) (done ready asked : ℕ) (passed : Option ℕ) : Prop := ∃ t : Prop, t ∧ B.records l.coin =
  some ⟨l, V.coins l.coin, (List.range done).map fun i => (cAt H key G V l i, dAt H key G V l i), t, ready, asked, passed⟩
/-- What serving the list leaves alone. -/
structure Frame (S : Finset p.Party) (B₀ B : Book p) : Prop where
  (key : B.key = B₀.key) (took : B.took = B₀.took) (mark : ∀ j ∉ S, B.mark j = B₀.mark j)
  called : ∀ j, ∀ v ∈ B.called j, v ∈ B₀.called j ∨ v.list.coin = l.coin
/-- The book before the list. -/
structure Ready (C : Finset p.Party) (B : Book p) : Prop where
  key : B.key = some key.pub
  form : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup
  some : (l.signers \ C).Nonempty
  free : ∀ j ∈ l.signers \ C, B.mark j (.coin l.coin) = .some .free ∧ (∀ y ∈ l.items, B.mark j y = .some .free) ∧
    ∀ x ∈ l.positions, B.took j x.attempt = x.commit
  new : ∀ j, ∀ v ∈ B.called j, v.list.coin ≠ l.coin

variable {H key G V l} {C C' : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ B : Book p} {W : Vault p}
theorem law_vault (x : Ask p) (W : Vault p) : lawWith (steered H key G g) (vault x) W = steered H key G g (.inr x) W := lawWith_call ..
theorem fixed_digest (k : PK) (m : Bytes) : fixed H (digest call k m : Common.P Bytes) = PMF.pure (take 64 (H (take 64 (H k.encode) ++ m))) := rfl
theorem law_digest {σ X : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {f : Bytes → Prog X Y Out}
    (hf : ∀ x s, lawWith h (f x) s = PMF.pure (H x, s)) (k : PK) (m : Bytes) (s : σ) :
    lawWith h (digest f k m) s = PMF.pure (take 64 (H (take 64 (H k.encode) ++ m)), s) := by
  simp only [digest, lawWith_seq, hf, PMF.pure_bind, lawWith_pure]
theorem law_each {σ X : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {n : ℕ} {f : Fin n → Prog X Y α} {a : Fin n → α} {s : σ}
    (hf : ∀ i, lawWith h (f i) s = PMF.pure (a i, s)) : lawWith h (each n f) s = PMF.pure (a, s) := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih =>
    rw [each_succ, lawWith_seq, hf, PMF.pure_bind, lawWith_seq, ih fun i => hf i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg PMF.pure (Prod.ext (Fin.cons_self_tail a) rfl)
theorem law_challenge {σ X : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {f : Bytes → Prog X Y Out}
    (hf : ∀ x s, lawWith h (f x) s = PMF.pure (H x, s)) (mu : Bytes) (w : High) (s : σ) : lawWith h (challengeOf f mu w) s =
      PMF.pure ((take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))), s) := by
  simp only [challengeOf, lawWith_seq, hf, PMF.pure_bind, lawWith_pure]
theorem law_pick {i : ℕ} (hi : i < l.positions.length) (W : Vault p) : lawWith (steered H key G g) (pick key.pub l (V.coins l.coin) i) W =
    PMF.pure (pickAt H key G V l i, draw G W (V.coins l.coin, l, i)) := by
  have e := List.getElem?_eq_getElem hi
  simp only [pick, pickAt, e, Option.bind_some]
  rw [lawWith_seq, law_vault]
  show (PMF.pure _).bind _ = _
  rw [PMF.pure_bind, lawWith_seq, law_digest law_hash, PMF.pure_bind, lawWith_map, law_each (a := chalAt H key l l.positions[i] (plusAt G V l i)) fun j => by
    rw [lawWith_map, law_challenge law_hash, PMF.pure_map]; simp only [chalAt, hashAt, commitment, plusAt, Key.pub], PMF.pure_map]
theorem picks_run (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) (W : Vault p) :
    ∀ r ∈ (lawWith (steered H key G g) (is.mapM (pick key.pub l (V.coins l.coin))) W).support,
      r.1 = is.map (pickAt H key G V l) ∧ ∀ i ∈ is, Drawn V l r.2 i := by
  induction is generalizing W with
  | nil => intro r hr; rw [List.mapM_nil] at hr; rw [mem_lawWith_pure.1 hr]; simp
  | cons i is ih =>
    intro r hr
    rw [List.mapM_cons, lawWith_seq, law_pick (hi i (by simp)), PMF.pure_bind] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, b⟩ := ih (fun j h => hi j (by simp [h])) _ y hy
    rw [mem_lawWith_pure.1 hr]
    refine ⟨by simp [a], fun j hj => (List.mem_cons.1 hj).elim (fun e => ?_) (b j)⟩
    exact (quiet_keeps {} (only_mapM (pick_quiet _ _ _) _) _ y hy).drawn _ (by simp [e, draw, enter_apply])
theorem law_mapM {σ X ι : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} {f : ι → Prog X Y α} {a : ι → α} {s : σ}
    (hf : ∀ i, lawWith h (f i) s = PMF.pure (a i, s)) (xs : List ι) : lawWith h (xs.mapM f) s = PMF.pure (xs.map a, s) := by
  induction xs with
  | nil => rw [List.mapM_nil]; rfl
  | cons x xs ih => rw [List.mapM_cons, lawWith_seq, hf, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
theorem masks_run (xs : List (Position × Chal)) (W : Vault p) :
    lawWith (steered H key G g) (List.mapM (β := Fp) (fun x => vault (.mask x.1.attempt x.1.kit x.2)) xs) W =
      PMF.pure (xs.map fun x => statistic key.2 (W.nonces x.1.attempt) x.2 + (W.kits x.1.kit).mask, W) :=
  law_mapM (fun x => by rw [law_vault]; simp only [steered, beside, Vault.answer]; rfl) xs

theorem marks_zero (m) : marks l 0 m = fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else m y :=
  funext fun y => by simp [marks]
theorem marks_add (done more : ℕ) (m) : (fun y => if ∃ x ∈ (l.positions.drop done).take more, y = Item.kit x.kit then some (.masked l.coin)
    else marks l done m y) = marks l (done + more) m := funext fun y => by
  simp only [marks, List.take_add, List.mem_append, or_and_right, exists_or]
  by_cases a : ∃ x ∈ l.positions.take done, y = .kit x.kit <;> by_cases b : ∃ x ∈ (l.positions.drop done).take more, y = .kit x.kit <;> simp only [a, b] <;> simp
theorem Frame.refl (S) (B : Book p) : Frame l S B B := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ h => .inl h⟩
/-- A signer sends on a view of the list. -/
theorem Frame.send {S j} (h : Frame l S B₀ B) (hj : j ∈ S) (f) {o : Open p} (ho : o.view.list = l) : Frame l S B₀ ((B.setMarks j f).send j l.coin o) :=
  ⟨h.key, h.took, fun i hi => (update_of_ne (ne_of_mem_of_not_mem hj hi).symm ..).trans (h.mark i hi), fun i v hv => by
    by_cases e : i = j
    · subst e
      simp only [Book.send, update_self] at hv
      exact hv.elim (fun e => .inr (by rw [e, ho])) (h.called _ v)
    · exact h.called i v (by simpa only [Book.send, Book.setMarks, update_of_ne e] using hv)⟩
theorem Local.other {steps sent done i j} (h : Local H key G V l B₀ B steps sent done i) (e : i ≠ j) (f o) :
    Local H key G V l B₀ ((B.setMarks j f).send j l.coin o) steps sent done i := by
  obtain ⟨a, b, c, d⟩ := h
  constructor <;> simpa only [Book.send, Book.setMarks, update_of_ne e]
theorem Local.note {steps sent done i} (h : Local H key G V l B₀ B steps sent done i) (n r) : Local H key G V l B₀ (B.note n r) steps sent done i :=
  ⟨h.list, h.mark, h.sent, h.short⟩
theorem Frame.note {S} (h : Frame l S B₀ B) (n r) : Frame l S B₀ (B.note n r) := ⟨h.key, h.took, h.mark, h.called⟩

/-- Round 1. -/
theorem list_round (h : Ready key l C B₀) : All H key C C' Q G g ((l.signers \ C).toList.mapM fun j => ask (.list j l)) (B₀, V) fun o s =>
    s.2 = V ∧ Frame l (l.signers \ C) B₀ s.1 ∧ (∀ j ∈ l.signers \ C, Local H key G V l B₀ s.1 [] 0 0 j) ∧ Noted H key G V l s.1 0 0 0 none ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD 0 = V.coins l.coin := by
  let S := l.signers \ C
  refine (All.mapM (Inv := fun d o s => s.2 = V ∧ Frame l S B₀ s.1 ∧ (∀ j ∈ d, Local H key G V l B₀ s.1 [] 0 0 j) ∧
      (∀ j ∉ d, s.1.mark j = B₀.mark j ∧ s.1.called j = B₀.called j) ∧ ((∀ j ∈ S, j ∈ d) → Noted H key G V l s.1 0 0 0 none ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD 0 = V.coins l.coin)) S.toList [] [] (fun d j rest o t e i => ?_)
    ⟨rfl, .refl _ _, by simp, fun _ _ => ⟨rfl, rfl⟩, fun a => absurd (a _ h.some.choose_spec) (by simp)⟩).mono
    fun o s i => ⟨i.1, i.2.1, fun j hj => i.2.2.1 j (mem_toList.2 hj), by simpa using i.2.2.2.2 fun j hj => mem_toList.2 hj⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨rfl, fr, loc, rest', -⟩ := i
  obtain ⟨m, c⟩ : B.mark j = B₀.mark j ∧ B.called j = B₀.called j := rest' j hd
  obtain ⟨f1, f2, f3⟩ := h.free j hj
  refine .ask (fr.key.trans h.key) fun r hr' => ?_
  simp only [Book.act] at hr'
  rw [if_pos ⟨h.form.1, h.form.2.1, (mem_sdiff.1 hj).1, h.form.2.2.1, h.form.2.2.2.1, h.form.2.2.2.2, m ▸ f1, m ▸ f2, fr.took ▸ f3⟩] at hr'
  set B' := (B.setMarks j _).send j l.coin { view := { list := l } } with hB
  have fr' : Frame l S B₀ B' := fr.send hj _ rfl
  have loc' : ∀ i ∈ d ++ [j], Local H key G W l B₀ B' [] 0 0 i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · exact (loc i hi).other (j := j) (fun e => hd (e ▸ hi)) _ _
    · obtain rfl := List.mem_singleton.1 hi
      refine ⟨by simp [hB, Book.send, viewAt], by simp [hB, Book.send, Book.setMarks, marks_zero, m], by simp [hB, Book.send, viewAt], fun v hv e => ?_⟩
      simp only [hB, Book.send, Book.setMarks, update_self, c] at hv
      exact hv.elim (fun e => by rw [e]) fun hv => absurd e (h.new _ v hv)
  have rest'' : ∀ i ∉ d ++ [j], B'.mark i = B₀.mark i ∧ B'.called i = B₀.called i := fun i hi => by
    simp only [List.mem_append, List.mem_singleton, not_or] at hi
    simpa only [hB, Book.send, Book.setMarks, update_of_ne hi.2] using rest' i hi.1
  split_ifs at hr' with ag
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr'
    rw [law_vault] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, ⟨fr'.key, fr'.took, fr'.mark, fr'.called⟩, fun i hi => ⟨(loc' i hi).list, (loc' i hi).mark, (loc' i hi).sent, (loc' i hi).short⟩, rest'',
      fun _ => ⟨⟨True, trivial, by simp [Book.note]⟩, by simp, by simp⟩⟩
  · rw [mem_lawWith_pure.1 hr']
    exact ⟨rfl, fr', loc', rest'', fun a => absurd (fun i hi => (loc' i (a i hi)).sent) ag⟩

/-- The state between two requests: `done` positions are masked, and `sent` are released and refused. -/
structure Phase (H : Bytes → Out) (key : Key) (G : Guide p) (V : Vault p) (l : Listing p) (C : Finset p.Party) (B₀ : Book p)
    (sent done asked : ℕ) (passed : Option ℕ) (s : Book p × Vault p) : Prop where
  keeps : Keeps G (B₀, V) s
  frame : Frame l (l.signers \ C) B₀ s.1
  loc : ∃ steps, (steps = [] → done = 0) ∧ ∀ j ∈ l.signers \ C, Local H key G V l B₀ s.1 steps sent done j
  noted : Noted H key G V l s.1 done sent asked passed
  le : sent ≤ done ∧ done ≤ l.positions.length
  picked : ∀ i < done, Drawn V l s.2 i ∧ pickAt H key G V l i ≠ none

theorem zip_new {done more : ℕ} (h : done + more ≤ l.positions.length) {W : Vault p} (n : W.nonces = V.nonces) (k : W.kits = V.kits) :
    (((l.positions.drop done).take more).zip ((List.range' done more).map (cAt H key G V l))).map
      (fun x => statistic key.2 (W.nonces x.1.attempt) x.2 + (W.kits x.1.kit).mask) = (List.range' done more).map (dAt H key G V l) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : done + i < l.positions.length := by simp at h2; omega
  simp [dAt, List.getElem?_eq_getElem this, n, k]
theorem range_add' (f : ℕ → α) (a b : ℕ) : (List.range a).map f ++ (List.range' a b).map f = (List.range (a + b)).map f := by
  rw [← List.map_append, List.range_eq_range', List.range_eq_range', ← List.range'_append]; simp
theorem filterMap_picks {is : List ℕ} (h : none ∉ is.map (pickAt H key G V l)) :
    (is.map (pickAt H key G V l)).filterMap id = is.map (cAt H key G V l) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
    simp only [List.map_cons, e, List.filterMap_cons_some (show id (some c) = some c from rfl), ih h.2, cAt, Option.getD_some]

/-- A later request, on true replies. -/
theorem step_round (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) {sent done more : ℕ} {s}
    (h : Phase H key G V l C B₀ sent done sent none s) (hm : done + more ≤ l.positions.length) (hp : 0 < done - sent + more) :
    All H key C C' Q G g ((l.signers \ C).toList.mapM fun j =>
      ask (.step j l.coin (V.coins l.coin) ((List.range' sent (done - sent)).map (dAt H key G V l)) more)) s fun o t => Bad H key G V l t.2 ∨
        (Phase H key G V l C B₀ done (done + more) sent none t ∧ (o.getLastD none).join.getD [] = (List.range' done more).map (dAt H key G V l)) := by
  let S := l.signers \ C
  set D := (List.range' sent (done - sent)).map (dAt H key G V l) with hD
  obtain ⟨steps, z, loc⟩ := h.loc
  let steps' := steps ++ [(D, more)]
  refine (All.mapM (Inv := fun d o t => Bad H key G V l t.2 ∨ (Keeps G (B₀, V) t ∧ Frame l S B₀ t.1 ∧
      (∀ j ∈ S, if j ∈ d then Local H key G V l B₀ t.1 steps' done (done + more) j else Local H key G V l B₀ t.1 steps sent done j) ∧
      (∀ i < done, Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∧
      (d ≠ [] → ∀ i < done + more, Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∧
      if ∀ j ∈ S, j ∈ d then Noted H key G V l t.1 (done + more) done sent none ∧
        (o.getLastD none).join.getD [] = (List.range' done more).map (dAt H key G V l) else Noted H key G V l t.1 done sent sent none))
    S.toList [] [] (fun d j rest o t e i => ?_) (.inr ⟨h.keeps, h.frame, fun j hj => by simpa using loc j hj, h.picked, by simp,
      by rw [if_neg fun a => absurd (a _ ne.choose_spec) (by simp)]; exact h.noted⟩)).mono fun o t i => i.imp_right fun i => ?_
  swap
  · obtain ⟨a, b, c, -, d, e⟩ := i
    rw [if_pos fun j hj => by simpa using hj] at e
    exact ⟨⟨a, b, ⟨steps', by simp [steps'], fun j hj => by simpa [hj, S] using c j hj⟩, e.1, ⟨by omega, hm⟩,
      d (by simpa [S] using ne.ne_empty)⟩, by simpa using e.2⟩
  have late := All.late (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := g)
    (m := ask (.step j l.coin (V.coins l.coin) D more)) (only_call trivial) t
  rcases i with ⟨i, a, b, c⟩ | ⟨kp, fr, lo, pk, -, no⟩
  · exact late.mono fun _ u k => .inl ⟨i, a, k.drawn _ b, c⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  have lj := lo j hj
  rw [if_neg hd] at lj
  rw [if_neg fun a => hd (a j hj)] at no
  obtain ⟨tr, htr, no⟩ := no
  refine (late.and (P' := fun a u => Keeps G (B, W) u → _) (.ask (fr.key.trans hk) fun r hr' kp' => ?_)).mono fun _ _ x => x.2 x.1
  have ll : B.lists j l.coin = _ := lj.list
  simp only [Book.act, ll, Option.elim_some, List.length_map, List.length_range] at hr'
  rw [if_pos ⟨by simp [hD], hm, by simpa [hD] using hp⟩] at hr'
  have tv : (if (viewAt V l steps).steps = [] then V.coins l.coin else (viewAt V l steps).toss) = V.coins l.coin := by
    simp only [viewAt]; split_ifs <;> rfl
  have vl : (viewAt V l steps).list = l := rfl
  simp only [tv, vl] at hr'
  obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr'
  obtain ⟨e1, dr⟩ := picks_run _ (fun i hi => by simp at hi; omega) _ y hy
  have ky := quiet_keeps B (only_mapM (pick_quiet _ _ _) _) _ y hy
  have v' : (⟨l, V.coins l.coin, (viewAt V l steps).steps ++ [(D, more)]⟩ : View p) = viewAt V l steps' := by simp [viewAt, steps']
  rw [e1, v'] at hr'
  by_cases bad : none ∈ (List.range' done more).map (pickAt H key G V l)
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 bad
    rw [if_pos bad] at hr'
    rw [mem_lawWith_pure.1 hr']
    exact .inl ⟨i, by simp at hi; omega, dr i hi, e⟩
  rw [if_neg bad] at hr'
  have lm : B.mark j = _ := lj.mark
  rw [filterMap_picks bad, range_add', lm, marks_add] at hr'
  set B' := (B.setMarks j _).send j l.coin ⟨viewAt V l steps', _, done⟩ with hB
  have fr' : Frame l S B₀ B' := fr.send hj _ rfl
  have lo' : ∀ i ∈ S, if i ∈ d ++ [j] then Local H key G V l B₀ B' steps' done (done + more) i else Local H key G V l B₀ B' steps sent done i := by
    intro i hi
    by_cases e : i = j
    · subst e
      rw [if_pos (by simp)]
      refine ⟨by simp [hB, Book.send], by simp [hB, Book.send, Book.setMarks], by simp [hB, Book.send], fun v hv e => ?_⟩
      simp only [hB, Book.send, Book.setMarks, update_self] at hv
      exact hv.elim (fun e => by rw [e]; rfl) fun hv => (lj.short v hv e).trans (by simp [steps'])
    · have := lo i hi
      simp only [List.mem_append, List.mem_singleton, e, or_false]
      split_ifs at this ⊢ <;> exact this.other e _ _
  have pk' {u : Vault p} (k : Keeps G (B, y.2) (B, u)) : ∀ i < done + more, Drawn V l u i ∧ pickAt H key G V l i ≠ none := fun i hi => by
    by_cases e : i < done
    · exact ⟨k.drawn _ (ky.drawn _ (pk i e).1), (pk i e).2⟩
    · have m : i ∈ List.range' done more := by simp; omega
      exact ⟨k.drawn _ (dr i m), fun e => bad (List.mem_map.2 ⟨i, m, e⟩)⟩
  have ag : B'.Agreed C (viewAt V l steps') ↔ ∀ i ∈ S, i ∈ d ++ [j] := by
    refine forall₂_congr fun i hi => ?_
    have := lo' i hi
    split_ifs at this with e
    · exact iff_of_true this.sent e
    · exact iff_of_false (fun hv => by have := this.short _ hv rfl; simp [viewAt, steps'] at this) e
  have re : B'.records l.coin = _ := no
  simp only [re, Option.elim_some] at hr'
  by_cases a : B'.Agreed C (viewAt V l steps')
  · erw [if_pos a, lawWith_seq, masks_run, PMF.pure_bind, zip_new hm (ky.nonces.trans kp.nonces) (ky.kits.trans kp.kits)] at hr'
    have ok : tr ∧ True ∧
        D = (((List.range done).map fun i => (cAt H key G V l i, dAt H key G V l i)).drop sent).map (·.2) := by
      refine ⟨htr, trivial, ?_⟩
      rw [← List.map_drop, List.map_map, List.range_eq_range', List.drop_range']; simp [hD]
    obtain rfl := mem_lawWith_pure.1 hr'
    refine .inr ⟨kp.trans kp', fr'.note _ _, fun i hi => ?_, fun i hi => pk' (.refl _) i (by omega), fun _ => pk' (.refl _), ?_⟩
    · have := lo' i hi
      split_ifs at this ⊢ <;> exact this.note _ _
    · rw [if_pos (ag.1 a)]
      refine ⟨⟨_, ok, ?_⟩, by simp⟩
      simp only [Book.note, update_self, if_pos ok, List.zip_map', range_add']
  · rw [if_neg a] at hr'
    obtain rfl := mem_lawWith_pure.1 hr'
    exact .inr ⟨kp.trans kp', fr', lo', fun i hi => pk' (.refl _) i (by omega), fun _ => pk' (.refl _), by rw [if_neg (mt ag.2 a)]; exact ⟨tr, htr, no⟩⟩

end MoulinTables.Honest
